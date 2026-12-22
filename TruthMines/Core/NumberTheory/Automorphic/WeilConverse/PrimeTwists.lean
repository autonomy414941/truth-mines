module

public import TruthMines.Core.NumberTheory.Automorphic.WeilConverse.CharacterOrthogonality
public import TruthMines.Core.NumberTheory.Automorphic.WeilConverse.Fricke
public import TruthMines.Core.NumberTheory.Automorphic.WeilConverse.MatrixComparison
public import TruthMines.Core.NumberTheory.Automorphic.WeilConverse.TwistAveraging

/-! # Prime twists and the weighted identity of translated Fricke transforms -/

@[expose] public section
noncomputable section
open Complex UpperHalfPlane Finset
open scoped MatrixGroups ModularForm Manifold
namespace TruthMines.Core.NumberTheory.Automorphic.WeilConverse

open HeckeConverse

/-- A real upper-unipotent translation acts by ordinary translation, without a
weight multiplier. -/
theorem slash_translation_apply (f : ℍ → ℂ) (k : ℤ) (x : ℝ) (z : ℍ) :
    (f ∣[k] (translation x).toGL) z = f (x +ᵥ z) := by
  have hd : (translation x).toGL.det.val = 1 := (translation x).property
  have hdz : denom (translation x).toGL z = 1 := by
    change ((0 : ℝ) : ℂ) * (z : ℂ) + ((1 : ℝ) : ℂ) = 1; simp
  have hv : (translation x).toGL • z = x +ᵥ z := by
    apply UpperHalfPlane.ext
    rw [UpperHalfPlane.coe_smul_of_det_pos (hd ▸ zero_lt_one), hdz, div_one, UpperHalfPlane.coe_vadd]
    change ((1 : ℝ) : ℂ) * (z : ℂ) + (x : ℂ) = _; simp [add_comm]
  simp [ModularForm.slash_apply, UpperHalfPlane.σ, hv, hdz]

private theorem translate_sum_eq {q : ℕ} [NeZero q] (ψ : DirichletCharacter ℂ q)
    (hψ : ψ.IsPrimitive) {a : ℕ → ℂ} (ha : PolynomialGrowth a) (k : ℤ) :
    (∑ u : ZMod q, ψ u • (fourier a ∣[k] (translation ((u.val : ℝ) / q)).toGL)) =
      gaussSum ψ ZMod.stdAddChar • fourier (twist ψ⁻¹ a) := by
  rw [show twist ψ⁻¹ a = (fun n : ℕ => ψ⁻¹ (n : ZMod q) * a n) by rfl]
  funext z
  simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, slash_translation_apply]
    using primitive_twist_expansion ψ hψ ha z

/-- Positive-sign Gauss sums: switching both the multiplicative and the additive
character in Mathlib's product formula gives the classical parity factor. -/
theorem gauss_product_prime {q : ℕ} [Fact q.Prime] (ψ : DirichletCharacter ℂ q)
    (hψ : ψ ≠ 1) : gaussSum ψ ZMod.stdAddChar * gaussSum ψ⁻¹ ZMod.stdAddChar =
      ψ (-1) * (q : ℂ) := by
  have e := gaussSum_mul_gaussSum_eq_card hψ (ZMod.isPrimitive_stdAddChar q)
  rw [← mul_gaussSum_inv_eq_gaussSum ψ⁻¹ ZMod.stdAddChar, mul_left_comm, e]
  simp [MulChar.inv_apply']

/-- The two finite sums have matching nebentypus/root normalization. No
principal-character functional equation at the prime q is used. -/
theorem twisted_translation_identity {M N k : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N}
    {a b : ℕ → ℂ} (ha0 : a 0 = 0) (hb0 : b 0 = 0) (ha : PolynomialGrowth a)
    (hb : PolynomialGrowth b) (h : PairedTwists M N k χ a b)
    {q : ℕ} [Fact q.Prime] (ψ : DirichletCharacter ℂ q) (hcop : q.Coprime (M*N)) (hψ : ψ ≠ 1) :
    (∑ u : ZMod q, ψ⁻¹ u • ((fourier a ∣[(k : ℤ)] (translation ((u.val : ℝ) / q)).toGL)
      ∣[(k : ℤ)] (fricke (N*q^2)).toGL)) =
    (χ (q : ZMod N) * ψ (-(N : ZMod q))) •
      ∑ v : ZMod q, ψ v • (fourier b ∣[(k : ℤ)] (translation ((v.val : ℝ) / q)).toGL) := by
  have hprim := primitive_of_prime_nonprincipal hψ
  have invprim := primitive_of_prime_nonprincipal (inv_ne_one.mpr hψ)
  have H := congrArg (fun F : ℍ → ℂ => F ∣[(k : ℤ)] (fricke (N*q^2)).toGL)
    (translate_sum_eq ψ⁻¹ invprim ha (k : ℤ))
  have hd : (fricke (N*q^2)).toGL.det.val = 1 := (fricke (N*q^2)).property
  simp only [inv_inv, SlashAction.sum_slash, ModularForm.smul_slash, UpperHalfPlane.σ, hd,
    zero_lt_one, ite_true, ContinuousAlgEquiv.refl_apply] at H
  rw [H, primitive_fricke ha0 hb0 ha hb h ψ hcop hprim, translate_sum_eq ψ hprim hb,
    smul_smul, smul_smul]
  congr 1
  have e := gauss_product_prime ψ hψ
  have hq : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : q.Prime).ne_zero
  rw [show -(N : ZMod q) = (-1) * (N : ZMod q) by ring, map_mul]
  field_simp [hq]
  linear_combination χ (q : ZMod N) * ψ (N : ZMod q) * gaussSum ψ ZMod.stdAddChar * e

/-- Involutive residue correspondence in Weil's signed comparison. At the unused
nonunit zero this definition takes the value zero, so sums may be over all residues. -/
def reverseResidue {q : ℕ} [Fact q.Prime] (N : ℕ) (u : ZMod q) : ZMod q :=
  (-(N : ZMod q))⁻¹ * u⁻¹

private theorem residue_nonzero {M N q : ℕ} [Fact q.Prime] (h : q.Coprime (M*N)) :
    -(N : ZMod q) ≠ 0 := by
  apply neg_ne_zero.mpr
  intro e
  exact ((Fact.out : q.Prime).coprime_iff_not_dvd.mp (Nat.coprime_mul_iff_right.mp h).2)
    ((ZMod.natCast_eq_zero_iff N q).mp e)

private theorem reindexed_prime_sum {q : ℕ} [Fact q.Prime] (N : ℕ) (hN : -(N : ZMod q) ≠ 0)
    (ψ : DirichletCharacter ℂ q) (B : ZMod q → ℂ) :
    ∑ u : ZMod q, ψ⁻¹ u * B (reverseResidue N u) =
    ψ (-(N : ZMod q)) * ∑ v : ZMod q, ψ v * B v := by
  have hr (u : ZMod q) : reverseResidue N (reverseResidue N u) = u := by
    have hn : (N : ZMod q) ≠ 0 := neg_ne_zero.mp hN
    simp [reverseResidue, mul_left_comm, hn]
  let e : ZMod q ≃ ZMod q := ⟨reverseResidue N, reverseResidue N, hr, hr⟩
  have hc (u : ZMod q) : ψ⁻¹ u = ψ (-(N : ZMod q)) * ψ (reverseResidue N u) := by
    rw [MulChar.inv_apply', ← map_mul]
    apply congrArg ψ
    change u⁻¹ = -(N : ZMod q) * ((-(N : ZMod q))⁻¹ * u⁻¹)
    rw [← mul_assoc, mul_inv_cancel₀ hN, one_mul]
  calc
    _ = ψ (-(N : ZMod q)) * ∑ u : ZMod q, ψ (e u) * B (e u) := by
      rw [Finset.mul_sum]; exact sum_congr rfl fun u _ => by rw [hc]; exact mul_assoc _ _ _
    _ = _ := by rw [e.sum_comp (fun v => ψ v * B v)]

/-- Actual equality of the signed prime discrepancies for any two unit residues.
This is the pointwise orthogonality step before transporting across the Fricke matrix. -/
theorem prime_discrepancies {M N k : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N}
    {a b : ℕ → ℂ} (ha0 : a 0 = 0) (hb0 : b 0 = 0) (ha : PolynomialGrowth a)
    (hb : PolynomialGrowth b) (h : PairedTwists M N k χ a b)
    {q : ℕ} [Fact q.Prime] (hcop : q.Coprime (M*N)) (z : ℍ)
    {u v : ZMod q} (hu : IsUnit u) (hv : IsUnit v) :
    ((fourier a ∣[(k : ℤ)] (translation ((u.val : ℝ) / q)).toGL) ∣[(k : ℤ)] (fricke (N*q^2)).toGL) z -
      χ (q : ZMod N) * (fourier b ∣[(k : ℤ)] (translation (((reverseResidue N u).val : ℝ) / q)).toGL) z =
    ((fourier a ∣[(k : ℤ)] (translation ((v.val : ℝ) / q)).toGL) ∣[(k : ℤ)] (fricke (N*q^2)).toGL) z -
      χ (q : ZMod N) * (fourier b ∣[(k : ℤ)] (translation (((reverseResidue N v).val : ℝ) / q)).toGL) z := by
  let A (w : ZMod q) := ((fourier a ∣[(k : ℤ)] (translation ((w.val : ℝ) / q)).toGL)
    ∣[(k : ℤ)] (fricke (N*q^2)).toGL) z
  let B (w : ZMod q) := (fourier b ∣[(k : ℤ)] (translation ((w.val : ℝ) / q)).toGL) z
  let C := χ (q : ZMod N)
  apply prime_residue_discrepancies_equal (fun w => A w - C * B (reverseResidue N w)) _ hu hv
  intro ξ hξ
  have hn : ξ ≠ 1 := by
    intro ee
    have e := ξ.eq_one_iff_conductor_eq_one.mp ee
    rw [show ξ.conductor = q from hξ] at e
    exact (Fact.out : q.Prime).ne_one e
  let ψ := ξ⁻¹
  have hh := congrFun (twisted_translation_identity ha0 hb0 ha hb h ψ hcop (inv_ne_one.mpr hn)) z
  have h₁ : ∑ w : ZMod q, ξ w * A w = (C * ψ (-(N : ZMod q))) * ∑ w : ZMod q, ψ w * B w := by
    simpa only [ψ, inv_inv, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, C, A, B] using hh
  have h₂ := reindexed_prime_sum N (residue_nonzero hcop) ψ B
  change ∑ w : ZMod q, ξ w * (A w - C * B (reverseResidue N w)) = 0
  simp only [mul_sub, Finset.sum_sub_distrib]
  have t : ∑ w : ZMod q, ξ w * (C * B (reverseResidue N w)) =
      C * ∑ w : ZMod q, ψ⁻¹ w * B (reverseResidue N w) := by
    rw [Finset.mul_sum]; refine sum_congr rfl fun w _ => ?_; simp [ψ, mul_left_comm]
  rw [t, h₁, h₂]; ring

end TruthMines.Core.NumberTheory.Automorphic.WeilConverse
