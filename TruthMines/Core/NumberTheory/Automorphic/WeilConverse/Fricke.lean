module

public import Mathlib.NumberTheory.DirichletCharacter.Bounds
public import TruthMines.Core.NumberTheory.Automorphic.WeilConverse.ScaledReflection

/-! # Primitive-twist Fricke laws from the completed Dirichlet series -/

@[expose] public section
noncomputable section
open Complex UpperHalfPlane
open scoped MatrixGroups ModularForm Manifold
namespace TruthMines.Core.NumberTheory.Automorphic.WeilConverse

open HeckeConverse

private theorem conductor_half {D : ℝ} (hD : 0 < D) (k : ℕ) :
    (D : ℂ) ^ (-(k : ℂ) / 2) = (((Real.sqrt D : ℝ) : ℂ) ^ k)⁻¹ := by
  have h : D ^ (-(k : ℝ) / 2) = ((Real.sqrt D) ^ k)⁻¹ := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hD.le, ← Real.rpow_neg hD.le]
    congr 1; ring
  have h' := congrArg Complex.ofReal h
  simpa [Complex.ofReal_cpow hD.le] using h'

/-- The normalized Fricke action on the positive imaginary axis. -/
theorem fricke_axis (D : ℕ) [NeZero D] {y : ℝ} (hy : 0 < y) :
    (fricke D).toGL • imaginaryPoint y hy =
      imaginaryPoint (y⁻¹ / D)
        (div_pos (inv_pos.mpr hy) (Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne D)))) := by
  have hD : 0 < (D : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne D))
  have hs : 0 < Real.sqrt (D : ℝ) := Real.sqrt_pos.mpr hD
  have hs2 : ((Real.sqrt (D : ℝ) : ℝ) : ℂ) ^ 2 = (D : ℂ) := by
    exact_mod_cast Real.sq_sqrt hD.le
  have hd : (fricke D).toGL.det.val = 1 := (fricke D).property
  apply UpperHalfPlane.ext
  rw [UpperHalfPlane.coe_smul_of_det_pos (hd ▸ zero_lt_one)]
  change ((0 : ℂ) * ((y : ℂ) * Complex.I) + ((-(Real.sqrt (D : ℝ))⁻¹ : ℝ) : ℂ)) /
      (((Real.sqrt (D : ℝ) : ℝ) : ℂ) * ((y : ℂ) * Complex.I) + 0) =
      ((y⁻¹ / (D : ℝ) : ℝ) : ℂ) * Complex.I
  simp only [zero_mul, zero_add, add_zero, Complex.ofReal_neg, Complex.ofReal_inv, Complex.ofReal_div,
    Complex.ofReal_natCast, ← hs2]
  field_simp [Complex.ofReal_ne_zero.mpr hs.ne', Complex.ofReal_ne_zero.mpr hy.ne', Complex.I_ne_zero]
  ring_nf; simp [Complex.I_sq]

/-- A two-series conductor-D reflection gives the actual holomorphic Fricke slash law.
The unit i^k in the reflection cancels the imaginary-axis automorphy factor. -/
theorem fricke_of_paired_reflection {a b : ℕ → ℂ} (ha0 : a 0 = 0) (hb0 : b 0 = 0)
    (ha : PolynomialGrowth a) (hb : PolynomialGrowth b) (k D : ℕ) [NeZero D]
    (η : ℂ) {L V : ℂ → ℂ} (hL : Differentiable ℂ L) (hV : Differentiable ℂ V)
    (hB : BoundedVerticalStrips L) (hagr : ∃ A : ℝ, ∀ s : ℂ, A < s.re →
      L s = dirichletCompletion a s ∧ V s = dirichletCompletion b s)
    (hFE : ∀ s : ℂ, L s = (Complex.I ^ k * η) * (D : ℂ) ^ ((k : ℂ) / 2 - s) * V ((k : ℂ) - s)) :
    fourier a ∣[(k : ℤ)] (fricke D).toGL = η • fourier b := by
  have hD : 0 < (D : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne D))
  have hd : (fricke D).toGL.det.val = 1 := (fricke D).property
  apply eq_of_axis ((mdiff_fourier ha).slash _ _) (by
    change MDiff (fun τ => η * fourier b τ)
    exact mdifferentiable_const.mul (mdiff_fourier hb))
  intro y hy
  have hY : 0 < y⁻¹ / D := div_pos (inv_pos.mpr hy) hD
  have E := paired_axis ha0 hb0 ha hb k hD (Complex.I ^ k * η) hL hV hB hagr hFE hY
  have ey : (y⁻¹ / (D : ℝ))⁻¹ / D = y := by field_simp [hy.ne',hD.ne']
  rw [show imaginaryPoint ((y⁻¹ / (D : ℝ))⁻¹ / D) _ = imaginaryPoint y hy by
    apply UpperHalfPlane.ext; change (_ : ℂ) * Complex.I = _; rw [ey]; rfl] at E
  rw [conductor_half hD, Complex.ofReal_div, Complex.ofReal_inv] at E
  rw [ModularForm.slash_apply, fricke_axis D hy, E]
  have hj : denom (fricke D).toGL (imaginaryPoint y hy) = (Real.sqrt D : ℂ) * ((y : ℂ) * Complex.I) := by
    change _ + (0 : ℂ) = _; rw [add_zero]; rfl
  have hs : (Real.sqrt (D : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hD).ne'
  have hD2 : (D : ℂ) = (Real.sqrt (D : ℝ) : ℂ) ^ 2 := by exact_mod_cast (Real.sq_sqrt hD.le).symm
  simp only [hj, UpperHalfPlane.σ, hd, zero_lt_one, ite_true, ContinuousAlgEquiv.refl_apply,
    abs_one, Complex.ofReal_one, one_zpow, mul_one, zpow_neg, zpow_natCast, Pi.smul_apply,
    smul_eq_mul, Complex.ofReal_natCast, hD2, sq, div_eq_mul_inv, mul_pow, inv_pow, mul_inv, inv_inv]
  field_simp [hs, Complex.I_ne_zero, Complex.ofReal_ne_zero.mpr hy.ne']

theorem twist_polynomialGrowth {q : ℕ} (ψ : DirichletCharacter ℂ q)
    {a : ℕ → ℂ} (ha : PolynomialGrowth a) : PolynomialGrowth (twist ψ a) := by
  obtain ⟨d,C,hC,h⟩ := ha
  refine ⟨d,C,hC, fun n => ?_⟩
  exact (norm_mul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) (ψ.norm_le_one _)).trans (h n))

/-- The genuine normalized Fricke relation for every primitive twist in Weil's input. -/
theorem primitive_fricke {M N k : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N}
    {a b : ℕ → ℂ} (ha0 : a 0 = 0) (hb0 : b 0 = 0) (ha : PolynomialGrowth a)
    (hb : PolynomialGrowth b) (h : PairedTwists M N k χ a b)
    {q : ℕ} [NeZero q] (ψ : DirichletCharacter ℂ q) (hcop : q.Coprime (M*N)) (hψ : ψ.IsPrimitive) :
    fourier (twist ψ a) ∣[(k : ℤ)] (fricke (N*q^2)).toGL =
      (χ (q : ZMod N) * ψ (N : ZMod q) * gaussSum ψ ZMod.stdAddChar ^ 2 / q) •
        fourier (twist ψ⁻¹ b) := by
  obtain ⟨L,V,hL,hV,hB,_,hagr,hFE⟩ := h q ψ hcop hψ
  apply fricke_of_paired_reflection (by simp [twist, ha0]) (by simp [twist, hb0])
    (twist_polynomialGrowth ψ ha) (twist_polynomialGrowth ψ⁻¹ hb) k (N*q^2) _ hL hV hB hagr
  intro s; rw [hFE]; unfold twistRoot; ring

end TruthMines.Core.NumberTheory.Automorphic.WeilConverse
