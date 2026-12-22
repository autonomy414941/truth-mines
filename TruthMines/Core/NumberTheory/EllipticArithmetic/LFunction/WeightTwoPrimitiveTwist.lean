module

public import TruthMines.Core.NumberTheory.EllipticArithmetic.LFunction.WeightTwoAdditiveTwist
public import TruthMines.Core.NumberTheory.Automorphic.WeilConverse.Basic
public import TruthMines.Core.NumberTheory.Automorphic.WeilConverse.MatrixComparison
import TruthMines.Core.NumberTheory.Automorphic.WeilConverse.IntegralLifts
import TruthMines.Core.NumberTheory.Automorphic.WeilConverse.FrickeCharacter
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Group
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring

/-!
# Forward primitive Dirichlet twists of weight-two cusp forms

A genuine weight-two cusp form on Gamma0(N) gives the analytic
primitive-twist inputs of the existing Weil converse. The proof works
at every character conductor coprime to N, and uses no hypothesis of a
Dirichlet-twist functional equation.

The matrix step uses the existing determinant-one Fricke factorization.
Finite Fourier inversion gives the primitive Gauss-sum product, including
at composite conductor. The analytic step uses the native completed
additive twists, a Mellin bound on each vertical strip, and the exact
rational representative of the Fricke companion on Gamma0(N).

No elliptic-curve modularity theorem, algebraic period normalization, or
newform hypothesis is used.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.Core.NumberTheory.EllipticArithmetic.WeightTwoPrimitiveTwist

open scoped BigOperators ZMod

namespace Translation

theorem gauss_product_primitive {n : ℕ} [NeZero n]
    (χ : DirichletCharacter ℂ n) (hχ : χ.IsPrimitive) :
    gaussSum χ ZMod.stdAddChar * gaussSum χ⁻¹ ZMod.stdAddChar = χ (-1) * (n : ℂ) := by
  have hcoef : (𝓕 (𝓕 (χ : ZMod n → ℂ))) 1 =
      gaussSum χ ZMod.stdAddChar * gaussSum χ⁻¹ ZMod.stdAddChar := by
    rw [ZMod.dft_apply]
    simp only [mul_one, smul_eq_mul, hχ.fourierTransform_eq_inv_mul_gaussSum]
    calc
      _ = (gaussSum χ ZMod.stdAddChar) * ∑ j : ZMod n, χ⁻¹ (-j) * ZMod.stdAddChar (-j) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl (fun _ _ ↦ by ring)
      _ = _ := by
        apply congrArg (gaussSum χ ZMod.stdAddChar * ·)
        exact Fintype.sum_equiv (Equiv.neg (ZMod n)) _ _ (fun _ ↦ rfl)
  simpa only [smul_eq_mul,mul_comm] using
    hcoef.symm.trans (congrFun (ZMod.dft_dft (χ : ZMod n → ℂ)) 1)

/-- The unit -1/(N*a) that labels the opposite cusp after Fricke. -/
def oppositeResidueUnit {N q : ℕ} [NeZero q] (hcop : Nat.Coprime q N)
    (a : (ZMod q)ˣ) : (ZMod q)ˣ :=
  (-1) * (a * ZMod.unitOfCoprime N hcop.symm)⁻¹

private theorem oppositeResidueUnit_product {N q : ℕ} [NeZero q] (hcop : Nat.Coprime q N)
    (a : (ZMod q)ˣ) :
    (a : ZMod q) * (N : ZMod q) * (oppositeResidueUnit hcop a : ZMod q) = -1 := by
  let v : (ZMod q)ˣ := a * ZMod.unitOfCoprime N hcop.symm
  have h : v * ((-1) * v⁻¹) = -1 := by simp
  rw [← ZMod.coe_unitOfCoprime N hcop.symm]
  change ((v * ((-1) * v⁻¹) : (ZMod q)ˣ) : ZMod q) = ((-1 : (ZMod q)ˣ) : ZMod q)
  exact congrArg Units.val h

theorem exists_integral_upperLeft {N q : ℕ} [NeZero q] (hcop : Nat.Coprime q N)
    (a : (ZMod q)ˣ) :
    ∃ d : ℤ, d * (q : ℤ) - ((a : ZMod q).val : ℤ) * (N : ℤ) *
      ((oppositeResidueUnit hcop a : ZMod q).val : ℤ) = 1 := by
  let t : ℤ := 1 + ((a : ZMod q).val : ℤ) * (N : ℤ) *
      ((oppositeResidueUnit hcop a : ZMod q).val : ℤ)
  have ht : (t : ZMod q) = 0 := by
    dsimp [t]
    simp only [Int.cast_add,Int.cast_one,Int.cast_mul,Int.cast_natCast,ZMod.natCast_zmod_val,
      oppositeResidueUnit_product,add_neg_cancel]
  obtain ⟨d,hd⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd t q).mp ht
  refine ⟨d,?_⟩
  dsimp [t] at hd
  linear_combination -hd

open CongruenceSubgroup Matrix.SpecialLinearGroup UpperHalfPlane
open scoped MatrixGroups ModularForm
open TruthMines.Core.NumberTheory.Automorphic.WeilConverse

private def forwardGamma (N q : ℕ) (a b d : ℤ)
    (hd : d * (q : ℤ) - a * (N : ℤ) * b = 1) : SL(2,ℤ) :=
  ⟨!![d,a; (N : ℤ)*b,(q : ℤ)], by
    simpa [Matrix.det_fin_two_of,mul_assoc] using hd⟩

theorem forwardIntegralFrickeFactor {N q : ℕ} [NeZero N] [NeZero q]
    (hcop : Nat.Coprime q N) (a : (ZMod q)ˣ) :
    ∃ γ : SL(2,ℤ), γ ∈ Gamma0 N ∧ γ 1 1 = (q : ℤ) ∧
      translation (((a : ZMod q).val : ℝ) / q) * fricke (N*q^2) =
        (Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) γ) * fricke N *
          translation (((oppositeResidueUnit hcop a : ZMod q).val : ℝ) / q) := by
  let u : ℤ := (a : ZMod q).val
  let v : ℤ := (oppositeResidueUnit hcop a : ZMod q).val
  obtain ⟨d,hd⟩ := exists_integral_upperLeft hcop a
  let γ : SL(2,ℤ) := forwardGamma N q u v d hd
  have hγ : γ ∈ Gamma0 N := by
    rw [Gamma0_mem]
    change (((N : ℤ) * v : ℤ) : ZMod N) = 0
    simp
  have hdr : (q : ℝ) * (d : ℝ) - (u : ℝ) * ((N : ℝ) * (v : ℝ)) = 1 := by
    have hc : (d : ℝ) * (q : ℝ) - (u : ℝ) * (N : ℝ) * (v : ℝ) = 1 := by exact_mod_cast hd
    linear_combination hc
  let A := pairMatrix (q : ℝ) (d : ℝ) (u : ℝ) ((N : ℝ)*(v : ℝ)) hdr
  have hinv : (Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) γ)⁻¹ = A := by
    apply Subtype.ext
    rw [Matrix.SpecialLinearGroup.SL2_inv_expl]
    let B : Matrix (Fin 2) (Fin 2) ℝ := (Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) γ).val
    change (!![B 1 1,-B 0 1;-B 1 0,B 0 0] : Matrix (Fin 2) (Fin 2) ℝ) = A.val
    have hB : B = !![(d : ℝ),(u : ℝ);(N : ℝ) * (v : ℝ),(q : ℝ)] := by
      dsimp only [B]
      rw [real_entries]
      simp [γ, forwardGamma]
    rw [hB]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [A,pairMatrix]
  have hmap : Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) γ = A⁻¹ := by
    apply inv_injective
    simpa using hinv
  have hcore := pair_fricke_relation (N := N) (p := q) (u : ℝ) (v : ℝ) (d : ℝ) hdr
  have h := congrArg (fun X : SL(2,ℝ) ↦ A⁻¹ * X) hcore
  refine ⟨γ,hγ,rfl,?_⟩
  change translation ((u : ℝ) / q) * fricke (N*q^2) =
    (Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) γ) * fricke N * translation ((v : ℝ) / q)
  rw [hmap]
  change A⁻¹ * (A * translation ((u : ℝ) / q) * fricke (N*q^2)) =
    A⁻¹ * (fricke N * translation ((v : ℝ) / q)) at h
  simpa only [mul_assoc, inv_mul_cancel_left] using h

theorem forwardResidueFrickeSlash {N q : ℕ} [NeZero N] [NeZero q]
    (hcop : Nat.Coprime q N) (χ : DirichletCharacter ℂ N) (k : ℤ) {F : ℍ → ℂ}
    (hF : HasNebentypus χ k F) (a : (ZMod q)ˣ) :
    (F ∣[k] (translation (((a : ZMod q).val : ℝ) / q)).toGL) ∣[k] (fricke (N*q^2)).toGL =
      χ (q : ZMod N) •
        ((F ∣[k] (fricke N).toGL) ∣[k] (translation
          (((oppositeResidueUnit hcop a : ZMod q).val : ℝ) / q)).toGL) := by
  obtain ⟨γ,hΓ,hq,hmat⟩ := forwardIntegralFrickeFactor hcop a
  have h := congrArg (fun X : SL(2,ℝ) ↦ F ∣[k] X.toGL) hmat
  have hγ := hF γ hΓ
  rw [hq, Int.cast_natCast] at hγ
  change F ∣[k] (Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) γ).toGL =
    χ (q : ZMod N) • F at hγ
  have hNdet : (fricke N).toGL.det.val = 1 := (fricke N).property
  have hTdet :
      (translation (((oppositeResidueUnit hcop a : ZMod q).val : ℝ) / q)).toGL.det.val = 1 :=
    (translation _).property
  simpa only [map_mul, SlashAction.slash_mul, hγ, ModularForm.smul_slash, UpperHalfPlane.σ,
    hNdet, hTdet, zero_lt_one, ite_true, ContinuousAlgEquiv.refl_apply] using h

private theorem oppositeResidueUnit_involutive {N q : ℕ} [NeZero q] (hcop : Nat.Coprime q N) :
    Function.Involutive (oppositeResidueUnit hcop) := by
  intro a
  simp [oppositeResidueUnit, mul_left_comm, mul_comm]

private def reflectedResidue {N q : ℕ} [NeZero q] (hcop : Nat.Coprime q N) (x : ZMod q) : ZMod q :=
  if h : IsUnit x then (oppositeResidueUnit hcop h.unit : ZMod q) else x

private theorem reflectedResidue_of_unit {N q : ℕ} [NeZero q] (hcop : Nat.Coprime q N)
    (a : (ZMod q)ˣ) :
    reflectedResidue hcop (a : ZMod q) = (oppositeResidueUnit hcop a : ZMod q) := by
  rw [reflectedResidue, dite_eq_left a.isUnit, show a.isUnit.unit = a from Units.ext a.isUnit.unit_spec]

private theorem reflectedResidue_involutive {N q : ℕ} [NeZero q] (hcop : Nat.Coprime q N) :
    Function.Involutive (reflectedResidue hcop) := by
  intro x
  by_cases hx : IsUnit x
  · obtain ⟨a,rfl⟩ := hx
    rw [reflectedResidue_of_unit, reflectedResidue_of_unit, oppositeResidueUnit_involutive]
  · simp only [reflectedResidue, dite_eq_right hx]

private theorem inverseCharacter_reflectedResidue {N q : ℕ} [NeZero q] (hcop : Nat.Coprime q N)
    (ψ : DirichletCharacter ℂ q) (x : ZMod q) :
    ψ⁻¹ x = ψ (-(N : ZMod q)) * ψ (reflectedResidue hcop x) := by
  by_cases hx : IsUnit x
  · obtain ⟨a,rfl⟩ := hx
    have h := congrArg ψ (oppositeResidueUnit_product hcop a)
    simp only [map_mul] at h
    have hs : ψ (-1)^2 = 1 := by rw [pow_two, ← map_mul]; simp
    have hn : ψ (a : ZMod q) ≠ 0 := MulChar.apply_ne_zero_iff.mpr a.isUnit
    rw [reflectedResidue_of_unit, MulChar.inv_apply_eq_inv',
      show -(N : ZMod q) = (-1) * (N : ZMod q) by simp, map_mul, ← one_div, div_eq_iff hn]
    calc
      1 = ψ (-1)^2 := hs.symm
      _ = ψ (-1) * (ψ (a : ZMod q) * ψ (N : ZMod q) *
        ψ (oppositeResidueUnit hcop a : ZMod q)) := by rw [h,pow_two]
      _ = _ := by ring
  · simp only [reflectedResidue, dite_eq_right hx, MulChar.map_nonunit _ hx, mul_zero]

theorem forwardWeightedFricke {N q : ℕ} [NeZero N] [NeZero q]
    (hcop : Nat.Coprime q N) (χ : DirichletCharacter ℂ N) (ψ : DirichletCharacter ℂ q)
    (k : ℤ) {F : ℍ → ℂ} (hF : HasNebentypus χ k F) :
    (∑ x : ZMod q, ψ⁻¹ x • (F ∣[k] (translation ((x.val : ℝ) / q)).toGL)) ∣[k]
        (fricke (N*q^2)).toGL =
      (χ (q : ZMod N) * ψ (-(N : ZMod q))) •
        ∑ y : ZMod q, ψ y • ((F ∣[k] (fricke N).toGL) ∣[k]
          (translation ((y.val : ℝ) / q)).toGL) := by
  let e : ZMod q ≃ ZMod q := (reflectedResidue_involutive hcop).toPerm _
  let G : ZMod q → ℍ → ℂ := fun y ↦ ψ y • ((F ∣[k] (fricke N).toGL) ∣[k]
    (translation ((y.val : ℝ) / q)).toGL)
  have hW : (fricke (N*q^2)).toGL.det.val = 1 := (fricke (N*q^2)).property
  simp only [SlashAction.sum_slash, ModularForm.smul_slash, UpperHalfPlane.σ,
    hW, zero_lt_one, ite_true, ContinuousAlgEquiv.refl_apply]
  change _ = (χ (q : ZMod N) * ψ (-(N : ZMod q))) • ∑ y, G y
  rw [← e.sum_comp G, Finset.smul_sum]
  refine Finset.sum_congr rfl (fun x _ ↦ ?_)
  by_cases hx : IsUnit x
  · obtain ⟨a,rfl⟩ := hx
    change _ = (χ (q : ZMod N) * ψ (-(N : ZMod q))) • G (reflectedResidue hcop ↑a)
    rw [forwardResidueFrickeSlash hcop χ k hF a, inverseCharacter_reflectedResidue hcop ψ,
      reflectedResidue_of_unit]
    simp only [G,smul_smul]
    congr 1
    ring
  · change _ = (χ (q : ZMod N) * ψ (-(N : ZMod q))) • G (reflectedResidue hcop x)
    simp only [G,reflectedResidue,dite_eq_right hx,MulChar.map_nonunit _ hx,zero_smul,smul_zero]

end Translation

open Set MeasureTheory
open scoped Real
open TruthMines.Core.NumberTheory.Automorphic.HeckeConverse

namespace Mellin

theorem boundedVerticalStrips_mellin (A : ℝ → ℂ) (hA : ∀ z, MellinConvergent A z) :
    BoundedVerticalStrips (mellin A) := by
  let w (z : ℂ) (t : ℝ) := ‖(t : ℂ)^(z - 1) • A t‖
  have hw (z : ℂ) : IntegrableOn (w z) (Ioi 0) := (hA z).norm
  intro u v
  refine ⟨∫ t in Ioi (0 : ℝ), w (u : ℂ) t + w (v : ℂ) t,?_⟩
  intro z hz
  calc
    ‖mellin A z‖ ≤ ∫ t in Ioi (0 : ℝ), w z t := norm_integral_le_integral_norm _
    _ ≤ _ := by
      apply setIntegral_mono_on (hw z) ((hw (u : ℂ)).add (hw (v : ℂ))) measurableSet_Ioi
      intro t ht
      have ht0 : 0 < t := ht
      change w z t ≤ w (u : ℂ) t + w (v : ℂ) t
      simp only [w,norm_smul,Complex.norm_cpow_eq_rpow_re_of_pos ht0,Complex.sub_re,
        Complex.one_re,Complex.ofReal_re]
      by_cases h1 : t ≤ 1
      · have hpow := Real.rpow_le_rpow_of_exponent_ge ht0 h1 (sub_le_sub_right hz.1 1)
        have hm := mul_le_mul_of_nonneg_right hpow (norm_nonneg (A t))
        have hn := mul_nonneg (Real.rpow_nonneg ht0.le (v-1)) (norm_nonneg (A t))
        linarith
      · have hpow := Real.rpow_le_rpow_of_exponent_le (le_of_lt (lt_of_not_ge h1))
          (sub_le_sub_right hz.2 1)
        have hm := mul_le_mul_of_nonneg_right hpow (norm_nonneg (A t))
        have hn := mul_nonneg (Real.rpow_nonneg ht0.le (u-1)) (norm_nonneg (A t))
        linarith

theorem mellin_reflection_of_axis (A B : ℝ → ℂ) {D : ℝ} (hD : 0 < D) (c : ℂ)
    (h : ∀ t > 0, A ((D * t)⁻¹) = (c * (D : ℂ)) * (t : ℂ)^2 * B t) (s : ℂ) :
    mellin A s = c * (D : ℂ)^(1-s) * mellin B (2-s) := by
  have hleft : mellin (fun t ↦ A ((D*t)⁻¹)) (-s) = (D : ℂ)^s * mellin A s := by
    calc
      _ = (D : ℂ)^(-(-s)) • mellin (fun t : ℝ ↦ A t⁻¹) (-s) :=
        mellin_comp_mul_left (fun t : ℝ ↦ A t⁻¹) (-s) hD
      _ = _ := by rw [mellin_comp_inv, neg_neg, smul_eq_mul]
  have hright : mellin (fun t ↦ A ((D*t)⁻¹)) (-s) =
      (c * (D : ℂ)) * mellin B (2-s) := by
    calc
      _ = mellin (fun t : ℝ ↦ (c * (D : ℂ)) • ((t : ℂ)^(2 : ℂ) • B t)) (-s) := by
        unfold mellin
        apply setIntegral_congr_fun measurableSet_Ioi
        intro t ht
        change (t : ℂ)^(-s-1) • A ((D*t)⁻¹) = (t : ℂ)^(-s-1) •
          ((c * (D : ℂ)) • ((t : ℂ)^(2 : ℂ) • B t))
        apply congrArg (fun x : ℂ ↦ (t : ℂ)^(-s-1) • x)
        simpa only [smul_eq_mul,Complex.cpow_two,mul_assoc] using h t ht
      _ = _ := by
        rw [mellin_const_smul,mellin_cpow_smul,show -s + 2 = 2-s by ring,smul_eq_mul]
  have hD' : (D : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hD.ne'
  calc
    _ = (D : ℂ)^(-s) * ((D : ℂ)^s * mellin A s) := by
      rw [← mul_assoc,← Complex.cpow_add _ _ hD',neg_add_cancel,Complex.cpow_zero,one_mul]
    _ = (D : ℂ)^(-s) * ((c * (D : ℂ)) * mellin B (2-s)) := by rw [← hleft,hright]
    _ = _ := by
      rw [show (1 : ℂ)-s = 1 + -s by ring, Complex.cpow_add _ _ hD', Complex.cpow_one]
      ring

end Mellin

open Complex UpperHalfPlane Matrix.GeneralLinearGroup CongruenceSubgroup
open scoped MatrixGroups ModularForm
open TruthMines.Core.NumberTheory.Automorphic.WeilConverse
open TruthMines.Core.NumberTheory.EllipticArithmetic.WeightTwoAdditiveTwist

namespace FrickeCompanion

/-- The rational Fricke representative with entries (0,-1;N,0). -/
def rationalFricke (N : ℕ) [NeZero N] : GL (Fin 2) ℚ :=
  mkOfDetNeZero !![0,-1; (N : ℚ),0] (by
    simpa [Matrix.det_fin_two_of] using (Nat.cast_ne_zero.mpr (NeZero.ne N) : (N : ℚ) ≠ 0))

/-- The real image of the rational Fricke representative, before rescaling to determinant one. -/
def rawFricke (N : ℕ) [NeZero N] : GL (Fin 2) ℝ :=
  (rationalFricke N).map (Rat.castHom ℝ)

theorem rawFricke_entries (N : ℕ) [NeZero N] :
    (rawFricke N : Matrix (Fin 2) (Fin 2) ℝ) = !![0,-1; (N : ℝ),0] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [rawFricke,rationalFricke]

theorem rawFricke_scalar_entries (N : ℕ) [NeZero N] :
    (rawFricke N : Matrix (Fin 2) (Fin 2) ℝ) =
      Real.sqrt N • ((fricke N).toGL : Matrix (Fin 2) (Fin 2) ℝ) := by
  have hp : 0 < (N : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne N))
  have hs := Real.sqrt_pos.mpr hp
  have hF : ((fricke N).toGL : Matrix (Fin 2) (Fin 2) ℝ) =
      !![0,-(Real.sqrt N)⁻¹; Real.sqrt N,0] := rfl
  rw [rawFricke_entries,hF]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [hs.ne', ← sq, Real.sq_sqrt hp.le]

theorem rawFricke_det (N : ℕ) [NeZero N] : (rawFricke N).det.val = (N : ℝ) := by
  change Matrix.det (rawFricke N : Matrix (Fin 2) (Fin 2) ℝ) = _
  rw [rawFricke_entries, Matrix.det_fin_two_of]
  simp

theorem rawFricke_slash_eq (N : ℕ) [NeZero N] (F : ℍ → ℂ) :
    F ∣[(2 : ℤ)] rawFricke N = F ∣[(2 : ℤ)] (fricke N).toGL := by
  funext z
  have hp : 0 < (N : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne N))
  have hs := Real.sqrt_pos.mpr hp
  have hsQ := Complex.ofReal_ne_zero.mpr hs.ne'
  have hds : (fricke N).toGL.det.val = 1 := (fricke N).property
  have hn : num (rawFricke N) z = (Real.sqrt N : ℂ) * num (fricke N).toGL z := by
    unfold num
    rw [rawFricke_scalar_entries]
    simp only [Matrix.smul_apply, smul_eq_mul, Complex.ofReal_mul]
    ring
  have hd : denom (rawFricke N) z = (Real.sqrt N : ℂ) * denom (fricke N).toGL z := by
    unfold denom
    rw [rawFricke_scalar_entries]
    simp only [Matrix.smul_apply, smul_eq_mul, Complex.ofReal_mul]
    ring
  have ha : rawFricke N • z = (fricke N).toGL • z := by
    apply UpperHalfPlane.ext
    rw [UpperHalfPlane.coe_smul_of_det_pos (rawFricke_det N ▸ hp),
      UpperHalfPlane.coe_smul_of_det_pos (hds ▸ zero_lt_one),hn,hd,
      mul_div_mul_left _ _ hsQ]
  have hs2 : (Real.sqrt (N : ℝ) : ℂ)^2 = (N : ℂ) := by exact_mod_cast Real.sq_sqrt hp.le
  rw [ModularForm.slash_apply,ModularForm.slash_apply,ha,hd]
  simp only [UpperHalfPlane.σ,rawFricke_det,hds,hp,zero_lt_one,ite_true,
    ContinuousAlgEquiv.refl_apply,abs_of_pos hp,abs_one,Complex.ofReal_one,Complex.ofReal_natCast,
    one_zpow,mul_one]
  rw [zpow_neg,zpow_neg,zpow_ofNat,zpow_ofNat,mul_pow,hs2,mul_inv]
  field_simp [Complex.ofReal_ne_zero.mpr hp.ne',denom_ne_zero (fricke N).toGL z]
  simp

open ConjAct Matrix.SpecialLinearGroup
open scoped Pointwise

private theorem rawFricke_square_commute (N : ℕ) [NeZero N] (X : GL (Fin 2) ℝ) :
    (rawFricke N * rawFricke N) * X = X * (rawFricke N * rawFricke N) := by
  apply Units.ext
  change ((rawFricke N : Matrix _ _ ℝ) * (rawFricke N : Matrix _ _ ℝ)) * X.val =
    X.val * ((rawFricke N : Matrix _ _ ℝ) * (rawFricke N : Matrix _ _ ℝ))
  have hsq : (rawFricke N : Matrix (Fin 2) (Fin 2) ℝ) * (rawFricke N : Matrix _ _ ℝ) =
      (-(N : ℝ)) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    rw [rawFricke_entries]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  simp only [hsq,smul_mul_assoc,mul_smul_comm,one_mul,mul_one]

private theorem rawFricke_conjugate {N : ℕ} [NeZero N] (γ : SL(2,ℤ)) (hγ : γ ∈ Gamma0 N) :
    ∃ δ : SL(2,ℤ), δ ∈ Gamma0 N ∧
      rawFricke N * mapGL ℝ γ = mapGL ℝ δ * rawFricke N ∧
      mapGL ℝ γ * rawFricke N = rawFricke N * mapGL ℝ δ := by
  obtain ⟨δ,hδ,_,hmat⟩ := fricke_conjugate γ hγ
  have hRaw : rawFricke N * mapGL ℝ γ = mapGL ℝ δ * rawFricke N := by
    apply Units.ext
    change (rawFricke N : Matrix (Fin 2) (Fin 2) ℝ) * (mapGL ℝ γ).val =
      (mapGL ℝ δ).val * (rawFricke N : Matrix (Fin 2) (Fin 2) ℝ)
    rw [rawFricke_scalar_entries,smul_mul_assoc,mul_smul_comm]
    exact congrArg (fun X : SL(2,ℝ) ↦ Real.sqrt N • X.val) hmat
  refine ⟨δ,hδ,hRaw,?_⟩
  calc
    _ = ((mapGL ℝ γ) * (rawFricke N * rawFricke N)) * (rawFricke N)⁻¹ := by group
    _ = ((rawFricke N * rawFricke N) * mapGL ℝ γ) * (rawFricke N)⁻¹ := by
      rw [rawFricke_square_commute]
    _ = (rawFricke N * (rawFricke N * mapGL ℝ γ)) * (rawFricke N)⁻¹ := by group
    _ = _ := by rw [hRaw]; group

theorem rationalFricke_normalizes_Gamma0 (N : ℕ) [NeZero N] :
    rationalLevel (Gamma0 N) (rationalFricke N) = (Gamma0 N : Subgroup (GL (Fin 2) ℝ)) := by
  ext X
  rw [rationalLevel, map_inv, Subgroup.mem_inv_pointwise_smul_iff, ConjAct.toConjAct_smul]
  change (rawFricke N * X * (rawFricke N)⁻¹) ∈
    (Gamma0 N : Subgroup (GL (Fin 2) ℝ)) ↔ X ∈ (Gamma0 N : Subgroup (GL (Fin 2) ℝ))
  change (∃ γ : SL(2,ℤ), γ ∈ Gamma0 N ∧ mapGL ℝ γ = rawFricke N * X * (rawFricke N)⁻¹) ↔
    (∃ γ : SL(2,ℤ), γ ∈ Gamma0 N ∧ mapGL ℝ γ = X)
  constructor
  · rintro ⟨γ,hγ,he⟩
    obtain ⟨δ,hδ,_,hr⟩ := rawFricke_conjugate γ hγ
    refine ⟨δ,hδ,?_⟩
    calc
      _ = (rawFricke N)⁻¹ * mapGL ℝ γ * rawFricke N := by rw [mul_assoc,hr]; group
      _ = _ := by rw [he]; group
  · rintro ⟨γ,hγ,he⟩
    obtain ⟨δ,hδ,hl,_⟩ := rawFricke_conjugate γ hγ
    refine ⟨δ,hδ,?_⟩
    rw [← he,hl]
    group

/-- The normalized Fricke companion as an actual cusp form of level Gamma0(N). -/
def frickeMate {N : ℕ} [NeZero N] (f : CuspForm (Gamma0 N) 2) :
    CuspForm (Gamma0 N) 2 :=
  rationalFricke_normalizes_Gamma0 N ▸ rationalTranslate f (rationalFricke N)

private theorem coe_cast_cusp {Γ Γ' : Subgroup (GL (Fin 2) ℝ)} {k : ℤ}
    (h : Γ = Γ') (f : CuspForm Γ k) :
    ((h ▸ f : CuspForm Γ' k) : ℍ → ℂ) = (f : ℍ → ℂ) := by
  subst Γ'
  rfl

theorem frickeMate_coe {N : ℕ} [NeZero N] (f : CuspForm (Gamma0 N) 2) :
    (frickeMate f : ℍ → ℂ) = (f : ℍ → ℂ) ∣[(2 : ℤ)] (fricke N).toGL := by
  unfold frickeMate
  rw [coe_cast_cusp]
  change (f : ℍ → ℂ) ∣[(2 : ℤ)] rawFricke N = _
  exact rawFricke_slash_eq N _

end FrickeCompanion

open Complex Filter Set MeasureTheory UpperHalfPlane CongruenceSubgroup Function.Periodic
open scoped MatrixGroups BigOperators
open TruthMines.Core.NumberTheory.EllipticArithmetic.WeightTwoAdditiveTwist
open TruthMines.Core.NumberTheory.Automorphic.WeilConverse
open TruthMines.Core.NumberTheory.Automorphic.HeckeConverse

namespace AnalyticCompletion

def atResidue {q : ℕ} (x : ZMod q) : ℚ := (x.val : ℚ) / q

private theorem qParam_atResidue {q : ℕ} [NeZero q] (x : ZMod q) :
    qParam 1 (atResidue x : ℂ) = ZMod.stdAddChar x := by
  have h : ZMod.stdAddChar x = Complex.exp (2 * (Real.pi : ℂ) * Complex.I * x.val / q) := by
    simpa using ZMod.stdAddChar_coe (N := q) (x.val : ℤ)
  rw [h,qParam]
  push_cast [atResidue]
  congr 1
  ring

private theorem gauss_phase {q : ℕ} [NeZero q] (ψ : DirichletCharacter ℂ q)
    (hψ : ψ.IsPrimitive) (n : ℕ) :
    ∑ x : ZMod q, ψ x * qParam 1 (atResidue x : ℂ)^n =
      (ψ⁻¹) (n : ZMod q) * gaussSum ψ ZMod.stdAddChar := by
  simp only [qParam_atResidue, ← AddChar.map_nsmul_eq_pow, nsmul_eq_mul]
  exact gaussSum_mulShift_of_isPrimitive ZMod.stdAddChar hψ (n : ZMod q)

variable {N q : ℕ} [NeZero N] [NeZero q]

/-- The level-Gamma0 Fourier coefficients at infinity, whose width is one. -/
def weightTwoCoeffs (f : CuspForm (Gamma0 N) 2) (n : ℕ) : ℂ := (qExpansion 1 f).coeff n

/-- The character-weighted sum of completed rational additive twists. -/
def weightedCompletion (f : CuspForm (Gamma0 N) 2) (ψ : DirichletCharacter ℂ q) (s : ℂ) : ℂ :=
  ∑ x : ZMod q, ψ x * ModularForm.Λ (by norm_num : (0 : ℤ) < 2) (additiveTranslate f (atResidue x)) s

private theorem cusp_mellinConvergent {Γ : Subgroup (GL (Fin 2) ℝ)} [Γ.IsArithmetic]
    (f : CuspForm Γ 2) (s : ℂ) :
    MellinConvergent (fun t : ℝ ↦ f (ofComplex (Complex.I * (t : ℂ)))) s :=
  ((CuspForm.isStrongFEPair (by norm_num : (0 : ℤ) < 2) f).hasMellin s).1

def weightedAxis (f : CuspForm (Gamma0 N) 2) (ψ : DirichletCharacter ℂ q) (t : ℝ) : ℂ :=
  ∑ x : ZMod q, ψ x * additiveTranslate f (atResidue x) (ofComplex (Complex.I * (t : ℂ)))

theorem weightedAxis_convergent (f : CuspForm (Gamma0 N) 2) (ψ : DirichletCharacter ℂ q) (s : ℂ) :
    MellinConvergent (weightedAxis f ψ) s := by
  unfold MellinConvergent
  simp only [weightedAxis,Finset.smul_sum]
  refine integrable_finsetSum _ (fun x _ ↦ ?_)
  exact (cusp_mellinConvergent (additiveTranslate f (atResidue x)) s).const_smul (ψ x)

theorem weightedCompletion_eq_mellin (f : CuspForm (Gamma0 N) 2) (ψ : DirichletCharacter ℂ q) (s : ℂ) :
    weightedCompletion f ψ s = mellin (weightedAxis f ψ) s := by
  unfold weightedCompletion
  symm
  unfold mellin
  simp only [weightedAxis,Finset.smul_sum]
  let integrand (x : ZMod q) (t : ℝ) := (t : ℂ)^(s-1) •
    (ψ x • additiveTranslate f (atResidue x) (ofComplex (Complex.I * (t : ℂ))))
  have hintegrable (x : ZMod q) : IntegrableOn (integrand x) (Ioi 0) :=
    (cusp_mellinConvergent (additiveTranslate f (atResidue x)) s).const_smul (ψ x)
  calc
    _ = ∑ x : ZMod q, ∫ t in Ioi 0, integrand x t :=
      integral_finsetSum Finset.univ (fun x _ ↦ hintegrable x)
    _ = _ := by
      refine Finset.sum_congr rfl (fun x _ ↦ ?_)
      change mellin (fun t : ℝ ↦ ψ x • additiveTranslate f (atResidue x)
        (ofComplex (Complex.I * (t : ℂ)))) s = _
      rw [mellin_const_smul,← CuspForm.Λ_eq_mellin (by norm_num : (0 : ℤ) < 2),smul_eq_mul]

theorem differentiable_weightedCompletion (f : CuspForm (Gamma0 N) 2) (ψ : DirichletCharacter ℂ q) :
    Differentiable ℂ (weightedCompletion f ψ) := by unfold weightedCompletion; fun_prop

private theorem completed_additive_eq (f : CuspForm (Gamma0 N) 2) (r : ℚ) {s : ℂ}
    (hs : 2 < s.re) :
    ModularForm.Λ (by norm_num : (0 : ℤ) < 2) (additiveTranslate f r) s =
      (((2*Real.pi : ℝ) : ℂ)^(-s)*Gamma s) * additiveL f r s := by
  have hp : (((2*Real.pi : ℝ) : ℂ)) ≠ 0 := ofReal_ne_zero.mpr (by positivity)
  have hg : Gamma s ≠ 0 := Gamma_ne_zero_of_re_pos (by linarith)
  simp only [additiveL,strictWidthInfty_Gamma0,ofReal_one,one_cpow,one_mul,ModularForm.L,Gammaℂ]
  push_cast
  field_simp [hp,hg,(cpow_ne_zero_iff (y := -s)).mpr (Or.inl hp)]

theorem weightedCompletion_eq_dirichletCompletion (f : CuspForm (Gamma0 N) 2)
    (ψ : DirichletCharacter ℂ q) (hψ : ψ.IsPrimitive) {s : ℂ} (hs : 2 < s.re) :
    weightedCompletion f ψ s =
      gaussSum ψ ZMod.stdAddChar * dirichletCompletion (twist ψ⁻¹ (weightTwoCoeffs f)) s := by
  have hsum (x : ZMod q) :
      HasSum (fun n : ℕ ↦ ψ x * (weightTwoCoeffs f n * qParam 1 (atResidue x : ℂ)^n / (n : ℂ)^s))
        (ψ x * additiveL f (atResidue x) s) := by
    simpa only [weightTwoCoeffs, strictWidthInfty_Gamma0] using
      (hasSum_additiveL f (atResidue x) hs).mul_left (ψ x)
  have hss := hasSum_sum (s := (Finset.univ : Finset (ZMod q))) (fun x _ ↦ hsum x)
  have hτ : HasSum (fun n : ℕ ↦ gaussSum ψ ZMod.stdAddChar *
      (twist ψ⁻¹ (weightTwoCoeffs f) n / (n : ℂ)^s))
      (∑ x : ZMod q, ψ x * additiveL f (atResidue x) s) := by
    apply hss.congr_fun
    intro n
    symm
    calc
      _ = (weightTwoCoeffs f n / (n : ℂ)^s) * ∑ x : ZMod q, ψ x * qParam 1 (atResidue x : ℂ)^n := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl (fun _ _ ↦ by ring)
      _ = _ := by rw [gauss_phase ψ hψ]; simp only [twist]; ring
  have hT : (∑ x : ZMod q, ψ x * additiveL f (atResidue x) s) =
      gaussSum ψ ZMod.stdAddChar * LSeries (twist ψ⁻¹ (weightTwoCoeffs f)) s := by
    rw [← hτ.tsum_eq,tsum_mul_left]
    congr 1
    unfold LSeries
    apply tsum_congr
    intro n
    by_cases hn : n = 0
    · subst n
      have hne : s ≠ 0 := by
        intro h
        norm_num [h] at hs
      simp [LSeries.term,zero_cpow hne]
    · simp [LSeries.term,hn]
  calc
    weightedCompletion f ψ s = (((2*Real.pi : ℝ) : ℂ)^(-s)*Gamma s) *
        ∑ x : ZMod q, ψ x * additiveL f (atResidue x) s := by
      unfold weightedCompletion
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun x _ ↦ by rw [completed_additive_eq f (atResidue x) hs]; ring)
    _ = _ := by rw [hT]; unfold dirichletCompletion; ring

end AnalyticCompletion

section Pairing
open Complex UpperHalfPlane CongruenceSubgroup MeasureTheory
open scoped MatrixGroups ModularForm BigOperators
open TruthMines.Core.NumberTheory.Automorphic.WeilConverse
open TruthMines.Core.NumberTheory.Automorphic.HeckeConverse
open TruthMines.Core.NumberTheory.EllipticArithmetic.WeightTwoAdditiveTwist
open Translation Mellin
open FrickeCompanion AnalyticCompletion
private theorem ofComplex_imaginaryPoint {t : ℝ} (ht : 0 < t) :
    ofComplex (Complex.I * (t : ℂ)) = imaginaryPoint t ht := by
  have hi : 0 < (Complex.I * (t : ℂ)).im := by simpa using ht
  apply UpperHalfPlane.ext
  rw [ofComplex_apply_of_im_pos hi]
  change Complex.I * (t : ℂ) = (t : ℂ) * Complex.I
  ring

private theorem axis_reflection_from_slash {D : ℕ} [NeZero D] {F G : ℍ → ℂ} {η : ℂ}
    (h : F ∣[(2 : ℤ)] (fricke D).toGL = η • G) (t : ℝ) (ht : 0 < t) :
    F (ofComplex (Complex.I * (((D : ℝ) * t)⁻¹ : ℝ))) =
      (-η * (D : ℂ)) * (t : ℂ)^2 * G (ofComplex (Complex.I * (t : ℂ))) := by
  have hD : 0 < (D : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne D))
  have hs : 0 < Real.sqrt (D : ℝ) := Real.sqrt_pos.mpr hD
  have ht' : 0 < t⁻¹ / (D : ℝ) := div_pos (inv_pos.mpr ht) hD
  let j : ℂ := (Real.sqrt (D : ℝ) : ℂ) * ((t : ℂ) * Complex.I)
  have hj : j ≠ 0 := mul_ne_zero (ofReal_ne_zero.mpr hs.ne')
    (mul_ne_zero (ofReal_ne_zero.mpr ht.ne') Complex.I_ne_zero)
  have hden : denom (fricke D).toGL (imaginaryPoint t ht) = j := by
    change _ + (0 : ℂ) = _
    rw [add_zero]
    rfl
  have he := congrFun h (imaginaryPoint t ht)
  rw [ModularForm.slash_apply, fricke_axis D ht, hden] at he
  have hdet : (fricke D).toGL.det.val = 1 := (fricke D).property
  simp only [UpperHalfPlane.σ,hdet,zero_lt_one,ite_true,ContinuousAlgEquiv.refl_apply,
    abs_one,Complex.ofReal_one,one_zpow,mul_one,Pi.smul_apply,smul_eq_mul] at he
  have hdiv : F (imaginaryPoint (t⁻¹ / (D : ℝ)) ht') / j^2 = η * G (imaginaryPoint t ht) := by
    rw [div_eq_mul_inv,← zpow_ofNat,← zpow_neg]
    exact he
  have hF := (div_eq_iff (pow_ne_zero 2 hj)).mp hdiv
  have htEq : ((D : ℝ) * t)⁻¹ = t⁻¹ / (D : ℝ) := by
    field_simp [hD.ne',ht.ne']
  have harg : ofComplex (Complex.I * (((D : ℝ) * t)⁻¹ : ℝ)) =
      imaginaryPoint (t⁻¹ / (D : ℝ)) ht' := by
    rw [htEq, ofComplex_imaginaryPoint ht']
  rw [harg, ofComplex_imaginaryPoint ht, hF]
  have hs2 : (Real.sqrt (D : ℝ) : ℂ)^2 = (D : ℂ) := by exact_mod_cast Real.sq_sqrt hD.le
  simp only [j,mul_pow,hs2,Complex.I_sq]
  ring

private theorem trivial_nebentypus {N : ℕ} [NeZero N] (f : CuspForm (Gamma0 N) 2) :
    HasNebentypus (1 : DirichletCharacter ℂ N) 2 f := by
  intro γ hγ
  have hu : IsUnit (γ 1 1 : ZMod N) := (Group.isUnit (⟨γ,hγ⟩ : Gamma0 N)).map (Gamma0Map N)
  have hmem : Matrix.SpecialLinearGroup.mapGL ℝ γ ∈ (Gamma0 N : Subgroup (GL (Fin 2) ℝ)) :=
    ⟨γ,hγ,rfl⟩
  rw [MulChar.one_apply hu,one_smul]
  exact SlashInvariantFormClass.slash_action_eq f _ hmem

variable {N q : ℕ} [NeZero N] [NeZero q]

/-- The character-weighted sum of rational translates on the upper half-plane. -/
def weightedForm (f : CuspForm (Gamma0 N) 2) (ψ : DirichletCharacter ℂ q) : ℍ → ℂ :=
  fun z ↦ ∑ x : ZMod q, ψ x * additiveTranslate f (atResidue x) z

omit [NeZero N] in
private theorem weightedForm_eq_sum (f : CuspForm (Gamma0 N) 2) (ψ : DirichletCharacter ℂ q) :
    weightedForm f ψ = ∑ x : ZMod q, ψ x •
      ((f : ℍ → ℂ) ∣[(2 : ℤ)] (translation ((x.val : ℝ)/q)).toGL) := by
  funext z
  simp only [weightedForm,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,slash_translation_apply]
  refine Finset.sum_congr rfl (fun x _ ↦ ?_)
  simpa only [atResidue,Rat.cast_div,Rat.cast_natCast] using
    congrArg (ψ x * ·) (additiveTranslate_apply f (atResidue x) z)

/-- The weighted additive reflection for any character of modulus coprime
to the level. This step does not divide by a Gauss sum or use primitivity. -/
theorem weightedCompletion_reflection (f : CuspForm (Gamma0 N) 2)
    (hcop : Nat.Coprime q N) (ψ : DirichletCharacter ℂ q) (s : ℂ) :
    weightedCompletion f ψ⁻¹ s =
      -ψ (-(N : ZMod q)) * ((N*q^2 : ℕ) : ℂ)^(1-s) *
        weightedCompletion (frickeMate f) ψ (2-s) := by
  let D : ℕ := N*q^2
  have hD : 0 < (D : ℝ) := by
    exact_mod_cast (Nat.pos_of_ne_zero (NeZero.ne D))
  have hqu : IsUnit (q : ZMod N) := by
    simpa using (ZMod.unitOfCoprime q hcop).isUnit
  have hslash := forwardWeightedFricke hcop (1 : DirichletCharacter ℂ N) ψ 2 (trivial_nebentypus f)
  rw [MulChar.one_apply hqu, one_mul, ← weightedForm_eq_sum,
    ← frickeMate_coe, ← weightedForm_eq_sum] at hslash
  have ha (t : ℝ) (ht : 0 < t) :
      weightedAxis f ψ⁻¹ ((D : ℝ) * t)⁻¹ =
        (-ψ (-(N : ZMod q)) * (D : ℂ)) * (t : ℂ)^2 * weightedAxis (frickeMate f) ψ t :=
    axis_reflection_from_slash hslash t ht
  rw [weightedCompletion_eq_mellin, weightedCompletion_eq_mellin]
  simpa only [ofReal_natCast] using
    mellin_reflection_of_axis (weightedAxis f ψ⁻¹) (weightedAxis (frickeMate f) ψ)
      hD (-ψ (-(N : ZMod q))) ha s

/-- The entire completion of a primitive Dirichlet twist. At a primitive
character its Gauss-sum denominator is nonzero and the function agrees
with the completed Dirichlet series for `2 < s.re`. -/
def normalizedCompletion (f : CuspForm (Gamma0 N) 2) (ψ : DirichletCharacter ℂ q) (s : ℂ) : ℂ :=
  weightedCompletion f ψ⁻¹ s / gaussSum ψ⁻¹ ZMod.stdAddChar

private theorem primitive_gauss_nonzero (ψ : DirichletCharacter ℂ q) (hψ : ψ.IsPrimitive) :
    gaussSum ψ ZMod.stdAddChar ≠ 0 ∧ gaussSum ψ⁻¹ ZMod.stdAddChar ≠ 0 := by
  apply mul_ne_zero_iff.mp
  rw [gauss_product_primitive ψ hψ]
  exact mul_ne_zero (MulChar.apply_ne_zero_iff.mpr isUnit_one.neg) (Nat.cast_ne_zero.mpr (NeZero.ne q))

theorem normalizedCompletion_eq_dirichletCompletion (f : CuspForm (Gamma0 N) 2)
    (ψ : DirichletCharacter ℂ q) (hψ : ψ.IsPrimitive) {s : ℂ} (hs : 2 < s.re) :
    normalizedCompletion f ψ s = dirichletCompletion (twist ψ (weightTwoCoeffs f)) s := by
  unfold normalizedCompletion
  rw [weightedCompletion_eq_dirichletCompletion f ψ⁻¹ (ψ.conductor_inv.trans hψ) hs,inv_inv]
  exact mul_div_cancel_left₀ _ (primitive_gauss_nonzero ψ hψ).2

theorem differentiable_normalizedCompletion (f : CuspForm (Gamma0 N) 2) (ψ : DirichletCharacter ℂ q) :
    Differentiable ℂ (normalizedCompletion f ψ) :=
  (differentiable_weightedCompletion f ψ⁻¹).div_const _

theorem boundedVerticalStrips_normalizedCompletion (f : CuspForm (Gamma0 N) 2)
    (ψ : DirichletCharacter ℂ q) : BoundedVerticalStrips (normalizedCompletion f ψ) := by
  have hh : BoundedVerticalStrips (weightedCompletion f ψ⁻¹) := by
    rw [funext (weightedCompletion_eq_mellin f ψ⁻¹)]
    exact boundedVerticalStrips_mellin _ (weightedAxis_convergent f ψ⁻¹)
  intro u v
  obtain ⟨C,hC⟩ := hh u v
  refine ⟨C / ‖gaussSum ψ⁻¹ ZMod.stdAddChar‖, fun z hz ↦ ?_⟩
  rw [normalizedCompletion,norm_div]
  exact div_le_div_of_nonneg_right (hC z hz) (norm_nonneg _)

omit [NeZero N] in
private theorem gaussScalar_reflection (ψ : DirichletCharacter ℂ q) (hψ : ψ.IsPrimitive) :
    -ψ (-(N : ZMod q)) / gaussSum ψ⁻¹ ZMod.stdAddChar =
      Complex.I ^ (2 : ℕ) * ψ (N : ZMod q) * gaussSum ψ ZMod.stdAddChar / (q : ℂ) := by
  have hqn : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  have hprod := gauss_product_primitive ψ hψ
  rw [show -(N : ZMod q) = (-1) * (N : ZMod q) by simp,map_mul,Complex.I_sq]
  field_simp [hqn,(primitive_gauss_nonzero ψ hψ).2]
  linear_combination ψ (N : ZMod q) * hprod

/-- The exact functional equation of the normalized primitive twist.
The factor `N*q^2` is the scale in this equation, not an assertion
about a least conductor. The weighted reflection itself does not
require primitivity; primitivity is used to divide by the Gauss sum. -/
theorem normalizedCompletion_functionalEquation (f : CuspForm (Gamma0 N) 2)
    (hcop : Nat.Coprime q N) (ψ : DirichletCharacter ℂ q) (hψ : ψ.IsPrimitive) (s : ℂ) :
    normalizedCompletion f ψ s =
      twistRoot 2 (1 : DirichletCharacter ℂ N) ψ * ((N*q^2 : ℕ) : ℂ)^(1-s) *
        normalizedCompletion (frickeMate f) ψ⁻¹ (2-s) := by
  have hqu : IsUnit (q : ZMod N) := by simpa using (ZMod.unitOfCoprime q hcop).isUnit
  have hroot : twistRoot 2 (1 : DirichletCharacter ℂ N) ψ =
      Complex.I ^ (2 : ℕ) * ψ (N : ZMod q) * gaussSum ψ ZMod.stdAddChar ^ 2 / q := by
    unfold twistRoot
    rw [MulChar.one_apply hqu,mul_one]
  rw [hroot]
  calc
    _ = (-ψ (-(N : ZMod q)) / gaussSum ψ⁻¹ ZMod.stdAddChar) *
        ((N*q^2 : ℕ) : ℂ)^(1-s) * weightedCompletion (frickeMate f) ψ (2-s) := by
      unfold normalizedCompletion
      rw [weightedCompletion_reflection f hcop ψ]
      ring
    _ = _ := by
      rw [gaussScalar_reflection ψ hψ, normalizedCompletion,inv_inv]
      field_simp [(primitive_gauss_nonzero ψ hψ).1]

/-- The forward primitive-twist equations for a weight-two cusp form on Gamma0(N).
The actual cusp form and its normalized Fricke companion supply the entire
paired completions, strip bounds, Dirichlet-series agreement, and exact
root factors required by the existing Weil-converse interface. -/
theorem pairedTwists_weightTwo_cuspForm (N : ℕ) [NeZero N] (f : CuspForm (Gamma0 N) 2) :
    PairedTwists 1 N 2 (1 : DirichletCharacter ℂ N)
      (weightTwoCoeffs f) (weightTwoCoeffs (frickeMate f)) := by
  intro q hq ψ hcop hψ
  have hcop' : q.Coprime N := by simpa only [one_mul] using hcop
  refine ⟨normalizedCompletion f ψ, normalizedCompletion (frickeMate f) ψ⁻¹,
    differentiable_normalizedCompletion f ψ, differentiable_normalizedCompletion _ _,
    boundedVerticalStrips_normalizedCompletion f ψ, boundedVerticalStrips_normalizedCompletion _ _,
    ⟨2,fun s hs ↦ ⟨normalizedCompletion_eq_dirichletCompletion f ψ hψ hs,?_⟩⟩,?_⟩
  · simpa only [inv_inv] using
      normalizedCompletion_eq_dirichletCompletion (frickeMate f) ψ⁻¹ (ψ.conductor_inv.trans hψ) hs
  · intro s
    change normalizedCompletion f ψ s =
      twistRoot 2 (1 : DirichletCharacter ℂ N) ψ * ((N*q^2 : ℕ) : ℂ)^((2 : ℂ)/2-s) *
        normalizedCompletion (frickeMate f) ψ⁻¹ (2-s)
    rw [show (2 : ℂ) / 2 = 1 by norm_num]
    exact normalizedCompletion_functionalEquation f hcop' ψ hψ s

end Pairing

end TruthMines.Core.NumberTheory.EllipticArithmetic.WeightTwoPrimitiveTwist
