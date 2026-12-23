module

public import TruthMines.Core.NumberTheory.Arith.Place.Relative
public import TruthMines.Core.NumberTheory.Arith.Local.Adic
public import TruthMines.Core.NumberTheory.EllipticArithmetic.Heights.LocalTateHeight
public import Mathlib.AlgebraicGeometry.EllipticCurve.Reduction
import all Mathlib.AlgebraicGeometry.EllipticCurve.Affine.AddSubMap

/-!
# Discrete Tate duplication loss at a finite place

The normalized integer loss is the order of the output Kummer radius
minus four times the order of its input. Integrality and the genuine
discriminant reconstruction identity give the bound by the discriminant
order on any integral equation, with no local minimality assumption.
-/

@[expose] public section

namespace TruthMines.Core.NumberTheory.EllipticArithmetic

open WeierstrassCurve MvPolynomial TateKummer NumberField TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.Arith.Local (integers)
open scoped Classical

set_option autoImplicit false

section IntegralPolynomials

variable {R S : Type*} [CommRing R] [CommRing S]

private theorem map_addSubMap (f : R →+* S) (W : WeierstrassCurve R) (i : Fin 3) :
    MvPolynomial.map f (W.addSubMap i) = (W.map f).addSubMap i := by
  fin_cases i <;>
    simp only [WeierstrassCurve.addSubMap, Fin.isValue, Fin.mk_one, Fin.zero_eta, Fin.reduceFinMk,
      Matrix.cons_val, Matrix.cons_val_one, Matrix.cons_val_zero, map_add, map_sub, map_mul, map_pow,
      map_X, map_C, WeierstrassCurve.map_b₂, WeierstrassCurve.map_b₄, WeierstrassCurve.map_b₆,
      WeierstrassCurve.map_b₈, map_ofNat]

private theorem map_addSubMapCoeff (f : R →+* S) (W : WeierstrassCurve R) (ij : Fin 3 × Fin 3) :
    MvPolynomial.map f (W.addSubMapCoeff ij) = (W.map f).addSubMapCoeff ij := by
  fin_cases ij <;>
    simp only [WeierstrassCurve.addSubMapCoeff, Nat.succ_eq_add_one, Nat.reduceAdd, Fin.isValue,
      Function.uncurry_apply_pair, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_fin_one,
      neg_mul, Fin.mk_one, Matrix.cons_val_one, Fin.reduceFinMk, Matrix.cons_val, Fin.zero_eta,
      map_add, map_sub, map_mul, map_neg, map_pow, map_X, map_C, WeierstrassCurve.map_b₂,
      WeierstrassCurve.map_b₄, WeierstrassCurve.map_b₆, WeierstrassCurve.map_b₈, map_ofNat]

end IntegralPolynomials

variable {A : Type*} [Field A] [NumberField A]

/-- The existing normalized order on units, extended to permit a total
affine coordinate formula. The convention at zero is not a valuation law. -/
noncomputable def completionOrder (v : FinPlace A) (x : v.place.Completion) : ℤ :=
  if hx : x = 0 then 0 else v.ord (Units.mk0 x hx)

@[simp]
theorem completionOrder_zero (v : FinPlace A) : completionOrder v 0 = 0 := by
  simp [completionOrder]

private theorem floor_neg_log_step_power (v : FinPlace A) (n : ℤ) :
    ⌊(-Real.log (v.step ^ n)) / Real.log v.step⌋ = -n := by
  rw [Real.log_zpow, ← neg_mul, mul_div_assoc, div_self (Real.log_pos v.one_lt_step).ne',
    mul_one, ← Int.cast_neg, Int.floor_intCast]

/-- The order agrees with the exponent of the normalized discrete norm. -/
theorem norm_eq_step_neg_order (v : FinPlace A) {x : v.place.Completion} (hx : x ≠ 0) :
    ‖x‖ = v.step ^ (-completionOrder v x) := by
  rw [completionOrder, dite_eq_right hx]
  exact v.norm_eq (Units.mk0 x hx)

/-- Comparing nonzero norms reverses the corresponding integer orders. -/
theorem completionOrder_le_iff_norm_le (v : FinPlace A) {x y : v.place.Completion}
    (hx : x ≠ 0) (hy : y ≠ 0) :
    completionOrder v x ≤ completionOrder v y ↔ ‖y‖ ≤ ‖x‖ := by
  rw [norm_eq_step_neg_order v hx, norm_eq_step_neg_order v hy,
    zpow_le_zpow_iff_right₀ v.one_lt_step, neg_le_neg_iff]

/-- Identify the additive exponent of a nonzero norm. -/
theorem completionOrder_eq_of_norm_eq_step (v : FinPlace A) {x : v.place.Completion} {n : ℤ}
    (h : ‖x‖ = v.step ^ (-n)) : completionOrder v x = n := by
  have hx : x ≠ 0 := norm_pos_iff.mp (h ▸ zpow_pos v.step_pos _)
  rw [completionOrder, dite_eq_right hx]
  exact (v.ord_eq_iff (Units.mk0 x hx) n).mpr h

/-- Identify the order scale without a choice of uniformizer. -/
theorem log_norm_eq_negative_completionOrder (v : FinPlace A)
    {x : v.place.Completion} (hx : x ≠ 0) :
    Real.log ‖x‖ = -(completionOrder v x : ℝ) * Real.log v.step := by
  rw [norm_eq_step_neg_order v hx, Real.log_zpow, Int.cast_neg]

private theorem kummer_radius_step (v : FinPlace A) {X : Fin 2 → v.place.Completion}
    (hX : X ≠ 0) :
    ∃ n : ℤ, radius (NormedField.toAbsoluteValue v.place.Completion) X = v.step ^ n := by
  obtain ⟨j, hj⟩ := radius_eq_value (NormedField.toAbsoluteValue v.place.Completion) X
  have hp := radius_pos (NormedField.toAbsoluteValue v.place.Completion) hX
  rw [hj] at hp ⊢
  exact v.norm_eq_step ((NormedField.toAbsoluteValue v.place.Completion).pos_iff.mp hp)

/-- The exact integer valuation loss of the genuine Kummer doubling lift. -/
noncomputable def discreteDuplicationLoss (v : FinPlace A)
    (W : WeierstrassCurve v.place.Completion) (P : W.toAffine.Point) : ℤ :=
  ⌊(-logDuplicationRatio (NormedField.toAbsoluteValue v.place.Completion) W P) /
    Real.log v.step⌋

/-- The logarithm and the integer loss represent the same correction. -/
theorem logDuplicationRatio_eq_negative_loss (v : FinPlace A)
    (W : WeierstrassCurve v.place.Completion) (P : W.toAffine.Point) :
    logDuplicationRatio (NormedField.toAbsoluteValue v.place.Completion) W P =
      -(discreteDuplicationLoss v W P : ℝ) * Real.log v.step := by
  obtain ⟨a, ha⟩ := kummer_radius_step v P.xRep_ne_zero
  obtain ⟨b, hb⟩ := kummer_radius_step v (duplicationLift_xRep_ne_zero P)
  let h := logDuplicationRatio (NormedField.toAbsoluteValue v.place.Completion) W P
  have hh : h = Real.log (v.step ^ (b - 4*a)) := by
    change logDuplicationRatio (NormedField.toAbsoluteValue v.place.Completion) W P = _
    rw [logDuplicationRatio_eq_log_radius_duplicationLift, ha, hb]
    simp only [Real.log_zpow, Int.cast_sub, Int.cast_mul, Int.cast_ofNat]
    ring
  change h = -((⌊-h / Real.log v.step⌋ : ℤ) : ℝ) * Real.log v.step
  rw [hh, floor_neg_log_step_power, Real.log_zpow, Int.cast_neg, neg_neg]

/-- Integral Weierstrass equations have nonpositive log duplication ratio,
bounded below by the log of the discriminant norm. -/
theorem logDuplicationRatio_nonarch_bounds_of_isIntegral (v : FinPlace A)
    (W : WeierstrassCurve v.place.Completion) [W.IsElliptic]
    [W.IsIntegral (integers v.place.Completion)] (P : W.toAffine.Point) :
    Real.log ‖W.Δ‖ ≤ logDuplicationRatio (NormedField.toAbsoluteValue v.place.Completion) W P ∧
      logDuplicationRatio (NormedField.toAbsoluteValue v.place.Completion) W P ≤ 0 := by
  let K := v.place.Completion
  let O := integers K
  let U := W.integralModel O
  let w := NormedField.toAbsoluteValue K
  have hw : IsNonarchimedean w := fun x y ↦ IsUltrametricDist.norm_add_le_max x y
  have hWU : U.map (algebraMap O K) = W := W.baseChange_integralModel_eq O
  have hA (j : Fin 3) (s : Fin 3 →₀ ℕ) : w ((W.addSubMap j).coeff s) ≤ 1 := by
    rw [← hWU, ← map_addSubMap, MvPolynomial.coeff_map]
    exact ((U.addSubMap j).coeff s).property
  have hB (ij : Fin 3 × Fin 3) (s : Fin 3 →₀ ℕ) : w ((W.addSubMapCoeff ij).coeff s) ≤ 1 := by
    rw [← hWU, ← map_addSubMapCoeff, MvPolynomial.coeff_map]
    exact ((U.addSubMapCoeff ij).coeff s).property
  obtain ⟨hl, hu⟩ := radius_addSubEval_nonarch_bounds_of_unit_coeffs hw W hA hB _
    (P.sym2x_ne_zero P)
  rw [radius_sym2x_self_eq_of_nonarch w hw P] at hl hu
  let r := radius w P.xRep
  let s := radius w (addSubEval W (P.sym2x P))
  have hr : 0 < r := radius_pos _ P.xRep_ne_zero
  have hΔ : 0 < ‖W.Δ‖ := norm_pos_iff.mpr W.isUnit_Δ.ne_zero
  have hl' : ‖W.Δ‖ * r^4 ≤ s := by
    change w W.Δ * r^4 ≤ s
    simpa only [← pow_mul, Nat.reduceMul] using hl
  have hu' : s ≤ r^4 := by simpa only [← pow_mul, Nat.reduceMul] using hu
  have hs : 0 < s := (by positivity : 0 < ‖W.Δ‖ * r^4).trans_le hl'
  have hlo := Real.log_le_log (by positivity : 0 < ‖W.Δ‖ * r^4) hl'
  have hup := Real.log_le_log hs hu'
  rw [Real.log_mul hΔ.ne' (by positivity : r^4 ≠ 0), Real.log_pow] at hlo
  rw [Real.log_pow] at hup
  change Real.log ‖W.Δ‖ ≤ Real.log s - 4 * Real.log r ∧ Real.log s - 4 * Real.log r ≤ 0
  norm_num at hlo hup
  exact ⟨by linarith only [hlo], by linarith only [hup]⟩

/-- The discriminant-depth bound on each term of the Tate series at a
finite place. This is the second assertion of Müller–Stoll, Lemma 4.3. -/
theorem discreteDuplicationLoss_bounds (v : FinPlace A) (W : WeierstrassCurve v.place.Completion)
    [W.IsElliptic] [W.IsIntegral (integers v.place.Completion)] (P : W.toAffine.Point) :
    0 ≤ discreteDuplicationLoss v W P ∧ discreteDuplicationLoss v W P ≤ completionOrder v W.Δ := by
  obtain ⟨hl, hu⟩ := logDuplicationRatio_nonarch_bounds_of_isIntegral v W P
  rw [logDuplicationRatio_eq_negative_loss] at hl hu
  rw [log_norm_eq_negative_completionOrder v W.isUnit_Δ.ne_zero] at hl
  have hp : 0 < Real.log v.step := Real.log_pos v.one_lt_step
  exact ⟨by exact_mod_cast (nonneg_of_mul_nonneg_right (by linarith only [hu]) hp :
      (0 : ℝ) ≤ (discreteDuplicationLoss v W P : ℝ)), by
    exact_mod_cast (le_of_mul_le_mul_right (by linarith only [hl]) hp :
      (discreteDuplicationLoss v W P : ℝ) ≤ completionOrder v W.Δ)⟩

end TruthMines.Core.NumberTheory.EllipticArithmetic

end
