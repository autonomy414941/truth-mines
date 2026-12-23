module

public import TruthMines.Core.NumberTheory.EllipticArithmetic.Heights.LocalTateDiscrete
public import TruthMines.Core.NumberTheory.EllipticArithmetic.Heights.LocalNeronHeightCertified

/-!
# Exact scale and geometric tail of the finite-place Tate correction

The dimensionless correction is the actual signed local Tate series divided
by the logarithm of the residue step. Its partial sums are rational; the
discriminant order bounds the signed tail uniformly.
-/

@[expose] public section

namespace TruthMines.Core.NumberTheory.EllipticArithmetic

open WeierstrassCurve TateKummer
open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.Arith.Local (integers)
open scoped Classical BigOperators

set_option autoImplicit false

variable {A : Type*} [Field A] [NumberField A]

/-- The pole order of the affine x-coordinate, with zero for x = 0. -/
noncomputable def completionPoleOrder (v : FinPlace A) (x : v.place.Completion) : ℕ :=
  (-completionOrder v x).toNat

/-- The local naive height is the pole order times the logarithmic step. -/
theorem log_max_one_norm_eq_poleOrder (v : FinPlace A) (x : v.place.Completion) :
    Real.log (max 1 ‖x‖) = completionPoleOrder v x * Real.log v.step := by
  by_cases hx : x = 0
  · subst x
    simp [completionPoleOrder, completionOrder_zero]
  by_cases hb : ‖x‖ ≤ 1
  · have hp : 0 < ‖x‖ := norm_pos_iff.mpr hx
    have hl : Real.log ‖x‖ ≤ 0 := Real.log_nonpos hp.le hb
    rw [log_norm_eq_negative_completionOrder v hx] at hl
    have hs : 0 < Real.log v.step := Real.log_pos v.one_lt_step
    have hi : 0 ≤ completionOrder v x := by
      exact_mod_cast (nonneg_of_mul_nonneg_right (by linarith only [hl]) hs :
        0 ≤ (completionOrder v x : ℝ))
    simp [completionPoleOrder, Int.toNat_eq_zero.mpr (neg_nonpos.mpr hi), max_eq_left hb]
  · have hl := Real.log_pos (lt_of_not_ge hb)
    rw [log_norm_eq_negative_completionOrder v hx] at hl
    have hs : 0 < Real.log v.step := Real.log_pos v.one_lt_step
    have hi : 0 ≤ -completionOrder v x := by
      exact_mod_cast (nonneg_of_mul_nonneg_right (by linarith only [hl]) hs :
        (0 : ℝ) ≤ -(completionOrder v x : ℝ))
    rw [max_eq_right (le_of_not_ge hb), log_norm_eq_negative_completionOrder v hx]
    unfold completionPoleOrder
    rw [← Int.cast_natCast, Int.toNat_of_nonneg hi, Int.cast_neg]

/-- Müller–Stoll's dimensionless correction μ, expressed using the actual
Tate doubling series. No rationality is assumed in this definition. -/
noncomputable def finiteTateCorrection (v : FinPlace A) (W : WeierstrassCurve v.place.Completion)
    (P : W.toAffine.Point) : ℝ :=
  -(∑' n, localTateSeriesTerm (NormedField.toAbsoluteValue _) W P n) / Real.log v.step

/-- The first N terms of μ are a finite rational sum of true duplication losses. -/
noncomputable def finiteTateCorrectionPartial (v : FinPlace A)
    (W : WeierstrassCurve v.place.Completion) (P : W.toAffine.Point) (N : ℕ) : ℚ :=
  ∑ n ∈ Finset.range N, (1 / 4 : ℚ) ^ (n + 1) * discreteDuplicationLoss v W ((2 ^ n : ℕ) • P)

@[simp]
theorem finiteTateCorrection_zero (v : FinPlace A)
    (W : WeierstrassCurve v.place.Completion) : finiteTateCorrection v W 0 = 0 := by
  simp [finiteTateCorrection, localTateSeriesTerm, logDuplicationRatio_zero]

private theorem finiteTateCorrection_mul_log_step (v : FinPlace A)
    (W : WeierstrassCurve v.place.Completion) (P : W.toAffine.Point) :
    finiteTateCorrection v W P * Real.log v.step =
      -(∑' n, localTateSeriesTerm (NormedField.toAbsoluteValue _) W P n) := by
  rw [finiteTateCorrection, div_mul_cancel₀ _ (Real.log_pos v.one_lt_step).ne']

private theorem finiteTateCorrectionPartial_mul_log_step (v : FinPlace A)
    (W : WeierstrassCurve v.place.Completion) (P : W.toAffine.Point) (N : ℕ) :
    (finiteTateCorrectionPartial v W P N : ℝ) * Real.log v.step =
      -(∑ n ∈ Finset.range N, localTateSeriesTerm (NormedField.toAbsoluteValue _) W P n) := by
  unfold finiteTateCorrectionPartial
  push_cast
  rw [Finset.sum_mul, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro n _
  rw [localTateSeriesTerm, logDuplicationRatio_eq_negative_loss]
  ring

/-- Convert the dimensionless correction to the existing discriminant-normalized
local Néron height on an actual affine point. -/
theorem localNeronHeight_eq_of_finiteTateCorrection (v : FinPlace A)
    (W : WeierstrassCurve v.place.Completion) [W.IsElliptic]
    {x y : v.place.Completion} (hP : W.toAffine.Nonsingular x y) :
    let P := Affine.Point.some x y hP
    localNeronHeight (NormedField.toAbsoluteValue _) W ⟨P, by simp [P]⟩ =
      (completionPoleOrder v x - finiteTateCorrection v W P) * Real.log v.step / 2 +
        (completionOrder v W.Δ : ℝ) * Real.log v.step / 12 := by
  dsimp only
  unfold localNeronHeight localNumberFieldNeronTateHeight
  rw [show (⨆ j, (NormedField.toAbsoluteValue v.place.Completion)
      ((Affine.Point.some x y hP).xRep j)) = max 1 ‖x‖ by
    change radius (NormedField.toAbsoluteValue _) _ = _
    rw [radius_fin_two]
    simp [max_comm]]
  change _ * (Real.log (max 1 ‖x‖) + _) - Real.log ‖W.Δ‖ / 12 = _
  rw [log_max_one_norm_eq_poleOrder, log_norm_eq_negative_completionOrder v W.isUnit_Δ.ne_zero,
    ← neg_eq_iff_eq_neg.mpr (finiteTateCorrection_mul_log_step v W (Affine.Point.some x y hP))]
  ring

/-- The rational partial sum underestimates μ by at most d/(3·4^N), where
d is the discriminant order of the given integral equation. -/
theorem finiteTateCorrection_tail_interval (v : FinPlace A)
    (W : WeierstrassCurve v.place.Completion) [W.IsElliptic]
    [W.IsIntegral (integers v.place.Completion)] (P : W.toAffine.Point) (N : ℕ) :
    let e := finiteTateCorrection v W P - (finiteTateCorrectionPartial v W P N : ℝ)
    0 ≤ e ∧ e ≤ (1 / 4 : ℝ) ^ N * (completionOrder v W.Δ : ℝ) / 3 := by
  dsimp only
  obtain ⟨hl, hu⟩ := localTateSeries_tail_interval (NormedField.toAbsoluteValue _) W P N
    (Real.log ‖W.Δ‖) 0
    (fun Q ↦ (logDuplicationRatio_nonarch_bounds_of_isIntegral v W Q).1)
    (fun Q ↦ (logDuplicationRatio_nonarch_bounds_of_isIntegral v W Q).2)
  rw [log_norm_eq_negative_completionOrder v W.isUnit_Δ.ne_zero] at hl
  rw [← neg_eq_iff_eq_neg.mpr (finiteTateCorrection_mul_log_step v W P),
    ← neg_eq_iff_eq_neg.mpr (finiteTateCorrectionPartial_mul_log_step v W P N)] at hl hu
  have hs : 0 < Real.log v.step := Real.log_pos v.one_lt_step
  constructor
  · apply nonneg_of_mul_nonneg_right _ hs
    linarith only [hu]
  · apply le_of_mul_le_mul_right _ hs
    nlinarith only [hl]

end TruthMines.Core.NumberTheory.EllipticArithmetic

end
