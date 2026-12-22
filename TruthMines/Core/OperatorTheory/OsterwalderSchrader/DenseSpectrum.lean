module

public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.SpectralGap
public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.SpectralGapSpecification
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap

/-!
# The real spectral interval and exponential decay of all dense diagonal correlations

For a positive operator on a complex Hilbert space, the rate is common but the constants
can vary with the observable. In particular a bound on a single noncyclic channel does not
control the operator spectrum.
-/

@[expose] public section

noncomputable section

namespace TruthMines.Core.OperatorTheory.OsterwalderSchrader

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- For positive bounded operators on a complete complex Hilbert space the operator
norm is exactly the upper endpoint of the real spectrum (with the trivial space allowed). -/
theorem real_spectrum_subset_iff_norm_le (T : H →L[ℂ] H) (hT : T.IsPositive)
    {r : ℝ} (hr : 0 ≤ r) : spectrum ℝ T ⊆ Set.Icc 0 r ↔ ‖T‖ ≤ r := by
  have hpos : 0 ≤ T := ContinuousLinearMap.nonneg_iff_isPositive.mpr hT
  rw [CStarAlgebra.norm_le_iff_le_algebraMap T hr hpos,
    le_algebraMap_iff_spectrum_le (R := ℝ) hT.isSelfAdjoint]
  exact ⟨fun hs x hx => (hs hx).2, fun hs x hx => ⟨spectrum_nonneg_of_nonneg hpos hx, hs x hx⟩⟩

omit [CompleteSpace H] in
/-- Sharp Cauchy–Schwarz control of any two possibly different channels, including
on the zero Hilbert space (where the operator algebra has no norm-one identity). -/
theorem coefficient_le_of_opNorm_le (T : H →L[ℂ] H) {r : ℝ} (h : ‖T‖ ≤ r)
    (x y : H) (n : ℕ) :
    ‖inner ℂ x ((T^n) y)‖ ≤ (‖x‖ * ‖y‖) * r^n := by
  have hp : ‖T^n‖ ≤ ‖T‖^n := by
    cases n with
    | zero =>
      simp only [pow_zero]
      exact ContinuousLinearMap.norm_id_le
    | succ n => exact norm_pow_le' T (Nat.succ_pos _)
  calc
    _ ≤ ‖x‖ * ‖(T^n) y‖ := norm_inner_le_norm _ _
    _ ≤ ‖x‖ * (‖T^n‖ * ‖y‖) :=
      mul_le_mul_of_nonneg_left ((T^n).le_opNorm _) (norm_nonneg _)
    _ ≤ ‖x‖ * (r^n * ‖y‖) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (hp.trans (pow_le_pow_left₀ (norm_nonneg _) h n)) (norm_nonneg _))
        (norm_nonneg _)
    _ = _ := by ring

theorem dense_spectral_criterion (T : H →L[ℂ] H) (hT : T.IsPositive)
    {ι : Type*} (q : ι → H) (hq : DenseRange q) {r : ℝ} (hr : 0 < r) :
    DenseSpectralCriterion T q r := by
  unfold DenseSpectralCriterion
  rw [real_spectrum_subset_iff_norm_le T hT hr.le]
  constructor
  · intro h i
    exact ⟨‖q i‖ * ‖q i‖, fun n => coefficient_le_of_opNorm_le T h (q i) (q i) n⟩
  · intro hc
    refine T.opNorm_le_bound hr.le fun x => hq.induction_on x
      (isClosed_le T.continuous.norm (continuous_const.mul continuous_norm)) ?_
    intro i
    obtain ⟨C, hC⟩ := hc i
    exact decay_at_implies_norm_at T hT.isSelfAdjoint (q i) hr C hC

end TruthMines.Core.OperatorTheory.OsterwalderSchrader
