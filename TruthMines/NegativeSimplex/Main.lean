module

public import TruthMines.NegativeSimplex.Small

/-!
# Uniform relative approximation for the negative Standard Simplex Conjecture
-/

@[expose] public section

open ProbabilityTheory MeasureTheory Filter Set Real Topology
open scoped RealInnerProductSpace ENNReal

noncomputable section

namespace TruthMines.NegativeSimplex


variable {ι : Type*} [Fintype ι] [Nontrivial ι]
local notation "q" => (Fintype.card ι : ℝ)

/-- The upper side of the estimate at the regular simplex. -/
theorem uniform_upper (hq : 3 ≤ q) {t : ℝ} (ht : 0 ≤ t) (hu : t ≤ 1/107) :
    q * agreement (-t) (simplex (ι := ι)) ≤ exp (-rate t * radiusSq ι + 9000*t^2) := by
  rcases le_total t (radiusSq ι / q) with h|h
  · exact (small_upper hq ht hu h).trans (exp_le_exp.mpr (by linarith [sq_nonneg t]))
  exact (large_upper hq ht hu h).trans (exp_le_exp.mpr (by linarith [sq_nonneg t]))

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E]

/-- At correlation −t the simplex is optimal up to a factor exp(18000 t²),
uniformly over all alphabet sizes and all finite positive dimensions.
The competing Gaussian labeling may be randomized and need not be balanced.
See Isaksson and Mossel, Conjecture 1.4(ii). -/
theorem negative_simplex {A : ι → E → ℝ} (h : Partition A)
    (hq : 3 ≤ q) {t : ℝ} (ht : 0 ≤ t) (hu : t ≤ 1/107) :
    agreement (-t) (simplex (ι := ι)) ≤ exp (18000*t^2) * agreement (-t) A := by
  apply le_of_mul_le_mul_left _ (by positivity : 0 < q)
  rw [mul_left_comm q]
  refine (uniform_upper hq ht hu).trans (le_trans (le_of_eq ?_)
    (mul_le_mul_of_nonneg_left (h.uniform_lower hq ht hu) (exp_pos _).le))
  rw [← exp_add]
  congr 1
  ring

end TruthMines.NegativeSimplex
