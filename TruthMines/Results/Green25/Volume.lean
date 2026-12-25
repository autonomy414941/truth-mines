module

public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Integrating the number of points in a moving ball

A pointwise inequality between counts of points in concentric balls
gives a comparison of the population sizes weighted by powers of the radii.
-/

@[expose] public section

open Finset MeasureTheory Metric

namespace TruthMines.Results.Green25

noncomputable section

abbrev Space (d : ℕ) := EuclideanSpace ℝ (Fin d)

variable {X : Type} {d : ℕ} (f : X → Space d)

def near (S : Finset X) (R : ℝ) (p : Space d) : Finset X :=
  S.filter fun x => dist p (f x) ≤ R

private theorem count_integral (S : Finset X) {R : ℝ} (hR : 0 ≤ R) :
    Integrable (fun p => ((near f S R p).card : ℝ)) ∧
      (∫ p, ((near f S R p).card : ℝ)) =
        S.card * R^d * volume.real (ball (0 : Space d) 1) := by
  let g (x : X) := (closedBall (f x) R).indicator (1 : Space d → ℝ)
  have hg (x : X) (_ : x ∈ S) : Integrable (g x) := by
    apply (integrable_indicator_iff measurableSet_closedBall).mpr
    exact integrableOn_const measure_closedBall_lt_top.ne
  have he (p : Space d) : ((near f S R p).card : ℝ) = ∑ x ∈ S, g x p := by
    simp [near, card_filter, g, Set.indicator, mem_closedBall, -sum_boole]
  simp_rw [he]
  refine ⟨integrable_finsetSum S hg, ?_⟩
  rw [integral_finsetSum S hg]
  simp only [g, integral_indicator_one measurableSet_closedBall,
    Measure.addHaar_real_closedBall volume _ hR, finrank_euclideanSpace_fin,
    sum_const, nsmul_eq_mul, mul_assoc]

theorem integrate_counts (U V W : Finset X) {R B r P : ℝ}
    (hR : 0 ≤ R) (hB : 0 ≤ B) (hr : 0 ≤ r)
    (h : ∀ p, ((near f U R p).card : ℝ) ≤
      (near f V B p).card + P * (near f W r p).card) :
    (U.card : ℝ) * R^d ≤ V.card * B^d + P * W.card * r^d := by
  obtain ⟨hu, eu⟩ := count_integral f U hR
  obtain ⟨hv, ev⟩ := count_integral f V hB
  obtain ⟨hw, ew⟩ := count_integral f W hr
  have hpos : 0 < volume.real (ball (0 : Space d) 1) :=
    ENNReal.toReal_pos (measure_ball_pos _ _ (by norm_num : (0 : ℝ) < 1)).ne'
      measure_ball_lt_top.ne
  have hi := integral_mono hu (hv.add (hw.const_mul P)) h
  simp only [Pi.add_apply] at hi
  rw [integral_add hv (hw.const_mul P), integral_const_mul, eu, ev, ew] at hi
  apply le_of_mul_le_mul_right _ hpos
  linarith only [hi]

end
end TruthMines.Results.Green25
