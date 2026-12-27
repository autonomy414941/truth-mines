module

public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Tactic.Ring

/-! Smooth weighted integrals for the diagonal coordinate of the end.
The same argument factors a smooth function at a simple coordinate zero
and integrates the equation with indicial exponent one half. -/
@[expose] public noncomputable section
open Set Filter Metric MeasureTheory
open scoped ContDiff Topology
namespace TruthMines.Results.RingSpinMoments

namespace Chart


def average (k n : ℕ) (q : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ s in (0:ℝ)..1, s^n * q (s^k*x)

variable {q : ℝ → ℝ}

lemma average_cont (k n : ℕ) (hq : Continuous q) (x : ℝ) :
    Continuous (fun s : ℝ => s^n * q (s^k*x)) :=
  (continuous_id.pow _).mul (hq.comp ((continuous_id.pow _).mul continuous_const))

lemma average_deriv (k n : ℕ) (hq : ContDiff ℝ ∞ q) (x : ℝ) :
    HasDerivAt (average k n q) (average k (n+k) (deriv q) x) x := by
  have hd := (contDiff_infty_iff_deriv.mp hq).2.continuous
  let S := closedBall x 1
  have hc : Continuous (fun z : ℝ × ℝ => z.2^(n+k) * deriv q (z.2^k * z.1)) :=
    (continuous_snd.pow _).mul (hd.comp ((continuous_snd.pow _).mul continuous_fst))
  obtain ⟨M,hM⟩ := ((isCompact_closedBall x (1:ℝ)).prod
    (isCompact_uIcc (a := (0:ℝ)) (b := 1))).exists_bound_of_continuousOn hc.continuousOn
  refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun y s : ℝ => s^n * q (s^k*y))
    (F' := fun y s : ℝ => s^(n+k) * deriv q (s^k*y))
    (bound := fun _ => M) (s := S) (μ := volume) (a := 0) (b := 1)
    (closedBall_mem_nhds x zero_lt_one)
    (Eventually.of_forall fun y => (average_cont k n hq.continuous y).aestronglyMeasurable)
    ((average_cont k n hq.continuous x).intervalIntegrable _ _)
    ((average_cont k (n+k) hd x).aestronglyMeasurable)
    (Eventually.of_forall fun s hs y hy => hM (y,s) ⟨hy, uIoc_subset_uIcc hs⟩)
    intervalIntegrable_const ?_).2
  refine Eventually.of_forall fun s _ y _ => ?_
  have h := ((hq.differentiable (by simp) (s^k*y)).hasDerivAt.comp y
    ((hasDerivAt_id' y).const_mul (s^k))).const_mul (s^n)
  convert h using 1
  · rfl
  rw [pow_add]
  ring

lemma average_smooth (k n : ℕ) (hq : ContDiff ℝ ∞ q) : ContDiff ℝ ∞ (average k n q) := by
  rw [contDiff_infty]
  intro m
  induction m generalizing n q with
  | zero =>
    simpa using (show Continuous (average k n q) from
      continuous_iff_continuousAt.mpr fun x => (average_deriv k n hq x).continuousAt)
  | succ m ih =>
    rw [Nat.cast_succ,contDiff_succ_iff_deriv]
    refine ⟨fun x => (average_deriv k n hq x).differentiableAt, by simp, ?_⟩
    have he : deriv (average k n q) = average k (n+k) (deriv q) :=
      funext fun x => (average_deriv k n hq x).deriv
    rw [he]
    exact ih _ (contDiff_infty_iff_deriv.mp hq).2

end Chart

end TruthMines.Results.RingSpinMoments
