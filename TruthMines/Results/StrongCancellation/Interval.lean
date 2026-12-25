module

public import TruthMines.Results.StrongCancellation.Primitive

/-!
# Moving a probability interval to an endpoint

For a letter of mass t starting at cumulative mass a, consider
the extra entropy of the two projections beyond the entropy of
the original letter. Its contribution is at most the integral
of binary entropy over [a,a+t] minus that over [0,t]. The
slack is smallest when one of the tails is empty.
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.StrongCancellation

open Finset Real
open scoped Classical
open TruthMines.Core.InformationTheory

def extra (t a : ℝ) :=
  negMulLog (a+t) + negMulLog (1-a) - negMulLog t

private def slack (t a : ℝ) :=
  area (a+t) - area a - t*extra t a

private def slope (t a : ℝ) :=
  (1-a-t)*(log (1-a)-log (1-a-t)) - a*(log (a+t)-log a)

private theorem deriv {t a : ℝ} (ht : 0 ≤ t) (ha : 0 < a) (hu : a+t < 1) :
    HasDerivAt (slack t) (slope t a) a := by
  have hp : 0 < a+t := by positivity
  have hv : a < 1 := by linarith
  have he := hasDerivAt_id' a
  have hf := he.add_const t
  have hx := ((hasDerivAt_negMulLog hp.ne').comp a hf).add
    ((hasDerivAt_negMulLog (sub_pos.mpr hv).ne').comp a (he.const_sub 1))
  have hy := ((area_deriv hp hu).comp a hf).sub (area_deriv ha hv)
  convert hy.sub ((hx.sub_const (negMulLog t)).const_mul t) using 1
  · rfl
  simp only [slope,binEntropy_eq_negMulLog_add_negMulLog_one_sub,
    negMulLog_def,← sub_sub]
  ring

private theorem left {t a : ℝ} (ht : 0 ≤ t) (ha : 0 ≤ a) (hu : a ≤ (1-t)/2) :
    area t ≤ slack t a := by
  have hc : Continuous (slack t) := by
    have hh : Continuous (fun x : ℝ ↦ x+t) := by fun_prop
    have hv : Continuous (fun x : ℝ ↦ 1-x) := by fun_prop
    exact ((area_cont.comp hh).sub area_cont).sub
      (continuous_const.mul (((continuous_negMulLog.comp hh).add
        (continuous_negMulLog.comp hv)).sub continuous_const))
  have hm : MonotoneOn (slack t) (Set.Icc 0 ((1-t)/2)) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (f' := slope t) (convex_Icc ..)
      hc.continuousOn
    · rw [interior_Icc]
      intro x hx
      exact (deriv ht hx.1 (by linarith [hx.1,hx.2])).hasDerivWithinAt
    rw [interior_Icc]
    intro x hx
    have hh := spread (y := 1-x-t) ht hx.1 (by linarith [hx.2])
    rw [sub_add_cancel] at hh
    exact sub_nonneg.mpr hh
  have he : slack t 0 = area t := by simp [slack,extra]
  exact he.ge.trans (hm ⟨le_rfl,ha.trans hu⟩ ⟨ha,hu⟩ ha)

private theorem symmetry (t a : ℝ) :
    slack t (1-a-t) = slack t a := by
  rw [slack,slack,extra,extra,sub_add_cancel,show 1-a-t=1-(a+t) by ring,
    sub_sub_cancel,area_compl,area_compl]
  ring

theorem interval {t a : ℝ} (ht : 0 ≤ t) (ha : 0 ≤ a) (hu : a+t ≤ 1) :
    t*extra t a ≤ area (a+t) - area a - area t := by
  have he : area t ≤ slack t a := by
    rcases le_total a ((1-t)/2) with h|h
    · exact left ht ha h
    rw [← symmetry]
    exact left ht (by linarith) (by linarith)
  unfold slack at he
  linarith only [he]


end TruthMines.Results.StrongCancellation
