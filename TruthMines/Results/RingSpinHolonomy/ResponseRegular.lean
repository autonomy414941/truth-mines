module

public import TruthMines.Results.RingSpinHolonomy.Exchange
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-! Regularity of the four curvature coefficients on the full testing space. -/
@[expose] public noncomputable section
open Matrix Complex
open scoped Matrix.Norms.Operator
namespace TruthMines.Results.RingSpinHolonomy

variable {n : ℕ} {A : Law n}

def probeEntry (k : Ix) : EndS →L[ℝ] ℂ :=
  LinearMap.toContinuousLinearMap {
    toFun := fun F => entry F k
    map_add' := by intro F G; simp [entry, mul_add]
    map_smul' := by
      intro c F
      simp [entry, Complex.real_smul]
      ring }

lemma axial_smooth : ContDiff ℝ 3 axial := by
  apply contDiff_pi.mpr
  intro i
  fin_cases i <;> simp [axial] <;> fun_prop

lemma center_smooth : ContDiff ℝ 3 (center (n := n)) := by
  unfold center base
  have := axial_smooth
  fun_prop

lemma velocity_smooth (n : ℕ) (i : Ix) :
    ContDiff ℝ 2 (fun p : Test n => velocity p i) := by
  suffices e : ContDiff ℝ 2 (fun p : Test n => column p i) from
    contDiff_const.prodMk e
  apply contDiff_pi.mpr
  intro j
  fin_cases i <;> fin_cases j <;>
    simp [column, skew, diagRic] <;> fun_prop

lemma Natural.response_smooth (h : Natural A) (k : Ix) :
    ContDiff ℝ 2 (response A k) := by
  have hd (i j : Ix) : ContDiff ℝ 2 (fun p : Test n =>
      fderiv ℝ (fun z => A z j) (center p) (velocity p i)) :=
    (((h.smooth j).fderiv_right (m := 2) (by decide)).comp
      (center_smooth.of_le (by decide))).clm_apply (velocity_smooth n i)
  have ha (i : Ix) : ContDiff ℝ 2 (fun p : Test n => A (center p) i) :=
    ((h.smooth i).comp center_smooth).of_le (by decide)
  exact (probeEntry k).contDiff.comp (((hd 0 2).sub (hd 2 0)).add
    (((ha 0).mul (ha 2)).sub ((ha 2).mul (ha 0))))

/-- Differentiating a map on a fixed line. -/
theorem line_deriv {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F}
    (h : Differentiable ℝ f) (v : E) :
    HasDerivAt (fun t : ℝ => f (t • v)) (fderiv ℝ f 0 v) 0 := by
  have e := (h _).hasFDerivAt.comp_hasDerivAt (0 : ℝ)
    ((hasDerivAt_id' (0 : ℝ)).smul_const v)
  simpa [Function.comp_def] using e

end TruthMines.Results.RingSpinHolonomy
