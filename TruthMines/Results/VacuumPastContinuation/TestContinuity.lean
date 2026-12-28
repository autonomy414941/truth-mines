module

public import TruthMines.Results.VacuumPastContinuation.UnitTests
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Joint continuity in position and the two test directions -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped Topology ContDiff NNReal
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Results.VacuumSimilarityRigidity
open TruthMines.Results.VacuumCumulativeContinuation.Atlas
namespace TruthMines.Results.VacuumPastContinuation

open TruthMines.VacuumShrinkingEndContinuation
open TruthMines.VacuumTrappedSurfaces
open TruthMines.Results.VacuumCurvatureContinuation
open TruthMines.Results.VacuumCurvatureContinuation.Fermi
open TruthMines.Results.VacuumCurvatureContinuation.Frame
open Travel
namespace Geometry

def height (m : Mat) (v : V) := Real.log (sizeSq m v)

variable {X : Type*} [TopologicalSpace X] {P : Presentation X} {S₀ : Set X} {c : Chart X}
  (H : Slice P S₀ c)

include H

theorem Slice.height_cont {q v : V} (hq : q 0 < 0) (hv : v ∈ unit) :
    ContinuousAt (fun p : V × V => height (form P c.symm p.1) p.2) (q,v) :=
  ((H.size_smooth (p := (q,v)) contDiffAt_fst hq contDiffAt_snd).continuousAt).log
    ((H.block hq).definite (unit_ne hv)).ne'

theorem Slice.joint {q w v : V} (hq : q 0 < 0) :
    ContDiffAt ℝ ∞ (fun p : V × V × V =>
      fderiv ℝ (fun y => quad (form P c.symm y) p.2.2) p.1 p.2.1) (q,w,v) := by
  let f (p : V × V × V) (y : V) := quad (form P c.symm y) p.2.2
  have h : ContDiffAt ℝ ∞ (Function.uncurry f) ((q,w,v),q) :=
    H.quad_smooth contDiffAt_snd hq (show ContDiffAt ℝ ∞
      (fun p : (V × V × V) × V => p.1.2.2) ((q,w,v),q) by fun_prop)
  exact (h.fderiv (g := Prod.fst) contDiffAt_fst (by simp)).clm_apply
    (show ContDiffAt ℝ ∞ (fun p : V × V × V => p.2.1) (q,w,v) by fun_prop)

theorem Slice.test_cont {q w v : V} (hq : q 0 < 0) (hw : w ∈ unit) (hv : v ∈ unit) :
    ContinuousAt (fun p : V × V × V =>
      test (form P c.symm) p.1 p.2.1 p.2.2) (q,w,v) := by
  have hw' : ContDiffAt ℝ ∞ (fun p : V × V × V => p.2.1) (q,w,v) := by fun_prop
  have hv' : ContDiffAt ℝ ∞ (fun p : V × V × V => p.2.2) (q,w,v) := by fun_prop
  have h := H.block hq
  exact (((H.regular hq 0 0).continuousAt.neg.comp continuousAt_fst).sqrt.mul
    (H.joint hq).continuousAt.abs).div
    (((H.size_smooth contDiffAt_fst hq hw').continuousAt.sqrt).mul
      (H.size_smooth contDiffAt_fst hq hv').continuousAt)
    (mul_pos (Real.sqrt_pos.mpr (h.definite (unit_ne hw))) (h.definite (unit_ne hv))).ne'

end Geometry

end TruthMines.Results.VacuumPastContinuation
