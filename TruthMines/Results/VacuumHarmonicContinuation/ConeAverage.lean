module

public import TruthMines.Results.VacuumHarmonicContinuation.DepthControl
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Averaging time jets in a fixed ball of causal velocities -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped Topology ContDiff NNReal
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Results.VacuumSimilarityRigidity
open TruthMines.Results.VacuumCumulativeContinuation.Atlas
namespace TruthMines.Results.VacuumHarmonicContinuation

open TruthMines.VacuumShrinkingEndContinuation
open TruthMines.VacuumTrappedSurfaces
open TruthMines.Results.VacuumCumulativeContinuation
open TruthMines.Results.VacuumCumulativeContinuation.Polar
namespace Clock

variable {g : Sym2Field4} {U : Set V} {R Λ t s r B : ℝ} {x y : Vec3} {f : ℝ → ℝ}

def mean (g : Sym2Field4) (j : ℕ) (Λ t : ℝ) (x : Vec3) (s : ℝ) :=
  ∫ y in disk, pathMag g j Λ t x y s

namespace Patch
variable (a : Patch g U R Λ) (hr : Reach R t r) (hx : x ∈ ball t)
include a hr hx

theorem fixed_cont (j : ℕ) (hs : s ∈ Icc 0 r) :
    ContinuousOn (fun y => pathMag g j Λ t x y s) disk :=
  path_cont a hr j continuousOn_const continuousOn_id continuousOn_const
    (fun _ _ => hx) (fun _ h => h) (fun _ _ => hs)

theorem joint_cont (j : ℕ) :
    ContinuousOn (fun z : Vec3 × ℝ => pathMag g j Λ t x z.1 z.2) (disk ×ˢ Icc 0 r) :=
  path_cont a hr j continuousOn_const continuousOn_fst continuousOn_snd
    (fun _ _ => hx) (fun _ h => h.1) (fun _ h => h.2)

theorem mean_cont (j : ℕ) : ContinuousOn (mean g j Λ t x) (Icc 0 r) :=
  continuousOn_setIntegral_closedBall (F := fun z => pathMag g j Λ t x z.2 z.1)
    isCompact_Icc 0 1 ((a.joint_cont hr hx j).comp (f := Prod.swap) (by fun_prop)
      (fun _ h => ⟨h.2,h.1⟩))

theorem mean_le (j : ℕ) (hs : s ∈ Icc 0 r) {C : ℝ}
    (h : ∀ y ∈ disk, pathMag g j Λ t x y s ≤ C) :
    mean g j Λ t x s ≤ diskVol*C := by
  rw [← disk_const]
  exact setIntegral_mono_on ((a.fixed_cont hr hx j hs).integrableOn_compact
    (isCompact_closedBall _ _)) (continuousOn_const.integrableOn_compact
      (isCompact_closedBall _ _)) measurableSet_closedBall h

end Patch

namespace Data
variable (b : Data g U R Λ f) (hB : boundedOffset g R f B)
  (hr : Reach R t r) (hx : x ∈ ball t)
include b hB hr hx

theorem mean_Y :
    diskVol * mag g 2 (point t x) ≤ pathK Λ B * mean g 2 Λ t x r +
      pathK Λ B * trackK Λ * ∫ s in (0:ℝ)..r, mean g 3 Λ t x s :=
  average_segment (f := fun y => pathMag g 2 Λ t x y r)
    (F := fun y => pathMag g 3 Λ t x y) hr.radius
    (b.fixed_cont hr hx 2 (right_mem_Icc.mpr hr.radius.le)) (b.joint_cont hr hx 3)
    (fun _ hy => b.ray_Y hB hr hx hy)

theorem mean_S :
    diskVol * mag g 3 (point t x) ≤ pathK Λ B *
      (mean g 3 Λ t x r + trackK Λ*r*mean g 4 Λ t x r) +
      pathK Λ B * trackK Λ^2 * ∫ s in (0:ℝ)..r, s*mean g 5 Λ t x s := by
  have hf := b.fixed_cont hr hx 3 (right_mem_Icc.mpr hr.radius.le)
  have hg := (b.fixed_cont hr hx 4 (right_mem_Icc.mpr hr.radius.le)).const_mul (trackK Λ*r)
  have h := average_segment (F := fun y s => s * pathMag g 5 Λ t x y s)
    (a := pathK Λ B) (b := pathK Λ B * trackK Λ^2) (v := mag g 3 (point t x))
    hr.radius (hf.add hg) (continuousOn_snd.mul (b.joint_cont hr hx 5))
    (fun _ hy => b.ray_S hB hr hx hy)
  simp only [Pi.add_apply] at h
  rw [integral_add (hf.integrableOn_compact (isCompact_closedBall _ _))
    (hg.integrableOn_compact (isCompact_closedBall _ _))] at h
  simp_rw [integral_const_mul] at h
  exact h

end Data

end Clock

end TruthMines.Results.VacuumHarmonicContinuation
