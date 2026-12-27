module

public import TruthMines.Results.VacuumHarmonicContinuation.MiddleEnergy
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Continuity of moving-ball integrals on a finite prefix -/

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

variable {g : Sym2Field4} {U : Set V} {p : V} {R Λ t s r B T' A k C : ℝ}
  {x y : Vec3} {f : ℝ → ℝ}

theorem scaled_mem (ht : t < 0) (hy : y ∈ disk) : (2*(-t)) • y ∈ ball t := by
  have hn : ‖y‖ ≤ 1 := by simpa using hy
  rw [ball_iff,norm_smul,Real.norm_eq_abs,abs_of_pos (by linarith : 0 < 2*(-t))]
  exact mul_le_of_le_one_right (by linarith) hn

theorem in_times (he : T' ∈ times R) (ht : t ∈ Icc (-R) T') : t ∈ times R :=
  ⟨ht.1,ht.2.trans_lt he.2⟩

theorem strip_slice (he : T' ∈ times R) (ht : t ∈ Icc (-R) T') (hx : x ∈ ball t) :
    point t x ∈ strip R T' := ⟨point_outer (in_times he ht) hx,ht.2⟩

theorem strip_cut {F : V → ℝ} (he : T' ∈ times R) (hf : ContinuousOn F (strip R T')) :
    ContinuousOn (fun t => cut t F) (Icc (-R) T') := by
  let Q (z : ℝ × Vec3) := point z.1 ((2*(-z.1)) • z.2)
  have hc : ContinuousOn (fun t => ∫ y in disk, F (Q (t,y))) (Icc (-R) T') := by
    apply continuousOn_setIntegral_closedBall (F := F ∘ Q) isCompact_Icc
    exact hf.comp (point_cont.comp_continuousOn
      (f := fun z : ℝ × Vec3 => (z.1,(2*(-z.1)) • z.2)) (by fun_prop))
      fun _ hz => strip_slice he hz.1 (scaled_mem (in_times he hz.1).2 hz.2)
  refine ((show ContinuousOn (fun t : ℝ => (2*(-t))^3) (Icc (-R) T') by fun_prop).mul hc).congr ?_
  intro t ht
  exact setIntegral_closedBall_smul (mul_pos (by norm_num) (neg_pos.mpr (in_times he ht).2))
    (fun x => F (point t x))

theorem strip_ball {F : V → ℝ} (he : T' ∈ times R) (hf : ContinuousOn F (strip R T'))
    (ht : t ∈ Icc (-R) T') : onBall t F :=
  onBall.of_cont hf fun _ hx => strip_slice he ht hx

theorem spent_nn (g : Sym2Field4) (ht : t ∈ times R) (j m : ℕ) : 0 ≤ spent g j m t :=
  cut_pos fun _ hx => mul_nonneg (pow_nonneg (depth_nonneg (point_outer ht hx)) m) (sq_nonneg _)

theorem Patch.spent_cont (b : Patch g U R Λ) (he : T' ∈ times R) (j m : ℕ) :
    ContinuousOn (spent g j m) (Icc (-R) T') :=
  strip_cut he ((((depth_cont R).mono (fun _ h => h.1)).pow m).mul
    (((mag_cont b.geo j).mono (fun _ h => b.mem h.1)).pow 2))

end Clock

end TruthMines.Results.VacuumHarmonicContinuation
