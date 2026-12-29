module

public import TruthMines.Results.VacuumCurvatureContinuation.Lifted
import Mathlib.Tactic.Abel

/-! # Torsion cancellation and the first Jacobi equation -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped Topology ContDiff NNReal
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Results.VacuumSimilarityRigidity
open TruthMines.Results.VacuumCumulativeContinuation.Atlas
namespace TruthMines.Results.VacuumCurvatureContinuation

open TruthMines.VacuumShrinkingEndContinuation
open TruthMines.VacuumTrappedSurfaces
open TruthMines.Results.VacuumCumulativeContinuation
open Average
open TruthMines.Results.VacuumCurvatureContinuation.Frame
namespace Radial

namespace Family

variable {g : Tensor} {E : Tetrad} {R Λ : ℝ} {f : Family g E} {r : Parcel}

theorem cov_pos (h : Data g E R Λ) (hp : f.pos r ∈ cone R) (i j : Parcel) :
    f.cov i (f.X j) r = co g E (f.pos r) (diff i (diff j f.pos) r) +
      (fderiv ℝ (co g E) (f.pos r) (diff i f.pos r) (diff j f.pos r) +
        gauge g E (f.pos r) (diff i f.pos r) (co g E (f.pos r) (diff j f.pos r))) := by
  have hc := (co_smooth h hp).differentiableAt (by simp)
  unfold cov X link
  rw [diff_apply (L := fun q => co g E (f.pos q)) (hc.comp _ (f.pos_diff r))
    (diff_regular f.pos_reg.contDiffAt j),diff_chain hc (f.pos_diff r),add_assoc]

theorem cov_symm (h : Data g E R Λ) (hp : f.pos r ∈ cone R) (i j : Parcel) :
    f.cov i (f.X j) r = f.cov j (f.X i) r := by
  rw [cov_pos h hp,cov_pos h hp,diff_comm f.pos_reg.contDiffAt i j,torsion h hp]

theorem vcomp (hr : f.active r) :
    f.X axis =ᶠ[𝓝 r] fun q => ((co g E (f.pos q)).comp (push E (f.pos q))) (f.vel q) := by
  filter_upwards [active_near hr] with q hq
  rw [X,speed hq,ContinuousLinearMap.comp_apply]

theorem jacobi (h : Data g E R Λ) (hr : f.active r) (hp : f.pos r ∈ cone R) (i : Parcel) :
    f.cov axis (f.X i) r = f.J i r := by
  let L := fun p => (co g E p).comp (push E p)
  have hl : DifferentiableAt ℝ L (f.pos r) :=
    ((co_smooth h hp).clm_comp (push_smooth h hp)).differentiableAt (by simp)
  have he : EqOn L (fun _ => (1:End)) (cone R) :=
    fun _ hq => ContinuousLinearMap.ext (co_push h hq)
  have hd := cone_deriv h.pos hp hl (differentiableAt_const _) he
  rw [fderiv_const_apply] at hd
  rw [cov_symm h hp,J,cov,cov,diff_eq (vcomp hr),(vcomp hr).eq_of_nhds]
  change diff i (fun q => L (f.pos q) (f.vel q)) r + f.link i r (L (f.pos r) (f.vel r)) = _
  rw [diff_apply (L := fun q => L (f.pos q)) (hl.comp _ (f.pos_diff r)) (f.vel_diff r),
    diff_chain hl (f.pos_diff r),hd,zero_apply,zero_apply,add_zero,he hp]
  rfl

end Family

end Radial

end TruthMines.Results.VacuumCurvatureContinuation
