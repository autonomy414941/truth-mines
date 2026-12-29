module

public import TruthMines.Results.VacuumCurvatureContinuation.Lifted
import Mathlib.Tactic.Abel

/-! # Commutation in the time-parallel frame -/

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

theorem link_rate (hr : f.active r) (i j : Parcel) :
    diff i (f.link j) r = gauge g E (f.pos r) (diff i (diff j f.pos) r) +
      fderiv ℝ (gauge g E) (f.pos r) (diff i f.pos r) (diff j f.pos r) := by
  have hg := (gauge_reg hr).differentiableAt (by simp)
  unfold link
  rw [diff_apply (L := fun q => gauge g E (f.pos q)) (hg.comp _ (f.pos_diff r))
    (diff_regular f.pos_reg.contDiffAt j)]
  rw [diff_chain hg (f.pos_diff r)]

theorem cov_pair (hr : f.active r) {W : Parcel → Col} (hw : ContDiffAt ℝ ∞ W r)
    (i j : Parcel) :
    f.cov i (f.cov j W) r =
      diff i (diff j W) r +
        (f.link j r (diff i W r) + diff i (f.link j) r (W r)) +
        f.link i r (diff j W r + f.link j r (W r)) := by
  have hd := hw.differentiableAt (by simp)
  have hl := (link_reg hr j).differentiableAt (by simp)
  unfold cov
  rw [diff_add (diff_regular hw _) (hl.clm_apply hd),diff_apply hl hd]

theorem commute (hr : f.active r) {W : Parcel → Col} (hw : ContDiffAt ℝ ∞ W r)
    (i j : Parcel) :
    f.cov i (f.cov j W) r = f.cov j (f.cov i W) r +
      field (gauge g E) (f.pos r) (diff i f.pos r) (diff j f.pos r) (W r) := by
  rw [cov_pair hr hw,cov_pair hr hw,link_rate hr,link_rate hr,
    diff_comm hw i j,diff_comm f.pos_reg.contDiffAt i j]
  simp only [link,Average.field,Average.curl,add_apply,sub_apply,
    ContinuousLinearMap.comp_apply,map_add]
  abel

theorem cov_eq {W Z : Parcel → Col} (h : W =ᶠ[𝓝 r] Z) (i : Parcel) :
    f.cov i W r = f.cov i Z r := by
  rw [cov,cov,diff_eq h,h.eq_of_nhds]

theorem accel (hr : f.active r) (i : Parcel) :
    f.cov axis (f.J i) r =
      field (gauge g E) (f.pos r) (diff axis f.pos r) (diff i f.pos r) (f.vel r) := by
  have hz : f.cov axis f.vel =ᶠ[𝓝 r] (fun _ => 0) :=
    (active_near hr).mono fun _ hq => parallel hq
  rw [J,commute hr f.vel_reg.contDiffAt,cov_eq hz]
  simp [cov,diff]

end Family

end Radial

end TruthMines.Results.VacuumCurvatureContinuation
