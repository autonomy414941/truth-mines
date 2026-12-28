module

public import TruthMines.Results.VacuumCurvatureContinuation.Directions
public import TruthMines.Results.VacuumCurvatureContinuation.Torsion

/-! # The pulled back connection and the velocity field -/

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

variable {g : Tensor} {E : Tetrad} (f : Family g E)

def pos (r : Parcel) := (f.Z r).1
def mat (r : Parcel) := (f.Z r).2
def vel (r : Parcel) := f.mat r (shot r.2)
def active (r : Parcel) := (f.Z r,shot r.2) ∈ f.D
def link (i : Parcel) (r : Parcel) := gauge g E (f.pos r) (diff i f.pos r)
def cov (i : Parcel) (W : Parcel → Col) (r : Parcel) :=
  diff i W r + f.link i r (W r)
def X (i : Parcel) (r : Parcel) := co g E (f.pos r) (diff i f.pos r)
def J (i : Parcel) := f.cov i f.vel

theorem pos_reg : ContDiff ℝ ∞ f.pos := f.smooth.fst
theorem mat_reg : ContDiff ℝ ∞ f.mat := f.smooth.snd
theorem vel_reg : ContDiff ℝ ∞ f.vel := f.mat_reg.clm_apply (shot.contDiff.comp contDiff_snd)
theorem pos_diff (r : Parcel) : DifferentiableAt ℝ f.pos r :=
  f.pos_reg.differentiable (by simp) r
theorem vel_diff (r : Parcel) : DifferentiableAt ℝ f.vel r :=
  f.vel_reg.differentiable (by simp) r

variable {f} {r : Parcel} {R Λ : ℝ}

theorem active_near (hr : f.active r) : ∀ᶠ p in 𝓝 r, f.active p :=
  (f.opens.preimage (f.smooth.continuous.prodMk
    (shot.continuous.comp continuous_snd))).mem_nhds hr

theorem gauge_reg (hr : f.active r) : ContDiffAt ℝ ∞ (gauge g E) (f.pos r) :=
  (f.reg _ hr).2

theorem link_reg (hr : f.active r) (i : Parcel) : ContDiffAt ℝ ∞ (f.link i) r :=
  ((gauge_reg hr).comp r f.pos_reg.contDiffAt).clm_apply (diff_smooth f.pos_reg.contDiffAt i)

theorem cov_reg (hr : f.active r) (i : Parcel) {W : Parcel → Col}
    (hw : ContDiffAt ℝ ∞ W r) : ContDiffAt ℝ ∞ (f.cov i W) r :=
  (diff_smooth hw i).add ((link_reg hr i).clm_apply hw)

theorem X_reg (h : Data g E R Λ) (hp : f.pos r ∈ cone R) (i : Parcel) :
    ContDiffAt ℝ ∞ (f.X i) r :=
  ((co_smooth h hp).comp r f.pos_reg.contDiffAt).clm_apply (diff_smooth f.pos_reg.contDiffAt i)

theorem J_reg (hr : f.active r) (i : Parcel) : ContDiffAt ℝ ∞ (f.J i) r :=
  cov_reg hr i f.vel_reg.contDiffAt

theorem speed (hr : f.active r) :
    diff axis f.pos r = push E (f.pos r) (f.vel r) :=
  (axis_rate (f.pos_diff r)).unique (f.rate _ _ hr).fst

theorem parallel (hr : f.active r) : f.cov axis f.vel r = 0 := by
  have hd : HasDerivAt (fun s => f.vel (s,r.2))
      ((-(gauge g E (f.pos r) (push E (f.pos r) (f.vel r))).comp (f.mat r)) (shot r.2)) r.1 :=
    (ContinuousLinearMap.apply ℝ Col (shot r.2)).hasFDerivAt.comp_hasDerivAt _
      (f.rate r.1 r.2 hr).snd
  rw [cov,(axis_rate (f.vel_diff r)).unique hd,link,speed hr,neg_apply,
      ContinuousLinearMap.comp_apply]
  exact neg_add_cancel _

end Family

end Radial

end TruthMines.Results.VacuumCurvatureContinuation
