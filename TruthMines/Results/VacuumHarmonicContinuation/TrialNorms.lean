module

public import TruthMines.Results.VacuumHarmonicContinuation.Spacetime
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Continuous weighted densities on the entire closed strip -/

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

namespace Trial

variable (u : Trial) {p : V} {t s : ℝ} {x : Vec3}

def F := ratio u.g u.ir
def G := sourceJ u.g

def timeCost (p : V) := u.ih p ^ 3 * u.S p^6
def Vcost (p : V) := density u.g p * (u.W p * u.timeCost p)
def damp (p : V) := u.W p * u.h p
def D (p : V) := density u.g p * (u.damp p * u.L p^2)

theorem inU (hp : p ∈ u.region) : p ∈ u.U := u.geom.mem hp.1

theorem cden : ContinuousOn (density u.g) u.region :=
  (density_smooth u.geom.geo).continuousOn.mono (fun _ hp => u.inU hp)

theorem cmag (n : ℕ) : ContinuousOn (mag u.g n) u.region :=
  (mag_cont u.geom.geo n).mono (fun _ hp => u.inU hp)

theorem cW : ContinuousOn u.W u.region :=
  (u.plan.cover_cont u.geom).mono (strip_subset _ _)

theorem cE : ContinuousOn u.E u.region :=
  (allowance_cont u.geom u.C u.σ u.A).mono (strip_subset _ _)

theorem cir : ContinuousOn u.ir u.region :=
  recip_cont u.geom u.plan.cont (fun _ hp => u.plan.reserve_pos hp)

theorem cih : ContinuousOn u.ih u.region :=
  recip_cont u.geom (history_cont u.plan.cont) (fun _ hp => u.plan.hist_reserve hp)

theorem cF : ContinuousOn u.F u.region :=
  u.cir.mul (((access_cont u.geom.geo).mono (fun _ hp => u.inU hp)).pow 2)

theorem cG : ContinuousOn u.G u.region :=
  (sourceJ_cont u.geom.geo).mono (fun _ hp => u.inU hp)

theorem cP : ContinuousOn u.P u.region :=
  u.cden.mul (u.cW.mul (((high_cont u.geom.geo).mono (fun _ hp => u.inU hp)).pow 3))

theorem cQ : ContinuousOn u.Q u.region :=
  u.cden.mul (u.cW.mul ((u.cF.pow 3).add (u.cG.pow 3)))

theorem cM : ContinuousOn u.M u.region :=
  u.cden.mul (((u.cW.mul (u.cmag 3)).mul
    ((high_cont u.geom.geo).mono (fun _ hp => u.inU hp))).mul (u.cmag 5))

theorem cTime : ContinuousOn u.timeCost u.region :=
  (u.cih.pow 3).mul ((u.cmag 3).pow 6)

theorem cV : ContinuousOn u.Vcost u.region := u.cden.mul (u.cW.mul u.cTime)

theorem damp_eq (hp : p ∈ u.region) :
    u.damp p = shield u.g u.R u.Λ u.σ u.j p * depth p^5 *
      reserve u.g u.σ (history u.R u.j) p := by
  unfold damp W h cover
  rcases (depth_nonneg hp.1).eq_or_lt with hh|hh
  · rw [← hh]; ring
  rw [reserve_eq _ _ _ hh]
  ring

theorem cD : ContinuousOn u.D u.region := by
  have hs : ContinuousOn (shield u.g u.R u.Λ u.σ u.j) u.region :=
    fun _ hp => (u.plan.shield_reg u.geom hp.1).continuousAt.continuousWithinAt
  have hd := (depth_cont u.R).mono (strip_subset u.R u.stop)
  have hr := (reserve_cont (σ := u.σ) u.geom (history_cont u.plan.cont)).mono
    (strip_subset u.R u.stop)
  have hm : ContinuousOn u.damp u.region :=
    ((hs.mul (hd.pow 5)).mul hr).congr fun _ hp => u.damp_eq hp
  exact u.cden.mul (hm.mul ((u.cmag 5).pow 2))

end Trial

end Clock

end TruthMines.Results.VacuumHarmonicContinuation
