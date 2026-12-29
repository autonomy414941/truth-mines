module
public import TruthMines.Results.MyersPerryRigidity.HorizonSpray
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The positive side of the affine parameter is exactly the exterior, uniformly over the horizon. -/

@[expose] public noncomputable section
open TruthMines.Results.FiveDimDegenerateHawkingRigidity
open TruthMines.Results.FiveDimDegenerateHawkingRigidity.IKFive
open scoped ContDiff
open Set
namespace TruthMines.Results.MyersPerryRigidity

open Matrix
open TruthMines.Core.Geometry.Lorentzian
open Filter Topology
open Multiplier Optics Radial
open Congruence
namespace Tube.Spray
variable {m : Sym2Field5} {G : Set E} {N : VecField5} (P : Spray m G N) {x : Vec5}

def radialSpeed (z : ℝ × Vec5) :=
  fderiv ℝ radius (P.chart z) (P.velocity z)

theorem radial_rate {s : ℝ} (hs : s ∈ Ioo (-P.width) P.width) (hx : x ∈ Ref.domain) :
    HasDerivAt (fun t => radius (P.chart (t,x))) (P.radialSpeed (s,x)) s :=
  by
    have hd := radius_diff (show 0 < radius (P.chart (s,x)) from (P.ode x hx s hs).2.2)
    have he := hd.hasFDerivAt.comp_hasDerivAt s (P.travel hs hx)
    exact he

theorem regular_speed : ContDiffOn ℝ ∞ P.radialSpeed (Ioo (-P.width) P.width ×ˢ Ref.domain) :=
  ((smooth_radius.fderiv_of_isOpen Ref.open_ref (by simp : ∞ + 1 ≤ ∞)).comp P.smooth.fst
    (fun _ hz => (P.ode _ hz.2 _ hz.1).2.2)).clm_apply P.smooth.snd

theorem side (hn : ∀ p ∈ horizon, 0 < fderiv ℝ radius p (N p)) :
    ∃ a : ℝ, 0 < a ∧ ∀ p ∈ horizon, ∀ s ∈ Ioo (-a) a,
      1 < radius (P.chart (s,p)) ↔ 0 < s := by
  have ho := P.regular_speed.continuousOn.isOpen_inter_preimage
    (isOpen_Ioo.prod Ref.open_ref) (isOpen_Ioi (a := (0:ℝ)))
  have hk : ({0} : Set ℝ) ×ˢ Section.level 1 ⊆
      (Ioo (-P.width) P.width ×ˢ Ref.domain) ∩ (P.radialSpeed ⁻¹' Ioi 0) := by
    rintro ⟨_,p⟩ ⟨(rfl : _ = (0:ℝ)),hp⟩
    refine ⟨⟨P.center_time,Cylinder.sphere_mem hp.2⟩,?_⟩
    change 0 < P.radialSpeed (0,p)
    rw [radialSpeed,P.fixed hp.2,P.start_velocity hp.2]
    exact hn _ hp.2
  obtain ⟨J,V,hJ,_,hj,hv,hsub⟩ := generalized_tube_lemma isCompact_singleton
    (Section.compact_level _) ho hk
  obtain ⟨a,ha,hball⟩ := Metric.mem_nhds_iff.mp (hJ.mem_nhds (hj (mem_singleton 0)))
  refine ⟨a,ha,fun p hp s hs => ?_⟩
  let y := zeroTime p
  have hy : y ∈ Section.level 1 := ⟨time_zero _,(zero_radius _).trans hp⟩
  let f := fun t => radius (P.chart (t,y))
  have hd (t) (ht : t ∈ Ioo (-a) a) : HasDerivAt f (P.radialSpeed (t,y)) t ∧
      0 < P.radialSpeed (t,y) := by
    have h : t ∈ J := hball (by
      rw [Metric.mem_ball,Real.dist_eq,sub_zero]
      exact abs_lt.mpr ht)
    have h₁ := hsub (show (t,y) ∈ J ×ˢ V from ⟨h,hv hy⟩)
    exact ⟨P.radial_rate h₁.1.1 h₁.1.2,h₁.2⟩
  have hm : StrictMonoOn f (Ioo (-a) a) := by
    apply strictMonoOn_of_deriv_pos (convex_Ioo _ _)
      (fun t ht => (hd t ht).1.continuousAt.continuousWithinAt)
    intro t ht
    rw [(hd t (interior_subset ht)).1.deriv]
    exact (hd t (interior_subset ht)).2
  have he : f 0 = 1 := by unfold f; rw [P.fixed hy.2]; exact hy.2
  have he' : f s = radius (P.chart (s,p)) := by
    simp only [f,y,zeroTime,chart,P.time _ (Cylinder.sphere_mem hp),Flow.shiftPhase,
      radius_translate]
  rw [← he',← he]
  exact hm.lt_iff_lt ⟨neg_lt_zero.mpr ha,ha⟩ hs

end Tube.Spray

end TruthMines.Results.MyersPerryRigidity
