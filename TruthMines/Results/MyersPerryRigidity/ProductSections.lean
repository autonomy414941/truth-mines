module
public import TruthMines.Results.MyersPerryRigidity.ProductIsometry
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Connectivity and compact sections of a stationary signed product. -/

@[expose] public noncomputable section
open TruthMines.Results.FiveDimDegenerateHawkingRigidity
open scoped ContDiff
open Set
namespace TruthMines.Results.MyersPerryRigidity

open Matrix
open TruthMines.Core.Geometry.Lorentzian
open Filter Topology
open Multiplier Optics Radial
open UnadaptedReslicing
namespace SignedTube

theorem connected_horizon : IsPreconnected horizon := by
  have hr : 1 < Module.rank ℝ Vec4 :=
    Module.one_lt_rank_of_one_lt_finrank (by simp [Vec4])
  let f := fun z : ℝ × Vec4 => translate z.1 (embed04CLM z.2)
  have hc : Continuous f := by unfold f translate; fun_prop
  have he : horizon = f '' (univ ×ˢ Metric.sphere 0 1) := by
    ext x
    constructor
    · intro hx
      refine ⟨(x 0,spatialProj45CLM x),⟨mem_univ _,?_⟩,?_⟩
      · rw [Metric.mem_sphere,dist_zero_right,← embed_radius,embed_spatial,radius_translate]
        exact hx
      · change translate (x 0) (embed04CLM (spatialProj45CLM x)) = x
        rw [embed_spatial]
        exact undo x
    · rintro ⟨⟨t,y⟩,⟨_,hy⟩,rfl⟩
      change radius (translate t (embed04CLM y)) = 1
      rw [radius_translate,embed_radius]
      simpa [Metric.mem_sphere] using hy
  rw [he]
  exact (isPreconnected_univ.prod (isPreconnected_sphere hr _ _)).image _ hc.continuousOn

variable (T : SignedTube)

theorem connected : IsPreconnected T.region := by
  let S := Ioo (-T.width) T.width ×ˢ horizon
  have he : T.region = T.chart '' S := by
    refine Subset.antisymm (fun x hx => ⟨T.inverse x,T.inverse_mem hx,T.right hx⟩) ?_
    exact T.coordinates.image_subset
  rw [he]
  exact (isPreconnected_Ioo.prod connected_horizon).image _ T.smooth_chart.continuousOn

/-- A whole parameter level modulo translations sits in a compact subset of the tube. -/
theorem compact_level {s : ℝ} (hs : s ∈ Ioo (-T.width) T.width) :
    ∃ K, IsCompact K ∧ K ⊆ T.region ∧
      ∀ x ∈ T.region, T.param x = s → zeroTime x ∈ K := by
  let H := fun p => zeroTime (T.chart (s,p))
  have hh : ContinuousOn H (Section.level 1) :=
    smooth_zero.continuous.comp_continuousOn (T.smooth_chart.continuousOn.comp
      (continuousOn_const.prodMk continuousOn_id) (fun _ hp => ⟨hs,hp.2⟩))
  refine ⟨H '' Section.level 1,(Section.compact_level 1).image_of_continuousOn hh,?_,?_⟩
  · rintro _ ⟨p,hp,rfl⟩
    exact T.stable _ (T.coordinates ⟨hs,hp.2⟩)
  · intro x hx he
    have hp := T.base hx
    refine ⟨zeroTime (T.foot x),⟨time_zero _,(zero_radius _).trans hp⟩,?_⟩
    change zeroTime (T.chart (s,translate (-(T.foot x 0)) (T.foot x))) = zeroTime x
    rw [← he,← T.time hx,zero_tr]

end SignedTube

end TruthMines.Results.MyersPerryRigidity
