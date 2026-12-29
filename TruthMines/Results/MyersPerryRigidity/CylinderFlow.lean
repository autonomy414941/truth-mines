module
public import TruthMines.Results.MyersPerryRigidity.SphereProjection
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Lift a field on the stationary cylinder by homogeneity. Radius is a first integral. -/

@[expose] public noncomputable section
open TruthMines.Results.FiveDimDegenerateHawkingRigidity
open scoped ContDiff
open Set
namespace TruthMines.Results.MyersPerryRigidity

open Matrix
open TruthMines.Core.Geometry.Lorentzian
open Filter Topology
open Multiplier Optics Radial
open Congruence
namespace Cylinder

open Flow

structure Field (V : VecField5) : Prop where
  smooth : ContDiffOn ℝ ∞ V horizon
  stationary : stationaryOn V horizon
  tangent : ∀ p ∈ horizon, fderiv ℝ radius p (V p) = 0

def extend (V : VecField5) : VecField5 := fun x => radius x • V (ray x)

def action (V : VecField5) := run (extend V) Ref.domain

variable {V : VecField5} {x : Vec5} (d : Field V)

theorem extend_stationary (V : VecField5) : stationaryOn (extend V) Ref.domain := by
  intro y _ t
  rw [extend,radius_translate,ray_shift]
  rfl

namespace Field

include d

theorem smooth_extension : ContDiffOn ℝ ∞ (extend V) Ref.domain :=
  smooth_radius.smul (d.smooth.comp smooth_ray (fun _ hx => ray_radius hx))

theorem agrees : EqOn (extend V) V horizon := by
  intro y hy
  rw [extend,ray,show radius y = 1 from hy,inv_one,one_smul,one_smul]
  exact d.stationary _ hy _

theorem first : Conserved Ref.domain (extend V) radius := by
  refine ⟨fun _ hy => radius_diff hy,fun y hy => ?_⟩
  rw [extend,map_smul,← dr_ray hy,d.tangent _ (ray_radius hy),smul_zero]

theorem complete : Solves (extend V) Ref.domain (action V) := by
  apply d.first.complete ⟨Ref.open_ref,d.smooth_extension⟩ stable (extend_stationary V)
  intro y hy
  refine ⟨Section.level (radius y),Section.compact_level _,?_,?_⟩
  · exact fun _ hz => (show 0 < radius y from hy).trans_eq hz.2.symm
  · exact fun z _ he => ⟨time_zero _,(zero_radius z).trans he⟩

theorem radial (hx : x ∈ Ref.domain) (t : ℝ) : radius (action V t x) = radius x :=
  d.first.on_orbit d.complete hx t

theorem horizon_mem (t : ℝ) : MapsTo (action V t) horizon horizon :=
  fun _ hx => (d.radial (sphere_mem hx) t).trans hx

theorem commutes (t u : ℝ) (hx : x ∈ Ref.domain) :
    action V t (translate u x) = translate u (action V t x) := by
  apply d.complete.agree (f := fun s => translate u (action V s x)) (stable u hx) _
    (by rw [d.complete.initial x hx])
  intro s _
  have ha := d.complete.maps s hx
  have he := (d.complete.ode _ hx s).add_const (u • basisVec5 0)
  exact ⟨he.congr_deriv (extend_stationary V _ ha u).symm,stable u ha⟩

theorem space_time (ht : ∀ p ∈ horizon, V p 0 = 0) (hx : x ∈ Ref.domain) (t : ℝ) :
    action V t x 0 = x 0 := by
  have he : Conserved Ref.domain (extend V) (proj5CLM 0) := by
    refine ⟨fun _ _ => (proj5CLM 0).differentiableAt,fun y hy => ?_⟩
    rw [ContinuousLinearMap.fderiv]
    change (radius y • V (ray y)) 0 = 0
    rw [PiLp.smul_apply,ht _ (ray_radius hy),smul_zero]
  exact he.on_orbit d.complete hx t

theorem ray_velocity (ht : ∀ p ∈ horizon, V p 0 = 0) (hx : x ∈ Ref.domain) :
    fderiv ℝ ray x (extend V x) = extend V (ray x) := by
  have hs := ray_split hx (extend V x)
  have hr : extend V x 0 = 0 := by
    rw [extend,PiLp.smul_apply,ht _ (ray_radius hx),smul_zero]
  rw [hr,d.first.tangent _ hx,zero_smul,zero_smul,add_zero,add_zero] at hs
  rw [d.agrees (show ray x ∈ horizon from ray_radius hx)]
  have hp := (show 0 < radius x from hx).ne'
  calc
    _ = (radius x)⁻¹ • (radius x • fderiv ℝ ray x (extend V x)) :=
      (inv_smul_smul₀ hp _).symm
    _ = (radius x)⁻¹ • (radius x • V (ray x)) := congrArg ((radius x)⁻¹ • ·) hs
    _ = _ := inv_smul_smul₀ hp _

theorem ray_commute (ht : ∀ p ∈ horizon, V p 0 = 0) (hx : x ∈ Ref.domain) (t : ℝ) :
    action V t (ray x) = ray (action V t x) := by
  apply d.complete.agree (f := fun s => ray (action V s x)) (sphere_mem (ray_radius hx)) _
    (by rw [d.complete.initial x hx])
  intro s _
  have hs : action V s x ∈ Ref.domain := d.complete.maps s hx
  have he := (ray_diff hs).hasFDerivAt.comp_hasDerivAt s (d.complete.ode x hx s)
  exact ⟨he.congr_deriv (d.ray_velocity ht hs),sphere_mem (ray_radius hs)⟩

theorem invariant_compact (ht : ∀ p ∈ horizon, V p 0 = 0) (hx : x ∈ Ref.domain) :
    ∃ K, IsCompact K ∧ x ∈ interior K ∧ K ⊆ Ref.domain ∧ ∀ s, MapsTo (action V s) K K := by
  let a := radius x / 2
  have ha : 0 < a := half_pos hx
  let b := |x 0| + 1
  let H := fun z : ℝ × Vec5 => translate z.1 z.2
  let K := H '' (Icc (-b) b ×ˢ Section.window (radius x) a)
  have hh : Continuous H := by unfold H translate; fun_prop
  have he (y : Vec5) : y ∈ K ↔ |y 0| ≤ b ∧ |radius y - radius x| ≤ a := by
    constructor
    · rintro ⟨⟨t,z⟩,⟨ht',hz⟩,rfl⟩
      change |translate t z 0| ≤ b ∧ |radius (translate t z) - radius x| ≤ a
      rw [tr_time,hz.1,zero_add,radius_translate]
      exact ⟨abs_le.mpr ht',hz.2⟩
    · intro hy
      exact ⟨(y 0,zeroTime y),⟨abs_le.mp hy.1,time_zero _,by rw [zero_radius]; exact hy.2⟩,undo y⟩
  have hi : K ⊆ Ref.domain := by
    intro y hy
    have h := (abs_le.mp ((he y).mp hy).2).1
    change 0 < radius y
    unfold a at h ha
    linarith
  refine ⟨K,(isCompact_Icc.prod (Section.compact_window _ _)).image hh,?_,hi,?_⟩
  · have hc : Continuous (fun y : Vec5 => |y 0|) := (proj5CLM 0).continuous.abs
    have hc' : Continuous (fun y => |radius y - radius x|) :=
      (cont_radius.sub continuous_const).abs
    rw [mem_interior_iff_mem_nhds]
    filter_upwards [hc.continuousAt (gt_mem_nhds (show |x 0| < b from
      lt_add_of_pos_right _ one_pos)),hc'.continuousAt (gt_mem_nhds
        (show |radius x - radius x| < a by simpa using ha))] with y h₁ h₂
    exact (he y).mpr ⟨le_of_lt h₁,le_of_lt h₂⟩
  · intro s y hy
    rw [he,d.space_time ht (hi hy),d.radial (hi hy)]
    exact (he y).mp hy

end Field

end Cylinder

end TruthMines.Results.MyersPerryRigidity
