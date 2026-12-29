module
public import TruthMines.Results.MyersPerryRigidity.InvariantRegion
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Completeness of the global field by compact confinement of every finite orbit segment. -/

@[expose] public noncomputable section
open TruthMines.Results.FiveDimDegenerateHawkingRigidity
open TruthMines.Results.FiveDimDegenerateHawkingRigidity.IKFive
open scoped ContDiff
open Set
namespace TruthMines.Results.MyersPerryRigidity


open Matrix
open TruthMines.Core.Geometry.Lorentzian
open Filter Topology
open Multiplier
open Optics
open Radial
namespace Flow

variable {g : MetricField} {G : Set E} {Z : VecField5} {x : Vec5}
  {a b ε R η T : ℝ}

theorem exterior_patch (h : StationaryVacuum g G) : Patch (g ∘ coords) outside :=
  patch h open_outside (fun _ hx => h.covers _ (le_of_lt hx))

theorem bounded_orbits (h : StationaryVacuum g G) (hd : Close g (reference a b) R ε)
    (hε : ε ≤ 1/40) (hz : StationaryKilling (g ∘ coords) outside Z)
    (P : PeriodicGerm (g ∘ coords)) (he : EqOn Z P.field (band 1 (1+P.width)))
    (hx : x ∉ P.region) : ∃ C, 0 ≤ C ∧ ∀ (d : ℝ) (f : ℝ → Vec5),
      solution Z outside f (Ioo (-d) d) → f 0 = x → ∀ t ∈ Ioo (-d) d, ‖Z (f t)‖ ≤ C := by
  obtain ⟨η,hη,hi⟩ := P.covers
  obtain ⟨C,hC,hc⟩ := bound_on_section hz hη (4 * Ref.mass a b)
  refine ⟨C+|control (g ∘ coords) Z x|+1,by positivity,fun d f hf h₀ t ht => ?_⟩
  rcases le_total (radius (f t)) (4 * Ref.mass a b) with hR|hR
  · have hh := hc (f t) (lower_radius hz P he hi (by rwa [h₀]) hf ht) hR
    linarith [abs_nonneg (control (g ∘ coords) Z x)]
  · have hzero : (0:ℝ) ∈ Ioo (-d) d := ⟨by linarith [ht.1,ht.2],by linarith [ht.1,ht.2]⟩
    have hh : ‖Z (f t)‖^2 ≤ control (g ∘ coords) Z (f t) :=
      Far.speed hd hε (x := coords (f t)) hR _
    rw [control_constant (exterior_patch h) hz hf ht hzero,h₀] at hh
    linarith only [hC,hh,le_abs_self (control (g ∘ coords) Z x),sq_nonneg (‖Z (f t)‖-1/2)]

theorem all_times (h : StationaryVacuum g G) (hd : Close g (reference a b) R ε)
    (hε : ε ≤ 1/40) (hz : StationaryKilling (g ∘ coords) outside Z)
    (P : PeriodicGerm (g ∘ coords)) (he : EqOn Z P.field (band 1 (1+P.width)))
    (hx : x ∈ outside) (hT : 0 ≤ T) : spans Z outside x T := by
  by_cases hx' : x ∈ P.region
  · exact ⟨T+1,fun s => P.flow s x,lt_add_of_pos_right _ one_pos,
      fun s _ => germ_orbit P he hx' s (mem_univ _),P.flow_zero _ hx'⟩
  obtain ⟨η,hη,hi⟩ := P.covers
  obtain ⟨C,hC,hb⟩ := bounded_orbits h hd hε hz P he hx'
  let K := Metric.closedBall x (C*T) ∩ {y : Vec5 | 1+η ≤ radius y}
  have hk : IsCompact K :=
    (isCompact_closedBall x _).inter_right (isClosed_le continuous_const cont_radius)
  have hs : K ⊆ outside := fun _ hy => (lt_add_of_pos_right _ hη).trans_le hy.2
  apply (exterior_system hz).spans_of_confined hT hk hs
  refine ⟨⟨Metric.mem_closedBall_self (mul_nonneg hC hT),
    le_of_not_gt fun h' => hx' (hi ⟨hx,h'⟩)⟩,fun d f hf h₀ t ht ht' =>
      ⟨?_,lower_radius hz P he hi (by rwa [h₀]) hf ht⟩⟩
  have hzero : (0:ℝ) ∈ Ioo (-d) d := ⟨by linarith [ht.1,ht.2],by linarith [ht.1,ht.2]⟩
  have hh := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := f) (f' := fun t => Z (f t)) (fun _ hu => (hf _ hu).1.hasDerivWithinAt)
    (hb _ f hf h₀) (convex_Ioo _ _) hzero ht
  rw [h₀,sub_zero,Real.norm_eq_abs] at hh
  rw [Metric.mem_closedBall,dist_eq_norm]
  exact hh.trans (mul_le_mul_of_nonneg_left ht' hC)

theorem complete (h : StationaryVacuum g G) (hd : Close g (reference a b) R ε)
    (hε : ε ≤ 1/40) (hz : StationaryKilling (g ∘ coords) outside Z)
    (P : PeriodicGerm (g ∘ coords)) (he : EqOn Z P.field (band 1 (1+P.width))) :
    Solves Z outside (run Z outside) := by
  have hall (x) (hx : x ∈ outside) :=
    (exterior_system hz).canonical (x := x) (fun _ ht => all_times h hd hε hz P he hx ht)
  exact ⟨open_outside,hz.smooth,fun t y hy => ((hall y hy).1 _ (mem_univ t)).2,
    fun y hy => (hall _ hy).2,fun y hy t => ((hall y hy).1 _ (mem_univ t)).1⟩

end Flow

end TruthMines.Results.MyersPerryRigidity
