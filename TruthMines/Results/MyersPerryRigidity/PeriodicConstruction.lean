module
public import TruthMines.Results.MyersPerryRigidity.PeriodicVelocity
public import TruthMines.Results.MyersPerryRigidity.PeriodKernel
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Select a common exterior band and normalize by the true kernel on an invariant region. -/

@[expose] public noncomputable section
open TruthMines.Results.FiveDimDegenerateHawkingRigidity
open scoped ContDiff
open Set
namespace TruthMines.Results.MyersPerryRigidity

open Matrix
open TruthMines.Core.Geometry.Lorentzian
open Filter Topology
open Multiplier Optics Radial
namespace Returns

variable {D : Tube} {X : VecField5} {Φ : ℝ → VecField5}

theorem restrict_period (d : generates D X Φ) (ht : generates D timeField translate)
    (h1 : EqOn (Φ 1) id D.region) {p : Vec5} (hp : p ∈ horizon) {i : I} (hi : X p i ≠ 0) :
    Nonempty (PeriodicGerm D.physical) := by
  obtain ⟨η,hη,he⟩ := D.covers_part D.pos
  have hb : band (1-η) (1+η) ⊆ D.region := fun _ hx => (he hx).1
  obtain ⟨a,ha,_,hA⟩ := D.inside_band hη
  let U := D.part a ∩ outside
  have ho : IsOpen U := (D.open_part _).inter Flow.open_outside
  have hU : U ⊆ D.region := fun _ hx => hx.1.1
  have hsub : U ⊆ band 1 (1+η) := fun _ hx => ⟨hx.2,(hA hx.1).2⟩
  obtain ⟨r,hr,hr'⟩ := D.covers_part ha
  have hc : ∃ r, 0 < r ∧ band 1 (1+r) ⊆ U :=
    ⟨r,hr,fun _ hx => ⟨hr' ⟨(sub_lt_self _ hr).trans hx.1,hx.2⟩,hx.1⟩⟩
  refine Lift.of_period hη (d.1.smooth.mono hb) (fun _ hx => d.stationary ht _ (hb hx))
    d.tangent ?_ ho hsub hc (F := Φ) (fun _ hx => d.1.initial _ (hU hx))
    (fun s t _ hx => d.1.add _ _ (hU hx)) ?_ (fun _ hx => d.1.ode _ (hU hx))
    (fun _ hx => h1 (hU hx)) (d.nontrivial hp hi hU hc)
  · intro x hx
    exact d.killing x (hb ⟨(sub_lt_self _ hη).trans hx.1,hx.2⟩) hx.1
  · intro s x hx
    have hy := d.1.maps s (hU hx)
    have heq := (d.2 s).param x (hU hx)
    refine ⟨⟨hy,?_⟩,(D.side hy).mpr ?_⟩
    · rw [heq]
      exact hx.1.2
    · rw [heq]
      exact (D.side (hU hx)).mp hx.2

end Returns

theorem periodicGerm : PeriodicGermGoal := by
  intro g U h hs δ hu V hV T
  obtain ⟨p,hp,hsp⟩ := hs
  obtain ⟨i,hi,hv⟩ := Returns.spatial_velocity T hp hsp
  have ht := Returns.time_central T h hu
  have ho := Returns.orbit_central T h hu hV
  obtain ⟨X,Φ,hd,h1,hne⟩ :=
    Returns.periodic_flow ht ho ⟨p,T.contains hp⟩ hi hv
  exact Returns.restrict_period hd ht h1 hp hne

end TruthMines.Results.MyersPerryRigidity
