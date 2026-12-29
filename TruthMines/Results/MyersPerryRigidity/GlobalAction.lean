module
public import TruthMines.Results.MyersPerryRigidity.ExteriorFlow
public import TruthMines.Results.MyersPerryRigidity.PeriodPropagation
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Every common period of the germ acts identically on the exterior, and conversely. -/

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

variable {g : MetricField} {G : Set E} {Z : VecField5} {F : ℝ → VecField5} {a b ε R : ℝ}

theorem Solves.integer_periods (d : Solves Z outside F) (h : StationaryVacuum g G)
    (hz : StationaryKilling (g ∘ coords) outside Z) (P : PeriodicGerm (g ∘ coords))
    (he : EqOn Z P.field (band 1 (1+P.width))) (s : ℝ) :
    (∀ x ∈ outside, F s x = x) ↔ ∃ n : ℤ, s = n := by
  rw [← P.kernel]
  have ha := d.on_region P he s
  constructor
  · intro hs x hx
    exact (ha hx).symm.trans (hs _ (P.inside hx).1)
  · intro hs
    obtain ⟨η,hη,hi⟩ := P.covers
    have hf : Rigid.Preserves (g ∘ coords) outside (F s) :=
      ⟨d.slice s,d.maps s,fun _ hx => d.isometry (exterior_patch h) hx
        (fun t => hz.killing _ (d.maps t hx)) s⟩
    have hj := hf.global_identity (exterior_patch h) hη
      (fun _ hx => (ha (hi hx)).trans (hs _ (hi hx)))
    exact fun _ hx => hj hx

theorem global_action (h : StationaryVacuum g G) (hd : Close g (reference a b) R ε)
    (hε : ε ≤ 1/40) (hz : StationaryKilling (g ∘ coords) outside Z)
    (P : PeriodicGerm (g ∘ coords)) (he : EqOn Z P.field (band 1 (1+P.width))) :
    ∃ F, Rotation g F := by
  have d := complete h hd hε hz P he
  exact ⟨_,d.rotation h hz (d.integer_periods h hz P he)⟩

end Flow

end TruthMines.Results.MyersPerryRigidity
