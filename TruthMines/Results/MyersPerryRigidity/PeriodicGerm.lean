module
public import TruthMines.Results.MyersPerryRigidity.RadialGeometry
import Mathlib.Tactic.Linarith

/-! Interface from the signed tube to a periodic Killing field. The
period applies to the flow on an invariant open subtube. No radial
band is assumed invariant under the new flow. -/

@[expose] public noncomputable section
open TruthMines.Results.FiveDimDegenerateHawkingRigidity
open scoped ContDiff
open Set
namespace TruthMines.Results.MyersPerryRigidity

def outside := {x : Vec5 | 1 < radius x}

structure StationaryKilling (m : Sym2Field5) (U : Set Vec5) (Z : VecField5) : Prop where
  smooth : ContDiffOn ℝ ∞ Z U
  stationary : stationaryOn Z U
  killing : IsKillingField5 Z m U

/-- The lift selected from the compact closure. It need not be a
linear combination of the two original infinitesimal generators. -/
structure PeriodicGerm (m : Sym2Field5) where
  width : ℝ
  pos : 0 < width
  field : VecField5
  smooth : ContDiffOn ℝ ∞ field (band (1-width) (1+width))
  stationary : stationaryOn field (band (1-width) (1+width))
  tangent : ∀ x ∈ horizon, fderiv ℝ radius x (field x) = 0
  killing : IsKillingField5 field m (band 1 (1+width))
  region : Set Vec5
  open_region : IsOpen region
  inside : region ⊆ band 1 (1+width)
  covers : ∃ η : ℝ, 0 < η ∧ band 1 (1+η) ⊆ region
  flow : ℝ → Vec5 → Vec5
  flow_zero : ∀ x ∈ region, flow 0 x = x
  invariant : ∀ t, MapsTo (flow t) region region
  generates : ∀ x ∈ region, ∀ t, HasDerivAt (fun s => flow s x) (field (flow t x)) t
  kernel : ∀ t : ℝ, (∀ x ∈ region, flow t x = x) ↔ ∃ n : ℤ, t = n

theorem PeriodicGerm.on_band {m : Sym2Field5} (P : PeriodicGerm m) :
    StationaryKilling m (band 1 (1+P.width)) P.field := by
  have hi : band 1 (1+P.width) ⊆ band (1-P.width) (1+P.width) := by
    intro x hx
    exact ⟨lt_trans (sub_lt_self 1 P.pos) hx.1,hx.2⟩
  exact ⟨P.smooth.mono hi,fun x hx => P.stationary x (hi hx),P.killing⟩

/-- Internal target for the torus and the zero-winding lift. -/
def PeriodicGermGoal : Prop :=
  ∀ (g : MetricField) (U : Set E), StationaryVacuum g U →
    (∃ y : Vec5, radius y = 1 ∧ 0 < (g ∘ coords) y 0 0) →
    ∀ δ : ℝ, 0 < δ → band (1-δ) (1+δ) ⊆ coords ⁻¹' U →
    ∀ V : VecField5, ContDiffOn ℝ ∞ V (band (1-δ) (1+δ)) →
      stationaryOn V (band (1-δ) (1+δ)) → IsKillingField5 V (g ∘ coords) (band 1 (1+δ)) →
      HorizonTube (g ∘ coords) V δ → Nonempty (PeriodicGerm (g ∘ coords))

end TruthMines.Results.MyersPerryRigidity
