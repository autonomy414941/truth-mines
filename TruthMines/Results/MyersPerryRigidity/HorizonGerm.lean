module
public import TruthMines.Results.MyersPerryRigidity.NormalGradient

import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Obtain the common exterior isometry tube from a smooth product
with flat deformation jets. The coordinate and propagation widths can differ. -/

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
namespace NormalFlow

variable {g : MetricField} {G : Set E} {Z : VecField5} (T : NormalFlow (g ∘ coords) Z)

theorem restrict_isometry {δ : ℝ} (hδ : 0 < δ) (h : StationaryVacuum g G)
    (hu : T.region ⊆ coords ⁻¹' G) (hz : ContDiffOn ℝ ∞ Z T.region)
    (hk : ∀ x ∈ T.region, 1 ≤ radius x → radius x < 1+δ →
      ∀ i j, lieDerivMetric5 Z (g ∘ coords) x i j = 0) :
    Nonempty (HorizonTube (g ∘ coords) Z δ) := by
  obtain ⟨a,ha,ha',hi⟩ := T.inside_band hδ
  let T' := T.cut ha ha'
  have hj : T'.region ⊆ T.region := fun _ hx => hx.1
  have hd : Flow.Solves Z T'.region T'.flow :=
    ⟨T'.open_region,hz.mono hj,T'.stays,T'.flow_zero,T'.generates⟩
  refine ⟨⟨T',hi,T.covers_part ha,?_⟩⟩
  intro t x hx hr u v
  exact hd.isometry (patch h T'.open_region (hj.trans hu)) hx
    (fun s => hk _ (hj (T'.stays s hx)) (T'.nonnegative s hx hr)
      (hi (T'.stays s hx)).2) t u v

end NormalFlow

/-- Smooth signed gauge and transport of the normalized generator.
No Killing property off the horizon appears in this construction. -/
def NullGaugeGoal : Prop :=
  ∀ (g : MetricField) (G : Set E), StationaryVacuum g G → Comparison.horizonInput (g ∘ coords) →
    ∃ Z L A, ∃ T : NormalFlow (g ∘ coords) Z,
      T.region ⊆ Optics.region G ∧ Gauge (g ∘ coords) T.region Z L A ∧
      stationaryOn Z T.region ∧ stationaryOn L T.region ∧ TimeInvariant T.region A ∧
      T.travels L ∧ (∀ x ∈ horizon, (∃ b : ℝ, 0 < b ∧ Z x = b • normal (g ∘ coords) x) ∧
        covDerivVec5 (g ∘ coords) Z Z x = Z x) ∧
      (∀ i j, AmbientFlat5 T.region horizon (fun x => lieDerivMetric5 Z (g ∘ coords) x i j)) ∧
      ∀ x ∈ horizon, A x = 0

theorem germ_of_gauge (construct : NullGaugeGoal) : ExteriorGermGoal := by
  intro g G h
  dsimp only
  intro hi
  obtain ⟨Z,L,A,T,hu,d,hz,hl,ha,hL,hn,hπ,hA⟩ := construct g G h hi
  have H := T.normalized h hu d.field hL hn
  obtain ⟨p,hp,hk⟩ := T.positive_strip h hi hu d hz hl ha hL H hπ hA
  obtain ⟨δ,hδ,hb⟩ := T.covers_part hp
  have hsub : band (1-δ) (1+δ) ⊆ T.region := fun _ hx => (hb hx).1
  have he : IsKillingField5 Z (g ∘ coords) (band 1 (1+δ)) := by
    intro x hx
    have hx' := hb (show x ∈ band (1-δ) (1+δ) from
      ⟨(sub_lt_self _ hδ).trans hx.1,hx.2⟩)
    exact hk _ ⟨hx'.1,(T.side hx'.1).mp hx.1,(abs_lt.mp hx'.2).2⟩
  refine ⟨δ,hδ,(hsub.trans hu).trans inter_subset_left,Z,d.field.mono hsub,
    fun _ hx => hz _ (hsub hx),he,T.restrict_isometry hδ h (hu.trans inter_subset_left)
      d.field ?_,hn⟩
  intro x _ hx hx' i j
  rcases hx.eq_or_lt with h₀|h₀
  · exact (hπ i j).2 x h₀.symm []
  · exact he x ⟨h₀,hx'⟩ i j

end TruthMines.Results.MyersPerryRigidity
