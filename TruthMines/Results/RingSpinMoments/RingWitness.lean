module

public import TruthMines.Results.RingSpinMoments.PhysicalAngles

/-! Every balanced parameter admits smooth real components satisfying
the metric hypotheses. Both axes are included in the local equalities. -/
@[expose] public noncomputable section
open Filter Polynomial
open scoped ContDiff Topology
open TruthMines.Results.RingSpinMoments.Kelvin
namespace TruthMines.Results.RingSpinMoments

namespace Chart


variable {r : RingData} {q : Profiles r} {u : Radial q} (v : Components q u)

lemma component_identities :
    RingEnd r (metric v) (shiftField q) (fieldX q) (fieldD q) where
  infinity := field_init q
  scale := field_start q
  radial := physical_both v
  mixed := physical_first v
  angles := physical_angle v
  orthogonal s := by
    unfold metric
    dsimp only
    rw [ortho]
    exact near rfl
  shift s := shift_entry q s
  noRadialShift v := by
    rw [shiftField,square_drops]
    exact near rfl
  symmetric := symmetric_block _ _ _ _ _ _

lemma ring_components (r : RingData) :
    ∃ (M : SymmetricField) (B : MatFn) (x d : FieldFn), RingEnd r M B x d := by
  obtain ⟨q⟩ := profiles_exist r
  obtain ⟨u⟩ := build_radial q
  obtain ⟨v⟩ := components_exist q u
  exact ⟨_,_,_,_,component_identities v⟩

end Chart

end TruthMines.Results.RingSpinMoments
