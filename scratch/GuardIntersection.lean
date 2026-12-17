import Mathlib.Data.Set.Basic

open Set
namespace TruthMines.CoincidingCyclesReset

theorem commonGuardComponents_crossing
    {α : Type*} {u v : α} {U V S : Set α}
    (hu : u ∈ U) (hv : v ∈ V)
    (hU : (∃ x ∈ S, x ∈ U) → (∃ y ∈ S, y ∉ U) → v ∈ S)
    (hV : (∃ x ∈ S, x ∈ V) → (∃ y ∈ S, y ∉ V) → u ∈ S)
    {x y : α} (hx : x ∈ S) (hxy : x ∈ U ∪ V)
    (hy : y ∈ S) (hyout : y ∉ U ∪ V) :
    u ∈ S ∧ v ∈ S := by
  have hyU : y ∉ U := fun h => hyout (Or.inl h)
  have hyV : y ∉ V := fun h => hyout (Or.inr h)
  rcases hxy with hxU | hxV
  · have hvS := hU ⟨x, hx, hxU⟩ ⟨y, hy, hyU⟩
    exact ⟨hV ⟨v, hvS, hv⟩ ⟨y, hy, hyV⟩, hvS⟩
  · have huS := hV ⟨x, hx, hxV⟩ ⟨y, hy, hyV⟩
    exact ⟨huS, hU ⟨u, huS, hu⟩ ⟨y, hy, hyU⟩⟩

theorem twoGuardComponents_distinctUnique
    {α : Type*} {p q : α} {V O : Set α}
    (hp : p ∈ O) (hpq : p ≠ q)
    (hq : ∀ x ∈ V, x ∈ O → x = q) :
    p ∉ V := fun h => hpq (hq p h hp)

#print axioms commonGuardComponents_crossing
#print axioms twoGuardComponents_distinctUnique

end TruthMines.CoincidingCyclesReset
