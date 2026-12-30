module

public import TruthMines.Results.AbsoluteFormLifting.Statement
public import TruthMines.Results.AbsoluteFormLifting.Cartan

/-! Contraction as an isomorphism on cycles and on quotients. -/

@[expose] public section

namespace TruthMines.Results.AbsoluteFormLifting

variable {A : Type*} [AddCommGroup A]

namespace Operators

variable (C : Operators A) (k w : ℤ)

def contraction : C.closed k w →+ C.horizontal k w where
  toFun z := ⟨C.i z.val, C.contract_mem z.property⟩
  map_zero' := Subtype.ext (map_zero _)
  map_add' x y := Subtype.ext (map_add C.i x.val y.val)

theorem contraction_apply (z : C.closed k w) :
    (C.contraction k w z).val = C.i z.val := rfl

theorem bijective : Function.Bijective (C.contraction k w) := by
  constructor
  · intro x z h
    exact Subtype.ext (C.inject_closed x.property.2 z.property.2 (congrArg Subtype.val h))
  · intro x
    obtain ⟨z, ⟨hz, he⟩, _⟩ := C.lift x.property
    exact ⟨⟨z, hz⟩, Subtype.ext he⟩

noncomputable def cycleEquiv : C.closed k w ≃+ C.horizontal k w :=
  AddEquiv.ofBijective (C.contraction k w) (C.bijective k w)

theorem cycle_apply (z : C.closed k w) : (C.cycleEquiv k w z).val = C.i z.val := rfl

theorem boundary_iff (z : C.closed k w) :
    C.cycleEquiv k w z ∈ C.boundaries k w ↔ z ∈ C.exactForms k w := by
  constructor
  · rintro ⟨e, he, y, _, _, hx⟩
    rw [C.cycle_apply] at hx
    exact ⟨e, he, C.detect z.property.2 hx⟩
  · rintro ⟨e, he, hx⟩
    refine ⟨e, he, -C.i e, (C.piece _ _).neg_mem (C.lower he), ?_, ?_⟩
    · rw [map_neg, ii, neg_zero]
    · rw [cycle_apply, hx, C.reduce, map_neg, sub_eq_add_neg]

theorem map_exact :
    (C.exactForms k w).map (C.cycleEquiv k w : _ →+ _) = C.boundaries k w := by
  apply SetLike.ext
  intro x
  obtain ⟨z, rfl⟩ := (C.cycleEquiv k w).surjective x
  rw [AddSubgroup.mem_map, C.boundary_iff]
  constructor
  · rintro ⟨y, hy, h⟩
    exact (C.cycleEquiv k w).injective h ▸ hy
  · exact fun hz => ⟨z, hz, rfl⟩

noncomputable def quotientEquiv :
    (C.closed k w ⧸ C.exactForms k w) ≃+ (C.horizontal k w ⧸ C.boundaries k w) :=
  QuotientAddGroup.congr _ _ (C.cycleEquiv k w) (C.map_exact k w)

end Operators

end TruthMines.Results.AbsoluteFormLifting
