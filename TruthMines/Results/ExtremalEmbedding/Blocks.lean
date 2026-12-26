module

public import TruthMines.Results.IntersectionEmbedding.Coherence

/-!
# Disjoint labeled copies of a binary table

Each block specifies distinct labels for the columns. The label of a row
specifies its zeros on these columns and may include arbitrary other labels.
Distinct tags separate all vertices of distinct blocks. The empty tag gives
a spare row and column of every label.
-/

@[expose] public section

namespace TruthMines.Results.ExtremalEmbedding

open IntersectionEmbedding

variable {B R X : Type} {Z : R → X → Prop}

private abbrev Block (Z : R → X → Prop) (B : Type) :=
  {p : (X ↪ B) × (R → Finset B) // ∀ r x, Z r x ↔ p.1 x ∉ p.2 r}

private abbrev Tag (Z : R → X → Prop) (B : Type) := Option (Block Z B × (R ⊕ X))

private def rows (p : Block Z B) : R ↪ Finset B × Tag Z B where
  toFun r := (p.val.2 r, some (p, .inl r))
  inj' _ _ h := Sum.inl.inj (Prod.mk.inj (Option.some.inj (Prod.mk.inj h).2)).2

private def cols (p : Block Z B) : X ↪ B × Tag Z B where
  toFun x := (p.val.1 x, some (p, .inr x))
  inj' _ _ h := p.val.1.injective (Prod.mk.inj h).1

private theorem exclusive_rows (r : Finset B × Tag Z B) : Exclusive rows r := by
  rintro p q ⟨u, rfl⟩ ⟨v, h⟩
  exact (Prod.mk.inj (Option.some.inj (Prod.mk.inj h).2)).1.symm

private theorem exclusive_cols (x : B × Tag Z B) : Exclusive cols x := by
  rintro p q ⟨u, rfl⟩ ⟨v, h⟩
  exact (Prod.mk.inj (Option.some.inj (Prod.mk.inj h).2)).1.symm

/-- All assignments of labels compatible with Z occur. -/
theorem exists_blocks (B : Type) [Finite B] [Finite R] [Finite X] (hz : CrownFree Z) :
    ∃ (V : Type) (_ : Finite V) (_ : Nonempty V) (A : Table B V),
      Respects A ∧ CrownFree A ∧
        ∀ (e : X ↪ B) (s : R → Finset B), (∀ r x, Z r x ↔ e x ∉ s r) →
          ∃ (u : R → V) (v : X → V), ∀ r x, A (s r, u r) (e x, v x) ↔ Z r x := by
  classical
  let := Fintype.ofFinite B
  let := Fintype.ofFinite X
  have hu : ∀ (p : Block Z B) r x, Z r x →
      Exclusive rows (rows p r) ∨ Exclusive cols (cols p x) :=
    fun _ _ _ _ => .inl (exclusive_rows _)
  refine ⟨Tag Z B, inferInstance, ⟨none⟩, glued Z rows cols, ?_, ?_, ?_⟩
  · rintro _ _ ⟨p, r, x, rfl, rfl, h⟩
    exact (p.property r x).mp h
  · exact hz.glued (fun _ => false)
      (fun p q a _ h h' _ _ _ _ => exclusive_rows a p q h h')
      (fun p q a _ h h' _ _ _ _ => exclusive_cols a p q h h') hu
  · intro e s h
    let p : Block Z B := ⟨(e, s), h⟩
    exact ⟨fun r => (rows p r).2, fun x => (cols p x).2, glued_iff hu p⟩

end TruthMines.Results.ExtremalEmbedding
