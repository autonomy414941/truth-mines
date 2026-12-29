module

public import Mathlib.Data.Fintype.Card
public import Mathlib.Algebra.Group.Fin.Basic
public import Mathlib.Data.Finset.Card

/-!
# The fourteen-orbit packing without a mask enumeration

Split the fourteen starts into two parity rings of length seven. An even mark at
i forbids odd marks at i+2,i+3,i+4. Either the active edges of the even
ring share a vertex, or two nonconsecutive even marks cover all but one or
two consecutive possible odd starts. In the latter case the odd active edges
share a vertex. Deleting the common vertex leaves six compatible rows.
-/

@[expose] public section

namespace TruthMines.Results.CaccettaHaggkvistGirth.Digraph.SixStep.Fourteen

abbrev Close (p q : Fin 7) : Prop := p=q ∨ p+1=q ∨ q+1=p
abbrev Blocked (p q : Fin 7) : Prop := q=p+2 ∨ q=p+3 ∨ q=p+4

/-- The marked edges i → i+1 have a common endpoint. -/
def Corner (A : Fin 7 → Prop) : Prop := ∃ z, ∀ i, A i → i=z ∨ i+1=z

private theorem no_triangle : ∀ p i : Fin 7, Close p i → Close (p+1) i → i=p ∨ i=p+1 := by
  decide

/-- Two nonconsecutive marks exclude two three-vertex intervals on the other
ring. Their uncovered positions form a subset of one adjacent pair. -/
private theorem uncovered_pair : ∀ p q : Fin 7, ¬ Close p q →
    ∃ z : Fin 7, ∀ t : Fin 7, ¬ Blocked p t → ¬ Blocked q t → t=z ∨ t+1=z := by
  decide

private theorem corner_or_nonconsecutive (A : Fin 7 → Prop) :
    Corner A ∨ ∃ p q, A p ∧ A q ∧ ¬ Close p q := by
  classical
  by_cases h : ∃ p q, A p ∧ A q ∧ ¬ Close p q
  · exact Or.inr h
  · left
    have near (p q : Fin 7) (hp : A p) (hq : A q) : Close p q :=
      by_contra fun hn => h ⟨p,q,hp,hq,hn⟩
    by_cases he : ∃ p, A p
    · obtain ⟨p,hp⟩ := he
      by_cases hnext : A (p+1)
      · refine ⟨p+1,fun i hi => ?_⟩
        rcases no_triangle p i (near _ _ hp hi) (near _ _ hnext hi) with h1|h1
        · exact Or.inr (congrArg (fun t : Fin 7 => t+1) h1)
        · exact Or.inl h1
      · refine ⟨p,fun i hi => ?_⟩
        rcases near p i hp hi with e|e|e
        · exact Or.inl e.symm
        · exact (hnext (e ▸ hi)).elim
        · exact Or.inr e
    · exact ⟨0,fun i hi => (he ⟨i,hi⟩).elim⟩

/-- The parity reduction replaces the earlier 479-mask enumeration. -/
theorem parity_corner (E O : Fin 7 → Prop)
    (hblocked : ∀ i j, E i → O j → ¬ Blocked i j) : Corner E ∨ Corner O := by
  rcases corner_or_nonconsecutive E with h|⟨p,q,hp,hq,hn⟩
  · exact Or.inl h
  · obtain ⟨z,hz⟩ := uncovered_pair p q hn
    exact Or.inr ⟨z,fun j hj => hz j (hblocked p j hp hj) (hblocked q j hq hj)⟩

/-- Six vertices of one parity remain with no marked initial and final endpoint
both selected. Positions on a single parity already avoid all neighboring anchors. -/
theorem six_on_one_parity (E O : Fin 7 → Prop)
    (hblocked : ∀ i j, E i → O j → ¬ Blocked i j) :
    ∃ T : Finset (Fin 7), T.card=6 ∧
      ((∀ i ∈ T, i+1 ∈ T → ¬ E i) ∨ (∀ i ∈ T, i+1 ∈ T → ¬ O i)) := by
  have get (A : Fin 7 → Prop) (h : Corner A) :
      ∃ T : Finset (Fin 7), T.card=6 ∧ ∀ i ∈ T, i+1 ∈ T → ¬ A i := by
    obtain ⟨z,hz⟩ := h
    refine ⟨Finset.univ.erase z,?_,?_⟩
    · simp [Finset.card_erase_of_mem]
    · intro i hi hi1 ha
      rcases hz i ha with e|e
      · exact (Finset.mem_erase.mp hi).1 e
      · exact (Finset.mem_erase.mp hi1).1 e
  rcases parity_corner E O hblocked with e|o
  · obtain ⟨T,ht,he⟩ := get _ e; exact ⟨T,ht,Or.inl he⟩
  · obtain ⟨T,ht,ho⟩ := get _ o; exact ⟨T,ht,Or.inr ho⟩

end TruthMines.Results.CaccettaHaggkvistGirth.Digraph.SixStep.Fourteen
