module

public import TruthMines.Results.TwoCycleReset.Statement
public import TruthMines.Core.Automata.LetterCycles.Basic

/-!
# Letters with at most two cycles

For a map on a finite state set, having at most two directed cycles
is equivalent to having no three disjoint nonempty forward-invariant
sets. We use the latter formulation, which passes directly to a sink
component. In particular there is no restriction on the trees feeding
the cycles or on the number of states on either cycle.
-/

@[expose] public section

open Finset TruthMines.Core.Automata TruthMines.Core.Automata.LetterCycles

namespace TruthMines.Results.TwoCycleReset

variable {Q α : Type*} {A : Automaton Q α}
    {c : α} {X Y : Finset Q}

variable [DecidableEq Q] [Fintype Q]

theorem AtMostTwoCycles.split [Nonempty Q] (H : AtMostTwoCycles A c) :
    (∃ X, Cycle A c X ∧ ∀ x, turn A c x (Fintype.card Q) ∈ X) ∨
    (∃ X Y, Cycle A c X ∧ Cycle A c Y ∧ Disjoint X Y ∧
      ∀ x, turn A c x (Fintype.card Q) ∈ X ∪ Y) := by
  obtain ⟨X,_,hx⟩ := extract_cycle (A := A) (c := c) (X := univ)
    ⟨univ_nonempty,fun _ _ => mem_univ _⟩
  by_cases h : ∃ Z, Closed A c Z ∧ Disjoint X Z
  · obtain ⟨Z,hz,hd⟩ := h
    obtain ⟨Y,hsub,hy⟩ := extract_cycle hz
    have hd' := hd.mono_right hsub
    refine Or.inr ⟨X,Y,hx,hy,hd',enters (hx.union hy.toClosed) ?_⟩
    exact fun W hw hdw => H _ _ _ hx.toClosed hy.toClosed hw hd'
      (hdw.mono_left subset_union_left) (hdw.mono_left subset_union_right)
  exact Or.inl ⟨X,hx,enters hx.toClosed (fun Z hz hd => h ⟨Z,hz,hd⟩)⟩

lemma AtMostTwoCycles.sink (H : AtMostTwoCycles A c) : AtMostTwoCycles A.sinkAutomaton c := by
  let f : A.SinkState → Q := Subtype.val
  have hl (S : Finset A.SinkState) (hS : Closed A.sinkAutomaton c S) :
      Closed A c (S.image f) := by
    refine ⟨hS.nonempty.image _,?_⟩
    intro x hx
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hx
    exact Finset.mem_image.mpr ⟨_,hS.step y hy,rfl⟩
  have hd (S T : Finset A.SinkState) (h : Disjoint S T) :
      Disjoint (S.image f) (T.image f) := by
    refine disjoint_left.mpr ?_
    intro z hz hz'
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨y,hy,he⟩ := Finset.mem_image.mp hz'
    have : y = x := Subtype.ext he
    subst y
    exact disjoint_left.mp h hx hy
  exact fun X Y Z hx hy hz hxy hxz hyz =>
    H _ _ _ (hl _ hx) (hl _ hy) (hl _ hz) (hd _ _ hxy) (hd _ _ hxz) (hd _ _ hyz)

end TruthMines.Results.TwoCycleReset
