module

public import TruthMines.Results.RegularClique.Positions

@[expose] public section

noncomputable section

namespace TruthMines.Results.RegularClique

open SimpleGraph Finset
open scoped Classical

variable {V W X : Type}

def blockRel (G : SimpleGraph V) (H : SimpleGraph W) (p : Prop) :
    V ⊕ W → V ⊕ W → Prop
  | .inl x, .inl y => G.Adj x y
  | .inr x, .inr y => H.Adj x y
  | _, _ => p

/-- A disjoint union or a complete join. -/
def block (G : SimpleGraph V) (H : SimpleGraph W) (p : Prop) : SimpleGraph (V ⊕ W) where
  Adj := blockRel G H p
  symm := by
    constructor
    rintro (x|x) (y|y) h
    · exact (show G.Adj _ _ from h).symm
    · exact h
    · exact h
    · exact (show H.Adj _ _ from h).symm
  loopless := by
    constructor
    rintro (x|x)
    · exact G.loopless.irrefl x
    · exact H.loopless.irrefl x

lemma block_signed {I : Set (X → Bool)} {F : X → SimpleGraph V}
    (hI : I.Nonempty) (h : Signed I F) (H : SimpleGraph W) (p : Prop) :
    Signed I (fun x => block (F x) H p) := by
  rintro (u|u) (v|v)
  · exact h u v
  · exact Literal.fixed hI p
  · exact Literal.fixed hI p
  · exact Literal.fixed hI (H.Adj u v)

lemma disjoint_free (G : SimpleGraph V) (H : SimpleGraph W) {k : ℕ}
    (hk : 0 < k) (h : H.CliqueFree k) :
    (block G H False).CliqueFree k ↔ G.CliqueFree k := by
  apply not_iff_not.mp
  constructor
  · intro bad
    obtain ⟨f, hf⟩ := along_of_not_free bad
    let z : Fin k := ⟨0, hk⟩
    rcases he : f z with u | u
    · have mem : ∀ i, ∃ v, f i = .inl v := by
        intro i
        rcases hi : f i with v | v
        · exact ⟨v, rfl⟩
        · have ne : z ≠ i := fun e => by rw [e, hi] at he; cases he
          have a := hf z i ne
          rw [he, hi] at a
          exact False.elim a
      choose g hg using mem
      refine Along.large (f := g) ?_ (by simp)
      intro i j ne
      have a := hf i j ne
      rw [hg i, hg j] at a
      exact a
    · have mem : ∀ i, ∃ v, f i = .inr v := by
        intro i
        rcases hi : f i with v | v
        · have ne : z ≠ i := fun e => by rw [e, hi] at he; cases he
          have a := hf z i ne
          rw [he, hi] at a
          exact False.elim a
        · exact ⟨v, rfl⟩
      choose g hg using mem
      exfalso
      apply Along.large (f := g) _ (by simp) h
      intro i j ne
      have a := hf i j ne
      rw [hg i, hg j] at a
      exact a
  · intro bad
    obtain ⟨f, hf⟩ := along_of_not_free bad
    exact Along.large (f := fun i => Sum.inl (β := W) (f i))
      (fun i j ne => hf i j ne) (by simp)

lemma too_small {k : ℕ} [Fintype V] (G : SimpleGraph V)
    (lt : Fintype.card V < k) : G.CliqueFree k := by
  by_contra bad
  obtain ⟨f, hf⟩ := along_of_not_free bad
  have le := Fintype.card_le_of_injective f hf.inj
  simp only [Fintype.card_fin] at le
  omega

lemma join_free (G : SimpleGraph V) (W : Type) [Fintype W] (k : ℕ) :
    (block G (⊤ : SimpleGraph W) True).CliqueFree (k + Fintype.card W) ↔ G.CliqueFree k := by
  apply not_iff_not.mp
  constructor
  · intro bad
    obtain ⟨f, hf⟩ := along_of_not_free bad
    let I := Fin (k + Fintype.card W)
    let P : I → Prop := fun i => ∃ v, f i = .inl v
    have find : ∀ i : {i // ¬P i}, ∃ w, f i.val = .inr w := by
      intro i
      rcases e : f i.val with v | w
      · exact (i.property ⟨v, e⟩).elim
      · exact ⟨w, rfl⟩
    choose t ht using find
    have inj : Function.Injective t := by
      intro i j eq
      apply Subtype.ext
      apply hf.inj
      rw [ht i, ht j, eq]
    have left : ∀ i : {i // P i}, ∃ v, f i.val = .inl v := fun i => i.property
    choose g hg using left
    refine Along.large (f := g) ?_
      (enough P _ (Fintype.card_le_of_injective t inj) (by simp [I]))
    intro i j ne
    have a := hf i.val j.val (fun e => ne (Subtype.ext e))
    rw [hg i, hg j] at a
    exact a
  · intro bad
    obtain ⟨f, hf⟩ := along_of_not_free bad
    refine Along.large (f := Sum.map f (id : W → W)) ?_ (by simp)
    rintro (i|i) (j|j) ne
    · exact hf i j (fun e => ne (congrArg _ e))
    · exact True.intro
    · exact True.intro
    · exact (show i ≠ j from fun e => ne (congrArg _ e))

end TruthMines.Results.RegularClique
