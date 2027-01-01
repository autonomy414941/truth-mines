module

public import TruthMines.Results.ReadableSwap.Budget
public import TruthMines.Results.ReadableSwap.Prism
public import TruthMines.Results.ReadableSwap.Ranks

/-!
# Stages of the cover

With s stages left, a nonterminal cell has a set J of at least
r + 1 − s slots, each with s(k+1) fixed live workers ready to
swap there. All active edges write inside J. Passing to the next
stage allows spending k+1 such workers per slot. We must either
find a decision or add another slot.
-/

@[expose] public section

namespace TruthMines.Results.ReadableSwap

open Finset Function
open TruthMines.Core.Distributed.ExecutionCells (Box)
open TruthMines.Core.Distributed.ExecutionCells.Space (Disk Post)

variable {P A V S D : Type} [Fintype P] [LinearOrder P]
  [DecidableEq A] [DecidableEq S] [DecidableEq D]
  {M : Model P A V S D} {B : Box P D} {x y : Cell P A V S D}
  {i p : P} {a : A} {s t : Local D S} {c : Cut P D S} {k n : ℕ}

noncomputable def writers (M : Model P A V S D) (x : Cell P A V S D) (a : A) : Finset P :=
  by classical exact univ.filter fun i => Ready M x i a

noncomputable def unavailable (x : Cell P A V S D) : Finset P :=
  by classical exact univ.filter fun i => ¬ ∃ b, Fixed x i b

omit [LinearOrder P] [DecidableEq S] [DecidableEq D] [DecidableEq A] in
theorem mem_writers : i ∈ writers M x a ↔ Ready M x i a := by
  classical
  simp [writers]

omit [LinearOrder P] [DecidableEq S] [DecidableEq D] [DecidableEq A] in
theorem mem_unavailable : i ∈ unavailable x ↔ ¬ ∃ b, Fixed x i b := by
  classical
  simp [unavailable]

theorem writers_cut (M : Model P A V S D) (hc : c ∈ x.cuts univ) (a : A) :
    writers M x a ⊆ writers M (x.cut c) a :=
  fun _ h => mem_writers.mpr ((mem_writers.mp h).cut hc)

theorem writers_gain (M : Model P A V S D) (_hc : c ∈ x.cuts univ) (a : A) :
    writers M (x.cut c) a ⊆ insert c.1 (writers M x a) := by
  intro i hi
  by_cases e : i = c.1
  · exact mem_insert.mpr (.inl e)
  obtain ⟨b,hb,hr⟩ := mem_writers.mp hi
  exact mem_insert_of_mem (mem_writers.mpr ⟨b,(Disk.cut_away e).symm.trans hb,hr⟩)

theorem unavailable_cut (hc : c ∈ x.cuts univ) :
    (unavailable (x.cut c)).card ≤ (unavailable x).card :=
  card_le_card fun _ h => mem_unavailable.mpr fun ⟨b,hb⟩ =>
    mem_unavailable.mp h ⟨b,hb.cut hc⟩

omit [LinearOrder P] [DecidableEq S] [DecidableEq D] [DecidableEq A] [Fintype P] in
theorem Ready.unique {a' : A} (h : Ready M x i a) (g : Ready M x i a') : a = a' := by
  obtain ⟨b,hb,v,f,he⟩ := h
  obtain ⟨b',hb',u,r,he'⟩ := g
  cases hb.unique hb'
  exact (Op.swap.inj (he.symm.trans he')).1

variable [Fintype A] {J K : Finset A} {l : ℕ}

noncomputable def covered (M : Model P A V S D) (x : Cell P A V S D) (l : ℕ) :=
  univ.filter fun a => l ≤ (writers M x a).card

omit [LinearOrder P] [DecidableEq S] [DecidableEq D] [DecidableEq A] in
theorem mem_covered : a ∈ covered M x l ↔ l ≤ (writers M x a).card := by simp [covered]

theorem covered_cut (M : Model P A V S D) (hc : c ∈ x.cuts univ) (l : ℕ) :
    covered M x l ⊆ covered M (x.cut c) l :=
  fun _ h => mem_covered.mpr ((mem_covered.mp h).trans (card_le_card (writers_cut _ hc _)))

omit [LinearOrder P] [DecidableEq S] [DecidableEq D] [DecidableEq A] in
theorem covered_mono (M : Model P A V S D) (x : Cell P A V S D) (h : l ≤ n) :
    covered M x n ⊆ covered M x l :=
  fun _ he => mem_covered.mpr (h.trans (mem_covered.mp he))

def Inside (J : Finset A) (x : Cell P A V S D) :=
  ∀ i u, x.act i = some u → u.slot ∈ J

def Stage (M : Model P A V S D) (k n : ℕ) (x : Cell P A V S D) :=
  Done M x ∨ (Fintype.card A < (covered M x (quota k n)).card + n ∧
    Inside (covered M x (quota k n)) x)

/-- Relative boundary at one stage. -/
def Escape (M : Model P A V S D) (J : Finset A) (l : ℕ) (x : Cell P A V S D) :=
  Done M x ∨ ¬ covered M x l ⊆ J

omit [Fintype P] [Fintype A] [LinearOrder P] [DecidableEq A] [DecidableEq S] [DecidableEq D] in
theorem Inside.mono (h : Inside J x) (hh : J ⊆ K) : Inside K x :=
  fun _ _ he => hh (h _ _ he)

omit [Fintype A] in
theorem Inside.cut (h : Inside J x) (_hc : c ∈ x.cuts univ) : Inside J (x.cut c) :=
  fun _ _ he => h _ _ (Disk.act_cut.mp he).2.1

omit [Fintype A] in
theorem Inside.bank (h : Inside J x) (_hc : c ∈ x.cuts univ) (ha : a ∉ J) :
    (x.cut c).mem a = x.mem a := by
  change Post.apply (x.hit c) x.mem a = _
  cases he : x.hit c with
  | none => rfl
  | some u =>
    have hu := h _ _ (Post.fire_some.mp he).1
    exact update_of_ne (show a ≠ u.slot by rintro rfl; contradiction) ..

theorem Stage.cut (h : Stage M k n x) (hc : c ∈ x.cuts univ) : Stage M k n (x.cut c) :=
  h.imp (fun g => g.cut hc) fun ⟨hn,hi⟩ =>
    ⟨lt_of_lt_of_le hn (Nat.add_le_add_right (card_le_card (covered_cut _ hc _)) _),
      (hi.cut hc).mono (covered_cut _ hc _)⟩

theorem Escape.cut (h : Escape M J l x) (hc : c ∈ x.cuts univ) : Escape M J l (x.cut c) :=
  h.imp (fun g => g.cut hc) fun he ht => he ((covered_cut _ hc _).trans ht)

omit [LinearOrder P] [DecidableEq S] [DecidableEq D] [DecidableEq A] in
theorem Stage.done (h : Stage M k 0 x) : Done M x :=
  h.resolve_right fun he => (not_lt.mpr (card_le_univ _)) he.1

/-- An unadvanced cell has exactly the required number of covered
slots and no additional slot even at the next, smaller quota. -/
structure Layer (M : Model P A V S D) (k n : ℕ) (J : Finset A) (x : Cell P A V S D) : Prop where
  here : J = covered M x (quota k (n+1))
  count : J.card + n = Fintype.card A
  inside : Inside J x

omit [LinearOrder P] [DecidableEq S] [DecidableEq D] [DecidableEq A] in
theorem layer (h : Stage M k (n+1) x) (hn : ¬ Stage M k n x) :
    Layer M k n (covered M x (quota k (n+1))) x := by
  obtain ⟨hl,hi⟩ := h.resolve_left fun hd => hn (.inl hd)
  have he := covered_mono M x (quota_mono (k := k) (show n ≤ n+1 by omega))
  have hc := card_le_card he
  refine ⟨rfl,?_,hi⟩
  have : ¬ Fintype.card A < (covered M x (quota k n)).card + n :=
    fun ht => hn (.inr ⟨ht,hi.mono he⟩)
  omega

theorem Layer.unique (h : Layer M k n J x) (hc : c ∈ x.cuts univ)
    (hy : Layer M k n K (x.cut c)) : J = K := by
  refine eq_of_subset_of_card_le ?_ (Nat.le_of_add_le_add_right (hy.count.trans h.count.symm).le)
  rw [h.here,hy.here]
  exact covered_cut _ hc _

omit [LinearOrder P] [DecidableEq S] [DecidableEq D] [DecidableEq A] in
theorem Layer.escape (h : Layer M k n J x) (hy : Stage M k n y) :
    Escape M J (quota k n) y := by
  refine hy.imp_right fun ht he => ?_
  have := card_le_card he
  have := h.count
  have := ht.1
  omega

omit [LinearOrder P] [DecidableEq S] [DecidableEq D] [DecidableEq A] in
theorem Layer.next (h : Layer M k n J x) (hy : Escape M J (quota k n) y)
    (hi : Inside J y) (hc : J ⊆ covered M y (quota k n)) : Stage M k n y := by
  refine hy.imp_right fun hn => ⟨?_,hi.mono hc⟩
  have := card_lt_card (show J ⊂ covered M y (quota k n) from ⟨hc,hn⟩)
  have := h.count
  omega

end TruthMines.Results.ReadableSwap
