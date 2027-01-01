module

public import TruthMines.Core.Automata.MergeGraph

/-!
# Fiber bounds and doubled outputs

The general bound on the number of inputs of each output through
a given time passes to the sink automaton. The no-triple restriction
is the existing specialization at bound two; doubled outputs and
their exclusion of a further short merge are shared by the triple
and four-state rendezvous arguments.
-/

@[expose] public section

open TruthMines.Core.Automata Finset

namespace TruthMines.Core.Automata.SubsetReset

variable {Q α : Type*} [Fintype Q] [DecidableEq Q]

/-- All fibers of words through time T have at most B elements. -/
def FiberBound (A : Automaton Q α) (T B : ℕ) : Prop :=
  ∀ w : List α, w.length ≤ T → ∀ y : Q, #{x | A.eval x w = y} ≤ B

lemma FiberBound.mono {A : Automaton Q α} {s t B : ℕ}
    (h : FiberBound A t B) (hst : s ≤ t) : FiberBound A s B :=
  fun w hw => h w (hw.trans hst)

lemma FiberBound.sink {A : Automaton Q α} {T B : ℕ} (h : FiberBound A T B) :
    FiberBound A.sinkAutomaton T B := by
  intro w hw y
  refine le_trans ?_ (h w hw y.val)
  apply card_le_card_of_injOn Subtype.val _ Subtype.val_injective.injOn
  intro x hx
  refine mem_filter.mpr ⟨mem_univ _, ?_⟩
  rw [← A.sinkAutomaton_eval_val, (mem_filter.mp hx).2]

variable (A : Automaton Q α)

/-- No word of length at most `T` maps three distinct starting states to one state. -/
def NoTriple (T : ℕ) : Prop :=
  FiberBound A T 2

lemma NoTriple.mono {A : Automaton Q α} {s t : ℕ} (h : NoTriple A t) (hst : s ≤ t) :
    NoTriple A s :=
  FiberBound.mono (B := 2) h hst

lemma NoTriple.sink {A : Automaton Q α} {T : ℕ} (h : NoTriple A T) :
    NoTriple A.sinkAutomaton T :=
  FiberBound.sink (B := 2) h

variable {A} {v : List α} {x : Q} {T : ℕ}

/-- Two distinct inputs have this output. -/
def Doubled (A : Automaton Q α) (v : List α) (x : Q) : Prop :=
  ∃ p q, p ≠ q ∧ A.eval p v = x ∧ A.eval q v = x

omit [Fintype Q] [DecidableEq Q] in
lemma Doubled.append (hx : Doubled A v x) (u : List α) :
    Doubled A (v ++ u) (A.eval x u) := by
  obtain ⟨p, q, hpq, hp, hq⟩ := hx
  exact ⟨p, q, hpq, by rw [A.eval_append, hp], by rw [A.eval_append, hq]⟩

lemma Doubled.mem_image (hx : Doubled A v x) : x ∈ A.image univ v := by
  obtain ⟨p, _, _, hp, _⟩ := hx
  exact A.mem_image.mpr ⟨p, mem_univ _, hp⟩

lemma NoTriple.no_third (h : NoTriple A T) (hx : Doubled A v x)
    {t : ℕ} (ht : v.length + t ≤ T) {y : Q} (hy : y ∈ A.image univ v) :
    ¬ A.AreMergedWithin t x y := by
  rintro ⟨hne, w, hw, he⟩
  obtain ⟨p, q, hpq, hp, hq⟩ := hx
  obtain ⟨z, _, hz⟩ := A.mem_image.mp hy
  have hsub : insert z {p, q} ⊆ univ.filter (fun a => A.eval a (v ++ w) = A.eval y w) := by
    intro a ha
    simp only [mem_insert, mem_singleton] at ha
    rcases ha with rfl | rfl | rfl <;> simp [A.eval_append, hz, hp, hq, he]
  have hz' : z ∉ ({p, q} : Finset Q) := by
    simp only [mem_insert, mem_singleton]
    rintro (rfl | rfl) <;> apply hne
    · exact hp.symm.trans hz
    · exact hq.symm.trans hz
  have hc := (card_le_card hsub).trans (h (v ++ w) (by rw [List.length_append]; omega) _)
  rw [card_insert_of_notMem hz', card_pair hpq] at hc
  omega

lemma exists_doubled [Nonempty Q] (hsync : A.IsSynchronizing) (hn : 3 ≤ Fintype.card Q)
    {L : ℕ} (hL : 1 ≤ L)
    (hc : #(A.image univ v) + A.maxCorankAtLength L = Fintype.card Q) :
    ∃ x, Doubled A v x := by
  have hpos : 0 < A.maxCorankAtLength L := by
    obtain ⟨a, p, q, hpq, he⟩ := A.exists_letter_merging_pair hsync (by omega)
    by_contra! hzero
    have hle := A.corank_le_maxCorankAtLength (w := [a]) hL
    have hcard := card_le_univ (A.image univ [a])
    have hEq : #(A.image univ [a]) = #(univ : Finset Q) := by rw [card_univ]; omega
    exact hpq (card_image_iff.mp hEq (mem_univ _) (mem_univ _) he)
  have hlt : #(A.image univ v) < #(univ : Finset Q) := by rw [card_univ]; omega
  obtain ⟨p, _, q, _, hpq, he⟩ := exists_ne_map_eq_of_card_image_lt hlt
  exact ⟨_, p, q, hpq, he, rfl⟩

end TruthMines.Core.Automata.SubsetReset
