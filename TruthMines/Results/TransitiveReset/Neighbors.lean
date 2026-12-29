module

public import TruthMines.Core.Automata.PermutationWords.Letters
public import TruthMines.Results.TransitiveReset.LetterCosts

/-!
# Counting pairs within a budget of singular letters

With no length limit the rows of this relation all have equal
size. Until they are full, each additional singular letter increases
their common size. A separate count of suffixes then imposes the
length limit too.
-/

@[expose] public section

open Finset TruthMines.Core.Automata TruthMines.Core.Automata.PermutationWords

namespace TruthMines.Results.TransitiveReset

variable {Q α : Type*} [Fintype Q] [DecidableEq Q] {A : Automaton Q α}
    {s t : ℕ} {x y : Q}

noncomputable def row (A : Automaton Q α) (s : ℕ) (x : Q) : Finset Q := by
  classical
  exact univ.filter (fun y => ∃ w, price A w ≤ s ∧ A.eval x w = A.eval y w)

omit [DecidableEq Q] in
lemma mem_row : y ∈ row A s x ↔ ∃ w, price A w ≤ s ∧ A.eval x w = A.eval y w := by
  classical
  simp [row]

omit [DecidableEq Q] in
lemma row_mono (h : s ≤ t) (x : Q) : row A s x ⊆ row A t x := by
  intro y hy
  obtain ⟨w,hw,he⟩ := mem_row.mp hy
  exact mem_row.mpr ⟨w,hw.trans h,he⟩

lemma Transitive.le (h : Transitive A) (s : ℕ) (x y : Q) :
    #(row A s x) ≤ #(row A s y) := by
  obtain ⟨w,hw⟩ := h y x
  have hh : row A s x ⊆ (forward A).image (row A s y) w := by
    intro z hz
    obtain ⟨u,hu,he⟩ := mem_row.mp hz
    obtain ⟨v,hv⟩ := Finite.surjective_of_injective (forward_perm A w) z
    refine (forward A).mem_image.mpr ⟨v,mem_row.mpr
      ⟨w.map Subtype.val ++ u,by rwa [price_append,free,zero_add],?_⟩,hv⟩
    change (forward A).eval v w = z at hv
    rwa [Automaton.eval_append,Automaton.eval_append,forward_eval,forward_eval,hw,hv]
  exact (card_le_card hh).trans ((forward A).card_image_le ..)

omit [DecidableEq Q] in
private lemma full (hs : A.IsSynchronizing)
    (h : ∀ x, row A (s+1) x ⊆ row A s x) (x : Q) :
    row A s x = univ := by
  obtain ⟨w,y,hw⟩ := hs
  have pull (u : List α) (z v : Q) (he : A.eval z u = A.eval v u) :
      v ∈ row A s z := by
    induction u generalizing z v with
    | nil => exact mem_row.mpr ⟨[],Nat.zero_le _,he⟩
    | cons a u ih =>
      obtain ⟨t,ht,he⟩ := mem_row.mp (ih (A.step z a) (A.step v a) he)
      exact h z (mem_row.mpr ⟨a::t,(price_cons ..).trans (Nat.add_le_add_right ht _),he⟩)
  exact eq_univ_of_forall (fun v => pull w x v ((hw x).trans (hw v).symm))

lemma Transitive.degree (h : Transitive A) (hs : A.IsSynchronizing) (x : Q)
    (hs' : s+1 ≤ Fintype.card Q) : s+1 ≤ #(row A s x) := by
  induction s with
  | zero =>
    exact card_pos.mpr ⟨x,mem_row.mpr ⟨[],le_rfl,rfl⟩⟩
  | succ s ih =>
    by_contra! hle
    have hu (z : Q) : row A (s+1) z ⊆ row A s z :=
      (eq_of_subset_of_card_le (row_mono (Nat.le_succ s) z)
        ((Transitive.le h _ z x).trans ((Nat.le_of_lt_succ hle).trans
          ((ih (by omega)).trans (Transitive.le h _ x z))))).ge
    have he := full hs hu x
    have hz := card_le_card (row_mono (A := A) (Nat.le_succ s) x)
    rw [he,card_univ] at hz
    exact hle.not_ge (hs'.trans hz)

noncomputable def shortRow (A : Automaton Q α) (s t : ℕ) (x : Q) : Finset Q := by
  classical
  exact univ.filter fun y =>
    ∃ w, w.length ≤ t ∧ price A w ≤ s ∧ A.eval x w = A.eval y w

omit [DecidableEq Q] in
lemma mem_shortRow : y ∈ shortRow A s t x ↔
    ∃ w, w.length ≤ t ∧ price A w ≤ s ∧ A.eval x w = A.eval y w := by
  classical
  simp [shortRow]

lemma shorten (hh : ∀ z, #(shortRow A s (Fintype.card Q*s) z) ≤ s)
    (hy : y ∈ row A s x) : y ∈ shortRow A s (Fintype.card Q*s) x := by
  let L := Fintype.card Q*s
  let R := shortRow A s L
  let P := univ.biUnion (fun z => (R z).image (fun v => (z,v)))
  have hp : #P ≤ L := by
    refine card_biUnion_le.trans ((sum_le_sum
      (fun z (_ : z ∈ univ) => card_image_le.trans (hh z))).trans ?_)
    simp [L]
  let lengths : Set ℕ := {l | ∃ w, w.length = l ∧ price A w ≤ s ∧ A.eval x w = A.eval y w}
  obtain ⟨u,hu,he⟩ := mem_row.mp hy
  obtain ⟨w,hw,hc,h⟩ := Nat.sInf_mem (show lengths.Nonempty from ⟨_,u,rfl,hu,he⟩)
  refine mem_shortRow.mpr ⟨w,?_,hc,h⟩
  change w.length ≤ L
  by_contra! hl
  let f := fun i => (A.eval x (w.take i), A.eval y (w.take i))
  have sp (i j) (hi : i < j) (hj : j ≤ w.length) (e : f i = f j) : False := by
    let v := w.take i ++ w.drop j
    have hv : A.eval x v = A.eval y v := by
      obtain ⟨hx,hy⟩ := Prod.mk.inj e
      unfold v
      rwa [Automaton.eval_append,Automaton.eval_append,hx,hy,← Automaton.eval_append,
        ← Automaton.eval_append,List.take_append_drop]
    have hn := hw.trans_le (Nat.sInf_le (show v.length ∈ lengths from
      ⟨v,rfl,(price_cut A w hi.le).trans hc,hv⟩))
    unfold v at hn
    rw [List.length_append,List.length_take,List.length_drop] at hn
    omega
  let I := Icc (w.length-L) w.length
  have hi : Set.InjOn f (↑I) := by
    intro i hi j hj hij
    rcases lt_trichotomy i j with h|h|h
    · exact (sp i j h (mem_Icc.mp hj).2 hij).elim
    · exact h
    exact (sp j i h (mem_Icc.mp hi).2 hij.symm).elim
  have hsub : I.image f ⊆ P := by
    intro p hp
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨ha,hb⟩ := mem_Icc.mp hi
    refine mem_biUnion.mpr ⟨_,mem_univ _,Finset.mem_image.mpr
      ⟨_,mem_shortRow.mpr ⟨w.drop i,?_,(price_drop ..).trans hc,?_⟩,rfl⟩⟩
    · rw [List.length_drop]; omega
    rwa [← Automaton.eval_append,← Automaton.eval_append,List.take_append_drop]
  have hz := (card_le_card hsub).trans hp
  rw [card_image_of_injOn hi] at hz
  unfold I at hz
  rw [Nat.card_Icc] at hz
  omega

end TruthMines.Results.TransitiveReset
