import TruthMines.SubcubicSynchronization.Neighbors

/-!
# Counting pairs near the first possible compression

Suppose no word of length at most `l+t` compresses `S`. After *any* word
of length `l`, count the pairs of the new image that can merge by time
`t+h`. At each earlier cut they must have distinct antecedents in a moving
interval of merge times of width `h`. Summing the interval counts telescopes.
-/

open Finset TruthMines.CernyCubicResetBound

namespace TruthMines.SubcubicSynchronization

variable {Q α : Type*} [Fintype Q] [DecidableEq Q] {A : Automaton Q α}

/-- Ordered distinct pairs in an image with a merger by a given time. -/
noncomputable def pairs (A : Automaton Q α) (S : Finset Q) (t : ℕ) : Finset (Q × Q) :=
  (S ×ˢ S).filter fun z => z.2 ∈ A.mergeNeighbors t z.1

lemma mem_pairs {S : Finset Q} {t : ℕ} {p q : Q} :
    (p,q) ∈ pairs A S t ↔ (p ∈ S ∧ q ∈ S) ∧ q ∈ A.mergeNeighbors t p := by
  simp only [pairs,mem_filter,mem_product]

lemma pairs_mono {S : Finset Q} {a b : ℕ} (h : a ≤ b) :
    pairs A S a ⊆ pairs A S b := by
  rintro ⟨p,q⟩ hmem
  obtain ⟨hpq,hm⟩ := mem_pairs.mp hmem
  exact mem_pairs.mpr ⟨hpq,A.mergeNeighbors_mono h _ hm⟩

/-- Each pair of the image is accounted for by a pair of the original set.
No injectivity hypothesis is needed. -/
lemma pairs_pull {S : Finset Q} {t b : ℕ} {u : List α} (ht : t + u.length ≤ b) :
    #(pairs A (A.image S u) t) ≤ #(pairs A S b) := by
  let f (z : Q × Q) := (A.eval z.1 u,A.eval z.2 u)
  refine le_trans (b := #((pairs A S b).image f)) (card_le_card ?_) card_image_le
  rintro ⟨x,y⟩ h
  obtain ⟨⟨hx,hy⟩,hxy⟩ := mem_pairs.mp h
  obtain ⟨p,hp,rfl⟩ := A.mem_image.mp hx
  obtain ⟨q,hq,rfl⟩ := A.mem_image.mp hy
  exact mem_image.mpr ⟨(p,q),mem_pairs.mpr ⟨⟨hp,hq⟩,pull rfl ht hxy⟩,rfl⟩

private lemma interval_card {S : Finset Q} {t : ℕ} (h : A.IsMergeIndependent t S) (d : ℕ) :
    #(pairs A S (t+d)) + #(pairs A univ t) ≤ #(pairs A univ (t+d)) := by
  have hd : Disjoint (pairs A S (t+d)) (pairs A univ t) := by
    refine disjoint_left.mpr ?_
    rintro ⟨p,q⟩ hx hy
    obtain ⟨⟨hp,hq⟩,_⟩ := mem_pairs.mp hx
    exact h p hp q hq (mem_pairs.mp hy).2
  rw [← card_union_of_disjoint hd]
  refine card_le_card (union_subset ?_ (pairs_mono (Nat.le_add_right _ _)))
  rintro ⟨p,q⟩ hpq
  exact mem_pairs.mpr ⟨⟨mem_univ _,mem_univ _⟩,(mem_pairs.mp hpq).2⟩

/-- The area under a window of width `d` in the ordered edge count. -/
noncomputable def area (A : Automaton Q α) (d t : ℕ) : ℕ :=
  ∑ i ∈ range d, #(pairs A univ (t+i))

private lemma area_step (A : Automaton Q α) (d t : ℕ) :
    area A d t + #(pairs A univ (t+d)) = area A d (t+1) + #(pairs A univ t) := by
  let f := fun i => #(pairs A univ (t+i))
  have he : ∑ i ∈ range (d+1), f i = (∑ i ∈ range d, f (i+1)) + f 0 :=
    sum_range_succ' f d
  rw [sum_range_succ] at he
  simpa only [area,f,add_zero,add_assoc,Nat.add_comm 1] using he

/-- The number of pairs near the deadline times the number of cuts
is at most the increase in the area. -/
theorem arrival_area (w : List α) {S : Finset Q} {t : ℕ}
    (h : A.IsMergeIndependent (t+w.length) S) (d : ℕ) :
    (w.length+1) * #(pairs A (A.image S w) (t+d)) + area A d t ≤ area A d (t+w.length+1) := by
  induction w generalizing S with
  | nil =>
    simp only [List.length_nil,add_zero,A.image_nil] at *
    have := interval_card h d
    have := area_step A d t
    omega
  | cons a w ih =>
    rw [List.length_cons] at h ⊢
    rw [show a :: w = [a] ++ w from rfl, A.image_append]
    have hi := (independent_image h [a] (by simp [add_assoc] : t+w.length+[a].length ≤
      t+(w.length+1))).2
    have hrec := ih hi
    have hp : #(pairs A (A.image (A.image S [a]) w) (t+d)) ≤
        #(pairs A S (t+(w.length+1)+d)) := by
      rw [← A.image_append]
      exact pairs_pull (by simp only [List.length_append,List.length_singleton]; omega)
    have := area_step A d (t+(w.length+1))
    have := interval_card h d
    rw [Nat.succ_mul (w.length+1)]
    simp only [show t + (w.length+1) = t + w.length + 1 by omega] at *
    omega

/-- A prefix whose length is a fixed fraction of `n²` leaves only a
bounded number of candidates for a merger at the next possible time. -/
theorem arrival_bound (w : List α) {S : Finset Q} {t : ℕ}
    (h : A.IsMergeIndependent (t+w.length) S) (d : ℕ) :
    (w.length+1) * #(pairs A (A.image S w) (t+d)) ≤ d * Fintype.card Q ^ 2 := by
  have hu (b : ℕ) : area A d b ≤ d * Fintype.card Q ^ 2 := by
    unfold area
    refine le_trans (sum_le_card_nsmul _ _ (Fintype.card Q ^ 2) ?_) (by simp)
    intro i _
    simpa only [Fintype.card_prod,sq] using card_le_univ (pairs A univ (b+i))
  exact (Nat.le_add_right _ _).trans ((arrival_area w h d).trans (hu _))

end TruthMines.SubcubicSynchronization
