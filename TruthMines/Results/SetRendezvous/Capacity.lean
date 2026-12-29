module

public import TruthMines.Core.Combinatorics.FiniteRelationCounting
public import TruthMines.Results.TripleRendezvous.ReachablePairs

/-!
# Growing a fiber using two merge graphs at once

Fix a word with a fiber of size at least `s`. For each state `y`, move the
fiber there and count *all* the other starting states by their destinations
`z`. If gains of 1, 2 and 3 all fail within their respective budgets, each
off-diagonal entry of this table has capacity at most two. The first unit
requires a pair outside the first merge graph, the second a pair outside
the second graph. Summing the capacities works even though the word used
to reach `y` can be different in every row.
-/

@[expose] public section

open TruthMines.Core.Automata TruthMines.Results.TripleRendezvous Finset
open scoped Classical

open TruthMines.Core.Combinatorics.FiniteRelationCounting

namespace TruthMines.Results.SetRendezvous

variable {Q α : Type*} [Fintype Q] [DecidableEq Q] {A : Automaton Q α}

/-- Ordered pairs still distinct after every word of length at most `t`. -/
def Slow (A : Automaton Q α) (t : ℕ) (x y : Q) : Prop :=
  x ≠ y ∧ ¬ A.AreMergedWithin t x y

lemma slow_bound (hsync : A.IsSynchronizing) (t : ℕ) :
    #(Rel.interedges (Slow A t) univ univ) ≤ Fintype.card Q * (Fintype.card Q - 1) - 2*t := by
  let S := Rel.interedges (Slow A t) univ univ
  rcases eq_empty_or_nonempty S with hs | ⟨⟨x, y⟩, hxy⟩
  · change S.card ≤ _
    simp [hs]
  obtain ⟨hx, hy, hne, hlate⟩ := Rel.mk_mem_interedges_iff.mp hxy
  have hl := reachable_lower hsync hx hy hne hlate
  let E := Rel.interedges (Reachable A univ t) univ univ
  have hd : Disjoint S E := by
    refine disjoint_left.mpr ?_
    rintro ⟨a, b⟩ hs he
    exact (Rel.mk_mem_interedges_iff.mp hs).2.2.2 (Rel.mk_mem_interedges_iff.mp he).2.2.1
  have hsub : S ∪ E ⊆ Rel.interedges (fun a b : Q => a ≠ b) univ univ := by
    rintro ⟨a,b⟩ hab
    refine Rel.mk_mem_interedges_iff.mpr ⟨mem_univ _, mem_univ _, ?_⟩
    rcases mem_union.mp hab with h | h
    · exact (Rel.mk_mem_interedges_iff.mp h).2.2.1
    · exact (Rel.mk_mem_interedges_iff.mp h).2.2.1.1
  have h := card_le_card hsub
  have hrow (a : Q) : bipartiteAbove (fun x y : Q => x ≠ y) univ a = univ.erase a := by
    ext b
    simp [ne_comm]
  rw [card_union_of_disjoint hd, count_rows (fun a b : Q => a ≠ b)] at h
  simp only [hrow, card_erase_of_mem (mem_univ _), card_univ, sum_const, smul_eq_mul] at h
  change 2*t ≤ E.card at hl
  change S.card ≤ _
  omega

lemma merged_all (hsync : A.IsSynchronizing) {t : ℕ}
    (ht : Fintype.card Q * (Fintype.card Q - 1) ≤ 2*t)
    {x y : Q} (hne : x ≠ y) : A.AreMergedWithin t x y := by
  by_contra hl
  have hp : 0 < #(Rel.interedges (Slow A t) univ univ) :=
    card_pos.mpr ⟨(x, y), Rel.mk_mem_interedges_iff.mpr ⟨mem_univ _, mem_univ _, hne, hl⟩⟩
  have := slow_bound hsync t
  omega

/-- Merging two destinations combines the whole of both fibers. -/
lemma combine {w v : List α} {x y : Q} (hne : x ≠ y)
    (he : A.eval x v = A.eval y v) :
    #{q | A.eval q w = x} + #{q | A.eval q w = y} ≤
      #{q | A.eval q (w ++ v) = A.eval x v} := by
  have hd : Disjoint (univ.filter fun q => A.eval q w = x)
      (univ.filter fun q => A.eval q w = y) :=
    disjoint_left.mpr fun _ hx hy => hne ((mem_filter.mp hx).2.symm.trans (mem_filter.mp hy).2)
  rw [← card_union_of_disjoint hd]
  apply card_le_card
  intro q hq
  refine mem_filter.mpr ⟨mem_univ _, ?_⟩
  rw [A.eval_append]
  rcases mem_union.mp hq with h | h
  · rw [(mem_filter.mp h).2]
  · rw [(mem_filter.mp h).2, he]

/-- Count the mass outside the destination `y` after steering a given fiber there. -/
private lemma row_bound (hsync : A.IsSynchronizing)
    {s : ℕ} {t : ℕ → ℕ} {w : List α} {y : Q}
    (h3 : Fintype.card Q * (Fintype.card Q - 1) ≤ 2 * t 3)
    (hy : s ≤ #{q | A.eval q w = y})
    (hfail : ∀ i, 1 ≤ i → i ≤ 3 → ∀ v : List α, v.length ≤ t i →
      ∀ p : Q, #{q | A.eval q (w ++ v) = p} < s+i) :
    Fintype.card Q ≤ s + #(bipartiteAbove (Slow A (t 1)) univ y) +
      #(bipartiteAbove (Slow A (t 2)) univ y) := by
  have hsum : ∑ z, #{q | A.eval q w = z} = Fintype.card Q := by
    simpa using sum_card_fiberwise_eq_card_filter univ univ (fun q => A.eval q w)
  rw [← hsum]
  unfold bipartiteAbove
  have hdiag : (∑ z, if y = z then s else 0) = s := by simp
  rw [card_filter, card_filter, ← hdiag,
    ← sum_add_distrib, ← sum_add_distrib]
  apply sum_le_sum
  intro z _
  by_cases he : y = z
  · subst z
    have h := hfail 1 le_rfl (by decide) [] (Nat.zero_le _) y
    simp [Slow] at h ⊢
    omega
  have hcap (i : ℕ) (hi : 1 ≤ i) (hi' : i ≤ 3) (hm : A.AreMergedWithin (t i) y z) :
      #{q | A.eval q w = z} < i := by
    obtain ⟨_, v, hv, heq⟩ := hm
    have h := (combine (w := w) he heq).trans_lt (hfail i hi hi' v hv _)
    omega
  have hc := hcap 3 (by decide) le_rfl (merged_all hsync h3 he)
  simp only [Slow, he, ne_eq, not_false_eq_true, true_and, ite_false]
  by_cases h₁ : A.AreMergedWithin (t 1) y z
  · have := hcap 1 le_rfl (by decide) h₁
    omega
  by_cases h₂ : A.AreMergedWithin (t 2) y z
  · have := hcap 2 (by decide) (by decide) h₂
    simp [h₁, h₂]
    omega
  simp [h₁, h₂]
  omega

/-- If the two graphs leave too little room for all rows, a word can gain
`i` units of mass at the price of steering and then spending `t i` letters. -/
lemma grow (hsync : A.IsSynchronizing) (hsc : A.IsStronglyConnected)
    {s : ℕ} {t : ℕ → ℕ} {w : List α} {x : Q}
    (hx : s ≤ #{q | A.eval q w = x})
    (h3 : Fintype.card Q * (Fintype.card Q - 1) ≤ 2 * t 3)
    (hroom : let n := Fintype.card Q
             n*s + (n*(n-1) - 2*t 1) + (n*(n-1) - 2*t 2) < n*n) :
    ∃ (i : ℕ) (u : List α) (p : Q), 1 ≤ i ∧ i ≤ 3 ∧
      u.length ≤ Fintype.card Q - 1 + t i ∧ s+i ≤ #{q | A.eval q (w ++ u) = p} := by
  by_contra! hfail
  have hrow (y : Q) :
      Fintype.card Q ≤ s + #(bipartiteAbove (Slow A (t 1)) univ y) +
        #(bipartiteAbove (Slow A (t 2)) univ y) := by
    obtain ⟨u, hu, he⟩ := A.exists_word_le_pred_card hsc x y
    apply row_bound (w := w ++ u) hsync h3
    · refine hx.trans (card_le_card ?_)
      intro q hq
      refine mem_filter.mpr ⟨mem_univ _, ?_⟩
      rw [A.eval_append, (mem_filter.mp hq).2, he]
    · intro i hi hi' v hv p
      rw [List.append_assoc]
      exact hfail i (u ++ v) p hi hi' (by rw [List.length_append]; omega)
  have hc := sum_le_sum (s := univ) (fun y _ => hrow y)
  rw [sum_add_distrib, sum_add_distrib, ← count_rows, ← count_rows] at hc
  simp only [sum_const, card_univ, smul_eq_mul] at hc
  exact hroom.not_ge (hc.trans (Nat.add_le_add (Nat.add_le_add_left (slow_bound hsync (t 1)) _)
    (slow_bound hsync (t 2))))

end TruthMines.Results.SetRendezvous
