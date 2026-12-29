module

public import TruthMines.Results.DenseCompression.Growth
public import TruthMines.Core.Combinatorics.FiniteRelationCounting

/-!
# Sparsity in the defect scale

A large independent set can be steered to cover any state, so the global
merge graph has maximum degree at most the defect. On a near-minimum-rank
image we get a much smaller internal degree by steering from the complement
of the high-degree vertices before applying the word giving that image.
-/

@[expose] public section

open Finset TruthMines.Core.Automata TruthMines.Core.Combinatorics.FiniteRelationCounting
open scoped Classical

namespace TruthMines.Results.DenseCompression

variable {Q α : Type*} [Fintype Q] [DecidableEq Q] {A : Automaton Q α}
    {X S : Finset Q} {m t T P K e : ℕ}

lemma small_diff (X : Finset Q) (hs : Fintype.card Q ≤ S.card + m) :
    #(X \ S) ≤ m := by
  have hc := card_sdiff_add_card_eq_card (subset_univ S)
  rw [card_univ] at hc
  exact (card_le_card (sdiff_subset_sdiff (subset_univ X) (Subset.refl S))).trans (by omega)

/-- One endpoint of every edge is outside the independent set. -/
lemma few_internal (hm : S.card + m = Fintype.card Q) (hs : A.IsMergeIndependent t S)
    (hd : ∀ x ∈ X, #(bipartiteAbove (A.AreMergedWithin t) X x) ≤ e) :
    #(Rel.interedges (A.AreMergedWithin t) X X) ≤ 2*m*e := by
  have hz : Rel.interedges (A.AreMergedWithin t) S S = ∅ := by
    apply eq_empty_of_forall_notMem
    rintro ⟨x,y⟩ h
    obtain ⟨hx, hy, he⟩ := Rel.mk_mem_interedges_iff.mp h
    exact hs x hx y hy (A.mem_mergeNeighbors.mpr he)
  have hc := count_cut (A.AreMergedWithin t) X X S S
  have : Std.Symm (A.AreMergedWithin t) := ⟨fun _ _ => A.areMergedWithin_symm⟩
  rw [hz, card_empty, Rel.card_interedges_comm (r := A.AreMergedWithin t) X (X \ S)] at hc
  have h := (count_le_of_degree (X := X \ S) (fun x hx => hd x (mem_sdiff.mp hx).1)).trans
    (Nat.mul_le_mul_right _ (small_diff X hm.ge))
  rw [mul_assoc]
  omega

lemma degree_bound (hsc : A.IsStronglyConnected) (hm : S.card + m = Fintype.card Q)
    (hn : m < Fintype.card Q) (hs : A.IsMergeIndependent T S) (ht : t+m ≤ T) (x : Q) :
    #(bipartiteAbove (A.AreMergedWithin t) univ x) ≤ m := by
  obtain ⟨z, hz⟩ := card_pos.mp (show 0 < S.card by omega)
  obtain ⟨w, hw, hx⟩ := A.steer x S ⟨z, hz, hsc z x⟩
  obtain ⟨he, hi⟩ := A.isMergeIndependent_image_shift (t := t) (w := w) hs (by omega)
  refine le_trans (card_le_card ?_) (small_diff (S := A.image S w) univ (m := m) (by omega))
  intro y hy
  exact mem_sdiff.mpr ⟨mem_univ _, fun h => hi x hx y h
    (A.mem_mergeNeighbors.mpr ((mem_bipartiteAbove _).mp hy).2)⟩

omit [DecidableEq Q] in
/-- At scale `m/K`, only `2Km` vertices can have larger degree. -/
lemma few_high {E : Q → Q → Prop} (hedge : #(Rel.interedges E univ univ) ≤ 2*m*m)
    (hk : 0 < K) :
    ∃ H : Finset Q, H.card ≤ 2*K*m ∧ ∀ x ∉ H, #(bipartiteAbove E univ x) ≤ m/K := by
  let H := univ.filter fun x => m/K < #(bipartiteAbove E univ x)
  refine ⟨H, ?_, by simp [H]⟩
  have h := (count_ge_of_degree (E := E) (Y := univ) (h := m/K+1)
    (subset_univ H) fun x hx => (mem_filter.mp hx).2).trans hedge
  have h₁ : m ≤ K * (m / K + 1) := by
    have := Nat.mod_add_div m K
    have := Nat.mod_lt m hk
    rw [mul_add, mul_one]
    omega
  apply Nat.le_of_mul_le_mul_right _ (Nat.succ_pos (m/K))
  exact h.trans ((Nat.mul_le_mul_left (2*m) h₁).trans (by apply le_of_eq; rw [Nat.succ_eq_add_one]; ring))

private lemma lift_neighbors {w : List α} (z : Q) (hw : w.length + t ≤ T) :
    #(bipartiteAbove (A.AreMergedWithin t) (A.image univ w) (A.eval z w)) ≤
      #(bipartiteAbove (A.AreMergedWithin T) univ z) := by
  refine le_trans (card_le_card ?_) (A.card_image_le _ w)
  intro x hx
  obtain ⟨hx, hne, u, hu, he⟩ := (mem_bipartiteAbove _).mp hx
  obtain ⟨y, hy, rfl⟩ := A.mem_image.mp hx
  exact A.mem_image.mpr ⟨y, (mem_bipartiteAbove _).mpr ⟨hy, fun h => hne (by rw [h]),
    w ++ u, by rw [List.length_append]; omega, by simpa using he⟩, rfl⟩

/-- A short prefix puts a low-degree preimage over any chosen point of
the image of `w`. Only the points lost to that prefix can escape lifting. -/
lemma stable_degree (hsc : A.IsStronglyConnected)
    (hedge : #(Rel.interedges (A.AreMergedWithin T) univ univ) ≤ 2*m*m)
    (hk : 0 < K) (hn : 2*K*m < Fintype.card Q) (hp : 2*K*m ≤ P)
    {w : List α} (hw : w.length + P + t ≤ T)
    (hloss : ∀ u : List α, u.length ≤ P →
      #(A.image univ w) ≤ #(A.image univ (u ++ w)) + m/K) :
    ∀ x ∈ A.image univ w,
      #(bipartiteAbove (A.AreMergedWithin t) (A.image univ w) x) ≤ 2*(m/K) := by
  obtain ⟨H, hh, hd⟩ := few_high hedge hk
  let B := univ \ H
  have hb : B.card + H.card = Fintype.card Q := by
    simpa [B] using card_sdiff_add_card_eq_card (subset_univ H)
  obtain ⟨z, hz⟩ := card_pos.mp (show 0 < B.card by omega)
  intro x hx
  obtain ⟨y, _, rfl⟩ := A.mem_image.mp hx
  obtain ⟨u, hu, hy⟩ := A.steer y B ⟨z, hz, hsc z y⟩
  obtain ⟨a, ha, rfl⟩ := A.mem_image.mp hy
  let Y := A.image univ (u ++ w)
  let N := bipartiteAbove (A.AreMergedWithin t) (A.image univ w) (A.eval (A.eval a u) w)
  have h₁ : #(N ∩ Y) ≤ m/K := by
    have hl := lift_neighbors (A := A) (T := T) (t := t) (w := u ++ w) a
      (by rw [List.length_append]; omega)
    rw [A.eval_append] at hl
    refine le_trans (card_le_card ?_) (hl.trans (hd a (mem_sdiff.mp ha).2))
    intro b hb'
    obtain ⟨h, h'⟩ := mem_inter.mp hb'
    exact (mem_bipartiteAbove _).mpr ⟨h', ((mem_bipartiteAbove _).mp h).2⟩
  have h₂ : #(N \ Y) ≤ m/K := by
    have hsub : N ⊆ A.image univ w := fun _ h => ((mem_bipartiteAbove _).mp h).1
    have hc := card_sdiff_add_card_eq_card (A.image_univ_append_subset u w)
    have := hloss u (by omega)
    refine (card_le_card (sdiff_subset_sdiff hsub (Subset.refl Y))).trans ?_
    unfold Y
    omega
  change N.card ≤ _
  have := card_sdiff_add_card_inter N Y
  omega

end TruthMines.Results.DenseCompression
