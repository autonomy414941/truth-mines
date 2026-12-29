module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import TruthMines.Core.Combinatorics.FiniteRelationCounting

/-!
# A packing bound for sets of small internal degree

A family of low-degree sets with many edges between every two distinct members has
bounded size, independently of the size of the ground set. Find a high-degree
vertex in many members, restrict to the members containing it, and delete its
neighborhood. This deletes few points of each retained member and a fixed fraction
of the original ground set. We use this to bound the number of different behaviors
of short images.
-/

@[expose] public section

open Finset
open scoped Classical

open TruthMines.Core.Combinatorics.FiniteRelationCounting

namespace TruthMines.Core.Combinatorics.FiniteRelationPacking

variable {Q I : Type*} [Fintype Q] [DecidableEq Q] {E : Q → Q → Prop}
  {b e : ℕ} {V X Y : Finset Q}

private noncomputable def high (E : Q → Q → Prop) (V : Finset Q) (b : ℕ) : Finset Q :=
  V.filter fun x => Fintype.card Q < b * #(bipartiteAbove E V x)

private lemma high_incidence (hn : 0 < Fintype.card Q)
    (herr : 2 * b ^ 2 * e ≤ Fintype.card Q)
    (hX : #(X \ V) ≤ b * e) (hY : #(Y \ V) ≤ b * e)
    (hsep : 4 * Fintype.card Q ^ 2 ≤ b * #(Rel.interedges E X Y)) :
    Fintype.card Q ≤ b * #(high E V b ∩ X) := by
  let n := Fintype.card Q
  let U := high E V b
  have hcut := count_cut E X Y (X ∩ V) V
  have heq : X \ (X ∩ V) = X \ V := by ext; simp
  rw [heq] at hcut
  have h₁ := (Rel.card_interedges_le_mul E (X \ V) Y).trans (Nat.mul_le_mul hX (card_le_univ Y))
  have h₂ := (Rel.card_interedges_le_mul E X (Y \ V)).trans (Nat.mul_le_mul (card_le_univ X) hY)
  have hlo : b * #(Rel.interedges E (X ∩ V) V) ≤ n ^ 2 + b * #(U ∩ X) * n := by
    rw [count_rows, mul_sum]
    have hrow : ∀ x ∈ X ∩ V, b * #(bipartiteAbove E V x) ≤
        n + (if x ∈ U then b * n else 0) := by
      intro x hx
      by_cases h : x ∈ U
      · rw [ite_eq_left h]
        exact le_trans (Nat.mul_le_mul_left b (card_le_univ _)) (Nat.le_add_left _ _)
      · have hv := (mem_inter.mp hx).2
        simp [U, high, hv] at h
        exact h.trans (Nat.le_add_right _ _)
    refine (sum_le_sum hrow).trans ?_
    rw [sum_add_distrib, sum_const, Nat.nsmul_eq_mul, sum_ite_mem _ U (fun _ => b * n),
      sum_const, Nat.nsmul_eq_mul]
    have hsub : X ∩ V ∩ U ⊆ U ∩ X := by
      intro x hx
      exact mem_inter.mpr ⟨(mem_inter.mp hx).2, (mem_inter.mp (mem_inter.mp hx).1).1⟩
    rw [pow_two, show b * #(U ∩ X) * n = #(U ∩ X) * (b * n) by ac_rfl]
    exact Nat.add_le_add (Nat.mul_le_mul_right _ (card_le_univ _))
      (Nat.mul_le_mul_right _ (card_le_card hsub))
  have hh := Nat.mul_le_mul_left b (hcut.trans
    (Nat.add_le_add (Nat.add_le_add_left h₁ _) h₂))
  apply Nat.le_of_mul_le_mul_right _ hn
  dsimp [n, U] at *
  linarith [Nat.mul_le_mul_right (Fintype.card Q) herr, Nat.zero_le (Fintype.card Q ^ 2)]

private lemma frequent_vertex {S : Finset I} {U : Finset Q} {X : I → Finset Q}
    (hn : 0 < Fintype.card Q) (hs : S.Nonempty)
    (h : ∀ i ∈ S, Fintype.card Q ≤ b * #(U ∩ X i)) :
    ∃ x ∈ U, S.card ≤ b * #(S.filter fun i => x ∈ X i) := by
  obtain ⟨i, hi⟩ := hs
  have hu : U.Nonempty := by
    by_contra he
    rw [not_nonempty_iff_eq_empty] at he
    have := h i hi
    simp [he, hn.ne'] at this
  have hswap : ∑ i ∈ S, #(U ∩ X i) = ∑ x ∈ U, #(S.filter fun i => x ∈ X i) := by
    simp only [card_filter]
    rw [sum_comm]
    apply sum_congr rfl
    intro j _
    rw [← card_filter]
    congr 1
  apply exists_le_of_sum_le hu (f := fun _ => S.card)
    (g := fun x => b * #(S.filter fun i => x ∈ X i))
  have hsum := sum_le_sum h
  rw [sum_const, Nat.nsmul_eq_mul, ← mul_sum, hswap] at hsum
  rw [sum_const, Nat.nsmul_eq_mul, mul_comm, ← mul_sum]
  exact (Nat.mul_le_mul_left _ (card_le_univ U)).trans hsum

private lemma packing_step {S : Finset I} {X : I → Finset Q}
    (hn : 0 < Fintype.card Q) (herr : 2 * b ^ 2 * e ≤ Fintype.card Q)
    (hs : 1 < S.card) (hV : ∀ i ∈ S, #(X i \ V) ≤ b * e)
    (hsep : ∀ i ∈ S, ∀ j ∈ S, i ≠ j →
      4 * Fintype.card Q ^ 2 ≤ b * #(Rel.interedges E (X i) (X j))) :
    ∃ x, Fintype.card Q < b * #(bipartiteAbove E V x) ∧
      S.card ≤ b * #(S.filter fun i => x ∈ X i) := by
  obtain ⟨j, hj, k, hk, hjk⟩ := one_lt_card.mp hs
  have h : ∀ i ∈ S, Fintype.card Q ≤ b * #(high E V b ∩ X i) := by
    intro i hi
    by_cases he : i = j
    · subst i
      exact high_incidence hn herr (hV j hj) (hV k hk) (hsep j hj k hk hjk)
    · exact high_incidence hn herr (hV i hi) (hV j hj) (hsep i hi j hj he)
  obtain ⟨x, hx, hfreq⟩ := frequent_vertex hn ⟨j, hj⟩ h
  exact ⟨x, (mem_filter.mp hx).2, hfreq⟩

private lemma packing_aux {X : I → Finset Q}
    (hn : 0 < Fintype.card Q) (hb : 0 < b) (herr : 2 * b ^ 2 * e ≤ Fintype.card Q)
    (l : ℕ) (hl : l ≤ b) (S : Finset I) (V : Finset Q)
    (hsize : b * V.card ≤ l * Fintype.card Q)
    (hV : ∀ i ∈ S, #(X i \ V) ≤ (b - l) * e)
    (hd : ∀ i ∈ S, ∀ x ∈ X i, #(bipartiteAbove E (X i) x) ≤ e)
    (hsep : ∀ i ∈ S, ∀ j ∈ S, i ≠ j →
      4 * Fintype.card Q ^ 2 ≤ b * #(Rel.interedges E (X i) (X j))) :
    S.card ≤ b ^ l := by
  by_cases hs : S.card ≤ 1
  · exact hs.trans (Nat.pow_pos hb)
  obtain ⟨x, hx, hfreq⟩ := packing_step hn herr (lt_of_not_ge hs)
    (fun i hi => (hV i hi).trans (Nat.mul_le_mul_right _ (Nat.sub_le _ _))) hsep
  let N := bipartiteAbove E V x
  have hNV : N ⊆ V := filter_subset _ _
  have hnV := card_sdiff_add_card_eq_card hNV
  have hh := congrArg (b * ·) hnV
  rw [mul_add] at hh
  change Fintype.card Q < b * N.card at hx
  cases l with
  | zero => rw [zero_mul] at hsize; omega
  | succ k =>
    rw [Nat.succ_mul] at hsize
    let S' := S.filter fun i => x ∈ X i
    have hsub : S' ⊆ S := filter_subset _ _
    have hV' (i : I) (hi : i ∈ S') : #(X i \ (V \ N)) ≤ (b - k) * e := by
      have hxi := (mem_filter.mp hi).2
      have hcut : X i \ (V \ N) ⊆ X i \ V ∪ bipartiteAbove E (X i) x := by
        intro y hy
        simp only [N, mem_sdiff, mem_bipartiteAbove, mem_union] at hy ⊢
        tauto
      have hcnt := (card_le_card hcut).trans ((card_union_le _ _).trans
        (Nat.add_le_add (hV i (hsub hi)) (hd i (hsub hi) x hxi)))
      rwa [show b - k = b - (k + 1) + 1 by omega, Nat.succ_mul]
    have hrec := packing_aux hn hb herr k (by omega) S' (V \ N) (by omega) hV'
      (fun i hi => hd i (hsub hi))
      (fun i hi j hj => hsep i (hsub hi) j (hsub hj))
    rw [pow_succ']
    exact hfreq.trans (Nat.mul_le_mul_left _ hrec)
termination_by l

/-- At most `b^b` sets of internal degree at most `e` can have pairwise
cross counts at least `4n²/b`, when `2b²e ≤ n`. -/
lemma packing_bound {X : I → Finset Q}
    (hn : 0 < Fintype.card Q) (hb : 0 < b) (herr : 2 * b ^ 2 * e ≤ Fintype.card Q)
    (S : Finset I)
    (hd : ∀ i ∈ S, ∀ x ∈ X i, #(bipartiteAbove E (X i) x) ≤ e)
    (hsep : ∀ i ∈ S, ∀ j ∈ S, i ≠ j →
      4 * Fintype.card Q ^ 2 ≤ b * #(Rel.interedges E (X i) (X j))) :
    S.card ≤ b ^ b :=
  packing_aux hn hb herr b le_rfl S univ (by rw [card_univ])
    (by intro i _; simp) hd hsep

section Representatives

variable {ι : Type*}

/-- A uniform bound on pairwise separated finite subfamilies gives a
finite representative cover for the original reflexive symmetric relation. -/
lemma exists_representatives (P : ι → Prop) (B : ι → ι → Prop) {K : ℕ}
    (hrefl : ∀ i, P i → B i i)
    (hsymm : ∀ i j, P i → P j → B i j → B j i)
    (hbound : ∀ S : Finset ι, (∀ i ∈ S, P i) →
      (∀ i ∈ S, ∀ j ∈ S, i ≠ j → ¬ B i j) → S.card ≤ K) :
    ∃ S : Finset ι, S.card ≤ K ∧ (∀ i ∈ S, P i) ∧ ∀ i, P i → ∃ j ∈ S, B i j := by
  by_contra hn
  have grow (k : ℕ) : ∃ S : Finset ι, S.card = k ∧ (∀ i ∈ S, P i) ∧
      ∀ i ∈ S, ∀ j ∈ S, i ≠ j → ¬ B i j := by
    induction k with
    | zero => exact ⟨∅, by simp⟩
    | succ k ih =>
      obtain ⟨S, hsize, hs, hsep⟩ := ih
      have hbad : ¬ ∀ i, P i → ∃ j ∈ S, B i j :=
        fun h => hn ⟨S, hbound S hs hsep, hs, h⟩
      push Not at hbad
      obtain ⟨i, hi, hnone⟩ := hbad
      have hiS : i ∉ S := fun h => hnone i h (hrefl i hi)
      refine ⟨insert i S, by rw [card_insert_of_notMem hiS, hsize], ?_, ?_⟩
      · intro j hj
        rcases mem_insert.mp hj with rfl | hj
        · exact hi
        · exact hs _ hj
      · intro j hj l hl hjl
        rcases mem_insert.mp hj with rfl | hjS <;> rcases mem_insert.mp hl with rfl | hlS
        · exact False.elim (hjl rfl)
        · exact hnone _ hlS
        · exact fun h => hnone _ hjS (hsymm _ _ (hs _ hjS) hi h)
        · exact hsep _ hjS _ hlS hjl
  obtain ⟨S, hc, hp, hs⟩ := grow (K+1)
  have := hbound S hp hs
  omega

end Representatives

end TruthMines.Core.Combinatorics.FiniteRelationPacking
