module

public import TruthMines.Combinatorics.OddCycleBlowups.Statement
import TruthMines.Combinatorics.OddCycleBlowups.Proof.ColoringSweep

/-!
# Proofs for Odd Cycles of Cliques in Hedetniemi's Problem
-/

open Finset
open scoped Classical

namespace TruthMines.Combinatorics.OddCycleBlowups

public theorem blowup_bound : Claim.blowup_bound := by
  intro L m k G ho hL hk h
  let J := blowup G m
  let H := exponential J (2 * m + k) h
  let N (i p : ℕ) := ∃ hi : i < L + 1, ∃ hp : p < L + 1, G.Adj ⟨i, hi⟩ ⟨p, hp⟩
  let A (x : Fin (L + 1) × Fin m → Fin (2 * m + k)) (i j : ℕ) : ℕ :=
    if hi : i < L + 1 then if hj : j < m then (x (⟨i, hi⟩, ⟨j, hj⟩)).val else 0 else 0
  have val (x) {i j : ℕ} (hi : i < L + 1) (hj : j < m) :
      A x i j = (x (⟨i, hi⟩, ⟨j, hj⟩)).val := by
    simp only [A, dite_eq_left hi, dite_eq_left hj]
  have R : Rows H.Adj N m k L A := by
    constructor
    · exact fun _ _ he => he.symm
    · intro x i hi j hj
      rw [val x (by omega) hj]
      exact Fin.isLt _
    · intro x y he i hi a b ha hb e
      rw [val x (by omega) ha, val y (by omega) hb] at e
      by_contra hn
      exact he (⟨i, by omega⟩, ⟨a, ha⟩) (⟨i, by omega⟩, ⟨b, hb⟩)
        (.inr ⟨rfl, fun eq => hn (congrArg Fin.val eq)⟩) (Fin.ext e)
    · intro i hi
      obtain ⟨p, hp, hg⟩ := ho i hi
      exact ⟨p, hp, by omega, by omega, hg⟩
    · intro x y he i p hn a ha b hb e
      obtain ⟨hi, hp, hg⟩ := hn
      rw [val x hi ha, val y hp hb] at e
      exact he (⟨i, hi⟩, ⟨a, ha⟩) (⟨p, hp⟩, ⟨b, hb⟩) (.inl hg) (Fin.ext e)
    · intro x hx
      apply h
      refine ⟨SimpleGraph.Coloring.mk x ?_⟩
      rintro ⟨⟨i, hi⟩, ⟨a, ha⟩⟩ ⟨⟨p, hp⟩, ⟨b, hb⟩⟩ he eq
      have e : A x i a = A x p b := by rw [val x hi ha, val x hp hb, eq]
      rcases he with hg | ⟨he, hn⟩
      · exact (hx i hi).2 p ⟨hi, hp, hg⟩ a ha b hb e
      · have : i = p := congrArg Fin.val he
        subst p
        exact hn (Fin.ext ((hx i hi).1 a b ha hb e))
  obtain ⟨c, hc, hne⟩ := start R hL hk
  refine ⟨SimpleGraph.Coloring.mk (fun x => ⟨c x, hc x trivial⟩) ?_⟩
  intro x y he e
  exact hne x y trivial trivial he (congrArg Fin.val e)

private theorem budget {m k : ℕ} (a b c : Finset (Fin (2 * m + k)))
    (hb : #b = m) (hc : #c = m) (hab : Disjoint a b) (hbc : Disjoint b c) :
    #(a \ c) ≤ k := by
  have hh := card_le_univ ((a ∪ c) ∪ b)
  rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨hab, hbc.symm⟩),
    Fintype.card_fin, ← card_sdiff_add_card] at hh
  omega

public theorem obstruction : Claim.obstruction := by
  intro m d k hd hk
  rintro ⟨c⟩
  let S (i : ℕ) := if hi : i < 2 * d + 1 then
    univ.image (fun j : Fin m => c (⟨i, hi⟩, j)) else ∅
  have size {i} (hi : i < 2 * d + 1) : #(S i) = m := by
    simp only [S, dite_eq_left hi]
    rw [card_image_of_injective, card_univ, Fintype.card_fin]
    intro a b e
    by_contra hn
    exact c.valid (v := (⟨i, hi⟩, a)) (w := (⟨i, hi⟩, b)) (.inr ⟨rfl, hn⟩) e
  have sep {i l} (hi : i < 2 * d + 1) (hl : l < 2 * d + 1)
      (he : (oddCycle d).Adj ⟨i, hi⟩ ⟨l, hl⟩) : Disjoint (S i) (S l) := by
    simp only [S, dite_eq_left hi, dite_eq_left hl]
    apply disjoint_left.mpr
    intro t ht ht'
    obtain ⟨a, _, ea⟩ := mem_image.mp ht
    obtain ⟨b, _, eb⟩ := mem_image.mp ht'
    exact c.valid (v := (⟨i, hi⟩, a)) (w := (⟨l, hl⟩, b)) (.inl he) (ea.trans eb.symm)
  have go (i : ℕ) (hi : i ≤ d) : #(S 0 \ S (2 * i)) ≤ i * k := by
    induction i with
    | zero => simp
    | succ i ih =>
      have h := budget (m := m) (k := k) (S (2 * i)) (S (2 * i + 1)) (S (2 * (i + 1)))
        (size (by omega)) (size (by omega)) (sep (by omega) (by omega) (.inl rfl))
        (sep (by omega) (by omega) (.inl (show 2 * i + 1 + 1 = 2 * (i + 1) by omega)))
      have sub : S 0 \ S (2 * (i + 1)) ⊆ (S 0 \ S (2 * i)) ∪ (S (2 * i) \ S (2 * (i + 1))) := by
        intro t ht
        obtain ⟨hx, hy⟩ := mem_sdiff.mp ht
        by_cases ht' : t ∈ S (2 * i)
        · exact mem_union_right _ (mem_sdiff.mpr ⟨ht', hy⟩)
        · exact mem_union_left _ (mem_sdiff.mpr ⟨hx, ht'⟩)
      rw [Nat.succ_mul i k]
      exact (card_le_card sub).trans ((card_union_le _ _).trans
        (Nat.add_le_add (ih (by omega)) h))
  have h := go d le_rfl
  have dis : Disjoint (S 0) (S (2 * d)) :=
    sep (by omega) (by omega) (.inr (.inr (.inl ⟨rfl, rfl, by omega⟩)))
  rw [sdiff_eq_self_of_disjoint dis, size (by omega)] at h
  exact hk.not_ge h

public theorem tardif : Claim.tardif := by
  intro m d k hd hk h
  have e : d * k < m := (Nat.mul_lt_mul_of_pos_right (show d < 2 * d - 1 by omega) hk).trans_le h
  have ho : Ordered (oddCycle d) := fun i _ => ⟨i, le_rfl, .inl rfl⟩
  exact ⟨obstruction hd e, blowup_bound _ ho (by omega) h (obstruction hd e)⟩

end TruthMines.Combinatorics.OddCycleBlowups
