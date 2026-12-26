module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Combinatorics.Pigeonhole
public import Mathlib.Combinatorics.SetFamily.Shatter
public import Mathlib.Data.Fintype.CardEmbedding
public import Mathlib.Data.Nat.Choose.Bounds

/-!
# Many sets with the same selected element

Choose an element of each nonempty subset of a sufficiently large alphabet.
For some single choice i, the sets that select i realize every trace on a
large set avoiding i. It suffices to count graphs of functions on m+2 points.
-/

@[expose] public section

namespace TruthMines.Results.ExtremalEmbedding

open Finset Function

private theorem large_trace {B : Type} [Fintype B] [DecidableEq B] {m : ℕ}
    (hb : 0 < Fintype.card B) (F : Finset (Finset B))
    (h : (m + 1) * Fintype.card B ^ m < F.card) :
    ∃ J, m ≤ J.card ∧ F.Shatters J := by
  by_contra! hn
  have hd : F.vcDim ≤ m :=
    Finset.sup_le fun s hs => le_of_not_ge fun h' => hn s h' (mem_shatterer.mp hs)
  apply h.not_ge
  refine (card_le_card_shatterer F).trans (card_shatterer_le_sum_vcDim.trans ?_)
  have bound (j) (hj : j ∈ Iic F.vcDim) :
      (Fintype.card B).choose j ≤ Fintype.card B ^ m :=
    (Nat.choose_le_pow _ _).trans (Nat.pow_le_pow_right hb ((mem_Iic.mp hj).trans hd))
  refine (sum_le_card_nsmul _ _ _ bound).trans ?_
  rw [Nat.card_Iic, smul_eq_mul]
  exact Nat.mul_le_mul_right _ (Nat.succ_le_succ hd)

private def graph {a b : ℕ} (f : Fin a → Fin b) : Finset (Fin a × Fin b) :=
  univ.image fun i => (i, f i)

private theorem graph_injective (a b : ℕ) : Injective (graph (a := a) (b := b)) := by
  intro f g h
  funext i
  have hm : (i, f i) ∈ graph f := mem_image.mpr ⟨i, mem_univ _, rfl⟩
  rw [h] at hm
  obtain ⟨j, _, he⟩ := mem_image.mp hm
  obtain ⟨rfl, e⟩ := Prod.mk.inj he
  exact e.symm

private theorem enough (m N : ℕ) (h : (m + 2) * (m + 1) * (m + 2) ^ m < N) :
    let B := Fin (m + 2) × Fin N
    Fintype.card B * ((m + 1) * Fintype.card B ^ m) <
      Fintype.card (Fin (m + 2) → Fin N) := by
  have hp : 0 < N := by omega
  simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_fun]
  calc
    _ = (m + 2) * (m + 1) * (m + 2) ^ m * N ^ (m + 1) := by
      rw [mul_pow, pow_succ]
      ac_rfl
    _ < N * N ^ (m + 1) := Nat.mul_lt_mul_of_pos_right h (Nat.pow_pos hp)
    _ = _ := (pow_succ' N (m + 1)).symm

/-- R can encode any additional requirement on a set and its selected element. -/
theorem exists_alphabet (m : ℕ) :
    ∃ (B : Type) (_ : Fintype B) (_ : DecidableEq B),
      ∀ R : Finset B → B → Prop, (∀ s, s.Nonempty → ∃ i ∈ s, R s i) →
        ∃ (i : B) (F : Finset (Finset B)) (J : Finset B),
          m ≤ J.card ∧ F.Shatters J ∧ i ∉ J ∧ ∀ s ∈ F, i ∈ s ∧ R s i := by
  let N := (m + 2) * (m + 1) * (m + 2) ^ m + 1
  let B := Fin (m + 2) × Fin N
  refine ⟨B, inferInstance, inferInstance, fun R hR => ?_⟩
  have h (f : Fin (m + 2) → Fin N) : (graph f).Nonempty :=
    ⟨(0, f 0), mem_image.mpr ⟨0, mem_univ _, rfl⟩⟩
  choose choice hm hr using fun f => hR _ (h f)
  obtain ⟨i, hi⟩ := Fintype.exists_lt_card_fiber_of_mul_lt_card choice
    (enough m N (Nat.lt_succ_self _))
  let F := (univ.filter fun f => choice f = i).image graph
  have hc : (m + 1) * Fintype.card B ^ m < F.card := by
    rw [card_image_of_injective _ (graph_injective _ _)]
    exact hi
  have hall (s) (hs : s ∈ F) : i ∈ s ∧ R s i := by
    obtain ⟨f, hf, rfl⟩ := mem_image.mp hs
    rw [← (mem_filter.mp hf).2]
    exact ⟨hm f, hr f⟩
  obtain ⟨J, hJ, hsh⟩ := large_trace (Fintype.card_pos_iff.mpr ⟨i⟩) F hc
  refine ⟨i, F, J, hJ, hsh, fun hij => ?_, hall⟩
  obtain ⟨s, hs, he⟩ := hsh (empty_subset _)
  exact notMem_empty i (he ▸ mem_inter.mpr ⟨hij, (hall s hs).1⟩)

end TruthMines.Results.ExtremalEmbedding
