module

public import TruthMines.Results.PermutationArrays.BlockBound
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

/-!
# Exact range for attaining the parallel insertion bound

Count ordered pairs of rows agreeing in a column. Each of the 2r columns
has q² possible entries. For a fixed row, the other rows that agree with
it anywhere all belong to its block, and each can agree only once.
-/

@[expose] public section

open Function Finset Sum
open scoped Classical

namespace TruthMines.Results.PermutationArrays

variable {E I W : Type*} [Field E] {q r m : ℕ}

namespace ParallelInsertion

variable [Fintype W] (P : ParallelInsertion E I W r)

private noncomputable def frequency (j : Fin r ⊕ Fin r) (a : E) : ℕ :=
  #{x | P.column j x = a}

variable [Fintype E]

private theorem column_lower (j : Fin r ⊕ Fin r) :
    Fintype.card W ^ 2 ≤ Fintype.card E * ∑ x, P.frequency j (P.column j x) := by
  have total : ∑ a, P.frequency j a = Fintype.card W := by
    simpa [frequency] using sum_card_fiberwise_eq_card_filter univ univ (P.column j)
  have pairs : ∑ x, P.frequency j (P.column j x) = ∑ a, (P.frequency j a) ^ 2 := by
    rw [← sum_fiberwise univ (P.column j)]
    apply sum_congr rfl
    intro a _
    calc
      _ = ∑ _x ∈ univ.filter (fun x => P.column j x = a), P.frequency j a := by
        exact sum_congr rfl fun x hx => congrArg (P.frequency j) (mem_filter.mp hx).2
      _ = _ := by rw [sum_const, smul_eq_mul, sq]; rfl
  rw [pairs]
  simpa [total] using sum_mul_sq_le_sq_mul_sq univ (fun _ => (1 : ℕ)) (P.frequency j)

private theorem row_upper (x : W) :
    (∑ j, P.frequency j (P.column j x)) + 1 ≤ Fintype.card E + 2 * r := by
  let hits (y : W) := #{j | P.column j y = P.column j x}
  have pointwise (y : W) :
      hits y + (if y = x then 1 else 0) ≤
        (if P.block y = P.block x then 1 else 0) + (if y = x then 2 * r else 0) := by
    by_cases eq : y = x
    · subst y
      simp [hits, Fintype.card_sum, two_mul, add_comm]
    simp only [ite_eq_right eq, add_zero]
    by_cases same : P.block y = P.block x
    · rw [ite_eq_left same]
      exact card_le_one.mpr fun j hj k hk =>
        P.unique_column eq (mem_filter.mp hj).2 (mem_filter.mp hk).2
    · have diff (j) : P.column j y ≠ P.column j x := fun h => same (P.same_block h)
      simp [hits, same, diff]
  have eq : (∑ j, P.frequency j (P.column j x)) = ∑ y, hits y := by
    simp only [frequency, hits, card_filter]
    rw [sum_comm]
  have le := sum_le_sum (s := univ) (fun y _ => pointwise y)
  rw [sum_add_distrib, sum_add_distrib] at le
  rw [eq]
  have h : (∑ y, hits y) + 1 ≤ (P.rows (P.block x)).card + 2 * r := by
    simpa [rows, sum_boole] using le
  exact h.trans (Nat.add_le_add_right (P.size_le _) _)

include P in
/-- Counting agreements gives a bound for any old alphabet size. -/
theorem agreement_bound (nonempty : 0 < Fintype.card W) :
    2 * r * Fintype.card W + Fintype.card E ≤ Fintype.card E * (Fintype.card E + 2 * r) := by
  have lower := sum_le_sum (s := univ) fun j _ => P.column_lower j
  rw [sum_const, smul_eq_mul, card_univ, Fintype.card_sum, Fintype.card_fin, ← two_mul,
    ← mul_sum, sum_comm] at lower
  have upper := sum_le_sum (s := univ) fun x _ => P.row_upper x
  rw [sum_add_distrib, sum_const, sum_const, smul_eq_mul, smul_eq_mul, mul_one, card_univ] at upper
  apply Nat.le_of_mul_le_mul_left _ nonempty
  calc
    _ = 2 * r * Fintype.card W ^ 2 + Fintype.card E * Fintype.card W := by ring
    _ ≤ _ := Nat.add_le_add_right lower (Fintype.card E * Fintype.card W)
    _ = Fintype.card E * ((∑ x, ∑ j, P.frequency j (P.column j x)) + Fintype.card W) :=
      (mul_add _ _ _).symm
    _ ≤ _ := Nat.mul_le_mul_left _ upper
    _ = _ := by ring

include P in
theorem necessary (hE : Fintype.card E = q ^ 2) (hq : 3 ≤ q)
    (hW : q * (q ^ 2 - 1) ≤ Fintype.card W) : 2 * r ≤ q + 1 := by
  have hsq : 1 < q ^ 2 := by nlinarith
  have nonempty : 0 < Fintype.card W :=
    lt_of_lt_of_le (Nat.mul_pos (by omega) (by omega)) hW
  have bound := P.agreement_bound nonempty
  rw [hE] at bound
  have h := (Nat.add_le_add_right (Nat.mul_le_mul_left (2 * r) hW) _).trans bound
  rw [Nat.mul_sub, mul_one, Nat.mul_sub] at h
  by_contra! large
  have small : q ^ 2 + q < q ^ 3 := by nlinarith
  have le := Nat.add_le_add_right h (2 * r * q)
  rw [add_right_comm, Nat.sub_add_cancel
    (Nat.mul_le_mul_left (2 * r) (show q ≤ q * q ^ 2 by nlinarith))] at le
  obtain ⟨u, hu⟩ := Nat.exists_eq_add_of_le (show q + 2 ≤ 2 * r by omega)
  rw [hu] at le
  have gap : 2 * q ^ 2 + 2 * q < q ^ 3 := by
    nlinarith [Nat.mul_lt_mul_of_pos_left (show 2 * q + 2 < q ^ 2 by nlinarith) (show 0 < q by omega)]
  nlinarith only [le, gap, Nat.mul_le_mul_right u small.le]

end ParallelInsertion

namespace Directions.Slots

variable {K : Type*} [Field K] [Fintype K] [Algebra K E] {D : Directions K E}

/-- The ordinary rows in the quadratic construction satisfy the partition conditions. -/
noncomputable def parallel (S : D.Slots r) (hr : 2 * r ≤ Fintype.card K + 1) :
    ParallelInsertion E K (K × Eˣ) r where
  block := Prod.fst
  base a x := D.slope a * x
  perm a _ _ := mul_left_cancel₀ (D.slope_ne a)
  shift z := S.target z.1 + z.2.val - D.slope z.1 * D.center z.1
  unique := by
    rintro ⟨a, b⟩ ⟨c, d⟩ (e : a = c) h
    subst c
    exact Prod.ext rfl (Units.ext (add_left_cancel (sub_left_inj.mp h)))
  pos z := S.pos z.1 z.2
  distinct z := S.pos_injective hr _ _
  separate_pos := by
    rintro ⟨a, b⟩ ⟨c, d⟩ j h
    by_contra ne
    exact distinct_centers hr ne j (S.even a b j) (S.even c d j) h
  separate_val := by
    rintro ⟨a, b⟩ ⟨c, d⟩ j h
    change S.base a b (S.pos a b j) = S.base c d (S.pos c d j) at h
    rw [displaced, displaced] at h
    by_contra ne
    exact S.distinct_targets hr ne j (S.odd a b j) (S.odd c d j) h
  distance := by
    rintro ⟨a, b⟩ ⟨c, d⟩ ne
    by_cases eq : a = c
    · subst c
      exact S.within hr a (fun hbd : b = d => ne (by rw [hbd]))
    · exact S.between hr eq b d

end Directions.Slots

/-- The general upper bound applies independently of the choice of field,
blocks, old permutations, or insertion positions. -/
theorem HasParallelInsertion.bound (h : HasParallelInsertion (q ^ 2) r m)
    (hq : 3 ≤ q) (hr : 2 ≤ r) : m ≤ q * (q ^ 2 - 1) := by
  obtain ⟨E, I, W, _, _, _, _, hE, rfl, ⟨P⟩⟩ := h
  exact P.bound hE hq hr

/-- The size q(q² - 1) is attainable exactly in the stated range.
It is the maximum size when at least two symbols are inserted and the range holds. -/
theorem parallel_insertion_iff_aux (hq : IsPrimePow q) (hq' : 3 ≤ q) :
    HasParallelInsertion (q ^ 2) r (q * (q ^ 2 - 1)) ↔ 2 * r ≤ q + 1 := by
  constructor
  · rintro ⟨E, I, W, _, _, _, _, hE, hW, ⟨P⟩⟩
    exact P.necessary hE hq' hW.ge
  · intro size
    obtain ⟨K, E, _, _, _, _, _, hK, hE, ⟨D⟩⟩ := Directions.of_prime_power hq
    rw [← hK] at size ⊢
    obtain ⟨S, _⟩ := D.slots_exist hE size (Equiv.refl K)
    exact ⟨E, K, K × Eˣ, _, _, inferInstance, inferInstance, hE,
      by rw [Fintype.card_prod, Fintype.card_units, hE], ⟨S.parallel size⟩⟩

end TruthMines.Results.PermutationArrays
