module

public import TruthMines.Results.PermutationArrays.Parallel
import Mathlib.Tactic.Linarith

/-!
# Sharp bound on the number of fully inserted rows

For two new symbols look at their four column supports in one block.
A full block on q² symbols cannot use only 4q support elements, counted
with multiplicity. Otherwise each position-value rectangle is full, forcing
the difference of the two displaced values to be injective and nonzero.

We charge the size of a block to these four supports, allowing unequal
support sizes and any number of blocks.
-/

@[expose] public section

open Function Finset Sum
open scoped Classical

namespace TruthMines.Results.PermutationArrays.ParallelInsertion

variable {E I W : Type*} [Field E] {q r : ℕ} (P : ParallelInsertion E I W r)

/-- Row-wise difference of two displaced values. -/
private def difference (j k : Fin r) (x : W) :=
  P.column (inr j) x - P.column (inr k) x

private theorem difference_ne {j k : Fin r} (ne : j ≠ k) (x : W) :
    P.difference j k x ≠ 0 := by
  intro h
  exact ne (P.distinct x (P.perm _ (add_right_cancel (sub_eq_zero.mp h))))

variable [Fintype W]

/-- The sum of the two support sizes associated to one symbol. -/
noncomputable def cost (i : I) (j : Fin r) : ℕ :=
  ((P.rows i).image (P.column (inl j))).card + ((P.rows i).image (P.column (inr j))).card

private theorem rectangle (i : I) (j : Fin r) :
    (P.rows i).image (fun x => (P.column (inl j) x, P.column (inr j) x)) ⊆
      (P.rows i).image (P.column (inl j)) ×ˢ (P.rows i).image (P.column (inr j)) := by
  intro z hz
  obtain ⟨x, hx, rfl⟩ := mem_image.mp hz
  exact mem_product.mpr ⟨mem_image_of_mem _ hx, mem_image_of_mem _ hx⟩

theorem cost_bound (i : I) (j : Fin r) :
    4 * (P.rows i).card ≤ P.cost i j ^ 2 := by
  have le := card_le_card (P.rectangle i j)
  rw [card_image_of_injective _ (P.pair_injective (by simp)), card_product] at le
  exact (Nat.mul_le_mul_left 4 le).trans (by rw [← mul_assoc]; exact four_mul_le_sq_add _ _)

private theorem fill {i : I} {j : Fin r} (full : (P.rows i).card = q ^ 2)
    (small : P.cost i j ≤ 2 * q) {x y : W} (hx : x ∈ P.rows i) (hy : y ∈ P.rows i) :
    ∃ a ∈ P.rows i, P.pos a j = P.pos y j ∧ P.column (inr j) a = P.column (inr j) x := by
  have h := P.rectangle i j
  have eq := eq_of_subset_of_card_le h (by
    rw [card_image_of_injective _ (P.pair_injective (by simp)), card_product, full]
    apply Nat.le_of_mul_le_mul_left _ (show 0 < 4 by decide)
    rw [← mul_assoc]
    apply (four_mul_le_sq_add _ _).trans
    exact (Nat.pow_le_pow_left small 2).trans (by rw [mul_pow]; exact le_rfl))
  have mem : (P.column (inl j) y, P.column (inr j) x) ∈
      (P.rows i).image (P.column (inl j)) ×ˢ (P.rows i).image (P.column (inr j)) :=
    mem_product.mpr ⟨mem_image_of_mem _ hy, mem_image_of_mem _ hx⟩
  rw [← eq] at mem
  obtain ⟨a, ha, he⟩ := mem_image.mp mem
  exact ⟨a, ha, congrArg Prod.fst he, congrArg Prod.snd he⟩

private theorem difference_injective {i : I} {j k : Fin r} (ne : j ≠ k)
    (full : (P.rows i).card = q ^ 2) (hj : P.cost i j ≤ 2 * q) (hk : P.cost i k ≤ 2 * q) :
    Set.InjOn (P.difference j k) (P.rows i) := by
  intro x hx y hy he
  obtain ⟨a, ha, hpa, hva⟩ := P.fill full hj hx hy
  obtain ⟨b, hb, hpb, hvb⟩ := P.fill full hk hx hy
  have ab : a = b := by
    apply P.unique ((P.mem_rows.mp ha).trans (P.mem_rows.mp hb).symm)
    unfold difference at he
    rw [← hva, ← hvb] at he
    simp only [column, elim_inr, hpa, hpb, P.mem_rows.mp ha, P.mem_rows.mp hb,
      P.mem_rows.mp hy] at he
    rw [add_sub_add_right_eq_sub, ← add_sub_add_right_eq_sub (P.base i (P.pos y j))
      (P.base i (P.pos y k)) (P.shift b)] at he
    exact add_left_cancel (sub_left_inj.mp he)
  subst b
  have ax : a = x :=
    P.pair_injective (inr_injective.ne ne) (Prod.ext hva hvb)
  subst a
  exact P.pair_injective (inl_injective.ne ne) (Prod.ext hpa hpb)

variable [Fintype E]

/-- For a full block the elementary product bound on both rectangles cannot
be attained simultaneously. -/
theorem full_cost (hE : Fintype.card E = q ^ 2) {i : I} {j k : Fin r} (ne : j ≠ k)
    (full : (P.rows i).card = q ^ 2) : 4 * q < P.cost i j + P.cost i k := by
  have lower (l : Fin r) : 2 * q ≤ P.cost i l := by
    have le := P.cost_bound i l
    rw [full] at le
    nlinarith
  by_contra! h
  have hi := P.difference_injective ne full (by have := lower k; omega) (by have := lower j; omega)
  have eq := eq_univ_of_card _ ((card_image_iff.mpr hi).trans (full.trans hE.symm))
  have hz : 0 ∈ (P.rows i).image (P.difference j k) := eq.symm ▸ mem_univ _
  obtain ⟨x, _, hzero⟩ := mem_image.mp hz
  exact P.difference_ne ne x hzero

private theorem short_support {m a b : ℕ} (hq : 3 ≤ q) (ha : 4 * m ≤ a ^ 2)
    (small : a < 2 * q) (le : a ≤ b) : 4 * q * m ≤ (q ^ 2 - 1) * (a + b) := by
  have h : q * a ≤ (q ^ 2 - 1) * 2 := by
    rw [Nat.sub_mul]
    apply Nat.le_sub_of_add_le
    nlinarith
  calc
    _ = q * (4 * m) := by ring
    _ ≤ q * a ^ 2 := Nat.mul_le_mul_left _ ha
    _ = q * a * a := by ring
    _ ≤ (q ^ 2 - 1) * 2 * a := Nat.mul_le_mul_right _ h
    _ ≤ (q ^ 2 - 1) * (a + b) := by
      rw [mul_assoc, two_mul]
      exact Nat.mul_le_mul_left _ (Nat.add_le_add_left le _)

private theorem rate {m a b u v : ℕ} (hq : 3 ≤ q) (hm : m ≤ q ^ 2)
    (ha : 4 * m ≤ a ^ 2) (hb : 4 * m ≤ b ^ 2) (hf : m = q ^ 2 → 4 * q < a + b)
    (ordinary : u * (q ^ 2 - 1) ≤ v * (4 * q)) (complete : u * q ^ 2 ≤ v * (4 * q + 1)) :
    u * m ≤ v * (a + b) := by
  by_cases full : m = q ^ 2
  · rw [full]
    exact complete.trans (Nat.mul_le_mul_left v (hf full))
  have h : 4 * q * m ≤ (q ^ 2 - 1) * (a + b) := by
    by_cases enough : 4 * q ≤ a + b
    · rw [mul_comm (4 * q)]
      exact Nat.mul_le_mul (by omega) enough
    rcases le_total a b with le | le
    · exact short_support hq ha (by omega) le
    · rw [add_comm a b]
      exact short_support hq hb (by omega) le
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 4 * q by omega)
  calc
    _ = u * (4 * q * m) := by ring
    _ ≤ u * ((q ^ 2 - 1) * (a + b)) := Nat.mul_le_mul_left _ h
    _ = u * (q ^ 2 - 1) * (a + b) := (mul_assoc _ _ _).symm
    _ ≤ v * (4 * q) * (a + b) := Nat.mul_le_mul_right _ ordinary
    _ = _ := by ring

variable [Fintype I]

include P in
private theorem total_rate (hE : Fintype.card E = q ^ 2) (hq : 3 ≤ q) (hr : 2 ≤ r)
    (u v : ℕ) (ordinary : u * (q ^ 2 - 1) ≤ v * (4 * q)) (complete : u * q ^ 2 ≤ v * (4 * q + 1)) :
    u * Fintype.card W ≤ v * (4 * q ^ 2) := by
  let j : Fin r := ⟨0, by omega⟩
  let k : Fin r := ⟨1, by omega⟩
  have ne : j ≠ k := fun e => Nat.zero_ne_one (congrArg Fin.val e)
  have charge (i : I) : u * (P.rows i).card ≤ v * (P.cost i j + P.cost i k) :=
    rate hq ((P.size_le i).trans_eq hE) (P.cost_bound i j) (P.cost_bound i k)
      (P.full_cost hE ne) ordinary complete
  have total (l : Fin r) : (∑ i, P.cost i l) ≤ q ^ 2 + q ^ 2 := by
    simp only [cost, sum_add_distrib]
    rw [← hE]
    exact Nat.add_le_add (P.total_support _) (P.total_support _)
  calc
    _ = ∑ i, u * (P.rows i).card := by rw [← mul_sum, P.total_size]
    _ ≤ ∑ i, v * (P.cost i j + P.cost i k) := sum_le_sum fun i _ => charge i
    _ ≤ v * (q ^ 2 + q ^ 2 + (q ^ 2 + q ^ 2)) := by
      rw [← mul_sum, sum_add_distrib]
      exact Nat.mul_le_mul_left _ (Nat.add_le_add (total j) (total k))
    _ = _ := by ring

include P in
/-- The fully inserted part of any such array has at most `q(q² - 1)` rows. -/
theorem bound (hE : Fintype.card E = q ^ 2) (hq : 3 ≤ q) (hr : 2 ≤ r) :
    Fintype.card W ≤ q * (q ^ 2 - 1) := by
  by_cases large : 5 ≤ q
  · have slope : 4 * q * q ^ 2 ≤ (q ^ 2 - 1) * (4 * q + 1) := by
      rw [Nat.sub_mul]
      apply Nat.le_sub_of_add_le
      nlinarith
    apply Nat.le_of_mul_le_mul_left _ (show 0 < 4 * q by omega)
    exact (P.total_rate hE hq hr _ _ (mul_comm _ _).le slope).trans_eq (by ring)
  have slope : (4 * q + 1) * (q ^ 2 - 1) ≤ q ^ 2 * (4 * q) := by
    rcases (show q = 3 ∨ q = 4 by omega) with rfl | rfl <;> decide
  have h := P.total_rate hE hq hr _ _ slope (mul_comm _ _).le
  rcases (show q = 3 ∨ q = 4 by omega) with rfl | rfl <;> norm_num at h ⊢ <;> omega

end TruthMines.Results.PermutationArrays.ParallelInsertion
