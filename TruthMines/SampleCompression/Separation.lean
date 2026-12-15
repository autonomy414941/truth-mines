module

public import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Data.Finset.Max
import Mathlib.Data.Multiset.Bind
import Mathlib.Data.Finset.Prod
import Mathlib.Tactic.Ring

/-!
# Strict separation of a finite table over the integers

We need the integer form of Gordan's alternative. If no nonempty multiset
of rows sums to zero, there is an integer linear functional strictly
positive on every row. Eliminate a column by combining opposite signs
with positive integer multiplicities. On the way back, scale the solution
on the remaining columns to leave room for an integer in the open interval
of admissible coefficients.
-/

@[expose] public section

namespace TruthMines.SampleCompression

open Finset
open scoped Classical

variable {α ι : Type*}

private theorem lift_column (D : Finset α) (a c : α → ℤ)
    (zero : ∀ b ∈ D, a b = 0 → 0 < c b)
    (cross : ∀ p ∈ D, ∀ n ∈ D, 0 < a p → a n < 0 → 0 < a p * c n - a n * c p) :
    ∃ l r : ℤ, ∀ b ∈ D, 0 < l * a b + r * c b := by
  let M := (∑ b ∈ D, (|a b| + |c b|)) + 1
  have pos : 0 < M := by
    have := sum_nonneg (s := D) (f := fun b => |a b| + |c b|)
      fun b _ => add_nonneg (abs_nonneg _) (abs_nonneg _)
    unfold M
    omega
  have bounds (b) (hb : b ∈ D) : -a b < M ∧ -c b < M := by
    have := single_le_sum (f := fun b => |a b| + |c b|)
      (fun b _ => add_nonneg (abs_nonneg _) (abs_nonneg _)) hb
    have := neg_le_abs (a b)
    have := neg_le_abs (c b)
    have := abs_nonneg (a b)
    have := abs_nonneg (c b)
    unfold M
    omega
  by_cases hp : (D.filter fun b => 0 < a b).Nonempty
  · obtain ⟨p, hp, least⟩ := exists_min_image _ (fun b => (c b : ℚ) / a b) hp
    obtain ⟨hpd, ha⟩ := mem_filter.mp hp
    refine ⟨1 - M * c p, M * a p, ?_⟩
    intro b hb
    rw [show (1 - M * c p) * a b + M * a p * c b =
        a b + M * (a p * c b - a b * c p) by ring]
    by_cases h : 0 < a b
    · have hq := (div_le_div_iff₀ (by exact_mod_cast ha : (0 : ℚ) < a p)
        (by exact_mod_cast h : (0 : ℚ) < a b)).mp (least b (mem_filter.mpr ⟨hb, h⟩))
      have hc : c p * a b ≤ c b * a p := by exact_mod_cast hq
      rw [mul_comm (c p), mul_comm (c b)] at hc
      exact add_pos_of_pos_of_nonneg h (mul_nonneg pos.le (sub_nonneg.mpr hc))
    have hc : 0 < a p * c b - a b * c p := by
      rcases lt_or_eq_of_le (le_of_not_gt h) with hn | hz
      · exact cross p hpd b hb ha hn
      · simpa only [hz, zero_mul, sub_zero] using mul_pos ha (zero b hb hz)
    have hM := mul_le_mul_of_nonneg_left (show 1 ≤ a p * c b - a b * c p by omega) pos.le
    rw [mul_one] at hM
    have := (bounds b hb).1
    omega
  · refine ⟨-M, 1, ?_⟩
    intro b hb
    have h : a b ≤ 0 := le_of_not_gt fun h => hp ⟨b, mem_filter.mpr ⟨hb, h⟩⟩
    rcases lt_or_eq_of_le h with hn | hz
    · rw [neg_mul, ← mul_neg, one_mul]
      have hM := mul_le_mul_of_nonneg_left (show 1 ≤ -a b by omega) pos.le
      rw [mul_one] at hM
      have := (bounds b hb).2
      omega
    · simpa [hz] using zero b hb hz

private def total (v : α → ι → ℤ) (m : Multiset α) (i : ι) : ℤ :=
  (m.map fun b => v b i).sum

private def cancelPair (a : α → ℤ) (p n : α) : Multiset α :=
  Multiset.replicate (-a n).toNat p + Multiset.replicate (a p).toNat n

private theorem total_cancel (v : α → ι → ℤ) (a : α → ℤ) (p n : α)
    (hp : 0 < a p) (hn : a n < 0) (j : ι) :
    total v (cancelPair a p n) j = a p * v n j - a n * v p j := by
  simp only [total, cancelPair, Multiset.map_add, Multiset.map_replicate, Multiset.sum_add,
    Multiset.sum_replicate, nsmul_eq_mul, Int.toNat_of_nonneg hp.le,
    Int.toNat_of_nonneg (neg_nonneg.mpr hn.le)]
  ring

/-- A positive integer separator when the rows have no nontrivial
nonnegative integer dependence. The column set may be empty. -/
theorem separate_rows (I : Finset ι) (D : Finset α) (v : α → ι → ℤ)
    (indep : ∀ m : Multiset α, m ≠ 0 → (∀ b ∈ m, b ∈ D) →
      ∃ i ∈ I, (m.map fun b => v b i).sum ≠ 0) :
    ∃ w : ι → ℤ, ∀ b ∈ D, 0 < ∑ i ∈ I, w i * v b i := by
  induction I using Finset.induction_on generalizing α with
  | empty =>
    refine ⟨fun _ => 0, ?_⟩
    intro b hb
    obtain ⟨i, hi, _⟩ := indep {b} (by simp) (by simpa)
    exact (notMem_empty i hi).elim
  | @insert i I hi ih =>
    let a (b) := v b i
    let candidates := (D.image fun b => ({b} : Multiset α)) ∪
      ((D ×ˢ D).image fun t => cancelPair a t.1 t.2)
    let E := candidates.filter fun m =>
      m ≠ 0 ∧ (∀ b ∈ m, b ∈ D) ∧ total v m i = 0
    have valid (m) (hm : m ∈ E) := (mem_filter.mp hm).2
    have step : ∀ M : Multiset (Multiset α), M ≠ 0 → (∀ m ∈ M, m ∈ E) →
        ∃ j ∈ I, (M.map fun m => total v m j).sum ≠ 0 := by
      intro M hM hE
      obtain ⟨m, hm⟩ := Multiset.exists_mem_of_ne_zero hM
      obtain ⟨b, hb⟩ := Multiset.exists_mem_of_ne_zero (valid m (hE m hm)).1
      have ne : M.join ≠ 0 := by
        have h : b ∈ M.join := Multiset.mem_join.mpr ⟨m, hm, hb⟩
        exact fun eq => by simp [eq] at h
      have sub (b) (hb : b ∈ M.join) : b ∈ D := by
        obtain ⟨m, hm, hb⟩ := Multiset.mem_join.mp hb
        exact (valid m (hE m hm)).2.1 b hb
      obtain ⟨j, hj, hj'⟩ := indep M.join ne sub
      rw [Multiset.map_join, Multiset.sum_join, Multiset.map_map] at hj'
      change (M.map fun m => total v m j).sum ≠ 0 at hj'
      rcases mem_insert.mp hj with rfl | hj
      · exact (hj' (Multiset.sum_eq_zero fun x hx => by
          obtain ⟨m, hm, rfl⟩ := Multiset.mem_map.mp hx
          exact (valid m (hE m hm)).2.2)).elim
      exact ⟨j, hj, hj'⟩
    obtain ⟨w, hw⟩ := ih E (total v) step
    let c (b) := ∑ j ∈ I, w j * v b j
    have zero (b) (hb : b ∈ D) (hz : a b = 0) : 0 < c b := by
      have he : ({b} : Multiset α) ∈ E := mem_filter.mpr
        ⟨mem_union_left _ (mem_image_of_mem _ hb), by simp, by simpa, by simpa [total]⟩
      simpa [total, c] using hw _ he
    have cross (p) (hp : p ∈ D) (n) (hn : n ∈ D) (ha : 0 < a p) (hb : a n < 0) :
        0 < a p * c n - a n * c p := by
      have he : cancelPair a p n ∈ E := by
        refine mem_filter.mpr ⟨mem_union_right _
          (mem_image.mpr ⟨(p, n), mem_product.mpr ⟨hp, hn⟩, rfl⟩), ?_, ?_, ?_⟩
        · intro eq
          have hm : n ∈ cancelPair a p n :=
            Multiset.mem_add.mpr (.inr (Multiset.mem_replicate.mpr ⟨by omega, rfl⟩))
          simp [eq] at hm
        · intro b h
          simp only [cancelPair, Multiset.mem_add, Multiset.mem_replicate] at h
          rcases h with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> assumption
        · rw [total_cancel v a p n ha hb]
          change a p * a n - a n * a p = 0
          ring
      have h := hw _ he
      simp only [total_cancel v a p n ha hb] at h
      unfold c
      rw [mul_sum, mul_sum, ← sum_sub_distrib]
      convert h using 1
      exact sum_congr rfl fun _ _ => by ring
    obtain ⟨l, r, hr⟩ := lift_column D a c zero cross
    refine ⟨fun j => if j = i then l else r * w j, ?_⟩
    intro b hb
    simp only [sum_insert hi, ↓reduceIte]
    have h := hr b hb
    unfold c at h
    rw [mul_sum] at h
    convert h using 2
    exact sum_congr rfl fun j hj => by simp only [ite_eq_right (ne_of_mem_of_not_mem hj hi), mul_assoc]

end TruthMines.SampleCompression
