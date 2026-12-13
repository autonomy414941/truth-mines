import TruthMines.ExceptionalAbc.Logistic
import Mathlib.Combinatorics.Pigeonhole

/-!
# Large classes of exponent words with small average distance

Take a tensor power of the finite partition sum and split words by
the integer part of their cost. One class has many more elements than
the number of colors at that cost. On each large color class the distance
estimate forces a short difference off the diagonal.
-/

open Finset Real
noncomputable section

namespace ExceptionalAbc

variable {ι : Type*} [Fintype ι] {d : ℕ} (w : Fin d → ℕ) (t : Fin d → ℝ)

/-- The one-sided distance of two exponent vectors. -/
def dist (x y : ι → ℕ) : ℝ := ∑ i, ((x i - y i : ℕ) : ℝ)

lemma dist_comm_of_sum_eq {x y : ι → ℕ} (h : ∑ i, x i = ∑ i, y i) :
    dist x y = dist y x := by
  have e : ∑ i, (x i - y i) + ∑ i, y i = ∑ i, (y i - x i) + ∑ i, x i := by
    rw [← sum_add_distrib, ← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    omega
  rw [h] at e
  unfold dist
  exact_mod_cast Nat.add_right_cancel e

def cost (s : ℝ) (x : ι → Letter w) : ℝ := ∑ i, price w t (x i).1 / s

lemma cost_nonneg {s : ℝ} (hs : 0 < s) (x : ι → Letter w) : 0 ≤ cost w t s x :=
  sum_nonneg fun _ _ => div_nonneg (price_nonneg w t _) hs.le

private lemma cost_le {s : ℝ} (hs : 1 ≤ s) (hw : ∑ j, (w j : ℝ) ≤ s ^ 2)
    (ht : ∀ j, t j ∈ Set.Icc (0 : ℝ) 1) (x : ι → Letter w) :
    cost w t s x ≤ 2 * Fintype.card ι * s := by
  have hs' : 0 < s := by linarith
  calc
    _ ≤ ∑ _i : ι, 2 * s := by
      apply sum_le_sum
      intro i _
      rw [div_le_iff₀ hs']
      nlinarith [price_le w t ht (x i).1]
    _ = _ := by simp [mul_comm, mul_left_comm]

private lemma partition_words [DecidableEq ι] {s L : ℝ}
    (hZ : exp L ≤ ∑ a : Letter w, exp (-(price w t a.1 / s))) :
    exp (Fintype.card ι * L) ≤ ∑ x : ι → Letter w, exp (-(cost w t s x)) := by
  let f := fun (_ : ι) (a : Letter w) => exp (-(price w t a.1 / s))
  calc
    _ ≤ ∏ i : ι, ∑ a, f i a := by
      unfold f
      rw [prod_const, card_univ, exp_nat_mul]
      exact pow_le_pow_left₀ (exp_pos _).le hZ _
    _ = _ := by
      rw [Fintype.prod_sum f]
      apply sum_congr rfl
      intro x _
      rw [cost, ← sum_neg_distrib, exp_sum]

private lemma extract_level {α : Type*} [Fintype α] (c : α → ℝ)
    {B L : ℝ} (hB : 0 ≤ B) (hc : ∀ x, 0 ≤ c x ∧ c x ≤ B)
    (hZ : (B + 1) * exp L < ∑ x, exp (-c x)) :
    ∃ (k : ℕ) (C : Finset α), exp (L + k) < (#C : ℝ) ∧ ∀ x ∈ C, c x < k + 1 := by
  have hmap : ∀ x ∈ (univ : Finset α), ⌊c x⌋₊ ∈ range (⌊B⌋₊ + 1) := by
    intro x _
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.floor_mono (hc x).2))
  have hs : #(range (⌊B⌋₊ + 1)) • exp L < ∑ x, exp (-c x) := by
    rw [card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right
      (add_le_add_left (Nat.floor_le hB) _) (exp_pos _).le) hZ
  obtain ⟨k, _, hk⟩ := exists_lt_sum_fiber_of_maps_to_of_nsmul_lt_sum hmap hs
  let C := (univ : Finset α).filter fun x => ⌊c x⌋₊ = k
  refine ⟨k, C, ?_, ?_⟩
  · have e : exp L < (#C : ℝ) * exp (-k) := by
      refine hk.trans_le ?_
      rw [← nsmul_eq_mul, ← sum_const]
      apply sum_le_sum
      intro x hx
      rw [← (mem_filter.mp hx).2]
      exact exp_le_exp.mpr (neg_le_neg (Nat.floor_le (hc x).1))
    rw [exp_add]
    simpa [exp_neg, mul_assoc, (exp_pos (k : ℝ)).ne'] using
      mul_lt_mul_of_pos_right e (exp_pos (k : ℝ))
  · intro x hx
    rw [← (mem_filter.mp hx).2]
    exact Nat.lt_floor_add_one (c x)

/-- A large class at some cost level in a tensor power. -/
theorem exists_level (ι : Type*) [Fintype ι] {s L δ : ℝ} (hs : 1 ≤ s)
    (hw : ∑ j, (w j : ℝ) ≤ s ^ 2) (ht : ∀ j, t j ∈ Set.Icc (0 : ℝ) 1)
    (hZ : exp L ≤ ∑ a : Letter w, exp (-(price w t a.1 / s)))
    (hδ : 2 * Fintype.card ι * s + 1 < exp δ) :
    ∃ (k : ℕ) (C : Finset (ι → Letter w)), exp (Fintype.card ι * L - δ + k) < (#C : ℝ) ∧
      ∀ x ∈ C, cost w t s x < k + 1 := by
  classical
  have hs' : 0 < s := by linarith
  refine extract_level (cost w t s) (B := 2 * Fintype.card ι * s) (by positivity)
    (fun x => ⟨cost_nonneg w t hs' x, cost_le w t hs hw ht x⟩) ?_
  refine lt_of_lt_of_le ?_ (partition_words w t hZ)
  refine (mul_lt_mul_of_pos_right hδ (exp_pos _)).trans_eq ?_
  rw [← exp_add]
  congr 1
  ring

private lemma off_diagonal {α : Type*} (C : Finset α) (D : α → α → ℝ)
    {B ε : ℝ} (hB : 0 < B) (hε : 0 < ε) (hC : 1 + 1 / ε < (#C : ℝ))
    (havg : ∑ x ∈ C, ∑ y ∈ C, D x y ≤ (#C : ℝ) * (#C * B))
    (hdiag : ∀ x, D x x = 0) :
    ∃ x ∈ C, ∃ y ∈ C, x ≠ y ∧ D x y ≤ (1 + ε) * B := by
  classical
  by_contra! h
  have hpos : (0 : ℝ) < #C := by linarith [one_div_pos.mpr hε]
  have hlt : (#C : ℝ) * B < ((#C : ℝ) - 1) * ((1 + ε) * B) := by
    rw [← mul_assoc]
    apply mul_lt_mul_of_pos_right _ hB
    linarith [(div_lt_iff₀ hε).mp (show 1 / ε < (#C : ℝ) - 1 by linarith)]
  have row (x : α) (hx : x ∈ C) : (#C : ℝ) * B < ∑ y ∈ C, D x y := by
    rw [← sum_erase_add _ _ hx, hdiag, add_zero]
    apply hlt.trans_le
    have hc : 1 ≤ #C := card_pos.mpr ⟨x, hx⟩
    rw [← Nat.cast_one (R := ℝ), ← Nat.cast_sub hc, ← card_erase_of_mem hx, ← nsmul_eq_mul,
      ← sum_const]
    apply sum_le_sum
    intro y hy
    simpa only [Nat.cast_one] using (h x hx y (mem_erase.mp hy).2 (mem_erase.mp hy).1.symm).le
  have ne : C.Nonempty := card_pos.mp (by exact_mod_cast hpos)
  exact (not_lt.mpr havg) (by
    simpa only [sum_const, nsmul_eq_mul] using sum_lt_sum_of_nonempty ne row)

theorem close_pair (hw : ∀ k, 0 < w k) {s K ε : ℝ} (hs : 0 < s) (hK : 0 < K) (hε : 0 < ε)
    (C : Finset (ι → Letter w)) (hC : 1 + 1 / ε < (#C : ℝ))
    (hcost : ∀ x ∈ C, cost w t s x ≤ K) :
    ∃ x ∈ C, ∃ y ∈ C, x ≠ y ∧ dist (code w ∘ x) (code w ∘ y) ≤ (1 + ε) * (s * K) := by
  let D := fun x y : ι → Letter w => dist (code w ∘ x) (code w ∘ y)
  refine off_diagonal C D (B := s * K) (by positivity) hε hC ?_ (by simp [D, dist])
  unfold D dist
  calc
    _ = ∑ i, ∑ x ∈ C, ∑ y ∈ C, ((code w (x i) - code w (y i) : ℕ) : ℝ) := by
      conv_rhs => rw [sum_comm]
      exact sum_congr rfl fun _ _ => sum_comm
    _ ≤ ∑ i, (#C : ℝ) * ∑ x ∈ C, price w t (x i).1 :=
      sum_le_sum fun i _ => sum_code_sub_le w t C (fun x => x i) hw
    _ ≤ _ := by
      rw [← mul_sum, sum_comm]
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      rw [← nsmul_eq_mul, ← sum_const]
      apply sum_le_sum
      intro x hx
      have h := hcost x hx
      rw [cost, ← sum_div, div_le_iff₀ hs, mul_comm K] at h
      exact h

end ExceptionalAbc
