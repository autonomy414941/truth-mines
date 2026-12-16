import Mathlib.NumberTheory.Harmonic.Bounds
import TruthMines.BroadcastPotential.Geometry

/-!
# Population growth and the cost of a simultaneous rerouting

The exponent of the group size grows by a linear factor in the depth.
This is enough to pay for all smaller groups and for the incremental cost
of following a more heavily loaded suffix.
-/

namespace TruthMines.BroadcastPotential

open Finset ShapleyNetworkDesignPoS.ShapleyNetworkGame

local notation "H" => harmonicSum

lemma H_mono : Monotone H := by
  apply monotone_nat_of_le_succ
  intro i
  rw [harmonicSum]
  exact le_add_of_nonneg_right (by positivity)

lemma H_nonneg (i : ℕ) : 0 ≤ H i := H_mono (Nat.zero_le i)

lemma H_add (a b : ℕ) : H (a + b) ≤ H a + H b := by
  induction b with
  | zero => simp [harmonicSum]
  | succ b ih =>
    rw [← Nat.add_assoc, harmonicSum, show H (b + 1) = H b + 1 / (((b+1 : ℕ) : ℝ)) from rfl, ← add_assoc]
    exact add_le_add ih (one_div_le_one_div_of_le (by positivity)
      (by exact_mod_cast Nat.add_le_add_right (Nat.le_add_left b a) 1))

lemma H_adopt (a b : ℕ) (h : b ≤ a) : H (a + b) ≤ H a + 1 := by
  have hh (j : ℕ) : H (a + j) ≤ H a + j / ((a : ℝ) + 1) := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [← Nat.add_assoc, harmonicSum, Nat.cast_succ, Nat.cast_add,
        Nat.cast_succ, add_div, ← add_assoc]
      exact add_le_add ih (one_div_le_one_div_of_le (by positivity) (by linarith))
  exact (hh b).trans (add_le_add le_rfl ((div_le_iff₀ (by positivity)).mpr
    (by have : (b : ℝ) ≤ a := by exact_mod_cast h
        linarith)))

lemma H_batch (a b r : ℕ) (h : b ≤ a) : H (a + r * b) ≤ H a + r := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Nat.succ_mul, ← Nat.add_assoc, Nat.cast_succ, ← add_assoc]
    exact (H_adopt _ b (h.trans (Nat.le_add_right a _))).trans (by linarith)

private lemma H_eq (i : ℕ) : H i = (harmonic i : ℝ) := by
  induction i with
  | zero => simp [harmonicSum]
  | succ i ih => rw [harmonicSum, ih, harmonic_succ, Rat.cast_add, Rat.cast_inv,
      Rat.cast_natCast, one_div]

lemma half_le_log_two : 1 / 2 ≤ Real.log 2 := by
  have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2⁻¹)
  rw [Real.log_inv] at h
  linarith

lemma log_two_le_one : Real.log 2 ≤ 1 := by
  linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]

lemma H_pow (j : ℕ) : (j : ℝ) / 2 ≤ H (2 ^ j) ∧ H (2 ^ j) ≤ 1 + j := by
  rw [H_eq]
  have hl := log_add_one_le_harmonic (2 ^ j)
  have hu := harmonic_le_one_add_log (2 ^ j)
  have h := (Real.log_le_log (by positivity : 0 < (↑(2 ^ j : ℕ) : ℝ))
    (Nat.cast_le.mpr (Nat.le_succ _))).trans hl
  push_cast at h hu
  rw [Real.log_pow] at h hu
  constructor
  · linarith [mul_le_mul_of_nonneg_left half_le_log_two (Nat.cast_nonneg (α := ℝ) j)]
  · linarith [mul_le_mul_of_nonneg_left log_two_le_one (Nat.cast_nonneg (α := ℝ) j)]

def height (m k : ℕ) : ℕ := (2 ^ m) ^ 3 * (16 * (2 * m + 3)) ^ (k + 1)

/-- The extra players all start at the unique vertex of the highest level.
This lets the construction attain every sufficiently large population size. -/
def copies (m a k : ℕ) : ℕ :=
  2 ^ height m (k + 1) + if k + 1 = m then a else 0

def mass {m : ℕ} (a : ℕ) (x : V m) : ℕ :=
  if x = 0 then 0 else copies m a (level x)

def small (m k : ℕ) : ℕ := 2 ^ m * 2 ^ height m k

lemma height_succ (m k : ℕ) :
    height m (k+1) = height m k * (16 * (2 * m + 3)) := by
  unfold height
  rw [pow_succ _ (k+1), mul_assoc]

lemma height_mono (m : ℕ) : Monotone (height m) := by
  intro i j hij
  unfold height
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by positivity) (Nat.succ_le_succ hij))

lemma height_base (m k : ℕ) :
    (2 ^ m) ^ 3 * (16 * (2 * m + 3)) ≤ height m k :=
  (show _ = height m 0 by simp [height]).le.trans (height_mono m (Nat.zero_le k))

lemma height_ge (m k : ℕ) : m + 1 ≤ height m k := by
  have hs : m + 1 ≤ 2 ^ m := Nat.lt_two_pow_self
  exact hs.trans ((show 2 ^ m ≤ (2 ^ m) ^ 3 by
    simpa using Nat.pow_le_pow_right (Nat.two_pow_pos m) (by decide : 1 ≤ 3)).trans
    ((Nat.le_mul_of_pos_right _ (by positivity)).trans (height_base m k)))

lemma copies_pos (m a k : ℕ) : 0 < copies m a k :=
  lt_of_lt_of_le (Nat.two_pow_pos _) (Nat.le_add_right _ _)

variable {m : ℕ}

lemma AtLevel.mass_eq {x : V m} {k : ℕ} (h : AtLevel k x) (a : ℕ) :
    mass a x = copies m a k := by simp [mass, h.1, h.2]

lemma mass_pos (a : ℕ) {x : V m} (hx : x ≠ 0) : 0 < mass a x := by
  rw [mass, ite_eq_right hx]
  exact copies_pos ..

lemma copies_lt_level (a : ℕ) {i k : ℕ} (hi : i < k) (hk : k < m) :
    copies m a i ≤ 2 ^ height m k := by
  rw [copies, ite_eq_right (by omega : i + 1 ≠ m), add_zero]
  exact Nat.pow_le_pow_right (by decide) (height_mono m hi)

lemma copies_mono (a : ℕ) {i k : ℕ} (hi : i < k) (hk : k < m) :
    copies m a i ≤ copies m a k :=
  (copies_lt_level a hi hk).trans ((Nat.pow_le_pow_right (by decide : 0 < 2)
    (height_mono m (Nat.le_succ k))).trans (Nat.le_add_right _ _))

lemma span_le (e : Edge m) : span e ≤ 2 ^ m := by
  induction e using Sym2.ind with
  | _ x y =>
    change Nat.dist x.val y.val ≤ _
    unfold Nat.dist
    omega

lemma total_price (m k : ℕ) : ∑ e : Edge m, price e ≤ (height m k : ℝ) := by
  have hc : Fintype.card (Edge m) ≤ 2 ^ m * 2 ^ m := by
    simpa [V] using Fintype.card_le_of_surjective _
      (Sym2.mk_surjective (α := V m))
  have hbound (e : Edge m) : price e ≤ (unit m 0 + 1) * (2 : ℝ) ^ m := by
    exact (price_bounds e).2.trans (mul_le_mul_of_nonneg_left
      (by exact_mod_cast span_le e) (by unfold unit; simp; positivity))
  calc
    _ ≤ _ := sum_le_card_nsmul univ price _ (fun e _ => hbound e)
    _ ≤ ((2 : ℝ) ^ m * 2 ^ m) * ((unit m 0 + 1) * 2 ^ m) := by
      rw [card_univ, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (by unfold unit; simp; positivity)
    _ ≤ (↑((2 ^ m) ^ 3 * (16 * (2 * m + 3)) : ℕ) : ℝ) := by
      unfold unit
      push_cast
      nlinarith [
        show 0 ≤ ((2 : ℝ) ^ m) ^ 3 * (2 * m + 3) by positivity]
    _ ≤ _ := Nat.cast_le.mpr (height_base m k)

lemma small_bound (m k : ℕ) : H (small m k) ≤ 2 * height m k := by
  rw [small, ← pow_add]
  have h : (m : ℝ) + 1 ≤ height m k := by exact_mod_cast height_ge m k
  have h₁ := (H_pow (m + height m k)).2
  push_cast at h₁
  linarith

/-- Savings on one missing shortcut exceed the entire cost charged to
that group, including one copy of every graph edge for its suffix. -/
lemma strict_saving (a : ℕ) {k : ℕ} (hk : k < m) :
    unit m k * 2 ^ k * H (copies m a k) + (∑ e : Edge m, price e) <
      (unit m k + 1) * 2 ^ k * (H (copies m a k) - H (small m k)) := by
  have hlo := (H_pow (height m (k+1))).1.trans
    (H_mono (show 2 ^ height m (k+1) ≤ copies m a k from Nat.le_add_right _ _))
  rw [height_succ] at hlo
  push_cast at hlo
  have hp : (0 : ℝ) < height m k := by exact_mod_cast (show 0 < height m k from
    lt_of_lt_of_le (Nat.succ_pos m) (height_ge m k))
  have hu := unit_lower hk
  have hm := small_bound m k
  have hgap : (height m k : ℝ) < H (copies m a k) - (unit m k + 1) * H (small m k) := by
    have hu' : unit m k + 1 ≤ 2 * (m : ℝ) + 3 := by unfold unit; linarith
    have hmul := mul_le_mul hu' hm (H_nonneg _) (by positivity)
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) m) hp.le]
  have hh := (total_price m k).trans_lt (hgap.trans_le
    (le_mul_of_one_le_left (hp.le.trans hgap.le) (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2) (n := k))))
  linarith

end TruthMines.BroadcastPotential
