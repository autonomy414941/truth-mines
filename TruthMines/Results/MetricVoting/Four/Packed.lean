module

public import TruthMines.Results.MetricVoting.Four.Rows
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Simultaneous integer comparisons of the 24 ballot orders

Pack nonnegative quantities into base 2^64. This is arbitrary-precision
natural arithmetic. The bound checked before each comparison prevents carries.
The high bit of each digit detects a violated coefficient inequality. We prove
soundness for a list of any length, including repeated orders.
-/

@[expose] public section

namespace TruthMines.MetricVoting.Four.Packed

open Finset

abbrev Vec := C → ℕ
abbrev Mat := C → Vec

def pack : List Rank → (Rank → ℕ) → ℕ
  | [], _ => 0
  | r :: rs, f => 2^64 * pack rs f + f r

private theorem pack_add (rs : List Rank) (f g : Rank → ℕ) :
    pack rs (fun r => f r + g r) = pack rs f + pack rs g := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [pack,ih]; ring

private theorem pack_mul (rs : List Rank) (k : ℕ) (f : Rank → ℕ) :
    pack rs (fun r => k * f r) = k * pack rs f := by
  induction rs with
  | nil => simp [pack]
  | cons r rs ih => simp only [pack,ih]; ring

private theorem no_high (rs : List Rank) (f : Rank → ℕ) (h : ∀ r, f r < 2^64)
    (hw : pack rs f &&& pack rs (fun _ => 2^63) = 0) : ∀ r ∈ rs, f r < 2^63 := by
  induction rs with
  | nil => simp
  | cons r rs ih =>
    simp only [pack] at hw
    have hu : 2^63 < (2:ℕ)^64 := by decide
    have he : f r < 2^63 := by
      by_contra! hge
      have hh := congrArg (fun x : ℕ => x.testBit 63) hw
      have hlo : (f r).testBit 63 = true :=
        Nat.testBit_of_two_pow_le_and_two_pow_add_one_gt hge (h r)
      simp only [Nat.testBit_and,Nat.testBit_two_pow_mul_add _ (h r),
        Nat.testBit_two_pow_mul_add _ hu] at hh
      simp [hlo] at hh
      exact (by decide : Nat.testBit 9223372036854775808 63 ≠ false) hh
    have ht := congrArg (fun x : ℕ => x / 2^64) hw
    simp only [Nat.and_div_two_pow, Nat.mul_add_div (by decide : 0 < (2:ℕ)^64),
      Nat.div_eq_of_lt (h r),Nat.div_eq_of_lt hu,Nat.add_zero,Nat.zero_div] at ht
    exact List.forall_mem_cons.mpr ⟨he,ih ht⟩

private theorem digit_bound {rs : List Rank} {f : Rank → ℕ} {n : ℕ}
    (hn : 304956 * n < 2^63)
    (hf : ∀ r, f r ≤ 304956 * n)
    (h : (pack rs f + (2^63-1-104956*n) * pack rs (fun _ => 1)) &&&
      pack rs (fun _ => 2^63) = 0) : ∀ r ∈ rs, f r ≤ 104956 * n := by
  let k := 2^63-1-104956*n
  have he : pack rs (fun r => f r + k) = pack rs f + k * pack rs (fun _ => 1) := by
    rw [pack_add]
    simpa only [mul_one] using congrArg (pack rs f + ·) (pack_mul rs k (fun _ => 1))
  rw [← he] at h
  have ht (r) : f r + k < 2^64 := by
    have := hf r
    unfold k
    omega
  intro r hr
  have := no_high rs _ ht h r hr
  unfold k at this
  omega

/-- Shift all payoffs by 2L and scale by 100000 at L = 52478/100000. -/
def cell (f : C → C) (r : Rank) (i j : C) : ℕ :=
  100000 * gain r i (f i) j + 52478 * (2 - drop r i (f i))

def table (rs : List Rank) (f : C → C) : Mat :=
  fun i j => pack rs (fun r => cell f r i j)

def dot (w p : Vec) : ℕ :=
  w 0 * p 0 + w 1 * p 1 + w 2 * p 2 + w 3 * p 3

def bil (A : Mat) (w p : Vec) : ℕ := dot w fun i => dot p (A i)
def mass (w : Vec) : ℕ := w 0 + w 1 + w 2 + w 3

private theorem bil_eq (A : Mat) (w p : Vec) :
    bil A w p = ∑ i, w i * ∑ j, p j * A i j := by
  simp [C,bil,dot,Fin.sum_univ_succ,← add_assoc]

theorem mass_eq (w : Vec) : mass w = ∑ i, w i := by
  simp [C,mass,Fin.sum_univ_succ,← add_assoc]

private theorem pack_dot (rs : List Rank) (w : Vec) (A : Rank → Vec) :
    pack rs (fun r => dot w (A r)) = dot w (fun i => pack rs (fun r => A r i)) := by
  simp only [dot, pack_add, pack_mul]

private theorem pack_bil (rs : List Rank) (f : C → C) (w p : Vec) :
    pack rs (fun r => bil (cell f r) w p) = bil (table rs f) w p := by
  simp only [bil, pack_dot rs w (fun r i => dot p (cell f r i))]
  exact congrArg (dot w) (funext fun i => pack_dot rs p (fun r => cell f r i))

private theorem bil_bound (f : C → C) (r : Rank) (w p : Vec) :
    bil (cell f r) w p ≤ 304956 * (mass w * mass p) := by
  have hc (i j) : cell f r i j ≤ 304956 := by
    unfold cell gain
    split_ifs <;> omega
  rw [bil_eq, mass_eq, mass_eq]
  calc
    _ ≤ ∑ i, w i * ∑ j, p j * 304956 :=
      sum_le_sum fun i _ => Nat.mul_le_mul_left _ (sum_le_sum fun j _ =>
        Nat.mul_le_mul_left _ (hc i j))
    _ = _ := by simp only [← sum_mul]; ring

/-- Test the coefficient of a product of two cone coordinates.
The same check with the same coordinate twice tests twice a diagonal entry. -/
def checkPair (A : Mat) (ones mask : ℕ) (w v p q : Vec) : Bool :=
  let n := mass w * mass q + mass v * mass p
  let k := 2^63-1-104956*n
  decide (304956*n < 2^63) &&
    ((bil A w q + bil A v p + k * ones) &&& mask == 0)

noncomputable def value (L : ℝ) (f : C → C) (r : Rank) (w p : Vec) : ℝ :=
  ∑ i, (w i : ℝ) * ∑ j, (p j : ℝ) * entry L r i (f i) j

private theorem value_le {L : ℝ} (hL : (52478:ℝ)/100000 ≤ L)
    (f : C → C) (r : Rank) (w p : Vec) :
    100000 * value L f r w p ≤ (bil (cell f r) w p : ℝ) -
      104956 * (mass w : ℝ) * mass p := by
  have hc (i j : C) : 100000 * entry L r i (f i) j ≤ (cell f r i j : ℝ) - 104956 := by
    have hu : drop r i (f i) ≤ 2 := by unfold drop; split_ifs <;> decide
    simp only [cell,entry,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_sub hu]
    linarith only [mul_le_mul_of_nonneg_right hL (Nat.cast_nonneg (α := ℝ) (drop r i (f i)))]
  unfold value
  rw [bil_eq, mass_eq,mass_eq]
  push_cast
  calc
    _ = ∑ i, (w i : ℝ) * ∑ j, (p j : ℝ) * (100000 * entry L r i (f i) j) := by
      simp only [mul_sum,mul_left_comm (100000:ℝ)]
    _ ≤ ∑ i, (w i : ℝ) * ∑ j, (p j : ℝ) * ((cell f r i j : ℝ) - 104956) :=
      sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (sum_le_sum fun j _ =>
        mul_le_mul_of_nonneg_left (hc i j) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
    _ = _ := by simp only [mul_sub,sum_sub_distrib,← sum_mul]; ring

theorem pair_sound {L : ℝ} (hL : (52478:ℝ)/100000 ≤ L)
    {rs : List Rank} {f : C → C} {w v p q : Vec}
    (h : checkPair (table rs f) (pack rs (fun _ => 1)) (pack rs (fun _ => 2^63)) w v p q = true)
    (r : Rank) (hr : r ∈ rs) :
    value L f r w q + value L f r v p ≤ 0 := by
  simp only [checkPair, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  have he : ∀ a, bil (cell f a) w q + bil (cell f a) v p ≤
      304956 * (mass w * mass q + mass v * mass p) := by
    intro a
    rw [mul_add]
    exact Nat.add_le_add (bil_bound f a _ _) (bil_bound f a _ _)
  have hk := digit_bound (rs := rs) h.1 he (by rw [pack_add,pack_bil,pack_bil]; exact h.2) r hr
  have hh := Nat.cast_le (α := ℝ) |>.mpr hk
  push_cast at hh
  linarith only [hh,value_le hL f r w q,value_le hL f r v p]

end TruthMines.MetricVoting.Four.Packed
