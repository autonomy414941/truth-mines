module

public import TruthMines.Results.HadamardCeiling.Scale
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section

namespace TruthMines.Results.HadamardCeiling

open Finset
open scoped BigOperators Classical


/-- Numbers of bits in a label and successive edge intervals. -/
def bits : ℕ → ℕ
  | 0 => 1
  | 1 => 1
  | i+2 => (bits i+1)*bits (i+1)+bits i

def slots : ℕ → ℕ
  | 0 => 1
  | 1 => 1
  | i+2 => 2^i*slots (i+1)+slots i

def charge : ℕ → ℝ
  | 0 => 1
  | 1 => 1
  | i+2 => joinCost (bits i) (2^i) (slots (i+2)) (charge i) (charge (i+1))

private theorem two_steps {P : ℕ → Prop} (h0 : P 0) (h1 : P 1)
    (h : ∀ i, P i → P (i+1) → P (i+2)) (i : ℕ) : P i := by
  suffices ∀ n, P n ∧ P (n+1) from (this i).1
  intro n
  induction n with
  | zero => exact ⟨h0,h1⟩
  | succ j ih => exact ⟨ih.2,h _ ih.1 ih.2⟩

theorem bits_one (i : ℕ) : 1 ≤ bits i := by
  induction i using two_steps with
  | h0 => simp [bits]
  | h1 => simp [bits]
  | h i hi _ => rw [bits]; omega

theorem slots_one (i : ℕ) : 1 ≤ slots i := by
  induction i using two_steps with
  | h0 => simp [slots]
  | h1 => simp [slots]
  | h i hi _ => rw [slots]; omega

theorem charge_nonneg (i : ℕ) : 0 ≤ charge i := by
  induction i using two_steps with
  | h0 => simp [charge]
  | h1 => simp [charge]
  | h i hi hj =>
    rw [charge]
    unfold joinCost bigK smallK through
    positivity

theorem have_diagram (i : ℕ) : Diagram (bits i) (slots i) (charge i) := by
  induction i using two_steps with
  | h0 => simpa only [bits, slots, charge] using single_bit
  | h1 => simpa only [bits, slots, charge] using single_bit
  | h i hi hj =>
    rw [charge, bits, slots]
    have h := join_diagram (r := 2^i) (by positivity) (charge_nonneg i)
      (charge_nonneg (i+1)) hi hj
    push_cast
    push_cast at h
    exact h

theorem bits_mono (i : ℕ) : bits i ≤ bits (i+1) := by
  cases i with
  | zero => simp [bits]
  | succ i =>
    rw [bits]
    nlinarith

theorem slots_mono (i : ℕ) : slots i ≤ slots (i+1) := by
  cases i with
  | zero => simp [slots]
  | succ i =>
    rw [slots]
    exact (Nat.le_mul_of_pos_left _ (by positivity : 0 < 2^i)).trans (Nat.le_add_right _ _)

private theorem slots_bound (i : ℕ) : slots i ≤ 2^(i^2) := by
  induction i using two_steps with
  | h0 => simp [slots]
  | h1 => simp [slots]
  | h i _ hj =>
    rw [slots]
    calc
      _ ≤ (2^i+1)*slots (i+1) := by rw [Nat.add_mul, one_mul]; exact Nat.add_le_add_left (slots_mono _) _
      _ ≤ 2^(i+1)*2^((i+1)^2) :=
        Nat.mul_le_mul (by
          rw [pow_succ]
          have : 0 < 2^i := by positivity
          omega) hj
      _ ≤ _ := by rw [← pow_add]; exact Nat.pow_le_pow_right (by decide) (by ring_nf; omega)

private theorem bits_square (i : ℕ) : bits i ^ 2 ≤ bits (i+2) := by
  rw [bits, pow_two]
  exact (Nat.mul_le_mul (Nat.le_succ _) (bits_mono i)).trans (Nat.le_add_right _ _)

private theorem exponential (j : ℕ) : 2^(2^j) ≤ bits (2*j+2) := by
  induction j with
  | zero => norm_num [bits]
  | succ i ih =>
    rw [pow_succ 2 i, pow_mul, show 2*(i+1)+2=2*i+2+2 by omega]
    exact (Nat.pow_le_pow_left ih 2).trans (bits_square _)

private theorem growth_aux (j : ℕ) : 2^(4*(j+32+4)^2) ≤ bits (j+32) := by
  induction j using two_steps with
  | h0 => exact (Nat.pow_le_pow_right (by decide) (by norm_num)).trans (exponential 15)
  | h1 =>
    refine le_trans ?_ ((exponential 15).trans (bits_mono _))
    exact Nat.pow_le_pow_right (by decide) (by norm_num)
  | h j hj _ =>
    rw [show j+2+32=j+32+2 by omega]
    refine le_trans ?_ ((Nat.pow_le_pow_left hj 2).trans (bits_square _))
    rw [← pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by ring_nf; omega)

private theorem growth (i : ℕ) (hi : 32 ≤ i) : 2^(4*(i+4)^2) ≤ bits i := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le' hi
  exact growth_aux j

theorem slots_sq (i : ℕ) (hi : 32 ≤ i) : slots i ^ 2 ≤ bits i := by
  refine (Nat.pow_le_pow_left (slots_bound i) 2).trans (le_trans ?_ (growth i hi))
  rw [← pow_mul]
  exact Nat.pow_le_pow_right (by decide) (by ring_nf; omega)

theorem scale_gap (i : ℕ) (hi : 33 ≤ i) :
    (2^i)^3 * bits i * slots (i+2)^2 ≤ bits (i+1) := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show i ≠ 0 by omega)
  have h : (2^(j+1))^3 * slots (j+1+2)^2 ≤ bits j := by
    refine (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (slots_bound _) 2)).trans
      (le_trans ?_ (growth j (by omega)))
    rw [← pow_mul, ← pow_mul, ← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by ring_nf; omega)
  rw [mul_right_comm, bits]
  exact (Nat.mul_le_mul_right _ (h.trans (Nat.le_succ _))).trans (Nat.le_add_right _ _)


private def allowance (M : ℝ) (i : ℕ) := (2 - 4096/(2:ℝ)^i)*M

private theorem allowance_ge {M : ℝ} (hM : 1 ≤ M) {i : ℕ} (hi : 33 ≤ i) :
    M ≤ allowance M i := by
  have h : (4096:ℝ) ≤ 2^i := by
    rw [show (4096:ℝ) = 2^12 by norm_num]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  have h' := (div_le_one (by positivity : 0 < (2:ℝ)^i)).mpr h
  exact le_mul_of_one_le_left (by linarith) (by linarith)

private theorem allowance_next {M : ℝ} (hM : 1 ≤ M) (i : ℕ) :
    (1+287/(2:ℝ)^i)*allowance M (i+1) ≤ allowance M (i+2) := by
  have hM' : 0 < M := by linarith
  unfold allowance
  rw [← mul_assoc, pow_succ _ (i+1), pow_succ _ i]
  apply mul_le_mul_of_nonneg_right _ hM'.le
  have h : 0 < (2:ℝ)^i := by positivity
  field_simp
  nlinarith

private theorem allowance_monotone {M : ℝ} (hM : 1 ≤ M) (i : ℕ) :
    allowance M i ≤ allowance M (i+1) := by
  unfold allowance
  rw [pow_succ]
  apply mul_le_mul_of_nonneg_right _ (by linarith)
  have h : 0 < (2:ℝ)^i := by positivity
  field_simp
  linarith

private def good (M : ℝ) (i : ℕ) :=
  charge i * slots i ≤ allowance M i * bits i

private theorem good_init {M : ℝ} (hM : 1 ≤ M) {i : ℕ} (hi : 33 ≤ i)
    (hi' : charge i * slots i ≤ M) : good M i := by
  exact hi'.trans ((allowance_ge hM hi).trans
    (le_mul_of_one_le_right (by linarith [allowance_ge hM hi])
      (by exact_mod_cast bits_one i)))

private theorem good_next {M : ℝ} (hM : 1 ≤ M) {i : ℕ} (hi : 33 ≤ i)
    (h0 : good M i) (h1 : good M (i+1)) : good M (i+2) := by
  have hq : (1:ℝ) ≤ 2^i := one_le_pow₀ (by norm_num)
  have hM' := hM.trans (allowance_ge hM (show 33 ≤ i+1 by omega))
  have h0' : charge i * slots i ≤ allowance M (i+1) * bits i :=
    h0.trans (mul_le_mul_of_nonneg_right (allowance_monotone hM i) (by positivity))
  have gap : ((2:ℝ)^i)^3 * (bits i:ℝ) * (2^i * (slots (i+1) : ℝ) + slots i)^2 ≤ bits (i+1) := by
    have h := scale_gap i hi
    rw [slots] at h
    exact_mod_cast h
  have h := join_estimate (m := bits i) (n := bits (i+1))
    (s := slots (i+1)) (t := slots i)
    (by exact_mod_cast bits_one i) (by exact_mod_cast bits_one (i+1))
    (by exact_mod_cast slots_one (i+1)) (by exact_mod_cast slots_one i)
    (by exact_mod_cast slots_mono i) hq (charge_nonneg i) (charge_nonneg _)
    hM' h0' h1 gap
  unfold good
  rw [charge, slots, bits]
  push_cast
  exact h.trans (mul_le_mul_of_nonneg_right (allowance_next hM i) (by positivity))

theorem bounded_charges (j : ℕ) (hj : 33 ≤ j) : ∃ M : ℝ, 1 ≤ M ∧
    ∀ i, j ≤ i → charge i * slots i ≤ M * bits i := by
  let B := max 1 (max (charge j * slots j) (charge (j+1) * slots (j+1)))
  have hb : 1 ≤ B := le_max_left _ _
  have h (k : ℕ) : good B (j+k) := by
    induction k using two_steps with
    | h0 => exact good_init hb hj (le_max_of_le_right (le_max_left _ _))
    | h1 => exact good_init hb (by omega) (le_max_of_le_right (le_max_right _ _))
    | h i h0 h1 => exact good_next hb (show 33 ≤ j+i by omega) h0 h1
  refine ⟨2*B, by linarith, fun i hi => ?_⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hi
  refine (h k).trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
  unfold allowance
  exact mul_le_mul_of_nonneg_right (sub_le_self _ (by positivity)) (by linarith)

end TruthMines.Results.HadamardCeiling
