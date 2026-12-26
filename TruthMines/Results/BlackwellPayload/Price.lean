module

public import TruthMines.Results.BlackwellPayload.Budget

/-!
# Worst price of the second round

If i of the m silences are shared, put j=m−i. When i is at most
half of m, leave k positions unmarked so that i+k is the central
index of row m of Pascal's triangle. The ratio of the two relevant
list factors then reduces to a ratio in that row.
-/

@[expose] public section

noncomputable section

namespace TruthMines.BMC.Payload

open Finset Filter Real
open scoped Classical

variable {m n i j k : ℕ} {r : ℝ}

def price (r : ℝ) := r + log (1 + exp r) - log 2

theorem price_lower (r : ℝ) : 3*r ≤ 2*price r := by
  have he : 2^2*exp r ≤ (1+exp r)^2 := by nlinarith only [sq_nonneg (exp r - 1)]
  have hh := log_le_log (by positivity) he
  rw [log_mul (by positivity) (by positivity),log_pow,log_pow,log_exp] at hh
  unfold price
  push_cast at hh
  linarith

theorem price_upper (hr : 0 ≤ r) : price r ≤ 2*r := by
  have he : 1+exp r ≤ 2*exp r := by linarith only [one_le_exp hr]
  have hh := log_le_log (by positivity) he
  rw [log_mul (by positivity) (by positivity),log_exp] at hh
  unfold price
  linarith

private theorem central (m : ℕ) :
    m*log 2 ≤ log ((m : ℝ)+1) + log (m.choose (m/2)) := by
  have hh : 2^m ≤ (m+1)*m.choose (m/2) := by
    rw [← Nat.sum_range_choose]
    exact (sum_le_sum (s := range (m+1)) (fun a _ ↦ Nat.choose_le_middle a m)).trans_eq
      (by simp)
  have hc := Nat.choose_pos (show m/2 ≤ m by omega)
  have he := log_le_log (by positivity) (show (2:ℝ)^m ≤ ((m:ℝ)+1)*m.choose (m/2) by
    exact_mod_cast hh)
  rwa [log_mul (by positivity) (by positivity),log_pow] at he

private theorem single (hi : i ≤ m) (r : ℝ) :
    log (m.choose i) + (↑(m-i) : ℝ)*r ≤ m * log (1+exp r) := by
  have hc := Nat.choose_pos hi
  have hh : exp r ^ (m-i) * m.choose i ≤ (1+exp r)^m := by
    rw [add_pow]
    simpa only [one_pow,one_mul] using
      (single_le_sum (f := fun a ↦ (1:ℝ)^a * exp r^(m-a) * m.choose a)
        (fun a _ ↦ by positivity) (mem_range.mpr (show i < m+1 by omega)))
  have he := log_le_log (by positivity) hh
  rw [log_mul (by positivity) (by positivity),log_pow,log_pow,log_exp] at he
  linarith

theorem ratio (hi : i ≤ m) (hk : k ≤ m-i) :
    log ((i+k).choose k) - log ((m-i).choose k) =
    log (m.choose i) - log (m.choose (i+k)) := by
  have ha := Nat.choose_pos (show i+k ≤ m by omega)
  have hb := Nat.choose_pos (show k ≤ i+k by omega)
  have hc := Nat.choose_pos hi
  have hd := Nat.choose_pos hk
  have hh := Nat.choose_mul (n := m) (k := i+k) (s := i) (by omega)
  rw [← Nat.choose_symm (show i ≤ i+k by omega),Nat.add_sub_cancel_left] at hh
  have he := congrArg (fun z : ℕ ↦ log z) hh
  simp only [Nat.cast_mul,log_mul (by positivity : (m.choose (i+k) : ℝ) ≠ 0)
    (by positivity : ((i+k).choose k : ℝ) ≠ 0),
    log_mul (by positivity : (m.choose i : ℝ) ≠ 0)
      (by positivity : ((m-i).choose k : ℝ) ≠ 0)] at he
  linarith

theorem balance (hj : j ≤ m) (hr : 0 ≤ r) :
    ∃ k ≤ j, log ((m-j+k).choose k) - log (j.choose k) + (m+(j:ℝ))*r ≤
      m*price r + log ((m:ℝ)+1) := by
  let i := m-j
  have hi : i ≤ m := Nat.sub_le ..
  have hij : m-i = j := by unfold i; omega
  by_cases hh : i ≤ m/2
  · let k := m/2-i
    have hk : k ≤ j := by unfold k; omega
    refine ⟨k,hk,?_⟩
    have he := ratio hi (show k ≤ m-i by omega)
    rw [hij,show i+k = m/2 by unfold k; omega] at he
    have hs := single hi r
    rw [hij] at hs
    change log ((i+k).choose k) - log (j.choose k) + _ ≤ _
    rw [show i+k = m/2 by unfold k; omega,he]
    unfold price
    linarith only [central m,hs]
  refine ⟨0,Nat.zero_le _,?_⟩
  simp only [Nat.choose_zero_right,Nat.cast_one,log_one]
  have ht : 2*(j:ℝ) ≤ m := by exact_mod_cast (show 2*j ≤ m by omega)
  linarith only [mul_le_mul_of_nonneg_right ht hr,
    mul_le_mul_of_nonneg_left (price_lower r) (Nat.cast_nonneg (α := ℝ) m),
    log_nonneg (show 1 ≤ (m:ℝ)+1 by simp)]


end TruthMines.BMC.Payload
