module

public import TruthMines.LocalColoring.Profile
import Mathlib.Data.Nat.Choose.Sum

/-!
# Exponential growth for comparable radius and color count

The profile dominates each term of a weighted Delannoy sum. For a
lower bound on the exponential rate, choose two binomial expansions
with a common maximizing index.
-/

@[expose] public section

open Finset

namespace TruthMines.LocalColoring

variable {a b c d j t k : ℕ}

private theorem layer_term (ha : 0 < a) (hbc : a*b ≤ (a+1)*c) {p : ℕ → ℕ}
    (h : ∀ t j, 2*t ≤ j → b^k * d.choose k * t.choose k ≤ c^k * p j)
    (hj : 2*t ≤ j) :
    b^(k+1) * d.choose k * t.choose (k+1) ≤ c^(k+1) * layers a p j := by
  induction t generalizing j with
  | zero => simp
  | succ t ih =>
    obtain ⟨i, rfl⟩ : ∃ i, j = i+2 := ⟨j-2, by omega⟩
    have hi : 2*t ≤ i := by omega
    rw [layers, Nat.choose_succ_succ, Nat.mul_add, Nat.mul_add, add_comm (c^(k+1)*_)]
    refine Nat.add_le_add ?_ (ih hi)
    apply Nat.le_of_mul_le_mul_left _ ha
    have h₁ := Nat.mul_le_mul_right (b^k * d.choose k * t.choose k) hbc
    have h₂ := Nat.mul_le_mul_left ((a+1)*c) (h t i hi)
    have h₃ := Nat.mul_le_mul_left (c^(k+1)) ((gain_le (m := p i) ha).mp le_rfl)
    rw [pow_succ] at h₃
    rw [pow_succ, pow_succ]
    nlinarith only [h₁, h₂, h₃]

private theorem profile_term (ha : 0 < a) (hbc : a*b ≤ (a+1)*c) (hd : 1 ≤ d)
    (k t j : ℕ) (hj : 2*t ≤ j) :
    b^k * d.choose k * t.choose k ≤ c^k * profile a d j := by
  induction d, hd using Nat.le_induction generalizing k t j with
  | base =>
    rw [profile]
    match k with
    | 0 => simp only [pow_zero, Nat.choose_zero_right, mul_one, one_mul]
           exact (by omega : 1 ≤ 2*j+1).trans (le_max_left _ _)
    | 1 =>
      have h : b ≤ 2*c := Nat.le_of_mul_le_mul_left
        (hbc.trans (by nlinarith only [Nat.mul_le_mul_right c (show a+1 ≤ 2*a by omega)])) ha
      simp only [pow_one, Nat.choose_one_right, mul_one]
      calc
        _ ≤ 2*c*t := Nat.mul_le_mul_right _ h
        _ = c*(2*t) := by ring
        _ ≤ _ := Nat.mul_le_mul_left _ ((by omega : 2*t ≤ 2*j+1).trans (le_max_left _ _))
    | i+2 => simp [Nat.choose_eq_zero_of_lt (by omega : 1 < i+2)]
  | succ d hd ih =>
    obtain ⟨d, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show d ≠ 0 by omega)
    rw [profile]
    cases k with
    | zero =>
      have h := ih 0 t j hj
      simp only [Nat.choose_zero_right, pow_zero, one_mul] at h ⊢
      exact h.trans (Nat.le_add_right _ _)
    | succ k =>
      have h := layer_term ha hbc (ih k) hj
      rw [Nat.choose_succ_succ, Nat.mul_add, Nat.add_mul, Nat.mul_add, add_comm]
      exact Nat.add_le_add (ih _ _ _ hj) h

private def term (u v n k : ℕ) := u^k * v^(n-k) * n.choose k

private lemma adjacent (u v n k : ℕ) (hk : k < n) :
    term u v n (k+1) * ((k+1)*v) = term u v n k * ((n-k)*u) := by
  unfold term
  calc
    _ = u^k * u * (v^(n-(k+1))*v) * (n.choose (k+1)*(k+1)) := by
      rw [pow_succ]; ring
    _ = _ := by
      rw [← pow_succ v, show n-(k+1)+1 = n-k by omega, Nat.choose_succ_right_eq]
      ring

private theorem peak {u v n m : ℕ} (hv : 0 < v) (hm : m ≤ n)
    (lo : m*(u+v) ≤ (n+1)*u) (hi : (n+1)*u ≤ (m+1)*(u+v)) :
    (u+v)^n ≤ (n+1)*term u v n m := by
  have up (k : ℕ) (h : k < m) : term u v n k ≤ term u v n (k+1) := by
    apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos (Nat.succ_pos k) hv)
    rw [adjacent u v n k (by omega)]
    apply Nat.mul_le_mul_left
    have hl := (Nat.mul_le_mul_right (u+v) (show k+1 ≤ m by omega)).trans lo
    nlinarith only [hl, congrArg (· * u) (Nat.sub_add_cancel (by omega : k ≤ n))]
  have down (k : ℕ) (h : m ≤ k) (hk : k < n) : term u v n (k+1) ≤ term u v n k := by
    apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos (Nat.succ_pos k) hv)
    rw [adjacent u v n k hk]
    apply Nat.mul_le_mul_left
    have hh := hi.trans (Nat.mul_le_mul_right (u+v) (Nat.succ_le_succ h))
    nlinarith only [hh, congrArg (· * u) (Nat.sub_add_cancel hk.le)]
  calc
    _ = ∑ i ∈ range (n+1), term u v n i := by simp [term, add_pow]
    _ ≤ ∑ _i ∈ range (n+1), term u v n m := by
      apply sum_le_sum
      intro i hi'
      have hi'' : i ≤ n := Nat.le_of_lt_succ (mem_range.mp hi')
      rcases le_total i m with h | h
      · have grow (k : ℕ) (hk : i ≤ k) (hm' : k ≤ m) : term u v n i ≤ term u v n k := by
          induction k, hk using Nat.le_induction with
          | base => exact le_rfl
          | succ k _ ih => exact (ih (by omega)).trans (up k hm')
        exact grow m h le_rfl
      · induction i, h using Nat.le_induction with
        | base => exact le_rfl
        | succ i h ih =>
          exact (down i h hi'').trans (ih (mem_range.mpr (by omega)) (by omega))
    _ = _ := by simp

private theorem mode_le {u v n m : ℕ} (hv : 0 < v) (hm : m = (n+1)*u/(u+v)) : m ≤ n := by
  rw [hm]
  apply Nat.le_of_lt_succ
  exact (Nat.div_lt_iff_lt_mul (by omega : 0 < u+v)).mpr
    (Nat.mul_lt_mul_of_pos_left (by omega) (by omega))

private theorem sum_le_peak {u v n m : ℕ} (hv : 0 < v)
    (hm : m = (n+1)*u/(u+v)) : (u+v)^n ≤ (n+1)*term u v n m := by
  apply peak hv (mode_le hv hm)
  · rw [hm]
    exact Nat.div_mul_le_self _ _
  · rw [hm, Nat.mul_comm (_ / _ + 1)]
    exact (Nat.lt_mul_div_succ _ (by omega)).le

/-- A family of estimates with no rounding of the exponential base.
The last equality puts a mode of both binomial expansions at the same index. -/
theorem profile_ratio (ha : 0 < a) (hd : 1 ≤ d) (hj : 2*t ≤ j) {u v w : ℕ}
    (hv : 0 < v) (hw : 0 < w)
    (hcost : a*u^2 ≤ (a+1)*(v*w)) (hmode : (d+1)*(u+v) = (t+1)*(u+w)) :
    (u+v)^t*(u+w)^d ≤ (t+1)*(d+1)*v^t*w^d*profile a d j := by
  let m := (t+1)*u/(u+v)
  have ht : m = (t+1)*u/(u+v) := rfl
  have he : m = (d+1)*u/(u+w) := by
    calc
      _ = ((d+1)*((t+1)*u))/((d+1)*(u+v)) := (Nat.mul_div_mul_left _ _ (by omega)).symm
      _ = ((t+1)*((d+1)*u))/((t+1)*(u+w)) := by rw [hmode, mul_left_comm (d+1)]
      _ = _ := Nat.mul_div_mul_left _ _ (by omega)
  have h₁ := Nat.mul_le_mul (sum_le_peak hv ht) (sum_le_peak hw he)
  apply h₁.trans
  have h₂ := profile_term ha hcost hd m t j hj
  calc
    _ = (t+1)*(d+1)*v^(t-m)*w^(d-m)*((u^2)^m * d.choose m * t.choose m) := by
      unfold term
      rw [← pow_mul, mul_comm 2, pow_mul]
      ring
    _ ≤ (t+1)*(d+1)*v^(t-m)*w^(d-m)*((v*w)^m * profile a d j) :=
      Nat.mul_le_mul_left _ h₂
    _ = _ := by
      rw [mul_pow]
      have hv' : v^(t-m)*v^m = v^t := by rw [← pow_add, Nat.sub_add_cancel (mode_le hv ht)]
      have hw' : w^(d-m)*w^m = w^d := by rw [← pow_add, Nat.sub_add_cancel (mode_le hw he)]
      rw [← hv', ← hw']
      ring

end TruthMines.LocalColoring
