module

public import TruthMines.Results.SparseMahler.FirstMode
public import TruthMines.Results.SparseMahler.DivisorModes
public import TruthMines.Results.SparseMahler.TorsionExpansion

/-!
# Collecting the constants

The signed expansion costs at most 2^(5 k²). The endpoint ratio of one
interval is at most 2^(15 k²), and we use 2048 k² intervals.
-/

@[expose] public noncomputable section

namespace TruthMines.Results.SparseMahler

open Finset

private lemma period_le (k : ℕ) : period k ≤ 2 ^ (k^2) := by
  calc
    _ ≤ ∏ _i ∈ Icc 1 k, k := prod_le_prod fun i hi ↦ (mem_Icc.mp hi).2
    _ = k ^ k := by simp
    _ ≤ (2^k)^k := Nat.pow_le_pow_left Nat.lt_two_pow_self.le _
    _ = _ := by rw [← pow_mul,sq]

private lemma budget_le (k : ℕ) : polygonBudget k ≤ (2 ^ (k^2)) ^ 5 := by
  let t := 2 ^ (k^2)
  have hk : k ≤ t := Nat.lt_two_pow_self.le.trans
    (Nat.pow_le_pow_right (by decide) (Nat.le_self_pow (by decide : 2 ≠ 0) k))
  have h3 : 3^(k^2) ≤ t^2 := by
    unfold t
    rw [← pow_mul,mul_comm (k^2),pow_mul]
    exact Nat.pow_le_pow_left (by decide) _
  apply le_trans (Nat.mul_le_mul h3 (Nat.mul_le_mul (period_le k)
    (Nat.mul_le_mul (period_le k) hk)))
  change t^2 * (t * (t * t)) ≤ t^5
  exact le_of_eq (by ring)

private lemma ratio_le {k : ℕ} (hk : 0 < k) :
    ratio k (polygonBudget k) ≤ (2 ^ (k^2)) ^ 15 := by
  let t := 2 ^ (k^2)
  have ht : 2 ≤ t := Nat.le_self_pow (by positivity) _
  have hkt : k ≤ t := (Nat.le_self_pow (by decide : 2 ≠ 0) k).trans Nat.lt_two_pow_self.le
  have ha : k + 2 ≤ t^2 := by nlinarith
  have hb : 4 * polygonBudget k * polygonBudget k + 1 ≤ t^13 := by
    have hc : 5 ≤ t^3 := (by decide : 5 ≤ 2^3).trans (Nat.pow_le_pow_left ht _)
    have hd : polygonBudget k ≤ t^5 := budget_le k
    have he := Nat.mul_le_mul hc (Nat.mul_le_mul hd hd)
    have h1 := Nat.pow_le_pow_left (show 1 ≤ polygonBudget k from budget_pos hk) 2
    nlinarith
  exact (Nat.mul_le_mul ha hb).trans_eq (by change t^2 * t^13 = t^15; ring)

private lemma natural_bound {k : ℕ} (hk : 0 < k) :
    10^20 * (10*k)^16 * spanFactor k (polygonBudget k) ≤ 2 ^ (32768*k^4) := by
  let t := 2 ^ (k^2)
  have ht : 2 ≤ t := Nat.le_self_pow (by positivity) _
  have hkt : k ≤ t := (Nat.le_self_pow (by decide : 2 ≠ 0) k).trans Nat.lt_two_pow_self.le
  have ht4 : 10 ≤ t^4 := (by decide : 10 ≤ 2^4).trans (Nat.pow_le_pow_left ht _)
  have hh : 10^20 * (10*k)^16 ≤ t^160 := by
    apply (Nat.mul_le_mul (Nat.pow_le_pow_left ht4 20)
      (Nat.pow_le_pow_left (Nat.mul_le_mul ht4 hkt) 16)).trans_eq
    ring
  have h4 : 4 ≤ t^2 := Nat.pow_le_pow_left ht 2
  have hspan : spanFactor k (polygonBudget k) ≤ (t^15)^(2048*k^2) * t^2 :=
    Nat.mul_le_mul (Nat.pow_le_pow_left (ratio_le hk) _) h4
  apply (Nat.mul_le_mul hh hspan).trans
  rw [← pow_mul t 15,← pow_add,← pow_add]
  unfold t
  rw [← pow_mul]
  apply Nat.pow_le_pow_right (by decide)
  linarith [Nat.pow_le_pow_right hk (show 2 ≤ 4 by decide), Nat.zero_le (k^4)]

theorem complexity_bound {k : ℕ} (hk : 0 < k) :
    heightFactor (10 * k) * (spanFactor k (polygonBudget k) : ℝ) ≤
      2 ^ (32768*k^4) := by
  unfold heightFactor
  exact_mod_cast natural_bound hk

end TruthMines.Results.SparseMahler
