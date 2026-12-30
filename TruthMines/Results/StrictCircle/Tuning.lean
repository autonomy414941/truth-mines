module

public import TruthMines.Core.Combinatorics.Pentagon
public import TruthMines.Results.StrictCircle.SmallSet
public import TruthMines.Results.StrictCircle.Witness
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Choose r > 1 just inside the small-set range and amplify its
saving by taking the k-th power. The growth factor 1+c will work
both for small ordinary pair counts and for the derivative argument. -/

@[expose] public noncomputable section

open scoped Classical
open Finset TruthMines.Core.Combinatorics.Pentagon Real
namespace TruthMines.Results.StrictCircle

structure Tuning (k : ℕ) (r c : ℝ) : Prop where
  length : 0 < k
  exp : 1 < r
  cost : (k : ℝ)*r*199999 + 2*200000 ≤ k*200000
  pos : 0 < c
  small : 4000000 * c ≤ 1
  price : 30 * c ≤ bonus r ^ k

theorem tuning : ∃ k r c, Tuning k r c := by
  let r : ℝ := 1000001/1000000
  have hr : 1 < r := by norm_num [r]
  let k : ℕ := 1000000
  let c := min (1/4000000) (bonus r ^ k / 30)
  have p := bonus_pos hr
  have h : 0 < c := by unfold c; positivity
  exact ⟨k,r,c,by decide,hr,by norm_num [k,r],h,
    by linarith [show c ≤ 1/4000000 from min_le_left _ _],
    by rw [mul_comm]; exact (le_div_iff₀ (by norm_num : (0 : ℝ) < 30)).mp (min_le_right _ _)⟩

namespace Tuning

variable {k n : ℕ} {r c : ℝ} (h : Tuning k r c) {s t : Finset (Vec n)}

include h in
theorem reserve (s t : Finset (Vec n)) : ratio r s t ^ k ≤ joint s t ^ 2 := by
  rcases (joint_nonneg s t).eq_or_lt with q|p
  · simp [ratio,← q,zero_pow h.length.ne']
  have w := p.trans_le (joint_pool _ _)
  have nn : log (joint s t) ≤ 0 := log_nonpos p.le ((joint_left s t).trans (mass_le_one s))
  have hr : 0 < r := by linarith [h.exp]
  have hk : (0 : ℝ) < k := Nat.cast_pos.mpr h.length
  have u := mul_le_mul_of_nonneg_left (pool_log p) (mul_pos hk hr).le
  have v := mul_le_mul_of_nonpos_right h.cost nn
  unfold ratio
  rw [← log_le_log_iff (by positivity) (by positivity),log_pow,log_pow,log_div p.ne'
    (by positivity : pool s t ^ r ≠ 0),log_rpow w]
  push_cast
  linarith only [u,v]

include h in
theorem initial (s t : Finset (Vec n)) : ratio r s t ^ k ≤ joint s t :=
  (h.reserve _ _).trans (sq_le (joint_nonneg s t) ((joint_left s t).trans (mass_le_one s)))

include h in
theorem tiny (p : 0 < joint s t) (u : (n : ℝ) ≤ -4000000 * log (joint s t)) {z : ℝ}
    (hz : 0 ≤ z) (hz' : z ≤ 1) : (1+c*z)^n * ratio r s t ^ k ≤ joint s t := by
  have hc := h.pos
  have a : 0 < 1+c*z := by positivity
  have b : log (1+c*z) ≤ 1/4000000 := by
    linarith [log_le_sub_one_of_pos a, h.small, mul_le_of_le_one_right hc.le hz']
  have v : (1+c*z)^n * joint s t ≤ 1 := by
    rw [← log_le_log_iff (by positivity) zero_lt_one, log_one, log_mul (by positivity) p.ne',
      log_pow]
    linarith [mul_le_mul_of_nonneg_left b (Nat.cast_nonneg n)]
  refine (mul_le_mul_of_nonneg_left (h.reserve _ _) (pow_nonneg a.le _)).trans ?_
  rw [sq,← mul_assoc]
  exact mul_le_of_le_one_left p.le v

end Tuning

end TruthMines.Results.StrictCircle
