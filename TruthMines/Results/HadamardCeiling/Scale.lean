module

public import TruthMines.Results.HadamardCeiling.Construction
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

/-!
The number of horizontal layers can grow, since their label count
grows much faster. The errors in the leading coefficient are summable.
-/

private theorem fourth_power {q : ℝ} (hq : 1 ≤ q) :
    (1+1/q)^4 ≤ 1+15/q := by
  have hq' : 0 < q := by linarith
  have hi : 0 ≤ 1/q := by positivity
  have hj : 1/q ≤ 1 := (div_le_iff₀ hq').2 (by linarith)
  have h2 := mul_nonneg hi (sub_nonneg.mpr hj)
  have ha : (1+1/q)^2 ≤ 1+3*(1/q) := by nlinarith
  rw [show (1+1/q)^4 = ((1+1/q)^2)^2 by ring]
  refine (pow_le_pow_left₀ (sq_nonneg _) ha 2).trans ?_
  rw [show 15/q = 15*(1/q) by ring]
  nlinarith

private theorem principal {m n s t q D M : ℝ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hs : 1 ≤ s) (ht : t ≤ s) (hq : 1 ≤ q)
    (hD : 0 ≤ D) (hM : 1 ≤ M) (hcost : D*s ≤ M*n) :
    bigK m q * ((1+1/q)*D/q) * (q*s+t) ≤ (1+15/q)*M*((m+1)*n) := by
  have hq' : 0 < q := by linarith
  have hs' : 0 < s := by linarith
  have hm' : 0 < m := by linarith
  have hM' : 0 < M := by linarith
  have hn' : 0 < n := by linarith
  have hsize : q*s+t ≤ (1+1/q)*s*q := by
    have he : (1+1/q)*s*q = q*s+s := by field_simp
    rw [he]
    linarith
  unfold bigK
  calc
    _ ≤ (1+1/q)^2*(m+1)*((1+1/q)*D/q)*((1+1/q)*s*q) := by gcongr
    _ = (1+1/q)^4*(m+1)*(D*s) := by field_simp
    _ ≤ (1+15/q)*(m+1)*(M*n) := by gcongr; exact fourth_power hq
    _ = _ := by ring

private theorem side_costs {m n w q C M : ℝ} (hm : 1 ≤ m) (hw : 1 ≤ w)
    (hq : 1 ≤ q) (hC : 0 ≤ C) (hM : 1 ≤ M)
    (hcost : C ≤ M*m) (hsize : q^3*m*w^2 ≤ n) :
    (bigK m q + smallK m q) * (4*(q+1)) * w^2 +
      smallK m q * ((1+1/q)*C) * w ≤ (272/q)*M*((m+1)*n) := by
  have hq' : 0 < q := by linarith
  have hw' : 0 < w := by linarith
  have hm' : 0 < m := by linarith
  have hM' : 0 < M := by linarith
  have ha : 1+1/q ≤ 2 := by rw [← le_sub_iff_add_le']; exact (div_le_iff₀ hq').2 (by linarith)
  have hb : 4*(q+1) ≤ 8*q := by linarith
  have hA : bigK m q ≤ 4*q*(m+1) := by
    unfold bigK
    exact mul_le_mul_of_nonneg_right
      ((pow_le_pow_left₀ (by positivity) ha 2).trans (by linarith)) (by positivity)
  have hB : smallK m q ≤ 24*q*(m+1) := by
    have h : (1+1/q)*(m+1)+1 ≤ 3*(m+1) := by
      nlinarith [mul_le_mul_of_nonneg_right ha (show 0 ≤ m+1 by positivity)]
    unfold smallK
    rw [mul_assoc _ 4]
    refine (mul_le_mul h hb (by positivity) (by positivity)).trans ?_
    exact le_of_eq (by ring)
  have hc : bigK m q + smallK m q ≤ 28*q*(m+1) := by linarith
  have hsmall : 0 ≤ smallK m q := by unfold smallK; positivity
  have hbig : 0 ≤ bigK m q := by unfold bigK; positivity
  have h1 : (bigK m q+smallK m q)*(4*(q+1))*w^2 ≤
      28*q*(m+1)*(8*q)*w^2*(M*m) := by
    refine le_trans ?_ (le_mul_of_one_le_right (by positivity) (one_le_mul_of_one_le_of_one_le hM hm))
    gcongr
  have h2 : smallK m q*((1+1/q)*C)*w ≤ 24*q*(m+1)*(2*(M*m))*w*(q*w) := by
    refine le_trans ?_ (le_mul_of_one_le_right (by positivity) (one_le_mul_of_one_le_of_one_le hq hw))
    gcongr
  calc
    _ ≤ _ := add_le_add h1 h2
    _ = (272/q)*M*((m+1)*(q^3*m*w^2)) := by field_simp; ring
    _ ≤ _ := by gcongr


theorem join_estimate {m n s t q C D M : ℝ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hs : 1 ≤ s) (ht : 1 ≤ t) (hts : t ≤ s) (hq : 1 ≤ q)
    (hC : 0 ≤ C) (hD : 0 ≤ D) (hM : 1 ≤ M)
    (hc : C*t ≤ M*m) (hd : D*s ≤ M*n) (hsize : q^3*m*(q*s+t)^2 ≤ n) :
    joinCost m q (q*s+t) C D * (q*s+t) ≤
      (1+287/q)*M*((m+1)*n+m) := by
  have hq' : 0 < q := by linarith
  have hM' : 0 < M := by linarith
  have hs' : 1 ≤ q*s+t := by linarith [one_le_mul_of_one_le_of_one_le hq hs]
  have h1 := principal hm hn hs hts hq hD hM hd
  have h2 := side_costs hm hs' hq hC hM ((le_mul_of_one_le_right hC ht).trans hc) hsize
  unfold joinCost through
  rw [div_one]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (show (m+1)*n ≤ (m+1)*n+m by linarith) (show 0 ≤ (1+287/q)*M by positivity))
  rw [show 287/q = 15/q + 272/q by ring]
  linarith only [h1,h2]


end TruthMines.Results.HadamardCeiling
