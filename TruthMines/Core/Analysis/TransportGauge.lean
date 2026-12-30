module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Increasing transport costs between two power laws

The lower exponent is one. The upper exponent can vary. The auxiliary
slope is recorded so that powers admit a formula valid also at the origin.
-/

@[expose] public section

open Set Metric

noncomputable section

namespace TruthMines.Core.Analysis.TransportDual

structure Gauge where
  cost : ℝ → ℝ
  continuous : Continuous cost
  zero : cost 0 = 0
  pos : ∀ {r}, 0 < r → 0 < cost r
  p : ℕ
  hp : 0 < p
  lower : ∀ {r s}, 0 ≤ r → r ≤ s → cost r * s ≤ cost s * r
  upper : ∀ {r s}, 0 ≤ r → r ≤ s → cost s * r^p ≤ cost r * s^p
  slope : ℝ → ℝ
  normalize : ∀ {r}, 0 < r → slope r * r = 272^p * cost r

namespace Gauge

variable (G : Gauge)

lemma nonneg {r : ℝ} (h : 0 ≤ r) : 0 ≤ G.cost r := by
  rcases h.eq_or_lt with rfl | h
  · exact G.zero.ge
  · exact (G.pos h).le

lemma strict {r s : ℝ} (h : 0 ≤ r) (hrs : r < s) : G.cost r < G.cost s :=
  lt_of_mul_lt_mul_right ((G.lower h hrs.le).trans_lt
    (mul_lt_mul_of_pos_left hrs (G.pos (h.trans_lt hrs)))) (h.trans hrs.le)

lemma mono {r s : ℝ} (h : 0 ≤ r) (hrs : r ≤ s) : G.cost r ≤ G.cost s := by
  rcases hrs.eq_or_lt with rfl | hrs
  · rfl
  · exact (G.strict h hrs).le

lemma double {r : ℝ} (h : 0 ≤ r) : 2 * G.cost r ≤ G.cost (2*r) := by
  rcases h.eq_or_lt with rfl | h
  · simp [G.zero]
  apply le_of_mul_le_mul_right _ h
  linarith [G.lower h.le (show r ≤ 2*r by linarith)]

lemma growth {r t : ℝ} (h : 0 < r) (ht : 1 ≤ t) :
    G.cost (t*r) ≤ t^G.p * G.cost r := by
  have he := G.upper h.le (le_mul_of_one_le_left h.le ht)
  rw [mul_pow] at he
  exact le_of_mul_le_mul_right (he.trans_eq (by ring)) (pow_pos h _)

lemma slope_pos {r : ℝ} (h : 0 < r) : 0 < G.slope r :=
  pos_of_mul_pos_left (by rw [G.normalize h]; exact mul_pos (by positivity) (G.pos h)) h.le

lemma power_diff {u v : ℝ} (hu : 0 ≤ u) (hv : u ≤ v) :
    (G.cost v - G.cost u) * v ≤ G.p * (v-u) * G.cost v := by
  rcases (hu.trans hv).eq_or_lt with h | h
  · have : u = 0 := by linarith
    simp [← h,this]
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero G.hp.ne'
  have e := G.upper hu hv
  have d := (le_abs_self _).trans (abs_pow_sub_pow_le v u G.p)
  rw [abs_of_nonneg (sub_nonneg.mpr hv),abs_of_pos h,abs_of_nonneg hu,max_eq_left hv,
    hm,Nat.succ_sub_one] at d
  rw [hm,pow_succ v] at e
  have a := mul_le_mul_of_nonneg_right d (G.nonneg h.le)
  rw [pow_succ v] at a
  apply le_of_mul_le_mul_right _ (pow_pos h m)
  rw [hm]
  linarith

lemma local_change {u v r : ℝ} (hu : 0 ≤ u) (hv : u ≤ v) (hr : v ≤ 68*r) :
    2 * |G.cost v - G.cost u| ≤ G.slope r * ((v-u)/4) := by
  rw [abs_of_nonneg (sub_nonneg.mpr (G.mono hu hv))]
  rcases (hu.trans hv).eq_or_lt with h | h
  · have : u = 0 := by linarith
    simp [← h,this]
  have hr' : 0 < r := by linarith
  have ht := G.lower h.le hr
  have h1 := G.growth hr' (by norm_num : (1:ℝ) ≤ 68)
  have he : 8 * (G.p:ℝ) * 68^G.p ≤ 68 * 272^G.p := by
    have e : (G.p:ℝ) ≤ 4^G.p := by
      exact_mod_cast (Nat.lt_two_pow_self (n := G.p)).le.trans
        (Nat.pow_le_pow_left (by decide : 2 ≤ 4) _)
    rw [show (272:ℝ) = 4*68 by norm_num,mul_pow,← mul_assoc]
    gcongr; norm_num
  have h2 : 8 * (G.p:ℝ) * G.cost v * r ≤ 272^G.p * G.cost r * v := by
    have a := mul_le_mul_of_nonneg_right he (mul_nonneg (G.pos hr').le h.le)
    have b := mul_le_mul_of_nonneg_left (ht.trans (mul_le_mul_of_nonneg_right h1 h.le))
      (by positivity : 0 ≤ 8*(G.p:ℝ))
    linarith
  have h3 := G.power_diff hu hv
  apply le_of_mul_le_mul_right _ (mul_pos h hr')
  have e := mul_le_mul_of_nonneg_right h3 hr'.le
  have a := mul_le_mul_of_nonneg_left h2 (sub_nonneg.mpr hv)
  have k := congrArg (fun z => z * (v-u) * v) (G.normalize hr')
  linarith

end Gauge

def monomial (m : ℕ) : Gauge where
  cost r := r^(m+1)
  continuous := by fun_prop
  zero := zero_pow (Nat.succ_ne_zero _)
  pos h := pow_pos h _
  p := m+1
  hp := by omega
  lower := by
    intro x y hx hy
    rw [pow_succ,pow_succ]
    have := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hx hy m)
      (mul_nonneg hx (hx.trans hy))
    linarith
  upper := fun _ _ => le_of_eq (mul_comm ..)
  slope r := 272^(m+1) * r^m
  normalize := by intro r _; rw [pow_succ r,mul_assoc]

end TruthMines.Core.Analysis.TransportDual
