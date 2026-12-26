module

public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Two ways to erase one coordinate

Let a and b be the two weights on the side to be decoded.
The zero slice of the erasure family must allow decoding each
of these separately. The one slice must allow decoding the union.
Normalize by max(a,b) and a+b, respectively. Both resulting
ratios have linear upper interpolants between the cases of
one empty slice and two equal slices.
-/

@[expose] public section

noncomputable section

namespace TruthMines.Cancellative

open Finset Filter Real
open scoped Classical
def factor (t x y : ℝ) :=
  max (1+y) ((1+x)^t * (1 + y / 2^t))

private theorem chord {t p q a b : ℝ} (ht : 1 ≤ t)
    (hp : 0 ≤ p) (hq : 0 ≤ q) (h : p+q=1) (ha : 0 ≤ a)
    (hb : 0 ≤ b) (he : a ≤ p*1+q*b) : a^t ≤ p+q*b^t := by
  apply (rpow_le_rpow ha he (by linarith)).trans
  simpa only [smul_eq_mul,one_rpow,mul_one] using
    (convexOn_rpow ht).2 (show 1 ∈ Set.Ici (0:ℝ) from zero_le_one)
      (show b ∈ Set.Ici (0:ℝ) from hb) hp hq h

private theorem interpolate {t x y q : ℝ} (ht : 1 ≤ t)
    (hx : 0 ≤ x) (hx' : x ≤ 1) (hy : 0 ≤ y) (hq : 0 ≤ q) (hq' : q ≤ 1) :
    (1+q*x)^t + y*((1+q*x)/(1+q))^t ≤ factor t x y := by
  have hp := sub_nonneg.mpr hq'
  have he : 1-q+q=1 := by ring
  have h₀ := chord ht hp hq he (a := 1+q*x) (by positivity)
    (b := 1+x) (by positivity) (by linarith)
  have hc : (1+q*x)/(1+q) ≤ (1-q)*1+q*((1+x)/2) := by
    rw [div_le_iff₀ (by positivity)]
    linarith only [mul_nonneg (mul_nonneg hp hq) (sub_nonneg.mpr hx')]
  have h₁ := chord ht hp hq he (by positivity) (by positivity) hc
  rw [div_rpow (y := 2) (by positivity) (by norm_num)] at h₁
  refine (add_le_add h₀ (mul_le_mul_of_nonneg_left h₁ hy)).trans ?_
  have h₂ : 1+y ≤ factor t x y := le_max_left ..
  have h₃ : (1+x)^t * (1+y/2^t) ≤ factor t x y := le_max_right ..
  simp only [div_eq_mul_inv] at h₃ ⊢
  linarith only [mul_le_mul_of_nonneg_left h₂ hp,mul_le_mul_of_nonneg_left h₃ hq]

theorem combine {t x y a b c d K : ℝ} (ht : 1 ≤ t)
    (hx : 0 ≤ x) (hx' : x ≤ 1) (hy : 0 ≤ y)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (h₀ : a^t*c ≤ K) (h₁ : b^t*c ≤ K) (h₂ : (a+b)^t*d ≤ K) :
    (a+x*b)^t*(c+y*d) ≤ factor t x y * K := by
  have hk : 0 ≤ K := le_trans (by positivity) h₀
  let m := max a b
  have ha' : a ≤ m := le_max_left ..
  have hb' : b ≤ m := le_max_right ..
  have hm : 0 ≤ m := ha.trans ha'
  have hs : m ≤ a+b := max_le (by linarith) (by linarith)
  have ht' : 0 < t := by linarith
  rcases hm.eq_or_lt with hz|hm
  · have hf : 0 ≤ factor t x y := le_trans (by positivity : 0 ≤ 1+y) (le_max_left ..)
    rw [show a = 0 by linarith,show b = 0 by linarith,mul_zero,add_zero,zero_rpow ht'.ne',zero_mul]
    exact mul_nonneg hf hk
  let q := (a+b-m)/m
  have hq : 0 ≤ q := div_nonneg (sub_nonneg.mpr hs) hm.le
  have hq' : q ≤ 1 := (div_le_iff₀ hm).mpr (by linarith)
  have he : (1+q)*m = a+b := by unfold q; field_simp; ring
  have hw : a+x*b ≤ (1+q*x)*m := by
    have eq : q*m = a+b-m := by unfold q; field_simp
    linarith only [mul_nonneg (sub_nonneg.mpr ha') (sub_nonneg.mpr hx'),congrArg (x*·) eq]
  have hw' : a+x*b ≤ (1+q*x)/(1+q)*(a+b) := by
    rw [← he,← mul_assoc,div_mul_cancel₀ _ (by positivity)]
    exact hw
  have h₃ : m^t*c ≤ K := by
    unfold m
    rcases le_total a b with h|h
    · rwa [max_eq_right h]
    · rwa [max_eq_left h]
  have h₄ := mul_le_mul_of_nonneg_right (rpow_le_rpow (by positivity) hw ht'.le) hc
  have h₅ := mul_le_mul_of_nonneg_right (rpow_le_rpow (by positivity) hw' ht'.le) hd
  rw [mul_rpow (by positivity) hm.le,mul_assoc] at h₄
  rw [mul_rpow (by positivity) (by positivity),mul_assoc] at h₅
  have hu := h₄.trans (mul_le_mul_of_nonneg_left h₃ (by positivity))
  have hv := h₅.trans (mul_le_mul_of_nonneg_left h₂ (by positivity))
  linarith only [hu,mul_le_mul_of_nonneg_left hv hy,
    mul_le_mul_of_nonneg_right (interpolate ht hx hx' hy hq hq') hk]


end TruthMines.Cancellative
