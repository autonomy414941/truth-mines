/-
Copyright (c) 2026 Truth Mines. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TruthMines.Results.NonOverlappingCodes.TwoLevel.Shape

/-!
# Signs at the two rounding boundaries

Write k = x(a+x) and normalize by a+x. The derivative in these
coordinates consists of a quadratic main term and the contribution from
the small negative characteristic root. We keep the latter in the
calculation, including when x is arbitrarily close to zero.
-/

@[expose] public section

namespace TruthMines.NonOverlappingCodes.TwoLevel

private lemma trial_exact (u d : ℝ) (j : ℕ) :
    (1+u) * trial u d u j = d - (1+u+d)*(-u)^j := by
  induction j with
  | zero => rw [trial]; ring
  | succ j ih =>
    rw [trial_same, pow_succ]
    linarith only [congrArg (fun x => -u*x) ih]

private lemma slope_exact (u d : ℝ) (j : ℕ) :
    (1+u)^3 * slope u d u (j+1) =
      (((j:ℝ)-1)*d-1) + u*(((j:ℝ)+1)*d-1) +
      (-u)^j * (((j:ℝ)+1)*(1+u)*(1+u+d)-u*(1+u+2*d)) := by
  induction j using Nat.twoStepInduction with
  | zero | one => norm_num [slope, trial]; ring
  | more j h0 h1 =>
    have ht := trial_exact u d (j+1)
    rw [slope, mul_add, mul_add]
    rw [mul_left_comm _ (1-u), mul_left_comm ((1+u)^3) u, h1, h0]
    rw [show (1+u)^3 * trial u d u (j+1) = (1+u)^2 * (d-(1+u+d)*(-u)^(j+1)) by
      rw [← ht]; ring]
    simp only [pow_succ (-u), Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
    ring

private lemma main_formula {a b x u d : ℝ} (n : ℕ) (hn : 1 ≤ n)
    (hu : u*(a+x) = x) (hd : d*(a+x) = b-x) :
    (a+x)^2 * (1+u)^3 * slope u d u n =
      (((n:ℝ)-2)*b - a - ((n:ℝ)-1)*x)*(a+2*x) + 2*x*(b-x) +
      (a+x)^2 * (-u)^(n-1) * (n*(1+u)*(1+u+d)-u*(1+u+2*d)) := by
  have he := slope_exact u d (n-1)
  rw [Nat.sub_add_cancel hn, Nat.cast_sub hn, Nat.cast_one] at he
  rw [mul_assoc, he]
  have h2 : (a+x)^2*(u*d) = x*(b-x) := by
    calc
      _ = (u*(a+x))*(d*(a+x)) := by ring
      _ = _ := by rw [hu, hd]
  have h3 : (a+x)^2*u = (a+x)*x := by
    linarith only [congrArg (fun w => (a+x)*w) hu]
  have h4 : (a+x)^2*d = (a+x)*(b-x) := by
    linarith only [congrArg (fun w => (a+x)*w) hd]
  linarith only [h2, h3, h4, congrArg (fun w => (n:ℝ)*w) h2, congrArg (fun w => (n:ℝ)*w) h4]

private lemma small_root_bound {n : ℕ} {a x u d : ℝ} (hn : 6 ≤ n)
    (hx : 0 ≤ x) (hx1 : x ≤ 1) (hu : 0 ≤ u) (hun : (n:ℝ)*u ≤ 1)
    (hu' : u*(a+x) = x) (hd : 0 ≤ d) (hd1 : d ≤ 2/5) :
    |(a+x)^2 * (-u)^(n-1) * (n*(1+u)*(1+u+d)-u*(1+u+2*d))| ≤ x/8 := by
  have hn' : 6 ≤ (n:ℝ) := by exact_mod_cast hn
  have hu1 : u ≤ 1/6 := by nlinarith
  have hw : |(n:ℝ)*(1+u)*(1+u+d)-u*(1+u+2*d)| ≤ 2*n := by
    have hh : 1 ≤ (1+u)*(1+u+d) := by nlinarith
    have hh' : (1+u)*(1+u+d) ≤ 2 := by
      nlinarith [mul_le_mul hu1 hd1 hd (by norm_num : (0:ℝ) ≤ 1/6)]
    rw [abs_le]
    constructor
    · have hsmall : u*(1+u+2*d) ≤ 1 := by
        nlinarith [mul_le_mul hu1 hd1 hd (by norm_num : (0:ℝ) ≤ 1/6)]
      linarith [mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg (α := ℝ) n)]
    · linarith [mul_le_mul_of_nonneg_left hh' (Nat.cast_nonneg (α := ℝ) n),
        show 0 ≤ u*(1+u+2*d) by positivity]
  have hp : u^(n-4) ≤ 1/36 := by
    calc
      _ ≤ u^2 := pow_le_pow_of_le_one hu (by linarith) (by omega)
      _ ≤ 1/36 := by nlinarith
  rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg _), abs_pow, abs_neg, abs_of_nonneg hu,
    show n-1 = 2+1+(n-4) by omega, pow_add, pow_succ u 2]
  calc
    _ ≤ (a+x)^2 * (u^2*u*u^(n-4)) * (2*n) := by gcongr
    _ = x^2 * ((n:ℝ)*u) * u^(n-4) * 2 := by
      rw [show x^2 = (u*(a+x))^2 from congrArg (·^2) hu'.symm]
      ring
    _ ≤ x * 1 * (1/36) * 2 := by
      have hh : x^2 ≤ x := by nlinarith
      gcongr
    _ ≤ x/8 := by linarith

/-- Conditions on the chosen alphabet split, in real arithmetic. -/
structure Band (n : ℕ) (a b : ℝ) : Prop where
  length : 6 ≤ n
  large : (n:ℝ) ≤ a
  small : 2 ≤ b
  gap : b = 2 ∨ 3 ≤ b
  first : ((n:ℝ)-1)*(b-1) ≤ a

/-- The nonnegative part of the predicted shift in the characteristic root. -/
noncomputable def offset (n : ℕ) (a b : ℝ) : ℝ :=
  max 0 ((((n:ℝ)-2)*b-a)/((n:ℝ)-1))

namespace Band

variable {n : ℕ} {a b : ℝ} (h : Band n a b)
include h

lemma n6 : 6 ≤ (n:ℝ) := by exact_mod_cast h.length

lemma apos : 0 < a := by linarith [h.n6, h.large]

lemma bsmall : 5*b ≤ 2*a := by nlinarith [h.n6, h.first, h.small]

lemma moderate : ((n:ℝ)-4)*b ≤ 2*a := by nlinarith [h.first, h.small, h.n6]

omit h in
lemma offset_nonneg (n : ℕ) (a b : ℝ) : 0 ≤ offset n a b := le_max_left _ _

lemma offset_le : ((n:ℝ)-1) * offset n a b ≤ (n:ℝ)-1-b ∨ offset n a b = 0 := by
  have hn : 0 < (n:ℝ)-1 := by linarith [h.n6]
  unfold offset
  rcases le_total ((((n:ℝ)-2)*b-a)/((n:ℝ)-1)) 0 with he | he
  · right; rw [max_eq_left he]
  · left
    rw [max_eq_right he, mul_div_cancel₀ _ hn.ne']
    linarith [h.first]

lemma offset_lt_one : offset n a b < 1 := by
  rcases h.offset_le with he | he
  · nlinarith [h.small, h.n6]
  · linarith

private lemma error {x u d : ℝ} (hx : 0 ≤ x) (hx1 : x ≤ 1) (hu : u*(a+x) = x)
    (hd : d*(a+x) = b-x) :
    |(a+x)^2 * (1+u)^3 * slope u d u n -
      ((((n:ℝ)-2)*b - a - ((n:ℝ)-1)*x)*(a+2*x) + 2*x*(b-x))| ≤ x/8 := by
  have ht : 0 < a+x := by linarith [h.apos]
  have hu0 : 0 ≤ u := nonneg_of_mul_nonneg_left (hu.trans_ge hx) ht
  have hd0 : 0 ≤ d := nonneg_of_mul_nonneg_left (hd.trans_ge (by linarith [h.small])) ht
  rw [main_formula n (by have := h.length; omega) hu hd, add_sub_cancel_left]
  refine small_root_bound h.length hx hx1 hu0 ?_ hu hd0 ?_
  · nlinarith [h.large, mul_nonneg hu0 hx]
  · nlinarith [h.bsmall]

private lemma main_upper {x : ℝ} (hx : 0 ≤ x) (hx1 : x ≤ 1)
    (hk : offset n a b * (a + offset n a b) + 1/2 ≤ x*(a+x)) :
    (((n:ℝ)-2)*b-a-((n:ℝ)-1)*x)*(a+2*x) + 2*x*(b-x) ≤ -x/8 := by
  let y := offset n a b
  let r := (n:ℝ)-1
  let w := x*(a+x) - y*(a+y)
  have hr : 5 ≤ r := by unfold r; linarith [h.n6]
  have hw : 1/2 ≤ w := by unfold w y; linarith
  have hy : 0 ≤ y := offset_nonneg n a b
  have hap := h.apos
  have hxy : y ≤ x := by
    by_contra! hlt
    have ht : x*(a+x) ≤ y*(a+y) := by gcongr
    unfold w at hw
    linarith
  have hminor : (n-2:ℝ)*b-a ≤ r*y := by
    have hr' : 0 < r := by linarith
    have hh : ((n-2:ℝ)*b-a)/r ≤ y := le_max_right _ _
    rw [div_le_iff₀ hr'] at hh
    linarith
  have hmain : (((n:ℝ)-2)*b-a-((n:ℝ)-1)*x)*(a+2*x) ≤ -r*w := by
    have hh : ((n-2:ℝ)*b-a-r*x)*(a+2*x) ≤ (r*y-r*x)*(a+2*x) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    change ((n-2:ℝ)*b-a-r*x)*(a+2*x) ≤ _
    unfold w
    linarith only [hh, mul_nonneg (by linarith : 0 ≤ r) (sq_nonneg (x-y))]
  rcases h.gap with he | hb
  · rw [he] at hmain ⊢
    linarith [mul_le_mul hr hw (by norm_num : (0:ℝ) ≤ 1/2) (by linarith : 0 ≤ r),
      sq_nonneg (1-x)]
  by_cases hy0 : y = 0
  · have hh : (n-2:ℝ)*b-a ≤ 0 := by rw [hy0] at hminor; linarith
    have hab : 2*b + 1 ≤ r*a := by nlinarith [h.bsmall, h.apos, h.large, h.n6]
    have hw' : x*(a+x) = w := by simp [w, hy0]
    linarith [mul_nonneg (sub_nonneg.mpr hab) hx, mul_nonneg (by linarith : 0 ≤ r) (sq_nonneg x),
      mul_nonpos_of_nonpos_of_nonneg hh (show 0 ≤ a+2*x by positivity), sq_nonneg x]
  have hby : b ≤ r*(1-y) := by
    rcases h.offset_le with he | he
    · change r*y ≤ r-b at he
      linarith
    · exact (hy0 he).elim
  have hax : 2*r ≤ a := by unfold r; nlinarith [h.first, h.n6]
  have hdx : 2*r*(x-y) ≤ w := by
    have hh : 2*r ≤ a+x+y := by linarith
    unfold w
    linarith [mul_nonneg (sub_nonneg.mpr hh) (sub_nonneg.mpr hxy)]
  linarith only [hmain, mul_le_mul_of_nonneg_left hby hx, mul_le_mul_of_nonneg_left hdx hx,
    mul_nonneg (sub_nonneg.mpr hw) (show 0 ≤ r-x by linarith),
    mul_nonneg (sub_nonneg.mpr hr) (sq_nonneg (x-1/2)), sq_nonneg (x-7/16), hx1]

theorem slope_nonpos {x u d : ℝ} (hx : 0 ≤ x) (hx1 : x ≤ 1) (hu : u*(a+x) = x)
    (hd : d*(a+x) = b-x)
    (hk : offset n a b * (a + offset n a b) + 1/2 ≤ x*(a+x)) :
    slope u d u n ≤ 0 := by
  have ht : 0 < a+x := by linarith [h.apos]
  have hu0 : 0 ≤ u := nonneg_of_mul_nonneg_left (hu.trans_ge hx) ht
  apply nonpos_of_mul_nonpos_right _ (show 0 < (a+x)^2 * (1+u)^3 by positivity)
  linarith [(abs_le.mp (h.error hx hx1 hu hd)).2, h.main_upper hx hx1 hk]

theorem slope_nonneg {x u d : ℝ} (hx : 0 ≤ x) (hx1 : x ≤ 1) (hu : u*(a+x) = x)
    (hd : d*(a+x) = b-x) (hk0 : 0 < x*(a+x))
    (hk : x*(a+x) ≤ offset n a b * (a + offset n a b)) :
    0 ≤ slope u d u n := by
  have ht : 0 < a+x := by linarith [h.apos]
  have hu0 : 0 ≤ u := nonneg_of_mul_nonneg_left (hu.trans_ge hx) ht
  have hxy : x ≤ offset n a b := by
    by_contra! hlt
    linarith [mul_pos (sub_pos.mpr hlt) (show 0 < a+x+offset n a b by
      linarith [offset_nonneg n a b])]
  have hy : 0 < offset n a b := by
    by_contra! hneg
    rw [le_antisymm hneg (offset_nonneg n a b)] at hk
    linarith
  have hmain : ((n:ℝ)-1)*x ≤ ((n:ℝ)-2)*b - a := by
    have hh : 0 < (n:ℝ)-1 := by linarith [h.n6]
    unfold offset at hxy hy
    rw [max_eq_right (by exact ((lt_max_iff.mp hy).resolve_left (lt_irrefl _)).le : 0 ≤ (((n:ℝ)-2)*b-a)/((n:ℝ)-1))] at hxy
    linarith [(le_div_iff₀ hh).mp hxy]
  apply nonneg_of_mul_nonneg_right _ (show 0 < (a+x)^2 * (1+u)^3 by positivity)
  linarith [(abs_le.mp (h.error hx hx1 hu hd)).1,
    mul_nonneg (sub_nonneg.mpr hmain) (show 0 ≤ a+2*x by linarith),
    mul_nonneg hx (show 0 ≤ b-x-1 by linarith [h.small])]

end Band

end TruthMines.NonOverlappingCodes.TwoLevel
