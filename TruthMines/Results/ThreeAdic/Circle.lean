module

public import TruthMines.Results.ThreeAdic.Split

/-!
# Local sizes of the quartic roots

The two traces are real and strictly between −2 and 2, so the roots
have absolute value one. At a finite place a reciprocal pair contributes
at most the size of its trace, truncated below at one.
-/

@[expose] public noncomputable section

namespace TruthMines.Results.ThreeAdic

open Core.NumberTheory.Arith Emb Core.NumberTheory.TotallyPadic

private lemma circle {z : ℂ} {s : ℝ} (hs : s^2 < 4)
    (hz : z^2 - s*z + 1 = 0) : ‖z‖ = 1 := by
  have hr := congrArg Complex.re hz
  have hi := congrArg Complex.im hz
  simp only [sq, Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, Complex.one_re, Complex.zero_re, Complex.add_im, Complex.sub_im,
    Complex.mul_im, Complex.one_im, Complex.zero_im, zero_mul] at hr hi
  have h : (2*z.re-s)*z.im = 0 := by linarith
  rcases mul_eq_zero.mp h with h | h
  · have hn : ‖z‖^2 = 1 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      linear_combination z.re*h - hr
    nlinarith [norm_nonneg z]
  · rw [h] at hr
    nlinarith [sq_nonneg (2*z.re-s)]

private lemma real_trace {s : ℂ} (h : 3*s^2+2*s = 7) :
    ∃ r : ℝ, (r:ℂ) = s ∧ r^2 < 4 := by
  let u := Real.sqrt 22
  have hu : u^2 = 22 := Real.sq_sqrt (by norm_num)
  have hu' : (u:ℂ)^2 = 22 := by exact_mod_cast hu
  have he : (3*s+1)^2 = (u:ℂ)^2 := by linear_combination 3*h - hu'
  have hl : -5 < u := by nlinarith
  have hr : u < 5 := by nlinarith
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp he with hq | hq
  · refine ⟨(u-1)/3,?_,by nlinarith⟩
    push_cast
    linear_combination -hq/3
  · refine ⟨(-u-1)/3,?_,by nlinarith⟩
    push_cast
    linear_combination -hq/3

lemma trace_circle {s x : A} (hs : 3*s^2+2*s = 7) (hx : x^2-s*x+1 = 0)
    {v : Emb A} (hv : v.base = none) : v.abv x = 1 := by
  obtain ⟨q,σ⟩ := v
  change q = none at hv
  subst q
  change ‖σ x‖ = 1
  have h1 := congrArg σ hs
  have h2 := congrArg σ hx
  simp only [map_add,map_sub,map_mul,map_pow,map_one,map_zero,map_ofNat] at h1 h2
  obtain ⟨r,hr,hr'⟩ := real_trace h1
  exact circle hr' (by rwa [hr])

lemma pair_ne {s x : A} (hx : x^2-s*x+1 = 0) : x ≠ 0 := by
  rintro rfl
  norm_num at hx

private lemma root_le {s x : A} (hx : x^2-s*x+1 = 0)
    {v : Emb A} (hv : v.base ≠ none) : v.abv x ≤ max 1 (v.abv s) := by
  have h := v.isNonarchimedean hv (s*x) (-1)
  rw [← sub_eq_add_neg, show s*x-1 = x^2 by linear_combination -hx, map_pow,
    map_mul, v.abv.map_neg, map_one] at h
  by_contra! hlt
  rw [max_lt_iff] at hlt
  rcases le_max_iff.mp h with h | h
  · exact h.not_gt (by nlinarith [hlt.1,hlt.2])
  · exact h.not_gt (by nlinarith [hlt.1])

def size (v : Emb A) (x : A) := max 1 (v.abv x)

lemma size_pos (v : Emb A) (x : A) : 0 < size v x := lt_max_of_lt_left zero_lt_one

lemma finite_pair {s x : A} (hx : x^2-s*x+1 = 0)
    {v : Emb A} (hv : v.base ≠ none) :
    size v x * size v x⁻¹ ≤ size v s := by
  have hne := pair_ne hx
  have hi : (x⁻¹)^2-s*x⁻¹+1 = 0 := by
    field_simp
    linear_combination hx
  unfold size
  rcases le_total (v.abv x) 1 with h | h
  · rw [max_eq_left h, one_mul]
    exact max_le (le_max_left ..) (root_le hi hv)
  · have hu : v.abv x⁻¹ ≤ 1 := by rw [map_inv₀]; exact inv_le_one_of_one_le₀ h
    rw [max_eq_left hu, mul_one]
    exact max_le (le_max_left ..) (root_le hx hv)

lemma finite_traces {s t : A} (hs : 3*(s+t) = -2) (ht : 3*s*t = -7)
    {v : Emb A} (hv : v.base ≠ none) :
    v.abv 3 * (size v s * size v t) ≤ 1 := by
  have hu (n : ℕ) : v.abv n ≤ 1 :=
    (Emb.isIntegral_iff _).mp (isIntegral_natCast _) v hv
  have h2 : v.abv 2 ≤ 1 := by simpa using hu 2
  have h3 : v.abv 3 ≤ 1 := by simpa using hu 3
  have h7 : v.abv 7 ≤ 1 := by simpa using hu 7
  have h (x y : A) (he : 3*(x+y) = -2) (hy : v.abv y ≤ 1) :
      v.abv 3 * v.abv x ≤ 1 := by
    have hh := v.isNonarchimedean hv (-2) (-(3*y))
    rw [show -2 + -(3*y) = 3*x by linear_combination -he, map_mul, v.abv.map_neg,
      v.abv.map_neg, map_mul] at hh
    exact hh.trans (max_le h2 ((mul_le_of_le_one_left (v.abv.nonneg _) h3).trans hy))
  unfold size
  rcases le_total 1 (v.abv s) with h1 | h1 <;> rcases le_total 1 (v.abv t) with h4 | h4
  · rw [max_eq_right h1,max_eq_right h4,← mul_assoc,← map_mul,← map_mul,ht,v.abv.map_neg]
    exact h7
  · rw [max_eq_right h1,max_eq_left h4,mul_one]
    exact h s t hs h4
  · rw [max_eq_left h1,max_eq_right h4,one_mul]
    exact h t s (by rwa [add_comm]) h1
  · rw [max_eq_left h1,max_eq_left h4,one_mul,mul_one]
    exact h3

end TruthMines.Results.ThreeAdic
