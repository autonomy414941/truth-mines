module

public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.NumberTheory.LSeries.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.MellinInversion
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket

/-!
# A smoothed Perron formula with the contour moved to the left

For coefficients `a n` whose Dirichlet series is `D s + ε / (s - 1)`, the difference
`∑ a n ((x + h - n)₊ - (x - n)₊)` of two Riesz means is an absolutely convergent integral over
`Re s = 2`. If `D` is holomorphic for `Re s > 1 / 2` and grows at most logarithmically in `|Im s|`,
the line of integration moves to `Re s = 1 / 2 + δ`, and `norm_tsum_smoothed_sub_le` bounds the
result explicitly.

The finite-height version `norm_tsum_smoothed_sub_le_finite` first moves
to a line in the right strip and then moves only the bounded vertical
segment across a zero-free rectangle. Its explicit three error terms
bound the left line, the tail remaining on the right line, and the two
horizontal edges. This requires no infinite zero-free strip to the left
of the right line.

Nothing here is specific to `L`-functions. The kernel identity comes from Mathlib's Mellin inversion
theorem and Beta integral, and the change of contour from Cauchy's theorem on rectangles.

## References

* H. Davenport, *Multiplicative Number Theory*, §17.
* H. L. Montgomery, R. C. Vaughan, *Multiplicative Number Theory I*, §5.1.
-/

@[expose] public section

namespace TruthMines.Core.NumberTheory.Analytic

open Complex Filter Topology MeasureTheory Set
open scoped Real Nat

/-! ## The kernels `(1 - u)₊ᵏ` -/

private theorem norm_add_natCast_ge {s : ℂ} (hs : 0 < s.re) (j : ℕ) : ‖s‖ ≤ ‖s + j‖ := by
  rw [Complex.norm_def, Complex.norm_def]
  refine Real.sqrt_le_sqrt ?_
  simp only [normSq_apply, add_re, natCast_re, add_im, natCast_im, add_zero]
  nlinarith [mul_nonneg hs.le (Nat.cast_nonneg (α := ℝ) j), sq_nonneg (j : ℝ)]

private theorem integrable_inv_norm_sq {c : ℝ} (hc : 0 < c) :
    Integrable fun t : ℝ => (‖(c : ℂ) + t * I‖ ^ 2)⁻¹ := by
  have hm : 0 < min (c ^ 2) 1 := by positivity
  refine ((integrable_inv_one_add_sq).const_mul (min (c ^ 2) 1)⁻¹).mono'
    (by fun_prop) (Eventually.of_forall fun t => ?_)
  rw [Real.norm_of_nonneg (by positivity), ← mul_inv, Complex.sq_norm]
  refine inv_anti₀ (by positivity) ?_
  simp only [normSq_apply, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
    sub_zero, add_im, mul_im, zero_add, add_zero]
  nlinarith [min_le_left (c ^ 2) 1, min_le_right (c ^ 2) 1, sq_nonneg t]

/-- The Mellin transform of the normalized order-k Riesz weight. -/
noncomputable def rieszMellinKernel (k : ℕ) (s : ℂ) : ℂ :=
  k ! / ∏ j ∈ Finset.range (k+1), (s + (j:ℂ))

/-- Mellin inversion for `(1 - u)₊ᵏ`, whose Mellin transform is `k! / (s (s + 1) ⋯ (s + k))`. -/
theorem riesz_mellin_inversion {k : ℕ} (hk : 1 ≤ k) {c y : ℝ} (hc : 0 < c) (hy : 0 < y) :
    1 / (2 * π) * ∫ t : ℝ, (y : ℂ) ^ (-(c + t * I)) *
      rieszMellinKernel k (c + t * I) = ((max (1 - y) 0) ^ k : ℝ) := by
  unfold rieszMellinKernel
  let kern : ℝ → ℂ := fun u => ((max (1 - u) 0) ^ k : ℝ)
  have hkern : Continuous kern := by fun_prop
  have hind (s : ℂ) : (fun t : ℝ => (t : ℂ) ^ (s - 1) • kern t) =
      fun t => (Iic (1 : ℝ)).indicator
        (fun t => (t : ℂ) ^ (s - 1) * (1 - (t : ℂ)) ^ ((k + 1 : ℂ) - 1)) t := by
    funext t
    by_cases ht : t ≤ 1
    · rw [indicator_of_mem (mem_Iic.mpr ht)]
      simp only [kern, max_eq_left (sub_nonneg.mpr ht), add_sub_cancel_right, cpow_natCast]
      push_cast
      rfl
    · rw [indicator_of_notMem (by simpa using ht)]
      simp [kern, max_eq_right (sub_nonpos.mpr (not_le.mp ht).le), show k ≠ 0 by omega]
  have hset : Ioi (0 : ℝ) ∩ Iic 1 = Ioc 0 1 := rfl
  have hmel (s : ℂ) (hs : 0 < s.re) :
      mellin kern s = k ! / ∏ j ∈ Finset.range (k + 1), (s + j) := by
    rw [← betaIntegral_eval_nat_add_one_right hs, mellin, hind,
      setIntegral_indicator measurableSet_Iic, hset, betaIntegral,
      intervalIntegral.integral_of_le zero_le_one]
  have hconv (s : ℂ) (hs : 0 < s.re) : MellinConvergent kern s := by
    have h := betaIntegral_convergent hs (v := (k + 1 : ℂ)) (by simp; positivity)
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one] at h
    rw [MellinConvergent, hind, IntegrableOn, integrable_indicator_iff measurableSet_Iic,
      IntegrableOn, Measure.restrict_restrict measurableSet_Iic, inter_comm, hset]
    exact h
  have hre (t : ℝ) : 0 < ((c : ℂ) + t * I).re := by simpa using hc
  have hvert : VerticalIntegrable (mellin kern) c := by
    refine Integrable.mono' ((integrable_inv_norm_sq hc).const_mul (k ! * (c ^ (k - 1))⁻¹)) ?_
      (Eventually.of_forall fun t => ?_)
    · have : (fun t : ℝ => mellin kern (c + t * I)) =
          fun t : ℝ => k ! / ∏ j ∈ Finset.range (k + 1), ((c : ℂ) + t * I + j) :=
        funext fun t => hmel _ (hre t)
      rw [this]
      exact (Measurable.aestronglyMeasurable (by fun_prop))
    · have hcn : c ≤ ‖(c : ℂ) + t * I‖ := by
        simpa using (Complex.re_le_norm ((c : ℂ) + t * I))
      have hnp : 0 < ‖(c : ℂ) + t * I‖ := hc.trans_le hcn
      have hprod : ‖(c : ℂ) + t * I‖ ^ (k + 1) ≤
          ‖∏ j ∈ Finset.range (k + 1), ((c : ℂ) + t * I + j)‖ := by
        rw [norm_prod]
        calc _ = ∏ _j ∈ Finset.range (k + 1), ‖(c : ℂ) + t * I‖ := by simp
          _ ≤ _ := by gcongr with j; exact norm_add_natCast_ge (hre t) j
      rw [hmel _ (hre t), norm_div, Complex.norm_natCast, div_eq_mul_inv, mul_assoc, ← mul_inv]
      refine mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) (le_trans ?_ hprod))
        (by positivity)
      rw [show k + 1 = (k - 1) + 2 by omega, pow_add]
      gcongr
  have h := mellinInv_mellin_eq c kern hy (hconv c (by simpa using hc)) hvert hkern.continuousAt
  rw [mellinInv] at h
  simp only [smul_eq_mul, fun t : ℝ => hmel _ (hre t)] at h
  change _ = kern y
  rw [← h, Complex.real_smul]
  push_cast
  rfl

/-! ## Moving the line of integration -/

/-- Integrals over two vertical lines agree when the integrand is holomorphic on the closed strip
and decays like `|Im s| ^ (-3 / 2)` there. -/
theorem integral_line_eq {G : ℂ → ℂ} {σ τ L : ℝ} (hστ : σ ≤ τ)
    (hG : DifferentiableOn ℂ G {s | σ ≤ s.re ∧ s.re ≤ τ})
    (hb : ∀ s : ℂ, σ ≤ s.re → s.re ≤ τ → ‖G s‖ ≤ L * (1 + |s.im|) ^ (-(3 / 2) : ℝ)) :
    Integrable (fun t : ℝ => G (σ + t * I)) ∧ ∫ t : ℝ, G (σ + t * I) = ∫ t : ℝ, G (τ + t * I) := by
  have hint (x : ℝ) (h1 : σ ≤ x) (h2 : x ≤ τ) : Integrable (fun t : ℝ => G (x + t * I)) := by
    refine Integrable.mono' ((integrable_one_add_norm (E := ℝ) (μ := volume) (r := 3 / 2)
      (by norm_num)).const_mul L) ?_ (Eventually.of_forall fun t => ?_)
    · refine Continuous.aestronglyMeasurable ?_
      exact hG.continuousOn.comp_continuous (by fun_prop) fun t => by simp [h1, h2]
    · simpa using hb (x + t * I) (by simpa using h1) (by simpa using h2)
  refine ⟨hint σ le_rfl hστ, ?_⟩
  have hlim (x : ℝ) (h1 : σ ≤ x) (h2 : x ≤ τ) :
      Tendsto (fun T : ℝ => ∫ t in (-T)..T, G (x + t * I)) atTop (𝓝 (∫ t : ℝ, G (x + t * I))) :=
    intervalIntegral_tendsto_integral (hint x h1 h2) tendsto_neg_atTop_atBot tendsto_id
  have hdec : Tendsto (fun T : ℝ => L * (1 + |T|) ^ (-(3 / 2) : ℝ) * |τ - σ|) atTop (𝓝 0) := by
    have h1 : Tendsto (fun T : ℝ => 1 + |T|) atTop atTop :=
      tendsto_atTop_add_const_left _ _ tendsto_abs_atTop_atTop
    simpa using (((tendsto_rpow_neg_atTop (show (0 : ℝ) < 3 / 2 by norm_num)).comp h1).const_mul
      L).mul_const |τ - σ|
  have hedge (T : ℝ) : ‖∫ x in σ..τ, G (x + T * I)‖ ≤ L * (1 + |T|) ^ (-(3 / 2) : ℝ) * |τ - σ| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun x hx => ?_
    rw [uIoc_of_le hστ] at hx
    simpa using hb (x + T * I) (by simpa using hx.1.le) (by simpa using hx.2)
  have hedge1 : Tendsto (fun T : ℝ => ∫ x in σ..τ, G (x + T * I)) atTop (𝓝 0) :=
    squeeze_zero_norm hedge hdec
  have hedge2 : Tendsto (fun T : ℝ => ∫ x in σ..τ, G (x + (-T : ℝ) * I)) atTop (𝓝 0) :=
    squeeze_zero_norm (fun T => by simpa only [abs_neg] using hedge (-T)) hdec
  have hrect (T : ℝ) : I * (∫ t in (-T)..T, G (τ + t * I)) - I * (∫ t in (-T)..T, G (σ + t * I)) =
      (∫ x in σ..τ, G (x + T * I)) - ∫ x in σ..τ, G (x + (-T : ℝ) * I) := by
    have h := integral_boundary_rect_eq_zero_of_differentiableOn G (σ + (-T : ℝ) * I) (τ + T * I)
      (hG.mono fun s hs => by
        have h1 := (mem_reProdIm.mp hs).1
        simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
          add_zero, uIcc_of_le hστ] at h1
        exact h1)
    simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
      add_zero, add_im, mul_im, zero_add, smul_eq_mul] at h
    linear_combination h
  have h1 := ((hlim τ hστ le_rfl).const_mul I).sub ((hlim σ le_rfl hστ).const_mul I)
  have h2 := (hedge1.sub hedge2).congr fun T => (hrect T).symm
  have h3 := tendsto_nhds_unique h1 h2
  rw [sub_zero, ← mul_sub, mul_eq_zero, or_iff_right I_ne_zero, sub_eq_zero] at h3
  exact h3.symm

/-! ## The smoothed formula on `Re s = 2` -/

/-- The point `2 + i t`. -/
private noncomputable abbrev lineTwo (t : ℝ) : ℂ := 2 + t * I

private theorem lineTwo_re (t : ℝ) : (lineTwo t).re = 2 := by simp [lineTwo]

private theorem cpow_div_neg {n X : ℝ} (hn : 0 < n) (hX : 0 < X) (s : ℂ) :
    ((n / X : ℝ) : ℂ) ^ (-s) = (n : ℂ) ^ (-s) * (X : ℂ) ^ s := by
  rw [div_eq_mul_inv, ofReal_mul, mul_cpow_ofReal_nonneg hn.le (inv_nonneg.mpr hX.le), ofReal_inv,
    inv_cpow _ _ (by rw [arg_ofReal_of_nonneg hX.le]; exact Real.pi_ne_zero.symm), cpow_neg,
    cpow_neg, inv_inv]

/-- The kernel `X ^ (s + 1) / (s (s + 1))`. -/
private noncomputable def rieszKernel (X : ℝ) (s : ℂ) : ℂ :=
  (X : ℂ) ^ (s + 1) * rieszMellinKernel 1 s

private theorem rieszKernel_eq (X : ℝ) (s : ℂ) :
    rieszKernel X s = (X : ℂ) ^ (s + 1) / (s * (s + 1)) := by
  simp only [rieszKernel,rieszMellinKernel,Finset.prod_range_succ,Finset.prod_range_zero,
    Nat.factorial_one,Nat.cast_one,Nat.cast_zero,add_zero,one_mul,div_eq_mul_inv]

private theorem norm_rieszKernel_le {X : ℝ} (hX : 0 < X) {s : ℂ} (hs : 0 < s.re) :
    ‖rieszKernel X s‖ ≤ X ^ (s.re + 1) * (‖s‖ ^ 2)⁻¹ := by
  have h1 : 0 < ‖s‖ := hs.trans_le (Complex.re_le_norm s)
  have h2 : ‖s‖ ≤ ‖s + 1‖ := by simpa using norm_add_natCast_ge hs 1
  rw [rieszKernel_eq, norm_div, norm_cpow_eq_rpow_re_of_pos hX, norm_mul, div_eq_mul_inv, sq]
  simp only [add_re, one_re]
  gcongr

private theorem integrable_rieszKernel {X : ℝ} (hX : 0 < X) :
    Integrable fun t : ℝ => rieszKernel X (lineTwo t) := by
  refine ((integrable_inv_norm_sq two_pos).const_mul (X ^ (3 : ℝ))).mono' ?_
    (Eventually.of_forall fun t => ?_)
  · simp_rw [rieszKernel_eq]
    unfold lineTwo
    exact (Measurable.aestronglyMeasurable (by fun_prop))
  · have h := norm_rieszKernel_le hX (s := lineTwo t) (by rw [lineTwo_re]; norm_num)
    rw [lineTwo_re] at h
    norm_num at h ⊢
    exact h

private theorem integral_cpow_mul_rieszKernel {n X : ℝ} (hn : 0 < n) (hX : 0 < X) :
    1 / (2 * π) * ∫ t : ℝ, (n : ℂ) ^ (-lineTwo t) * rieszKernel X (lineTwo t) =
      (max (X - n) 0 : ℝ) := by
  have h := riesz_mellin_inversion (k := 1) le_rfl two_pos (div_pos hn hX)
  unfold rieszMellinKernel at h
  have hX' : (X : ℂ) ≠ 0 := ofReal_ne_zero.mpr hX.ne'
  have hmax : max (X - n) 0 = X * (max (1 - n / X) 0) ^ 1 := by
    rw [pow_one, mul_max_of_nonneg _ _ hX.le, mul_zero, mul_sub, mul_one, mul_div_cancel₀ _ hX.ne']
  have hfun (t : ℝ) : (n : ℂ) ^ (-lineTwo t) * rieszKernel X (lineTwo t) =
      X * (((n / X : ℝ) : ℂ) ^ (-((2 : ℝ) + t * I : ℂ)) *
        ((1 ! : ℕ) / ∏ j ∈ Finset.range (1 + 1), ((2 : ℝ) + t * I + j : ℂ))) := by
    simp only [ofReal_ofNat]
    rw [cpow_div_neg hn hX, rieszKernel_eq, cpow_add _ _ hX', cpow_one]
    simp only [Finset.prod_range_succ, Finset.prod_range_zero, Nat.factorial_one, Nat.cast_one,
      Nat.cast_zero, add_zero, one_mul, lineTwo]
    ring
  rw [hmax, ofReal_mul, ← h, integral_congr_ae (Eventually.of_forall hfun), integral_const_mul]
  ring

private theorem integral_pole_mul_rieszKernel {X : ℝ} (hX : 1 ≤ X) :
    1 / (2 * π) * ∫ t : ℝ, 1 / (lineTwo t - 1) * rieszKernel X (lineTwo t) =
      ((X - 1) ^ 2 / 2 : ℝ) := by
  have hX0 : 0 < X := by linarith
  have h := riesz_mellin_inversion (k := 2) one_le_two one_pos (div_pos one_pos hX0)
  unfold rieszMellinKernel at h
  have hX' : (X : ℂ) ≠ 0 := ofReal_ne_zero.mpr hX0.ne'
  have hmax : (X - 1) ^ 2 / 2 = X ^ 2 / 2 * (max (1 - 1 / X) 0) ^ 2 := by
    rw [max_eq_left (by rw [sub_nonneg, div_le_one hX0]; exact hX)]
    field_simp
  have hfun (t : ℝ) : 1 / (lineTwo t - 1) * rieszKernel X (lineTwo t) =
      ((X ^ 2 / 2 : ℝ) : ℂ) * (((1 / X : ℝ) : ℂ) ^ (-((1 : ℝ) + t * I : ℂ)) *
        ((2 ! : ℕ) / ∏ j ∈ Finset.range (2 + 1), ((1 : ℝ) + t * I + j : ℂ))) := by
    have hs : lineTwo t = 1 + (1 + t * I) := by simp only [lineTwo]; ring
    rw [cpow_div_neg one_pos hX0, rieszKernel_eq, hs, ofReal_one, one_cpow]
    have hpow : (X : ℂ) ^ (1 + (1 + t * I) + 1) = X ^ 2 * (X : ℂ) ^ (1 + t * I) := by
      rw [show (1 + (1 + t * I) + 1 : ℂ) = 2 + (1 + t * I) by ring, cpow_add _ _ hX']
      norm_num
    rw [hpow]
    simp only [Finset.prod_range_succ, Finset.prod_range_zero, Nat.factorial_two, Nat.cast_ofNat,
      Nat.cast_zero, Nat.cast_one, add_zero, one_mul]
    push_cast
    have h1 : (1 + t * I : ℂ) ≠ 0 := fun h => by simpa using congrArg re h
    have h2 : (1 + t * I + 1 : ℂ) ≠ 0 := fun h => by
      have := congrArg re h; norm_num at this
    have h3 : (1 + t * I + 2 : ℂ) ≠ 0 := fun h => by
      have := congrArg re h; norm_num at this
    rw [show (1 + (1 + t * I) - 1 : ℂ) = 1 + t * I by ring,
      show (1 + (1 + t * I) : ℂ) = 1 + t * I + 1 by ring]
    generalize (1 + t * I : ℂ) = w at *
    rw [show w + 1 + 1 = w + 2 by ring]
    field_simp
  rw [hmax, ofReal_mul, ← h, integral_congr_ae (Eventually.of_forall hfun), integral_const_mul]
  ring

/-- **Smoothed Perron formula** for the weights `(X - n)₊`. The Dirichlet series of `a` is
`D s + ε / (s - 1)` on the line `Re s = 2`. -/
private theorem hasSum_riesz {a : ℕ → ℂ} {D : ℂ → ℂ} {ε : ℂ} (ha0 : a 0 = 0)
    (ha : LSeriesSummable a 2)
    (hD : ∀ t : ℝ, LSeries a (lineTwo t) = D (lineTwo t) + ε * (1 / (lineTwo t - 1)))
    {X : ℝ} (hX : 1 ≤ X) :
    Integrable (fun t : ℝ => D (lineTwo t) * rieszKernel X (lineTwo t)) ∧
    HasSum (fun n : ℕ => a n * (max (X - n) 0 : ℝ))
      (1 / (2 * π) * (∫ t : ℝ, D (lineTwo t) * rieszKernel X (lineTwo t)) +
        ε * ((X - 1) ^ 2 / 2 : ℝ)) := by
  have hX0 : 0 < X := by linarith
  have hK := integrable_rieszKernel hX0
  let F : ℕ → ℝ → ℂ := fun n t => LSeries.term a (lineTwo t) n * rieszKernel X (lineTwo t)
  have hnorm (n : ℕ) (t : ℝ) : ‖LSeries.term a (lineTwo t) n‖ = ‖LSeries.term a 2 n‖ := by
    rw [LSeries.norm_term_eq, LSeries.norm_term_eq, lineTwo_re]; rfl
  have hmeas (n : ℕ) : Measurable fun t : ℝ => LSeries.term a (lineTwo t) n := by
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    · simp only [LSeries.term_of_ne_zero hn]; fun_prop
  have hFi (n : ℕ) : Integrable (F n) :=
    hK.bdd_mul (hmeas n).aestronglyMeasurable (Eventually.of_forall fun t => (hnorm n t).le)
  have hFs : Summable fun n => ∫ t, ‖F n t‖ := by
    refine (ha.norm.mul_right (∫ t, ‖rieszKernel X (lineTwo t)‖)).congr fun n => ?_
    rw [← integral_const_mul]
    simp only [F, norm_mul, hnorm]
  have hsum := (hasSum_integral_of_summable_integral_norm hFi hFs).mul_left (1 / (2 * π) : ℂ)
  have hterm (n : ℕ) : 1 / (2 * π) * ∫ t, F n t = a n * (max (X - n) 0 : ℝ) := by
    rcases eq_or_ne n 0 with rfl | hn
    · simp [F, ha0]
    · have hfun (t : ℝ) : F n t =
          a n * (((n : ℝ) : ℂ) ^ (-lineTwo t) * rieszKernel X (lineTwo t)) := by
        simp only [F, LSeries.term_of_ne_zero hn, cpow_neg, div_eq_mul_inv, mul_assoc,
          ofReal_natCast]
      rw [← integral_cpow_mul_rieszKernel (n := n) (by exact_mod_cast Nat.pos_of_ne_zero hn) hX0,
        integral_congr_ae (Eventually.of_forall hfun), integral_const_mul]
      ring
  simp only [hterm] at hsum
  have hpole : Integrable fun t : ℝ => 1 / (lineTwo t - 1) * rieszKernel X (lineTwo t) := by
    refine hK.bdd_mul (c := 1) (Measurable.aestronglyMeasurable (by unfold lineTwo; fun_prop))
      (Eventually.of_forall fun t => ?_)
    have h1 : (1 : ℝ) ≤ ‖lineTwo t - 1‖ := by
      refine le_trans ?_ (Complex.re_le_norm _)
      rw [sub_re, lineTwo_re]; norm_num
    rw [norm_div, norm_one]
    exact div_le_one_of_le₀ h1 (norm_nonneg _)
  have htot : Integrable fun t : ℝ => LSeries a (lineTwo t) * rieszKernel X (lineTwo t) := by
    have hb (t : ℝ) : ‖LSeries a (lineTwo t)‖ ≤ ∑' n, ‖LSeries.term a 2 n‖ :=
      tsum_of_norm_bounded ha.norm.hasSum fun n => (hnorm n t).le
    refine hK.bdd_mul (aestronglyMeasurable_of_tendsto_ae atTop
      (f := fun N t => ∑ n ∈ Finset.range N, LSeries.term a (lineTwo t) n)
      (fun N => (Finset.measurable_fun_sum _ fun n _ => hmeas n).aestronglyMeasurable)
      (Eventually.of_forall fun t => ?_)) (Eventually.of_forall hb)
    exact (Summable.of_norm (ha.norm.congr fun n => (hnorm n t).symm)).hasSum.tendsto_sum_nat
  have hDK : (fun t : ℝ => D (lineTwo t) * rieszKernel X (lineTwo t)) = fun t =>
      LSeries a (lineTwo t) * rieszKernel X (lineTwo t) -
        ε * (1 / (lineTwo t - 1) * rieszKernel X (lineTwo t)) := by
    funext t; rw [hD t]; ring
  have hDi : Integrable fun t : ℝ => D (lineTwo t) * rieszKernel X (lineTwo t) := by
    rw [hDK]; exact htot.sub (hpole.const_mul ε)
  refine ⟨hDi, ?_⟩
  convert hsum using 1
  have hLS : (fun t => ∑' n, F n t) = fun t => LSeries a (lineTwo t) * rieszKernel X (lineTwo t) :=
    funext fun t => tsum_mul_right
  have hI : ∫ t : ℝ, D (lineTwo t) * rieszKernel X (lineTwo t) =
      (∫ t : ℝ, LSeries a (lineTwo t) * rieszKernel X (lineTwo t)) -
        ε * ∫ t : ℝ, 1 / (lineTwo t - 1) * rieszKernel X (lineTwo t) := by
    rw [← integral_const_mul, ← integral_sub htot (hpole.const_mul ε)]
    exact congrArg (fun f : ℝ → ℂ => ∫ t, f t) hDK
  rw [hLS, ← integral_pole_mul_rieszKernel hX]
  rw [hI]
  ring

/-! ## The estimate -/

/-- The kernel for the weights `(x + h - n)₊ - (x - n)₊`. -/
private noncomputable def stepKernel (x h : ℝ) (s : ℂ) : ℂ :=
  rieszKernel (x + h) s - rieszKernel x s

private theorem norm_stepKernel_le_sq {x h : ℝ} (hx : 1 ≤ x) (hh : 0 ≤ h) (hhx : h ≤ x) {s : ℂ}
    (hs : 0 < s.re) : ‖stepKernel x h s‖ ≤ 2 * (2 * x) ^ (s.re + 1) * (‖s‖ ^ 2)⁻¹ := by
  have h1 := norm_rieszKernel_le (X := x + h) (by linarith) hs
  have h2 := norm_rieszKernel_le (X := x) (by linarith) hs
  have h3 : (x + h) ^ (s.re + 1) ≤ (2 * x) ^ (s.re + 1) :=
    Real.rpow_le_rpow (by linarith) (by linarith) (by linarith)
  have h4 : x ^ (s.re + 1) ≤ (2 * x) ^ (s.re + 1) :=
    Real.rpow_le_rpow (by linarith) (by linarith) (by linarith)
  have h5 : 0 ≤ (‖s‖ ^ 2)⁻¹ := by positivity
  refine (norm_sub_le _ _).trans ?_
  nlinarith [mul_le_mul_of_nonneg_right h3 h5, mul_le_mul_of_nonneg_right h4 h5]

private theorem norm_stepKernel_le_inv {x h : ℝ} (hx : 1 ≤ x) (hh : 0 ≤ h) (hhx : h ≤ x) {s : ℂ}
    (hs : 0 < s.re) : ‖stepKernel x h s‖ ≤ h * (2 * x) ^ s.re * ‖s‖⁻¹ := by
  have hs0 : 0 < ‖s‖ := hs.trans_le (Complex.re_le_norm s)
  have hs1 : s + 1 ≠ 0 := fun h => by
    have := congrArg re h; simp at this; linarith
  have hmv : ‖((x + h : ℝ) : ℂ) ^ (s + 1) - ((x : ℝ) : ℂ) ^ (s + 1)‖ ≤
      (‖s + 1‖ * (2 * x) ^ s.re) * ‖x + h - x‖ := by
    refine (convex_Icc x (x + h)).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun u : ℝ => (u : ℂ) ^ (s + 1)) (f' := fun u : ℝ => (s + 1) * (u : ℂ) ^ s)
      (fun u hu => ?_) (fun u hu => ?_) (left_mem_Icc.mpr (by linarith))
      (right_mem_Icc.mpr (by linarith))
    · have hu0 : 0 < u := by linarith [hu.1]
      simpa using (hasDerivAt_ofReal_cpow_const (r := s + 1) hu0.ne' hs1).hasDerivWithinAt
    · have hu0 : 0 < u := by linarith [hu.1]
      rw [norm_mul, norm_cpow_eq_rpow_re_of_pos hu0]
      gcongr
      linarith [hu.2]
  rw [stepKernel, rieszKernel_eq, rieszKernel_eq, ← sub_div, norm_div, norm_mul,
    div_le_iff₀ (by have := norm_pos_iff.mpr hs1; positivity)]
  refine hmv.trans (le_of_eq ?_)
  rw [add_sub_cancel_left, Real.norm_of_nonneg hh]
  field_simp

private theorem line_norm_lower {s : ℂ} (hs : 1/2 ≤ s.re) : (1 + |s.im|) / 3 ≤ ‖s‖ := by
    rcases le_total |s.im| (1 / 2) with h1 | h1
    · linarith [Complex.re_le_norm s]
    · linarith [Complex.abs_im_le_norm s]

/-- Interpolation between the two bounds for the step kernel. -/
private theorem norm_stepKernel_le {x h η : ℝ} (hx : 1 ≤ x) (hh : 1 ≤ h) (hhx : h ≤ x) (hη : 0 ≤ η)
    (hη1 : η ≤ 1) {s : ℂ} (hs : 1 / 2 ≤ s.re) :
    ‖stepKernel x h s‖ ≤ 9 * h * (2 * x) ^ s.re * (4 * x) ^ η * (1 + |s.im|) ^ (-(1 + η)) := by
  have hs' : 0 < s.re := by linarith
  have hs0 : 0 < ‖s‖ := hs'.trans_le (Complex.re_le_norm s)
  have hx2 : 0 < (2 * x) ^ s.re := by positivity
  have key : ‖stepKernel x h s‖ ≤ h * (2 * x) ^ s.re * ‖s‖⁻¹ * (4 * x / ‖s‖) ^ η := by
    rcases le_total (4 * x) ‖s‖ with hle | hle
    · have h1 := norm_stepKernel_le_sq hx (by linarith) hhx hs'
      have h2 : 4 * x / ‖s‖ ≤ (4 * x / ‖s‖) ^ η := by
        conv_lhs => rw [← Real.rpow_one (4 * x / ‖s‖)]
        exact Real.rpow_le_rpow_of_exponent_ge (by positivity) ((div_le_one hs0).mpr hle) hη1
      calc _ ≤ 2 * (2 * x) ^ (s.re + 1) * (‖s‖ ^ 2)⁻¹ := h1
        _ = 1 * (2 * x) ^ s.re * ‖s‖⁻¹ * (4 * x / ‖s‖) := by
            rw [Real.rpow_add_one (by positivity)]; field_simp; ring
        _ ≤ h * (2 * x) ^ s.re * ‖s‖⁻¹ * (4 * x / ‖s‖) ^ η := by gcongr
    · have h1 := norm_stepKernel_le_inv hx (by linarith) hhx hs'
      have h2 : 1 ≤ (4 * x / ‖s‖) ^ η := Real.one_le_rpow ((one_le_div hs0).mpr hle) hη
      exact h1.trans (le_mul_of_one_le_right (by positivity) h2)
  have hT : 0 < 1 + |s.im| := by positivity
  have hsT := line_norm_lower hs
  have h3 : ‖s‖ ^ (-(1 + η)) ≤ 9 * (1 + |s.im|) ^ (-(1 + η)) := by
    calc ‖s‖ ^ (-(1 + η)) ≤ ((1 + |s.im|) / 3) ^ (-(1 + η)) :=
          Real.rpow_le_rpow_of_nonpos (by positivity) hsT (by linarith)
      _ = 3 ^ (1 + η) * (1 + |s.im|) ^ (-(1 + η)) := by
          rw [Real.div_rpow hT.le (by norm_num), Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 3),
            div_inv_eq_mul, mul_comm]
      _ ≤ 3 ^ (2 : ℝ) * (1 + |s.im|) ^ (-(1 + η)) := by gcongr <;> linarith
      _ = _ := by norm_num
  calc _ ≤ _ := key
    _ = h * (2 * x) ^ s.re * (4 * x) ^ η * ‖s‖ ^ (-(1 + η)) := by
        rw [Real.div_rpow (by positivity) hs0.le, neg_add, Real.rpow_add hs0, Real.rpow_neg_one,
          Real.rpow_neg hs0.le]
        ring
    _ ≤ h * (2 * x) ^ s.re * (4 * x) ^ η * (9 * (1 + |s.im|) ^ (-(1 + η))) := by gcongr
    _ = _ := by ring

private theorem add_log_add_two_le {t α B : ℝ} (hα : 0 < α) (hα1 : α ≤ 1) (hB : 0 ≤ B) :
    B + Real.log (|t| + 2) ≤ (B + 3 / α) * (1 + |t|) ^ α := by
  have h0 : 0 < 1 + |t| := by positivity
  have h1 : Real.log (|t| + 2) ≤ Real.log 2 + Real.log (1 + |t|) := by
    rw [← Real.log_mul two_ne_zero h0.ne']
    exact Real.log_le_log (by positivity) (by linarith [abs_nonneg t])
  have h2 := Real.log_le_rpow_div h0.le hα
  have h3 : 1 ≤ (1 + |t|) ^ α := Real.one_le_rpow (by linarith [abs_nonneg t]) hα.le
  have h4 : 1 ≤ 1 / α := (one_le_div hα).mpr hα1
  have h5 : 1 ≤ 1 / α * (1 + |t|) ^ α := one_le_mul_of_one_le_of_one_le h4 h3
  have h6 : (1 + |t|) ^ α / α = 1 / α * (1 + |t|) ^ α := by ring
  have h7 : 3 / α * (1 + |t|) ^ α = 3 * (1 / α * (1 + |t|) ^ α) := by ring
  have h8 := le_mul_of_one_le_right hB h3
  have := Real.log_two_lt_d9
  rw [add_mul, h7]
  linarith

private theorem integral_one_add_abs_rpow {α : ℝ} (hα : 0 < α) :
    Integrable (fun t : ℝ => (1 + |t|) ^ (-(1 + α))) ∧
      ∫ t : ℝ, (1 + |t|) ^ (-(1 + α)) = 2 / α := by
  refine ⟨by simpa using integrable_one_add_norm (E := ℝ) (μ := volume) (r := 1 + α) (by simpa),
    ?_⟩
  have h1 : ∫ t : ℝ in Ioi 0, (1 + t) ^ (-(1 + α)) = 1 / α := by
    have h2 := (measurePreserving_add_left volume (1 : ℝ)).setIntegral_preimage_emb
      (measurableEmbedding_addLeft 1) (fun t : ℝ => t ^ (-(1 + α))) (Ioi 1)
    rw [preimage_const_add_Ioi, sub_self] at h2
    rw [h2, integral_Ioi_rpow_of_lt (by linarith) one_pos, Real.one_rpow]
    rw [show -(1 + α) + 1 = -α by ring, neg_div_neg_eq]
  rw [integral_comp_abs (f := fun t => (1 + t) ^ (-(1 + α))), h1]
  ring

private theorem smoothed_identity_lineTwo {a : ℕ → ℂ} {D : ℂ → ℂ} {ε : ℂ}
    (ha0 : a 0 = 0) (ha : LSeriesSummable a 2)
    (hD : ∀ s : ℂ, s.re = 2 → LSeries a s = D s + ε * (1 / (s - 1)))
    {x h : ℝ} (hx : 1 ≤ x) (hh : 0 ≤ h) :
    ∑' n : ℕ, a n * ((max (x + h - n) 0 - max (x - n) 0 : ℝ) : ℂ) -
      ε * (((x + h - 1) ^ 2 - (x - 1) ^ 2) / 2 : ℝ) =
        1 / (2 * π) * ∫ t : ℝ, D ((2:ℝ)+t*I) * stepKernel x h ((2:ℝ)+t*I) := by
  obtain ⟨hi1, hs1⟩ := hasSum_riesz ha0 ha (fun t => hD _ (lineTwo_re t)) (X := x + h) (by linarith)
  obtain ⟨hi2, hs2⟩ := hasSum_riesz ha0 ha (fun t => hD _ (lineTwo_re t)) hx
  let G : ℂ → ℂ := fun s => D s * stepKernel x h s
  have hsum : ∑' n : ℕ, a n * ((max (x + h - n) 0 - max (x - n) 0 : ℝ) : ℂ) -
      ε * (((x + h - 1) ^ 2 - (x - 1) ^ 2) / 2 : ℝ) =
        1 / (2 * π) * ∫ t : ℝ, G ((2 : ℝ) + t * I) := by
    have h1 := (hs1.sub hs2).tsum_eq
    have h2 : (fun n : ℕ => a n * (max (x + h - n) 0 : ℝ) - a n * (max (x - n) 0 : ℝ)) =
        fun n : ℕ => a n * ((max (x + h - n) 0 - max (x - n) 0 : ℝ) : ℂ) := by
      funext n; push_cast; ring
    have h3 : ∫ t : ℝ, G ((2 : ℝ) + t * I) =
        (∫ t : ℝ, D (lineTwo t) * rieszKernel (x + h) (lineTwo t)) -
          ∫ t : ℝ, D (lineTwo t) * rieszKernel x (lineTwo t) := by
      rw [← integral_sub hi1 hi2]
      refine integral_congr_ae (Eventually.of_forall fun t => ?_)
      simp only [G, stepKernel, lineTwo, ofReal_ofNat]
      ring
    rw [h2] at h1
    rw [h1, h3]
    push_cast
    ring
  exact hsum

private theorem differentiableAt_stepKernel {x h : ℝ} (hx : 0 < x) (hh : 0 ≤ h)
    {s : ℂ} (hs : 0 < s.re) : DifferentiableAt ℂ (stepKernel x h) s := by
  have hs0 : s ≠ 0 := by rintro rfl; norm_num at hs
  have hs1 : s+1 ≠ 0 := fun he => by
    have hr := congrArg re he
    simp at hr
    linarith
  have hX (X : ℝ) (hX : 0 < X) : DifferentiableAt ℂ (rieszKernel X) s := by
    rw [show rieszKernel X = fun s => (X:ℂ)^(s+1)/(s*(s+1)) from funext (rieszKernel_eq X)]
    refine DifferentiableAt.div ?_ (by fun_prop) (mul_ne_zero hs0 hs1)
    exact (differentiableAt_id.add_const 1).const_cpow (.inl (ofReal_ne_zero.mpr hX.ne'))
  exact (hX (x+h) (by linarith)).sub (hX x hx)

/-- **Smoothed Perron estimate.** Let `a` have Dirichlet series `D s + ε / (s - 1)` on `Re s = 2`,
where `D` is holomorphic for `Re s > 1 / 2` and `|D s| ≤ A (B + log (|Im s| + 2))` for
`1 / 2 + δ ≤ Re s ≤ 2`. Then the sum of `a n ((x + h - n)₊ - (x - n)₊)` differs from
`ε ((x + h - 1)² - (x - 1)²) / 2` by at most
`3 h (2 x) ^ (1 / 2 + δ) (4 x) ^ (2 δ) A (B + 3 / δ) / δ`. -/
theorem norm_tsum_smoothed_sub_le {a : ℕ → ℂ} {D : ℂ → ℂ} {ε : ℂ} (ha0 : a 0 = 0)
    (ha : LSeriesSummable a 2)
    (hD : ∀ s : ℂ, s.re = 2 → LSeries a s = D s + ε * (1 / (s - 1)))
    (hDd : DifferentiableOn ℂ D {s | 1 / 2 < s.re}) {x h δ A B : ℝ} (hx : 1 ≤ x) (hh : 1 ≤ h)
    (hhx : h ≤ x) (hδ : 0 < δ) (hδ1 : δ ≤ 1 / 2) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hb : ∀ s : ℂ, 1 / 2 + δ ≤ s.re → s.re ≤ 2 → ‖D s‖ ≤ A * (B + Real.log (|s.im| + 2))) :
    ‖∑' n : ℕ, a n * ((max (x + h - n) 0 - max (x - n) 0 : ℝ) : ℂ) -
        ε * (((x + h - 1) ^ 2 - (x - 1) ^ 2) / 2 : ℝ)‖ ≤
      3 * h * (2 * x) ^ (1 / 2 + δ) * (4 * x) ^ (2 * δ) * (A * (B + 3 / δ)) / δ := by
  let G : ℂ → ℂ := fun s => D s * stepKernel x h s
  have hsum := smoothed_identity_lineTwo ha0 ha hD hx (by linarith : 0≤h)
  have hGd : DifferentiableOn ℂ G {s | 1 / 2 + δ ≤ s.re ∧ s.re ≤ 2} :=
    (hDd.mono fun s hs => show 1 / 2 < s.re by linarith [hs.1]).mul
      (fun s hs => (differentiableAt_stepKernel (by linarith : 0<x) (by linarith : 0≤h)
        (by linarith [hs.1])).differentiableWithinAt)
  have hGb (s : ℂ) (h1 : 1 / 2 + δ ≤ s.re) (h2 : s.re ≤ 2) {η α : ℝ} (hη : 0 ≤ η) (hη1 : η ≤ 1)
      (hα : 0 < α) (hα1 : α ≤ 1) : ‖G s‖ ≤
        9 * h * (2 * x) ^ s.re * (4 * x) ^ η * (A * (B + 3 / α)) *
          (1 + |s.im|) ^ (α - (1 + η)) := by
    have h3 := norm_stepKernel_le hx hh hhx hη hη1 (s := s) (by linarith)
    have h4 := (hb s h1 h2).trans (mul_le_mul_of_nonneg_left
      (add_log_add_two_le (t := s.im) hα hα1 hB) hA)
    calc ‖G s‖ = ‖D s‖ * ‖stepKernel x h s‖ := norm_mul _ _
      _ ≤ (A * ((B + 3 / α) * (1 + |s.im|) ^ α)) *
          (9 * h * (2 * x) ^ s.re * (4 * x) ^ η * (1 + |s.im|) ^ (-(1 + η))) := by gcongr
      _ = _ := by rw [sub_eq_add_neg, Real.rpow_add (by positivity)]; ring
  obtain ⟨hint, hshift⟩ := integral_line_eq (σ := 1 / 2 + δ) (τ := 2)
    (L := 9 * h * (2 * x) ^ (2 : ℝ) * (4 * x) ^ (1 : ℝ) * (A * (B + 3 / (1 / 2)))) (by linarith) hGd
    fun s h1 h2 => by
      refine (hGb s h1 h2 zero_le_one le_rfl one_half_pos (by norm_num)).trans ?_
      have h3 : (2 * x) ^ s.re ≤ (2 * x) ^ (2 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith) h2
      rw [show (1 / 2 - (1 + 1) : ℝ) = -(3 / 2) by norm_num]
      gcongr
  rw [hsum, ← hshift, norm_mul]
  have hI := integral_one_add_abs_rpow hδ
  have hbound : ‖∫ t : ℝ, G ((1 / 2 + δ : ℝ) + t * I)‖ ≤
      9 * h * (2 * x) ^ (1 / 2 + δ) * (4 * x) ^ (2 * δ) * (A * (B + 3 / δ)) * (2 / δ) := by
    rw [← hI.2, ← integral_const_mul]
    refine norm_integral_le_of_norm_le (hI.1.const_mul _) (Eventually.of_forall fun t => ?_)
    have h1 := hGb ((1 / 2 + δ : ℝ) + t * I) (by simp) (by simp; linarith) (η := 2 * δ) (α := δ)
      (by linarith) (by linarith) hδ (by linarith)
    have h2 : ((1 / 2 + δ : ℝ) + t * I : ℂ).re = 1 / 2 + δ := by simp
    have h3 : ((1 / 2 + δ : ℝ) + t * I : ℂ).im = t := by simp
    rw [h2, h3, show δ - (1 + 2 * δ) = -(1 + δ) by ring] at h1
    exact h1
  have hpi : ‖(1 / (2 * π) : ℂ)‖ ≤ 1 / 6 := by
    rw [show (1 / (2 * π) : ℂ) = ((1 / (2 * π) : ℝ) : ℂ) by push_cast; rfl, norm_real,
      Real.norm_of_nonneg (by positivity)]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith [Real.pi_gt_three])
  calc _ ≤ 1 / 6 * (9 * h * (2 * x) ^ (1 / 2 + δ) * (4 * x) ^ (2 * δ) * (A * (B + 3 / δ)) *
          (2 / δ)) := by
        gcongr
    _ = _ := by field_simp; ring


/-- Finite-height smoothed Perron estimate. The right half-strip is used
only to move the absolute-convergence line to b. Holomorphy to the left
of b and the bound M are needed only on the finite rectangle of height T.
The three terms account for the left line, the right-line tail, and both
horizontal edges respectively. -/
theorem norm_tsum_smoothed_sub_le_finite {a : ℕ → ℂ} {D : ℂ → ℂ} {ε : ℂ}
    (ha0 : a 0 = 0) (ha : LSeriesSummable a 2)
    (hD : ∀ s : ℂ, s.re = 2 → LSeries a s = D s + ε * (1 / (s - 1)))
    {x h σ b T η A B M : ℝ} (hx : 1 ≤ x) (hh : 1 ≤ h) (hhx : h ≤ x)
    (hσ : 1/2 ≤ σ) (hσb : σ ≤ b) (hb2 : b ≤ 2) (hT : 1 ≤ T)
    (hη : 0 < η) (hη1 : η ≤ 1) (hA : 0 ≤ A) (hB : 0 ≤ B) (hM : 0 ≤ M)
    (hDright : DifferentiableOn ℂ D {s | b ≤ s.re ∧ s.re ≤ 2})
    (hDrect : DifferentiableOn ℂ D {s | σ ≤ s.re ∧ s.re ≤ b ∧ |s.im| ≤ T})
    (hRight : ∀ s : ℂ, b ≤ s.re → s.re ≤ 2 → ‖D s‖ ≤ A*(B+Real.log (|s.im|+2)))
    (hRect : ∀ s : ℂ, σ ≤ s.re → s.re ≤ b → |s.im| ≤ T → ‖D s‖ ≤ M) :
    ‖∑' n : ℕ, a n * ((max (x + h - n) 0 - max (x - n) 0 : ℝ) : ℂ) -
      ε * (((x + h - 1) ^ 2 - (x - 1) ^ 2) / 2 : ℝ)‖ ≤
      18*h*(2*x)^σ*(4*x)^η*M/η +
      72*(2*x)^(b+1)*A*(B+12)*T^(-1/4:ℝ) +
      4*M*(2*x)^(b+1)*(b-σ)/T^2 := by
  let G : ℂ → ℂ := fun s => D s * stepKernel x h s
  let V : ℝ → ℂ := fun r => ∫ t in (-T)..T, G (r+t*I)
  let H : ℝ → ℂ := fun t => ∫ r in σ..b, G (r+t*I)
  have hT0 : 0 < T := by linarith
  have hx0 : 0 < x := by linarith
  have hgRight : DifferentiableOn ℂ G {s | b ≤ s.re ∧ s.re ≤ 2} :=
    hDright.mul (fun s hs => (differentiableAt_stepKernel hx0 (by linarith : 0≤h)
      (by linarith [hs.1])).differentiableWithinAt)
  have hgRect : DifferentiableOn ℂ G {s | σ ≤ s.re ∧ s.re ≤ b ∧ |s.im| ≤ T} :=
    hDrect.mul (fun s hs => (differentiableAt_stepKernel hx0 (by linarith : 0≤h)
      (by linarith [hs.1])).differentiableWithinAt)
  have hrightPoint (s : ℂ) (hsb : b ≤ s.re) (hs2 : s.re ≤ 2) :
      ‖G s‖ ≤ 18*(2*x)^(s.re+1)*A*(B+12)*(1+|s.im|)^(-7/4:ℝ) := by
    have hs : 1/2 ≤ s.re := by linarith
    have hLo := line_norm_lower hs
    have hsn : 0 < ‖s‖ := (by linarith : 0 < s.re).trans_le (Complex.re_le_norm s)
    have hInv : (‖s‖^2)⁻¹ ≤ 9*(1+|s.im|)^(-2:ℝ) := calc
      _ = ‖s‖^(-2:ℝ) := by rw [Real.rpow_neg hsn.le,show ‖s‖^(2:ℝ)=‖s‖^(2:ℕ) from Real.rpow_natCast _ 2]
      _ ≤ ((1+|s.im|)/3)^(-2:ℝ) :=
          Real.rpow_le_rpow_of_nonpos (by positivity) hLo (by norm_num)
      _ = _ := by
        rw [Real.div_rpow (by positivity) (by norm_num : (0:ℝ)≤3)]
        norm_num [Real.rpow_neg]
        ring
    have hd := (hRight s hsb hs2).trans
      (mul_le_mul_of_nonneg_left (add_log_add_two_le (t := s.im)
        (by norm_num : (0:ℝ)<1/4) (by norm_num) hB) hA)
    have hk := (norm_stepKernel_le_sq hx (by linarith) hhx (by linarith : 0<s.re)).trans
      (mul_le_mul_of_nonneg_left hInv (by positivity))
    calc ‖G s‖ = ‖D s‖*‖stepKernel x h s‖ := norm_mul _ _
      _ ≤ (A*((B+3/(1/4:ℝ))*(1+|s.im|)^(1/4:ℝ)))*
          (2*(2*x)^(s.re+1)*(9*(1+|s.im|)^(-2:ℝ))) :=
        mul_le_mul hd hk (norm_nonneg _) (by positivity)
      _ = _ := by
        rw [show (3/(1/4:ℝ))=12 by norm_num,show (-7/4:ℝ)=1/4+(-2) by ring,
          Real.rpow_add (by positivity : 0<1+|s.im|)]
        ring
  have hrightDecay (s : ℂ) (hsb : b ≤ s.re) (hs2 : s.re ≤ 2) :
      ‖G s‖ ≤ (18*(2*x)^(3:ℝ)*A*(B+12))*(1+|s.im|)^(-3/2:ℝ) := by
    have hp := hrightPoint s hsb hs2
    have hp1 : (2*x)^(s.re+1) ≤ (2*x)^(3:ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith only [hx]) (by linarith only [hs2])
    have hp2 : (1+|s.im|)^(-7/4:ℝ) ≤ (1+|s.im|)^(-3/2:ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith [abs_nonneg s.im]) (by norm_num)
    have hc := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp1 (by norm_num : (0:ℝ)≤18)) hA)
      (show 0≤B+12 by linarith)
    exact hp.trans (mul_le_mul hc hp2 (by positivity) (by positivity))
  obtain ⟨hint,hshift⟩ := integral_line_eq (L := 18*(2*x)^(3:ℝ)*A*(B+12)) hb2 hgRight
    (fun w hw1 hw2 => by simpa only [show (-3/2:ℝ)=-(3/2) by ring] using hrightDecay w hw1 hw2)
  have hsum := smoothed_identity_lineTwo ha0 ha hD hx (by linarith : 0≤h)
  have hleft : ‖V σ‖ ≤ 18*h*(2*x)^σ*(4*x)^η*M/η := by
    let C := 9*h*(2*x)^σ*(4*x)^η*M
    have hI := integral_one_add_abs_rpow hη
    have he : 18*h*(2*x)^σ*(4*x)^η*M/η = C*(2/η) := by dsimp [C]; ring
    rw [he,←hI.2,←integral_const_mul]
    unfold V
    rw [intervalIntegral.integral_of_le (by linarith : -T ≤ T),
      ←integral_indicator measurableSet_Ioc]
    apply norm_integral_le_of_norm_le (hI.1.const_mul C)
    filter_upwards with t
    by_cases ht : t ∈ Ioc (-T) T
    · rw [Set.indicator_of_mem ht]
      have him : |t| ≤ T := abs_le.mpr ⟨ht.1.le,ht.2⟩
      have hDb : ‖D ((σ:ℝ)+t*I)‖ ≤ M :=
        hRect _ (by simp) (by simpa using hσb) (by simpa using him)
      have hk := norm_stepKernel_le hx hh hhx hη.le hη1
        (s := (σ:ℝ)+t*I) (by simpa using hσ)
      simp only [Complex.add_re,ofReal_re,Complex.mul_re,I_re,mul_zero,ofReal_im,I_im,
        sub_zero,add_zero,Complex.add_im,Complex.mul_im,mul_one,zero_add] at hk
      calc ‖G ((σ:ℝ)+t*I)‖ = ‖D ((σ:ℝ)+t*I)‖ * ‖stepKernel x h ((σ:ℝ)+t*I)‖ := norm_mul _ _
        _ ≤ M*(9*h*(2*x)^σ*(4*x)^η*(1+|t|)^(-(1+η))) :=
          mul_le_mul hDb hk (norm_nonneg _) hM
        _ = _ := by dsimp [C]; ring
    · rw [Set.indicator_of_notMem ht,norm_zero]
      dsimp [C]
      positivity
  let S : Set ℝ := Ioc (-T) T
  have hsMeas : MeasurableSet S := measurableSet_Ioc
  let J : ℝ → ℂ := fun t => G (b+t*I)
  let tail : ℂ := ∫ t : ℝ, Sᶜ.indicator J t
  have hsplit : (∫ t : ℝ, J t) = V b+tail := by
    have hi : Integrable J := hint
    have heq : J = S.indicator J + Sᶜ.indicator J := by
      funext t
      by_cases ht : t∈S <;> simp [ht]
    rw [heq]
    change (∫ t : ℝ, S.indicator J t + Sᶜ.indicator J t) = V b + tail
    rw [integral_add (hi.indicator hsMeas) (hi.indicator hsMeas.compl)]
    dsimp [V,tail,J,S]
    rw [intervalIntegral.integral_of_le (by linarith : -T≤T),integral_indicator measurableSet_Ioc]
  have htail : ‖tail‖ ≤ 72*(2*x)^(b+1)*A*(B+12)*T^(-1/4:ℝ) := by
    let C := 18*(2*x)^(b+1)*A*(B+12)*T^(-1/4:ℝ)
    have hI := integral_one_add_abs_rpow (by norm_num : (0:ℝ)<1/2)
    have he : 72*(2*x)^(b+1)*A*(B+12)*T^(-1/4:ℝ) = C*(2/(1/2:ℝ)) := by dsimp [C]; ring
    rw [he,←hI.2,←integral_const_mul]
    unfold tail
    apply norm_integral_le_of_norm_le (hI.1.const_mul C)
    filter_upwards with t
    by_cases ht : t∈S
    · rw [Set.indicator_of_notMem (by simpa using ht),norm_zero]
      dsimp [C]
      positivity
    · rw [Set.indicator_of_mem ht]
      have hTt : T ≤ |t| := by
        by_contra! hn
        exact ht ⟨(abs_lt.mp hn).1,(abs_lt.mp hn).2.le⟩
      have hk := hrightPoint ((b:ℝ)+t*I) (by simp) (by simpa using hb2)
      simp only [Complex.add_re,ofReal_re,Complex.mul_re,I_re,mul_zero,ofReal_im,I_im,
        sub_zero,add_zero,Complex.add_im,Complex.mul_im,mul_one,zero_add] at hk
      dsimp [J,C]
      calc _ ≤ _ := hk
        _ = (18*(2*x)^(b+1)*A*(B+12))*((1+|t|)^(-1/4:ℝ))*((1+|t|)^(-3/2:ℝ)) := by
          have he : (1+|t|)^(-7/4:ℝ) = (1+|t|)^(-1/4:ℝ)*(1+|t|)^(-3/2:ℝ) := by
            rw [←Real.rpow_add (by positivity)]
            congr 1
            ring
          rw [he]
          ring
        _ ≤ _ := by
          rw [show (-(1+1/2):ℝ) = -3/2 by ring]
          have hhpow : (1+|t|)^(-1/4:ℝ) ≤ T^(-1/4:ℝ) :=
            Real.rpow_le_rpow_of_nonpos hT0 (by linarith only [hTt]) (by norm_num)
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hhpow (by positivity)) (by positivity)
  have hedge (t : ℝ) (ht : |t|=T) :
      ‖H t‖ ≤ 2*M*(2*x)^(b+1)*(b-σ)/T^2 := by
    have h0 : 0 ≤ 2*M*(2*x)^(b+1)*(T^2)⁻¹ := by positivity
    have hbound : ‖∫ r in σ..b,G (r+t*I)‖ ≤
        (2*M*(2*x)^(b+1)*(T^2)⁻¹)*|b-σ| := by
      apply intervalIntegral.norm_integral_le_of_norm_le_const
      intro r hr
      rw [uIoc_of_le hσb] at hr
      have hd := hRect ((r:ℝ)+t*I) (by simpa using hr.1.le) (by simpa using hr.2) (by simp [ht])
      have hk := norm_stepKernel_le_sq hx (by linarith) hhx
        (s := (r:ℝ)+t*I) (by simpa using (show 0<r by linarith [hr.1]))
      have hnorm : T ≤ ‖(r:ℝ)+t*I‖ := by
        have h := Complex.abs_im_le_norm ((r:ℝ)+t*I)
        simpa [ht] using h
      have hinv : (‖(r:ℝ)+t*I‖^2)⁻¹ ≤ (T^2)⁻¹ := by
        simpa only [one_div] using one_div_le_one_div_of_le (by positivity : 0<T^2)
          (pow_le_pow_left₀ hT0.le hnorm 2)
      have hpow : (2*x)^(r+1) ≤ (2*x)^(b+1) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith [hr.2])
      calc ‖G ((r:ℝ)+t*I)‖ = ‖D ((r:ℝ)+t*I)‖*‖stepKernel x h ((r:ℝ)+t*I)‖ := norm_mul _ _
        _ ≤ M*(2*(2*x)^(r+1)*(‖(r:ℝ)+t*I‖^2)⁻¹) := by
          apply mul_le_mul hd _ (norm_nonneg _) hM
          simpa using hk
        _ ≤ M*(2*(2*x)^(b+1)*(T^2)⁻¹) := by gcongr
        _ = _ := by ring
    dsimp [H]
    refine hbound.trans_eq ?_
    rw [abs_of_nonneg (sub_nonneg.mpr hσb)]
    ring
  have hrectangle : I*(V b - V σ) = H T - H (-T) := by
    have hc := integral_boundary_rect_eq_zero_of_differentiableOn G
      ((σ:ℝ)+(-T:ℝ)*I) ((b:ℝ)+T*I)
      (hgRect.mono fun s hs => by
        obtain ⟨hre,him⟩ := mem_reProdIm.mp hs
        simp only [Complex.add_re,ofReal_re,Complex.mul_re,I_re,mul_zero,ofReal_im,I_im,
          zero_mul,sub_zero,add_zero,uIcc_of_le hσb] at hre
        simp only [Complex.add_im,ofReal_im,Complex.mul_im,ofReal_re,I_im,mul_one,I_re,
          zero_mul,add_zero,zero_add,uIcc_of_le (by linarith : -T≤T)] at him
        exact ⟨hre.1,hre.2,abs_le.mpr him⟩)
    simp only [Complex.add_re,ofReal_re,Complex.mul_re,I_re,mul_zero,ofReal_im,I_im,
      mul_one,sub_zero,add_zero,Complex.add_im,Complex.mul_im,zero_add,smul_eq_mul] at hc
    dsimp [V,H]
    linear_combination hc
  have hVb : ‖V b‖ ≤ 18*h*(2*x)^σ*(4*x)^η*M/η +
      4*M*(2*x)^(b+1)*(b-σ)/T^2 := by
    have hnorm := congrArg norm hrectangle
    rw [norm_mul,norm_I,one_mul] at hnorm
    calc ‖V b‖ ≤ ‖V σ‖+‖V b-V σ‖ := norm_le_norm_add_norm_sub' _ _
      _ ≤ _ := by
        rw [hnorm]
        have h1 := (norm_sub_le (H T) (H (-T))).trans
          (add_le_add (hedge T (abs_of_pos hT0)) (hedge (-T) (by rw [abs_neg,abs_of_pos hT0])))
        exact (add_le_add hleft h1).trans_eq (by ring)
  rw [hsum]
  change ‖(1/(2*π):ℂ) * ∫ t : ℝ, G ((2:ℝ)+t*I)‖ ≤ _
  rw [←hshift,norm_mul]
  change ‖(1/(2*π):ℂ)‖ * ‖∫ t : ℝ, J t‖ ≤ _
  rw [hsplit]
  have hπ : ‖(1/(2*π):ℂ)‖ ≤ 1 := by
    rw [show (1/(2*π):ℂ) = ((1/(2*π):ℝ):ℂ) by push_cast; rfl,norm_real,Real.norm_of_nonneg (by positivity)]
    exact (div_le_one (by positivity)).mpr (by linarith [Real.pi_gt_three])
  calc _ ≤ ‖V b+tail‖ := mul_le_of_le_one_left (norm_nonneg _) hπ
    _ ≤ ‖V b‖+‖tail‖ := norm_add_le _ _
    _ ≤ _ := (add_le_add hVb htail).trans_eq (by ring)


end TruthMines.Core.NumberTheory.Analytic
