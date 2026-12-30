module

public import TruthMines.Core.NumberTheory.Analytic.PrimeProgressions.SmoothedPerron
public import TruthMines.Core.NumberTheory.Analytic.DirichletAFE.VerticalContours

/-!
# Higher order Riesz smoothing on vertical lines

The compactly supported polynomial Riesz weight has a rational Mellin
kernel. Its numerator after removing the factor at zero is holomorphic
on the strip to the right of -1. The derivative in the smoothing
parameter accounts for the pole-removing linear factor in a mollified
Dirichlet series.
-/

@[expose] public section

namespace TruthMines.Core.NumberTheory.Analytic

open Complex Finset Filter MeasureTheory Set
open scoped Nat

namespace RieszPolynomial

noncomputable def cutoff (k : ℕ) (Y : ℝ) (n : ℕ) : ℝ := max (1 - (n : ℝ) / Y) 0 ^ k

theorem cutoff_nonneg (k : ℕ) (Y : ℝ) (n : ℕ) : 0 ≤ cutoff k Y n :=
  pow_nonneg (le_max_right _ _) _

theorem cutoff_le_one (k : ℕ) {Y : ℝ} (hY : 0 ≤ Y) (n : ℕ) : cutoff k Y n ≤ 1 :=
  pow_le_one₀ (le_max_right _ _) (max_le (sub_le_self _ (by positivity)) zero_le_one)

theorem cutoff_vanish {k : ℕ} (hk : 1 ≤ k) {Y : ℝ} (hY : 0 < Y) {n : ℕ}
    (hn : Y ≤ n) : cutoff k Y n = 0 := by
  rw [cutoff, max_eq_right (sub_nonpos.mpr ((one_le_div hY).mpr hn)), zero_pow (by omega)]

theorem shift_series {a : ℕ → ℂ} {s w f : ℂ} (h : LSeriesHasSum a (s + w) f) :
    LSeriesHasSum (fun n => a n * (n : ℂ) ^ (-s)) w f := by
  have he (n : ℕ) :
      LSeries.term (fun m => a m * (m : ℂ) ^ (-s)) w n = LSeries.term a (s + w) n := by
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    simp only [LSeries.term_of_ne_zero hn, div_eq_mul_inv, ← cpow_neg]
    rw [neg_add, cpow_add _ _ (by exact_mod_cast hn : (n : ℂ) ≠ 0)]
    ring
  change HasSum (LSeries.term (fun n => a n * (n : ℂ) ^ (-s)) w) _
  rw [funext he]
  exact h

end RieszPolynomial

/-- The Riesz kernel, with its simple pole at zero removed. -/
noncomputable def rieszNumerator (k : ℕ) (z : ℂ) : ℂ :=
  k ! / ∏ j ∈ range k, (z + (j:ℂ) + 1)

theorem rieszMellinKernel_eq (k:ℕ) (z:ℂ) :
    rieszMellinKernel k z=rieszNumerator k z/z := by
  rw [rieszMellinKernel,rieszNumerator,Finset.prod_range_succ']
  simp [Nat.cast_succ,add_zero,←add_assoc,div_eq_mul_inv,mul_comm,mul_left_comm]

theorem differentiableOn_rieszNumerator (k:ℕ) :
    DifferentiableOn ℂ (rieszNumerator k) {z:ℂ|-1<z.re} := by
  unfold rieszNumerator
  apply DifferentiableOn.div (differentiableOn_const _)
  · exact DifferentiableOn.fun_finsetProd (fun _ _=>(differentiable_id.add_const _ |>.add_const _).differentiableOn)
  · intro z hz
    refine Finset.prod_ne_zero_iff.mpr fun j _ h=>?_
    have he := congrArg Complex.re h
    simp only [add_re,natCast_re,one_re,zero_re] at he
    have hj : (0:ℝ)≤j := Nat.cast_nonneg _
    change -1<z.re at hz
    linarith

theorem riesz_at_zero (k : ℕ) : rieszNumerator k 0 = 1 := by
  unfold rieszNumerator
  simp only [zero_add, ← Nat.cast_one (R := ℂ), ← Nat.cast_add, ← Nat.cast_prod,
    prod_range_add_one_eq_factorial]
  rw [Nat.cast_one]
  exact div_self (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k) : (k ! : ℂ) ≠ 0)

/-- Explicit numerator bound for the fixed wide strip Re z ≥ -7/8. -/
noncomputable def rieszBound (k : ℕ) : ℝ := (k ! : ℝ) * 16 ^ k

theorem rieszBound_pos (k : ℕ) : 0 < rieszBound k := by unfold rieszBound; positivity

/-- Riesz decay with an adjustable margin to the first negative pole. -/
theorem norm_riesz_margin (k : ℕ) {K : ℝ} (hK : 2 ≤ K) {z : ℂ}
    (hz : 2 / K ≤ 1 + z.re) :
    ‖rieszNumerator k z‖ ≤ (k ! : ℝ) * K ^ k / (1 + |z.im|) ^ k := by
  have hk : 0 < K := by linarith
  have hl (j : ℕ) : (1 + |z.im|) / K ≤ ‖z + (j : ℂ) + 1‖ := by
    have h1 := Complex.re_le_norm (z + (j : ℂ) + 1)
    have h2 := Complex.abs_im_le_norm (z + (j : ℂ) + 1)
    simp only [add_re, natCast_re, one_re, add_im, natCast_im, add_zero, one_im] at h1 h2
    have hn : 2 / K ≤ ‖z + (j:ℂ) + 1‖ := by linarith [Nat.cast_nonneg (α := ℝ) j]
    rw [div_le_iff₀ hk] at hn ⊢
    linarith [mul_le_mul_of_nonneg_left hK (norm_nonneg (z+(j:ℂ)+1))]
  have hprod : ((1 + |z.im|) / K) ^ k ≤ ∏ j ∈ range k, ‖z + (j : ℂ) + 1‖ :=
    (by simp only [prod_const, card_range] : ((1 + |z.im|) / K) ^ k =
      ∏ _j ∈ range k, ((1 + |z.im|) / K)).trans_le
      (prod_le_prod₀ (fun _ _ => by positivity) (fun j _ => hl j))
  rw [rieszNumerator, norm_div, Complex.norm_natCast, norm_prod,
    ← div_div_eq_mul_div, ← div_pow]
  exact div_le_div_of_nonneg_left (by positivity) (by positivity) hprod

/-- Fixed bound on the wider closed strip Re z ≥ -7/8. -/
theorem norm_riesz_wide (k : ℕ) {z : ℂ} (hz : -7 / 8 ≤ z.re) :
    ‖rieszNumerator k z‖ ≤ rieszBound k / (1 + |z.im|) ^ k := by
  exact norm_riesz_margin k (K := 16) (by norm_num) (by linarith)

/-- Any smaller decay exponent on the fixed wide strip Re z ≥ -7/8. -/
theorem riesz_decay {k l : ℕ} (h : l ≤ k) {z : ℂ} (hz : -7 / 8 ≤ z.re) :
    ‖rieszNumerator k z‖ ≤ rieszBound k / (1 + |z.im|) ^ l := by
  refine (norm_riesz_wide k hz).trans ?_
  exact div_le_div_of_nonneg_left (rieszBound_pos _).le (by positivity)
    (pow_le_pow_right₀ (by simp) h)

/-- Adjustable-margin decay with any exponent up to the smoothing order. -/
theorem norm_riesz_margin_decay {k l : ℕ} {K : ℝ} (hK : 2 ≤ K) (hl : l ≤ k)
    {z : ℂ} (hz : 2 / K ≤ 1 + z.re) :
    ‖rieszNumerator k z‖ ≤ (k ! : ℝ) * K ^ k / (1 + |z.im|) ^ l := by
  have hK0 : 0 ≤ K := by linarith
  refine (norm_riesz_margin k hK hz).trans ?_
  exact div_le_div_of_nonneg_left (by positivity) (by positivity)
    (pow_le_pow_right₀ (by simp) hl)

/-- The adjustable Riesz numerator estimate absorbs polynomial ordinate growth
when at least two powers of smoothing are left. -/
theorem norm_riesz_margin_product {k m : ℕ} {K : ℝ} (hK : 2 ≤ K) (hk : m + 2 ≤ k)
    {z : ℂ} (hz : 2 / K ≤ 1 + z.re) {f : ℂ} {B : ℝ} (hB : 0 ≤ B)
    (hf : ‖f‖ ≤ B * (1 + |z.im|) ^ m) :
    ‖f * rieszNumerator k z‖ ≤ B * ((k ! : ℝ) * K ^ k) / (1 + |z.im|) ^ 2 := by
  have hK0 : 0 ≤ K := by linarith
  rw [norm_mul]
  refine (mul_le_mul hf (norm_riesz_margin_decay hK hk hz) (norm_nonneg _)
    (by positivity)).trans (le_of_eq ?_)
  rw [pow_add]
  have ht : 0 < 1 + |z.im| := by positivity
  field_simp

/-- Product bound on the fixed wide strip Re z ≥ -7/8. -/
theorem norm_kernel_product {k m : ℕ} (hk : m + 2 ≤ k) {z : ℂ} (hz : -7 / 8 ≤ z.re)
    {f : ℂ} {B : ℝ} (hB : 0 ≤ B) (hf : ‖f‖ ≤ B * (1 + |z.im|) ^ m) :
    ‖f * rieszNumerator k z‖ ≤ B * rieszBound k / (1 + |z.im|) ^ 2 :=
  norm_riesz_margin_product (K := 16) (by norm_num) hk (by linarith) hB hf

/-- The original fixed-strip Riesz bound, as a specialization of the
adjustable-margin estimate. -/
theorem norm_rieszNumerator_le (k:ℕ) {z:ℂ} (hz:-3/4≤z.re) :
    ‖rieszNumerator k z‖≤(k !:ℝ)*8^k/(1+|z.im|)^k :=
  norm_riesz_margin k (K := 8) (by norm_num) (by linarith)

private theorem rieszMellinKernel_succ_mul (k:ℕ) {z:ℂ} (hz:0<z.re) :
    z*rieszMellinKernel (k+1) z=(k+1:ℂ)*(rieszMellinKernel k z-rieszMellinKernel (k+1) z) := by
  have hne : z+(k+1:ℕ)≠0 := by
    intro h
    have hh:=congrArg Complex.re h
    simp only [add_re,natCast_re,zero_re] at hh
    have : (0:ℝ)≤(k+1:ℕ) := Nat.cast_nonneg _
    linarith
  unfold rieszMellinKernel
  rw [Finset.prod_range_succ (n:=k+1),Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
  by_cases hp:(∏ j∈range (k+1), (z+(j:ℂ)))=0
  · simp [hp]
  · push_cast at hne
    field_simp
    ring

private noncomputable def lineTwo (t:ℝ) : ℂ := 2+(t:ℂ)*I

private theorem integrable_rieszMellinKernel (k:ℕ) (hk:2≤k) :
    Integrable (fun t:ℝ=>rieszMellinKernel k (lineTwo t)) := by
  refine ((integrable_one_add_norm (E:=ℝ) (μ:=volume) (r:=2) (by norm_num)).const_mul
    ((k !:ℝ)*8^k)).mono' ?_ (Eventually.of_forall fun t=>?_ )
  · unfold rieszMellinKernel lineTwo
    exact Measurable.aestronglyMeasurable (by fun_prop)
  · have h1 : (1:ℝ)≤‖lineTwo t‖ := by
      have h := re_le_norm (lineTwo t); have hh : (lineTwo t).re=2 := by norm_num [lineTwo]
      rw [hh] at h; linarith
    have h := norm_rieszNumerator_le k (z:=lineTwo t) (by norm_num [lineTwo])
    rw [rieszMellinKernel_eq,norm_div]
    calc
      _ ≤ ‖rieszNumerator k (lineTwo t)‖ := div_le_self (norm_nonneg _) h1
      _ ≤ (k !:ℝ)*8^k/(1+|t|)^k := by simpa [lineTwo] using h
      _ ≤ ((k !:ℝ)*8^k)*(1+‖t‖)^(-(2:ℝ)) := by
        rw [Real.rpow_neg (by positivity),Real.rpow_two]
        simp only [Real.norm_eq_abs,div_eq_mul_inv]
        exact mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity)
          (pow_le_pow_right₀ (by linarith [abs_nonneg t]) hk)) (by positivity)
      _ = _ := by simp [Real.norm_eq_abs]

private theorem integral_rieszMellinKernel_cpow (k:ℕ) (hk:1≤k) {n Y:ℝ}
    (hn:0<n) (hY:0<Y) :
    (2*(Real.pi:ℂ))⁻¹*∫ t:ℝ,
      (Y:ℂ)^(lineTwo t)*(n:ℂ)^(-lineTwo t)*rieszMellinKernel k (lineTwo t)=
        ((max (1-n/Y) 0)^k:ℝ) := by
  have h:=riesz_mellin_inversion hk (c:=2) (y:=n/Y) two_pos (div_pos hn hY)
  have he (t:ℝ) : (Y:ℂ)^(lineTwo t)*(n:ℂ)^(-lineTwo t)*rieszMellinKernel k (lineTwo t)=
      ((n/Y:ℝ):ℂ)^(-lineTwo t)*rieszMellinKernel k (lineTwo t) := by
    rw [ofReal_div,div_cpow_ofReal_nonneg hn.le hY.le,cpow_neg (x:=(Y:ℂ)),div_inv_eq_mul,mul_comm ((n:ℂ)^_)]
  simp_rw [he]
  simpa [rieszMellinKernel,lineTwo,one_div] using h

/-- Higher order Riesz summation for an absolutely convergent
Dirichlet series on the line Re s = 2. -/
theorem hasSum_rieszMellinKernel {a:ℕ→ℂ} (ha0:a 0=0) (ha:LSeriesSummable a 2)
    (k:ℕ) (hk:2≤k) {Y:ℝ} (hY:0<Y) :
    Integrable (fun t:ℝ=>(Y:ℂ)^(2+(t:ℂ)*I)*LSeries a (2+(t:ℂ)*I)*
      rieszMellinKernel k (2+(t:ℂ)*I)) ∧
    HasSum (fun n:ℕ=>a n*((max (1-(n:ℝ)/Y) 0)^k:ℝ))
      (DirichletAFE.verticalIntegral (fun z=>(Y:ℂ)^z*LSeries a z*rieszMellinKernel k z) 2) := by
  let H : ℝ→ℂ := fun t=>(Y:ℂ)^(lineTwo t)*rieszMellinKernel k (lineTwo t)
  have hH : Integrable H := by
    refine (integrable_rieszMellinKernel k hk).bdd_mul
      (by have : (Y:ℂ)≠0 := ofReal_ne_zero.mpr hY.ne'; unfold lineTwo; fun_prop) (c:=Y^2) (Eventually.of_forall fun t=>?_ )
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hY]
    norm_num [lineTwo]
  let F : ℕ→ℝ→ℂ := fun n t=>LSeries.term a (lineTwo t) n*H t
  have hnrm (n:ℕ) (t:ℝ) : ‖LSeries.term a (lineTwo t) n‖=‖LSeries.term a 2 n‖ := by
    rw [LSeries.norm_term_eq,LSeries.norm_term_eq]; norm_num [lineTwo]
  have hcont (n:ℕ) : Continuous (fun t:ℝ=>LSeries.term a (lineTwo t) n) := by
    by_cases hn:n=0
    · subst n; simp only [LSeries.term_zero]; exact continuous_const
    · simp only [LSeries.term_of_ne_zero hn,div_eq_mul_inv,← cpow_neg]
      exact continuous_const.mul (by
        have hn' : (n:ℂ)≠0 := by exact_mod_cast hn
        apply Continuous.const_cpow _ (Or.inl hn')
        unfold lineTwo; fun_prop)
  have hFi (n:ℕ) : Integrable (F n) := hH.bdd_mul (hcont n).aestronglyMeasurable
    (Eventually.of_forall fun t=>(hnrm n t).le)
  have hFs : Summable (fun n=>∫ t,‖F n t‖) := by
    simp_rw [F,norm_mul,hnrm,integral_const_mul]
    exact ha.norm.mul_right _
  have hsum := (hasSum_integral_of_summable_integral_norm hFi hFs).mul_left ((2*(Real.pi:ℂ))⁻¹)
  have he (t:ℝ) : (∑' n,F n t)= LSeries a (lineTwo t)*H t := by
    unfold F LSeries
    exact tsum_mul_right
  have htot : Integrable (fun t=>LSeries a (lineTwo t)*H t) := by
    refine (hH.norm.const_mul (∑' n,‖LSeries.term a 2 n‖)).mono' ?_
      (Eventually.of_forall fun t=>?_ )
    · simp_rw [← he]
      have hHm : Measurable H := by
        have : (Y:ℂ)≠0 := ofReal_ne_zero.mpr hY.ne'
        unfold H lineTwo rieszMellinKernel
        fun_prop
      exact (Measurable.tsum fun n=>(hcont n).measurable.mul hHm).aestronglyMeasurable
    · rw [norm_mul]
      have hs : Summable fun n=>‖LSeries.term a (lineTwo t) n‖ := by simp_rw [hnrm]; exact ha.norm
      exact mul_le_mul_of_nonneg_right (by unfold LSeries; exact (norm_tsum_le_tsum_norm hs).trans_eq (by simp_rw [hnrm])) (norm_nonneg _)
  refine ⟨?_,?_⟩
  · convert htot using 1
    funext t
    unfold H lineTwo
    ring
  simp_rw [he] at hsum
  have hterm (n:ℕ) : (2*(Real.pi:ℂ))⁻¹*∫ t,F n t=
      a n*((max (1-(n:ℝ)/Y) 0)^k:ℝ) := by
    rcases eq_or_ne n 0 with rfl|hn
    · simp [F,ha0]
    · have hn' : (0:ℝ)<n := by exact_mod_cast Nat.pos_of_ne_zero hn
      have hf (t:ℝ) : F n t=a n*((Y:ℂ)^(lineTwo t)*(n:ℂ)^(-lineTwo t)*
          rieszMellinKernel k (lineTwo t)) := by
        simp only [F,H,LSeries.term_def₀ ha0]
        ring
      rw [show (fun t=>F n t)=(fun t=>a n*((Y:ℂ)^(lineTwo t)*(n:ℂ)^(-lineTwo t)*
          rieszMellinKernel k (lineTwo t))) from funext hf,integral_const_mul]
      have hi := integral_rieszMellinKernel_cpow k (by omega) hn' hY
      push_cast at hi
      calc
        _ = a n*((2*(Real.pi:ℂ))⁻¹*∫ t:ℝ,(Y:ℂ)^(lineTwo t)*(n:ℂ)^(-lineTwo t)*
          rieszMellinKernel k (lineTwo t)) := by ring
        _ = _ := by rw [hi,ofReal_pow]
  simp_rw [hterm] at hsum
  convert hsum using 2
  unfold DirichletAFE.verticalIntegral
  congr 1
  apply integral_congr_ae
  filter_upwards [] with t
  unfold H lineTwo
  push_cast
  ring

/-- Multiplication of the higher order Mellin kernel by a linear factor. -/
theorem linear_rieszMellinKernel (k:ℕ) {z:ℂ} (hz:0<z.re) (d:ℂ) :
    (1+d*z)*rieszMellinKernel (k+1) z =
      (1-d*(k+1:ℂ))*rieszMellinKernel (k+1) z+
        d*(k+1:ℂ)*rieszMellinKernel k z := by
  rw [show (1+d*z)*rieszMellinKernel (k+1) z=
    rieszMellinKernel (k+1) z+d*(z*rieszMellinKernel (k+1) z) by ring,
    rieszMellinKernel_succ_mul k hz]
  ring

end TruthMines.Core.NumberTheory.Analytic
