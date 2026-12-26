module

public import TruthMines.Results.Depolarizing.Taper

@[expose] public section

/-!
# A real average of complex polynomials

The normalized functional takes real parts. We will apply it to products of
local matrix coefficients. Only their real parts contribute to the certificate.
-/
noncomputable section

namespace TruthMines.Results.Depolarizing

open Set MeasureTheory
open scoped ComplexConjugate BigOperators

variable {m : ℕ} {s : ℝ}

def mass (m : ℕ) : ℝ := ∫ x in (-1:ℝ)..1, weight m x

def avg (m : ℕ) (f : ℝ → ℂ) : ℝ :=
  (∫ x in (-1:ℝ)..1, weight m x * (f x).re) / mass m

theorem wt_cont (m : ℕ) : Continuous (weight m) := by unfold weight; fun_prop

theorem wt_int (m : ℕ) (a b : ℝ) : IntervalIntegrable (weight m) volume a b :=
  (wt_cont m).intervalIntegrable _ _

private theorem restrict_wt {a b : ℝ} (ha : -1 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    (∫ x in a..b, weight m x) ≤ mass m := by
  apply intervalIntegral.integral_mono_interval ha hab hb _ (wt_int m _ _)
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
  exact weight_nn (abs_le.mpr ⟨hx.1.le, hx.2⟩)

theorem mass_low (h : Scale m s) : 1/2 ≤ mass m := by
  apply le_trans _ (restrict_wt (a := -1/2) (b := 1/2) (by norm_num) (by norm_num) (by norm_num))
  have hi := intervalIntegral.integral_mono_on (by norm_num : (-1:ℝ)/2 ≤ 1/2)
    (intervalIntegrable_const (c := (1:ℝ)/2)) (wt_int m _ _) (fun x hx => by
      have hh := weight_large h (x := x) (abs_le.mpr ⟨by linarith [hx.1], hx.2⟩)
      linarith [h.small])
  norm_num [intervalIntegral.integral_const, smul_eq_mul] at hi
  norm_num
  exact hi

theorem mass_pos (h : Scale m s) : 0 < mass m := by linarith [mass_low h]

theorem mass_le (m : ℕ) : mass m ≤ 2 := by
  have hi := intervalIntegral.integral_mono_on (by norm_num : (-1:ℝ) ≤ 1)
    (wt_int m _ _) (intervalIntegrable_const (c := (1:ℝ))) (fun x hx => by
      have hr : x^(2*m) ≤ 1 := by
        rw [← Even.pow_abs (even_two_mul m)]
        exact pow_le_one₀ (abs_nonneg _) (abs_le.mpr hx)
      exact pow_le_one₀ (sub_nonneg.mpr hr) (sub_le_self _ ((even_two_mul m).pow_nonneg x)))
  norm_num [intervalIntegral.integral_const, smul_eq_mul] at hi
  exact hi

theorem mass_second (h : Scale m s) :
    mass m / 1000 ≤ ∫ x in (-1:ℝ)..1, weight m x * x^2 := by
  let f := fun x => weight m x * x^2
  have hf : Continuous f := (wt_cont m).mul (continuous_id.pow 2)
  have h1 := intervalIntegral.integral_mono_on (by norm_num : (1:ℝ)/4 ≤ 1/2)
    (intervalIntegrable_const (c := (1:ℝ)/32)) (hf.intervalIntegrable (μ := volume) _ _)
    (fun x hx => by
      have hh := weight_large h (x := x) (abs_le.mpr ⟨by linarith [hx.1], hx.2⟩)
      have ha : 1/2 ≤ weight m x := by linarith [h.small]
      exact show 1/32 ≤ weight m x * x^2 from
        le_trans (by norm_num : (1:ℝ)/32 ≤ 1/2*(1/4:ℝ)^2)
          (mul_le_mul ha (by nlinarith [hx.1]) (by positivity) (by linarith)))
  have h2 : (∫ x in (1:ℝ)/4..1/2, f x) ≤ ∫ x in (-1:ℝ)..1, f x := by
    apply intervalIntegral.integral_mono_interval (by norm_num) (by norm_num) (by norm_num)
      _ (hf.intervalIntegrable ..)
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    exact mul_nonneg (weight_nn (abs_le.mpr ⟨hx.1.le, hx.2⟩)) (sq_nonneg _)
  norm_num [intervalIntegral.integral_const, smul_eq_mul] at h1
  change _ ≤ ∫ x in (-1:ℝ)..1, f x
  linarith [mass_le m]

theorem avg_one (h : Scale m s) : avg m (fun _ => 1) = 1 := by
  simpa [avg, mass] using div_self (mass_pos h).ne'

theorem avg_real_mul (m : ℕ) (r : ℝ) (f : ℝ → ℂ) :
    avg m (fun x => (r:ℂ) * f x) = r * avg m f := by
  unfold avg
  simp only [Complex.re_ofReal_mul, mul_left_comm (weight m _) r]
  rw [intervalIntegral.integral_const_mul, mul_div_assoc]

theorem avg_finset {ι : Type*} (m : ℕ) (A : Finset ι) (f : ι → ℝ → ℂ)
    (hf : ∀ i ∈ A, Continuous (f i)) :
    avg m (fun x => ∑ i ∈ A, f i x) = ∑ i ∈ A, avg m (f i) := by
  unfold avg
  simp only [Complex.re_sum, Finset.mul_sum]
  rw [intervalIntegral.integral_finsetSum, Finset.sum_div]
  intro i hi
  exact ((wt_cont m).mul (Complex.continuous_re.comp (hf i hi))).intervalIntegrable _ _

theorem avg_re (m : ℕ) (F : ℂ → ℂ) (hF : Continuous F) :
    avg m (fun x => F x) =
    (∫ x in (-1:ℝ)..1, taper m x * F x).re / mass m := by
  have hc : Continuous (fun x : ℝ => taper m x * F x) := by unfold taper; fun_prop
  have hh := Complex.reCLM.intervalIntegral_comp_comm (hc.intervalIntegrable (μ := volume) (-1) 1)
  have hw (x : ℝ) : taper m x = (weight m x : ℂ) := by simp [taper, weight]
  apply congrArg (· / mass m)
  simpa [hw, Complex.re_ofReal_mul] using hh

theorem mass_dilate (h : Scale m s) :
    (∫ x in (-1:ℝ)..1, weight m ((1-s/500)*x) + s/10000) ≤ (1+s/100)*mass m := by
  let r := 1-s/500
  have hr : 0 < r := by dsimp [r]; linarith [h.small]
  have hr' : r ≤ 1 := by dsimp [r]; linarith [h.pos]
  have hc : Continuous (fun x : ℝ => weight m (r*x)) :=
    (wt_cont m).comp (continuous_const.mul continuous_id)
  rw [intervalIntegral.integral_add (hc.intervalIntegrable ..) intervalIntegrable_const,
    intervalIntegral.integral_comp_mul_left _ hr.ne', intervalIntegral.integral_const,
    smul_eq_mul, smul_eq_mul]
  have hh := restrict_wt (m := m) (a := r*(-1)) (b := r*1) (by linarith)
    (by linarith) (by linarith)
  have hri : r⁻¹ ≤ 1+s/200 := by
    rw [inv_le_iff_one_le_mul₀ hr]
    dsimp [r]
    nlinarith [h.pos, h.small]
  have hhh := mul_le_mul_of_nonneg_left hh (inv_nonneg.mpr hr.le)
  have hm := mul_le_mul_of_nonneg_right hri (mass_pos h).le
  change r⁻¹ * _ + _ ≤ _
  nlinarith [mass_low h, h.pos]

end TruthMines.Results.Depolarizing
