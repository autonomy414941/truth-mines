module

public import TruthMines.Core.NumberTheory.Analytic.DirichletAFE.VerticalContourBounds
public import TruthMines.Results.HybridDensity.Transfer
public import TruthMines.Results.HybridDensity.Growth

/-! # The entire mollified product and its coefficients -/

@[expose] public noncomputable section

namespace TruthMines.Results.HybridDensity.LogFree

open TruthMines.Core.NumberTheory.Analytic.DirichletAFE.Contour (height_add)

open HybridDensity Complex ArithmeticFunction

variable {d : ℕ} {a ξ T L : ℝ} {F : Family d} {x : Twist}

theorem trunc_windowed (b : ArithmeticFunction ℂ) (ha : 0 < a) (hT : 2 ≤ T) :
    trunc (windowed b ha (Real.log T)) (T^(2*a)) = windowed b ha (Real.log T) := by
  have ht : 0 < T := by linarith
  have hl := Real.log_pos (by linarith : 1 < T)
  ext n
  by_cases hn : (n:ℝ) ≤ T^(2*a)
  · simp [trunc,hn]
  have hn0 : 0 < (n:ℝ) := (Real.rpow_pos_of_pos ht _).trans (not_le.mp hn)
  have hlog := Real.log_le_log (Real.rpow_pos_of_pos ht _) (not_le.mp hn).le
  rw [Real.log_rpow ht] at hlog
  have hn' : n ≠ 0 := Nat.ne_of_gt (by exact_mod_cast hn0)
  simp [trunc,windowed,hn,window_zero ha hl hn' hlog]

private theorem windowed_le (b : ArithmeticFunction ℂ) (ha : 0 < a) (L : ℝ) (n : ℕ) :
    ‖windowed b ha L n‖ ≤ ‖b n‖ := by
  simp only [windowed,coe_mk,norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) (norm_window _ _ _)

theorem norm_windowed_moll (hf : F.Admissible) (ha : 0 < a) (x : Twist) (hT : 0 < T)
    {z : ℂ} (hz : 0 ≤ z.re) :
    ‖moll (windowed F.b ha (Real.log T)) x (T^(2*a)) z‖ ≤ weightTwo F.b * T^(4*a) := by
  let b := windowed F.b ha (Real.log T)
  have h : finiteMean (absolute b) := by
    intro δ hδ
    refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_) (hf.invMean δ hδ)
    apply div_le_div_of_nonneg_right _ (by positivity)
    rw [absolute_apply,absolute_apply]
    exact pow_le_pow_left₀ (norm_nonneg _) (windowed_le _ _ _ _) _
  have hb : weightTwo b ≤ weightTwo F.b :=
    (summable_weight_two h).tsum_le_tsum (fun n =>
      div_le_div_of_nonneg_right (windowed_le _ _ _ n) (by positivity)) (summable_weight_two hf.invMean)
  refine (norm_moll_le h x (by positivity : 0 ≤ T^(2*a)) hz).trans ?_
  rw [sq,← Real.rpow_add hT,show 2*a+2*a = 4*a by ring]
  exact mul_le_mul_of_nonneg_right hb (by positivity)

def product (F : Family d) (ha : 0 < a) (T : ℝ) (x : Twist) : ℂ → ℂ :=
  F.L x * moll (windowed F.b ha (Real.log T)) x (T^(2*a))

theorem differentiable_product (hf : F.Admissible) (ha : 0 < a) (T : ℝ) (hx : x ∈ F.twists) :
    Differentiable ℂ (product F ha T x) :=
  (hf.differentiable_L hx).mul (differentiable_moll _ _ _)

theorem product_series (hf : F.Admissible) (ha : 0 < a) (hT : 2 ≤ T) (hx : x ∈ F.twists)
    (s : ℂ) (hs : 1 < s.re) :
    LSeriesHasSum (twist x (coeff F ha (Real.log T))) s (product F ha T x s) := by
  have ht : 0 < T := by linarith
  have hm := series_moll (windowed F.b ha (Real.log T)) x (by positivity : 0 ≤ T^(2*a)) s
  rw [trunc_windowed _ _ hT] at hm
  rw [coeff,mul_comm _ F.a,← twist_product]
  exact (show LSeriesHasSum (twist x F.a) s _ from hf.series _ hx s hs).convolution hm

theorem product_bound (hf : F.Admissible) (ha : 0 < a) (hξ : 0 < ξ) (hξ' : ξ ≤ 1/4) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ (T : ℝ), 2 ≤ T → ∀ x ∈ F.twists, ∀ s : ℂ, s.re ≤ 1+ξ/2 →
    (x.q:ℝ) * (1 + |s.im|) ≤ 4*T → ∀ z : ℂ, ξ - s.re ≤ z.re → z.re ≤ 2 →
      ‖product F ha T x (s+z)‖ ≤
        B * T^(power d ξ + 4*a) * (1 + |z.im|)^(2*d) := by
  obtain ⟨C,hC,hg⟩ := growth_bound hf hξ hξ'
  have hc : 0 < C := by linarith
  have hp := power_nonneg d hξ
  have hw := weightTwo_nonneg F.b
  refine ⟨max 1 (C * 4^power d ξ * weightTwo F.b),le_max_left _ _,
    fun T hT x hx s hs ht z hz hu => ?_⟩
  have ht0 : 0 < T := by linarith
  have hq : (x.q:ℝ)*(1+|(s+z).im|) ≤ 4*T*(1+|z.im|) := by
    rw [add_im]
    refine (mul_le_mul_of_nonneg_left (height_add _ _) (by positivity)).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right ht (by positivity)
  have hpow : (1+|z.im|)^power d ξ ≤ (1+|z.im|)^(2*d) := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by simp) (power_le d hξ')
  have hi := Real.rpow_le_rpow (by positivity) hq hp
  rw [Real.mul_rpow (by positivity : 0 ≤ 4*T) (by positivity),
    Real.mul_rpow (by positivity) ht0.le] at hi
  have h1 := (hg x hx (s+z) (by rw [add_re];linarith) (by rw [add_re];linarith)).trans
    (mul_le_mul_of_nonneg_left
      (hi.trans (mul_le_mul_of_nonneg_left hpow (by positivity))) hc.le)
  have h2 := norm_windowed_moll hf ha x ht0 (z := s+z) (by rw [add_re];linarith)
  rw [product,Pi.mul_apply,norm_mul]
  refine (mul_le_mul h1 h2 (norm_nonneg _) (by positivity)).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)) (by positivity))
  rw [Real.rpow_add ht0]
  exact le_of_eq (by ring)

end TruthMines.Results.HybridDensity.LogFree
