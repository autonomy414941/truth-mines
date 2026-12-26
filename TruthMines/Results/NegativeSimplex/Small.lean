module

public import TruthMines.Results.NegativeSimplex.Growth

/-!
# Matching the linear term for arbitrarily small correlations
-/

@[expose] public section

open ProbabilityTheory MeasureTheory Filter Set Real Topology
open scoped RealInnerProductSpace ENNReal

noncomputable section

namespace TruthMines.Results.NegativeSimplex

private theorem taylor_lower {x : ℝ} (hx : 0 ≤ x) (hu : x ≤ 1) :
    1-x+x^2/2 - x^3/4 ≤ exp (-x) := by
  have he := Real.exp_bound (x := -x) (by rwa [abs_neg,abs_of_nonneg hx]) (by decide : 0 < 3)
  rw [abs_neg, abs_of_nonneg hx] at he
  norm_num [Finset.sum_range_succ, Nat.factorial] at he
  linarith [(abs_le.mp he).1, pow_nonneg hx 3]

private theorem bounded_argument {t U N : ℝ} (ht : 0 ≤ t) (hu : t ≤ 1/107) (hU : 0 ≤ U)
    (hn : 0 < N) (hg : U^4 ≤ 1296*N) (hb : t ≤ U/N) :
    rate t * U ≤ 1 ∧ (rate t * U)^3 ≤ 1800*t^2 := by
  have hr := rate_bounds ht hu
  have hh : t*U^3 ≤ 1296 := by
    have he := mul_le_mul_of_nonneg_right hb (pow_nonneg hU 3)
    rw [div_mul_eq_mul_div, show U*U^3 = U^4 by ring] at he
    exact he.trans ((div_le_iff₀ hn).mpr hg)
  have he : (rate t * U)^3 ≤ 1800*t^2 := by
    refine le_trans (pow_le_pow_left₀ (mul_nonneg (ht.trans hr.1) hU)
      (mul_le_mul_of_nonneg_right hr.2 hU) 3) ?_
    linarith [mul_le_mul_of_nonneg_left hh (sq_nonneg t), sq_nonneg t]
  have hw : (rate t * U)^3 ≤ 1 := by nlinarith
  exact ⟨le_of_pow_le_pow_left₀ (by decide : (3:ℕ) ≠ 0) (by norm_num) (by simpa using hw), he⟩

private theorem perturbative {t U N : ℝ} (ht : 0 ≤ t) (hu : t ≤ 1/107) (hU : 0 ≤ U)
    (hn : 0 < N) (hg : U^4 ≤ 1296*N) (hg' : U^2 ≤ 7*N) (hb : t ≤ U/N) :
    1-t*U+t^2/2*(U^2-2*U+67) + N*t^4 ≤ exp (-rate t*U + 2000*t^2) := by
  have hh := bounded_argument ht hu hU hn hg hb
  have hr : t*U ≤ rate t*U := mul_le_mul_of_nonneg_right (rate_bounds ht hu).1 hU
  have hp := mul_nonneg ht hU
  have he := taylor_lower (hp.trans hr) hh.1
  have hz : rate t * U = t*U + t^2*U + t^2*(rate t * U) := by
    have : 0 < 1-t := by linarith
    unfold rate
    field_simp
    ring
  have h₁ : N*t^4 ≤ 7*t^2 := by
    have hw : N*t^2 ≤ 7 := by
      have hl := pow_le_pow_left₀ ht hb 2
      rw [div_pow, le_div_iff₀ (by positivity)] at hl
      apply le_of_mul_le_mul_right _ hn
      linarith
    linarith [mul_le_mul_of_nonneg_right hw (sq_nonneg t)]
  have h₂ : (1:ℝ)/4 ≤ exp (-(rate t*U)) := by
    rw [exp_neg, ← one_div, one_div_le_one_div (by norm_num) (exp_pos _)]
    refine (exp_le_exp.mpr hh.1).trans ?_
    have hl := exp_bound_div_one_sub_of_interval (x := 1/2) (by norm_num) (by norm_num)
    norm_num at hl
    rw [show (1:ℝ) = 1/2+1/2 by norm_num, exp_add]
    nlinarith [exp_pos (1/2)]
  rw [neg_mul, exp_add]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (add_one_le_exp _) (exp_pos _).le)
  linarith only [he, hz, h₁, hh.2, pow_le_pow_left₀ hp hr 2,
    mul_le_mul_of_nonneg_left hh.1 (sq_nonneg t),
    mul_le_mul_of_nonneg_left h₂ (sq_nonneg t), sq_nonneg t]

open Quantization
variable {ι : Type*} [Fintype ι] [Nontrivial ι]
local notation "q" => (Fintype.card ι : ℝ)

theorem small_upper {t : ℝ} (hq : 3 ≤ q) (ht : 0 ≤ t) (hu : t ≤ 1/107)
    (hb : t ≤ radiusSq ι / q) :
    q * agreement (-t) (simplex (ι := ι)) ≤ exp (-rate t * radiusSq ι + 2000*t^2) := by
  classical
  have hn : 0 < q := by positivity
  have hs := mul_le_mul_of_nonneg_left
    (simplex_upper (ι := ι) (by linarith) ht (by linarith)) hn.le
  rw [mul_add, mul_div_cancel₀ _ hn.ne'] at hs
  have hc := score_bound hq (max_nonneg (ι := ι)) price_square_le max_fourth_bound
    (max_variance (ι := ι) (by linarith)) (U := radiusSq ι) rfl
  have hg := growth hq
  refine hs.trans (le_trans ?_ (perturbative ht hu radius_relation.1 hn hg.2 hg.1 hb))
  linarith only [mul_le_mul_of_nonneg_left hc (sq_nonneg t)]
