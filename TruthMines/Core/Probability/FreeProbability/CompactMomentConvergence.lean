/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.MeasureTheory.Measure.LevyConvergence
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.TaylorExpansion

/-! # Method of moments with a compactly supported nonnegative limit

Use the genuine characteristic-function Taylor theorem and Lévy's
continuity theorem; no exponential moment of the approximating laws
is needed.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset Filter Topology MeasureTheory Complex
open scoped BigOperators Topology ENNReal
namespace TruthMines.Core.Probability.FreeProbability

def charMomentTaylor (μ : Measure ℝ) (n : ℕ) (t : ℝ) : ℂ :=
  ∑ k ∈ range (n+1), (k.factorial:ℂ)⁻¹ * ((t:ℂ)*I)^k *
    Complex.ofReal (∫ x : ℝ,x^k ∂μ : ℝ)

theorem charMomentTaylor_error (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hpos : ∀ᵐ x ∂μ,0≤x) (hI : ∀ n : ℕ, Integrable (fun x : ℝ=>x^n) μ)
    (n : ℕ) (t : ℝ) (ht : 0<t) :
    ‖charFun μ t-charMomentTaylor μ n t‖≤
      (∫ x : ℝ,x^(n+1) ∂μ)*t^(n+1)/(n.factorial:ℝ) := by
  have hLp : MemLp id (n+1:ℕ) μ := by
    apply (integrable_norm_rpow_iff (f:=id) (by fun_prop)
      (by simp : ((n+1:ℕ):ℝ≥0∞)≠0) (by simp)).mp
    apply (hI (n+1)).congr
    filter_upwards [hpos] with x hx
    simp only [id,Real.norm_of_nonneg hx,ENNReal.toReal_natCast,Real.rpow_natCast]
  have hc : ContDiff ℝ (n+1) (charFun μ) := contDiff_charFun hLp
  have hDeriv (y : ℝ) (hy : y∈Set.Icc 0 t) :
      ‖iteratedDerivWithin (n+1) (charFun μ) (Set.Icc 0 t) y‖≤∫ x : ℝ,x^(n+1) ∂μ := by
    rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc ht) hc.contDiffAt hy,
      iteratedDeriv_charFun hLp,norm_mul,norm_pow,Complex.norm_I,one_pow,one_mul]
    refine (norm_integral_le_integral_norm _).trans_eq ?_
    apply integral_congr_ae
    filter_upwards [hpos] with x hx
    simp [norm_pow,Complex.norm_real,Real.norm_of_nonneg hx,Complex.norm_exp,Complex.mul_re]
  have hTaylor : taylorWithinEval (charFun μ) n (Set.Icc 0 t) 0 t=charMomentTaylor μ n t := by
    have hn : MemLp id (n:ℕ) μ := hLp.mono_exponent (by norm_cast; omega)
    rw [charMomentTaylor,← taylorWithinEval_charFun_zero hn]
    simp_rw [taylor_within_apply,iteratedDerivWithin_univ]
    apply sum_congr rfl
    intro k hk
    rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc ht)
      (hc.of_le (by exact_mod_cast Nat.le_of_lt (mem_range.mp hk))).contDiffAt
      (Set.left_mem_Icc.mpr ht.le)]
  have h := taylor_mean_remainder_bound ht.le hc.contDiffOn (Set.right_mem_Icc.mpr ht.le) hDeriv
  rw [hTaylor,sub_zero] at h
  exact h

/-- Convergence of all moments to a compactly supported probability on
the nonnegative real axis implies weak convergence. -/
theorem weak_of_nonnegative_moments (ν : ℕ→ProbabilityMeasure ℝ) (ν₀ : ProbabilityMeasure ℝ)
    (L : ℝ) (hL : 1≤L)
    (hpos : ∀ n, ∀ᵐ x ∂(ν n : Measure ℝ),0≤x)
    (hsupp : ∀ᵐ x ∂(ν₀ : Measure ℝ),x∈Set.Icc 0 L)
    (hI : ∀ n k,Integrable (fun x : ℝ=>x^k) (ν n : Measure ℝ))
    (hI₀ : ∀ k,Integrable (fun x : ℝ=>x^k) (ν₀ : Measure ℝ))
    (hMom : ∀ k : ℕ,Tendsto (fun n : ℕ=>∫ x : ℝ,x^k ∂(ν n : Measure ℝ))
      atTop (𝓝 (∫ x : ℝ,x^k ∂(ν₀ : Measure ℝ)))) :
    Tendsto ν atTop (𝓝 ν₀) := by
  apply ProbabilityMeasure.tendsto_iff_tendsto_charFun.2
  have hpos₀ : ∀ᵐ x ∂(ν₀ : Measure ℝ),0≤x := by
    filter_upwards [hsupp] with x hx
    exact hx.1
  have hbound₀ (k : ℕ) : (∫ x : ℝ,x^k ∂(ν₀ : Measure ℝ))≤L^k := by
    calc
      _ ≤ ∫ x : ℝ,L^k ∂(ν₀ : Measure ℝ) :=
        integral_mono_ae (hI₀ k) (integrable_const _) (by
          filter_upwards [hsupp] with x hx
          exact pow_le_pow_left₀ hx.1 hx.2 k)
      _ = _ := by simp
  have hTaylorLim (n : ℕ) (t : ℝ) :
      Tendsto (fun j : ℕ=>charMomentTaylor (ν j : Measure ℝ) n t) atTop
        (𝓝 (charMomentTaylor (ν₀ : Measure ℝ) n t)) := by
    unfold charMomentTaylor
    apply tendsto_finsetSum
    intro k _
    exact tendsto_const_nhds.mul ((Complex.continuous_ofReal.tendsto _).comp (hMom k))
  have hpositive (t : ℝ) (ht : 0<t) :
      Tendsto (fun n : ℕ=>charFun (ν n : Measure ℝ) t) atTop
        (𝓝 (charFun (ν₀ : Measure ℝ) t)) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hDecay : Tendsto (fun n : ℕ=>2*L^(n+1)*t^(n+1)/(n.factorial:ℝ)) atTop (𝓝 0) := by
      have hh := (Real.summable_pow_div_factorial (L*t)).tendsto_atTop_zero.const_mul (2*(L*t))
      simp only [mul_zero] at hh
      apply hh.congr
      intro n
      simp only [mul_pow,pow_succ]
      ring
    obtain ⟨k,hk⟩ := eventually_atTop.1 (hDecay.eventually_lt_const (show 0<ε/3 by positivity))
    have hk' := hk k le_rfl
    have hupper : ∀ᶠ j : ℕ in atTop,(∫ x : ℝ,x^(k+1) ∂(ν j : Measure ℝ))≤2*L^(k+1) := by
      have hp : 0<L^(k+1) := by positivity
      have hlt : (∫ x : ℝ,x^(k+1) ∂(ν₀ : Measure ℝ))<2*L^(k+1) := by
        linarith [hbound₀ (k+1)]
      filter_upwards [(hMom (k+1)).eventually_lt_const hlt] with j hj
      exact hj.le
    have hnear₀ : ‖charFun (ν₀ : Measure ℝ) t-charMomentTaylor (ν₀ : Measure ℝ) k t‖<ε/3 := by
      refine (charMomentTaylor_error _ hpos₀ hI₀ k t ht).trans_lt ?_
      apply lt_of_le_of_lt _ hk'
      gcongr
      linarith [hbound₀ (k+1),show 0≤L^(k+1) by positivity]
    filter_upwards [hupper,(Metric.tendsto_nhds.1 (hTaylorLim k t)) (ε/3) (by positivity)] with j hj htay
    have hnear : ‖charFun (ν j : Measure ℝ) t-charMomentTaylor (ν j : Measure ℝ) k t‖<ε/3 := by
      refine (charMomentTaylor_error _ (hpos j) (hI j) k t ht).trans_lt ?_
      apply lt_of_le_of_lt _ hk'
      gcongr
    rw [dist_eq_norm] at htay ⊢
    have hdist : ‖charFun (ν j : Measure ℝ) t-charFun (ν₀ : Measure ℝ) t‖≤
        ‖charFun (ν j : Measure ℝ) t-charMomentTaylor (ν j : Measure ℝ) k t‖+
        ‖charMomentTaylor (ν j : Measure ℝ) k t-charMomentTaylor (ν₀ : Measure ℝ) k t‖+
        ‖charFun (ν₀ : Measure ℝ) t-charMomentTaylor (ν₀ : Measure ℝ) k t‖ := by
      calc
        _ ≤ ‖charFun (ν j : Measure ℝ) t-charMomentTaylor (ν j : Measure ℝ) k t‖+
            ‖charMomentTaylor (ν j : Measure ℝ) k t-charFun (ν₀ : Measure ℝ) t‖ := by
          rw [show charFun (ν j : Measure ℝ) t-charFun (ν₀ : Measure ℝ) t =
              (charFun (ν j : Measure ℝ) t-charMomentTaylor (ν j : Measure ℝ) k t)+
              (charMomentTaylor (ν j : Measure ℝ) k t-charFun (ν₀ : Measure ℝ) t) from by ring]
          exact norm_add_le _ _
        _ ≤ _ := by
          rw [add_assoc]
          apply add_le_add_right
          rw [norm_sub_rev (charFun (ν₀ : Measure ℝ) t) (charMomentTaylor (ν₀ : Measure ℝ) k t)]
          rw [show charMomentTaylor (ν j : Measure ℝ) k t-charFun (ν₀ : Measure ℝ) t =
              (charMomentTaylor (ν j : Measure ℝ) k t-charMomentTaylor (ν₀ : Measure ℝ) k t)+
              (charMomentTaylor (ν₀ : Measure ℝ) k t-charFun (ν₀ : Measure ℝ) t) from by ring]
          exact norm_add_le _ _
    linarith
  intro t
  rcases lt_trichotomy t 0 with ht|rfl|ht
  · have h := (Complex.continuous_conj.tendsto _).comp (hpositive (-t) (neg_pos.mpr ht))
    simpa only [Function.comp_def,← charFun_neg,neg_neg] using h
  · simp
  · exact hpositive t ht

end TruthMines.Core.Probability.FreeProbability
