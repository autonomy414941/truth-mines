/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.MeasureTheory.Measure.LevyConvergence
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.TaylorExpansion

/-! # Method of moments with a compactly supported real limit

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

/-- The genuine Taylor error is controlled by an absolute moment,
including measures on the full real line. -/
theorem charMomentTaylor_norm_error (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hI : ∀ n : ℕ, Integrable (fun x : ℝ=>x^n) μ)
    (n : ℕ) (t : ℝ) (ht : 0<t) :
    ‖charFun μ t-charMomentTaylor μ n t‖≤
      (∫ x : ℝ,‖x‖^(n+1) ∂μ)*t^(n+1)/(n.factorial:ℝ) := by
  have hLp : MemLp id (n+1:ℕ) μ := by
    apply (integrable_norm_rpow_iff (f:=id) (by fun_prop)
      (by simp : ((n+1:ℕ):ℝ≥0∞)≠0) (by simp)).mp
    simpa only [id,Real.rpow_natCast,ENNReal.toReal_natCast,norm_pow] using (hI (n+1)).norm
  have hc : ContDiff ℝ (n+1) (charFun μ) := contDiff_charFun hLp
  have hDeriv (y : ℝ) (hy : y∈Set.Icc 0 t) :
      ‖iteratedDerivWithin (n+1) (charFun μ) (Set.Icc 0 t) y‖≤∫ x : ℝ,‖x‖^(n+1) ∂μ := by
    rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc ht) hc.contDiffAt hy,
      iteratedDeriv_charFun hLp,norm_mul,norm_pow,Complex.norm_I,one_pow,one_mul]
    refine (norm_integral_le_integral_norm _).trans_eq ?_
    apply integral_congr_ae
    filter_upwards [] with x
    simp [norm_pow,Complex.norm_real,Complex.norm_exp,Complex.mul_re]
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

theorem charMomentTaylor_error (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hpos : ∀ᵐ x ∂μ,0≤x) (hI : ∀ n : ℕ, Integrable (fun x : ℝ=>x^n) μ)
    (n : ℕ) (t : ℝ) (ht : 0<t) :
    ‖charFun μ t-charMomentTaylor μ n t‖≤
      (∫ x : ℝ,x^(n+1) ∂μ)*t^(n+1)/(n.factorial:ℝ) := by
  have h := charMomentTaylor_norm_error μ hI n t ht
  rwa [show (∫ x : ℝ,‖x‖^(n+1) ∂μ) = ∫ x : ℝ,x^(n+1) ∂μ from by
    apply integral_congr_ae
    filter_upwards [hpos] with x hx
    rw [Real.norm_of_nonneg hx]] at h

/-- Convergence of all moments to a compactly supported real probability
implies weak convergence by the characteristic-function method. There
is no support restriction on the approximating measures. Choose the
Taylor remainder to be an even moment. -/
theorem weak_of_compact_moments (ν : ℕ→ProbabilityMeasure ℝ) (ν₀ : ProbabilityMeasure ℝ)
    (L : ℝ) (hL : 1≤L)
    (hsupp : ∀ᵐ x ∂(ν₀ : Measure ℝ),x∈Set.Icc (-L) L)
    (hI : ∀ n k,Integrable (fun x : ℝ=>x^k) (ν n : Measure ℝ))
    (hI₀ : ∀ k,Integrable (fun x : ℝ=>x^k) (ν₀ : Measure ℝ))
    (hMom : ∀ k : ℕ,Tendsto (fun n : ℕ=>∫ x : ℝ,x^k ∂(ν n : Measure ℝ))
      atTop (𝓝 (∫ x : ℝ,x^k ∂(ν₀ : Measure ℝ)))) :
    Tendsto ν atTop (𝓝 ν₀) := by
  apply ProbabilityMeasure.tendsto_iff_tendsto_charFun.2
  have hbound₀ (k : ℕ) : (∫ x : ℝ,‖x‖^k ∂(ν₀ : Measure ℝ))≤L^k := by
    calc
      _ ≤ ∫ x : ℝ,L^k ∂(ν₀ : Measure ℝ) :=
        integral_mono_ae (by simpa [norm_pow] using (hI₀ k).norm) (integrable_const _) (by
          filter_upwards [hsupp] with x hx
          exact pow_le_pow_left₀ (norm_nonneg x) (by rw [Real.norm_eq_abs]; exact abs_le.mpr hx) k)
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
    obtain ⟨j,hj⟩ := eventually_atTop.1 (hDecay.eventually_lt_const (show 0<ε/3 by positivity))
    let k := 2*j+1
    have hk' := hj k (by dsimp [k]; omega)
    have heven (x : ℝ) : ‖x‖^(k+1)=x^(k+1) := by
      rw [← norm_pow,Real.norm_of_nonneg]
      rw [show k+1=2*(j+1) by dsimp [k]; omega,pow_mul]
      positivity
    have hM (ρ : ProbabilityMeasure ℝ) :
        (∫ x : ℝ,‖x‖^(k+1) ∂(ρ : Measure ℝ)) =
          ∫ x : ℝ,x^(k+1) ∂(ρ : Measure ℝ) :=
      integral_congr_ae (Filter.Eventually.of_forall heven)
    have hb₀ : (∫ x : ℝ,x^(k+1) ∂(ν₀ : Measure ℝ))≤L^(k+1) := by
      rw [← hM ν₀]
      exact hbound₀ (k+1)
    have hupper : ∀ᶠ j : ℕ in atTop,(∫ x : ℝ,x^(k+1) ∂(ν j : Measure ℝ))≤2*L^(k+1) := by
      have hp : 0<L^(k+1) := by positivity
      have hlt : (∫ x : ℝ,x^(k+1) ∂(ν₀ : Measure ℝ))<2*L^(k+1) := by
        linarith [hb₀]
      filter_upwards [(hMom (k+1)).eventually_lt_const hlt] with j hj
      exact hj.le
    have hnear₀ : ‖charFun (ν₀ : Measure ℝ) t-charMomentTaylor (ν₀ : Measure ℝ) k t‖<ε/3 := by
      have h := charMomentTaylor_norm_error (ν₀ : Measure ℝ) hI₀ k t ht
      rw [hM ν₀] at h
      refine h.trans_lt ?_
      apply lt_of_le_of_lt _ hk'
      gcongr
      linarith [hb₀,show 0≤L^(k+1) by positivity]
    filter_upwards [hupper,(Metric.tendsto_nhds.1 (hTaylorLim k t)) (ε/3) (by positivity)] with j hj htay
    have hnear : ‖charFun (ν j : Measure ℝ) t-charMomentTaylor (ν j : Measure ℝ) k t‖<ε/3 := by
      have h := charMomentTaylor_norm_error (ν j : Measure ℝ) (hI j) k t ht
      rw [hM (ν j)] at h
      refine h.trans_lt ?_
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

/-- The earlier nonnegative-support specialization, obtained directly
from the full real compact-support moment theorem. -/
theorem weak_of_nonnegative_moments (ν : ℕ→ProbabilityMeasure ℝ) (ν₀ : ProbabilityMeasure ℝ)
    (L : ℝ) (hL : 1≤L)
    (_hpos : ∀ n, ∀ᵐ x ∂(ν n : Measure ℝ),0≤x)
    (hsupp : ∀ᵐ x ∂(ν₀ : Measure ℝ),x∈Set.Icc 0 L)
    (hI : ∀ n k,Integrable (fun x : ℝ=>x^k) (ν n : Measure ℝ))
    (hI₀ : ∀ k,Integrable (fun x : ℝ=>x^k) (ν₀ : Measure ℝ))
    (hMom : ∀ k : ℕ,Tendsto (fun n : ℕ=>∫ x : ℝ,x^k ∂(ν n : Measure ℝ))
      atTop (𝓝 (∫ x : ℝ,x^k ∂(ν₀ : Measure ℝ)))) :
    Tendsto ν atTop (𝓝 ν₀) := by
  apply weak_of_compact_moments ν ν₀ L hL _ hI hI₀ hMom
  filter_upwards [hsupp] with x hx
  exact ⟨by linarith [hx.1],hx.2⟩

end TruthMines.Core.Probability.FreeProbability
