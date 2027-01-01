/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.ChiralCriticalQED4DGlobalScreening.PlaquetteMeasureTightness
public import TruthMines.Results.ChiralCriticalQED4DGlobalScreening.ContinuousMomentLimits

/-!
# Weak limits with uniform exponential integrability

Finite monomials and the Laplace generating functionals are not
bounded cylinder functions. Uniform exponential moments give the
necessary second-moment bound for the continuous weak-limit transfer.
-/

@[expose] public section
noncomputable section
namespace TruthMines.Results.ChiralCriticalQED4DGlobalScreening

open MeasureTheory Finset Filter Topology
open scoped ENNReal NNReal BoundedContinuousFunction

variable {Ω : Type*} [MeasurableSpace Ω] [TopologicalSpace Ω]
  [OpensMeasurableSpace Ω] [HasOuterApproxClosed Ω]

/-- A finite signed exponential sum bounds the square of every finite
monomial. In particular, repeated coordinate indices cause no issue. -/
theorem monomial_sq_le_signedExp {m : ℕ} (x : Fin m→ℝ) :
    (∏ i,x i)^2 ≤ ∑ ε : Fin m→Bool,Real.exp (∑ i, if ε i then 2*x i else -2*x i) := by
  classical
  let ε : Fin m→Bool := fun i ↦ decide (0≤x i)
  have h (i : Fin m) : x i^2≤Real.exp (2*|x i|) := by
    calc
      _ = |x i|^2 := (sq_abs _).symm
      _ ≤ (Real.exp |x i|)^2 := pow_le_pow_left₀ (abs_nonneg _) (by linarith [Real.add_one_le_exp |x i|]) 2
      _ = _ := by rw [pow_two,← Real.exp_add]; congr 1; ring
  rw [← Finset.prod_pow]
  refine (Finset.prod_le_prod₀ (fun i _ ↦ sq_nonneg _) (fun i _ ↦ h i)).trans ?_
  rw [← Real.exp_sum]
  have heq (i : Fin m) : 2*|x i|=if ε i then 2*x i else -2*x i := by
    unfold ε
    by_cases hi : 0≤x i
    · simp [hi,abs_of_nonneg hi]
    · simp [hi,abs_of_neg (lt_of_not_ge hi)]
  simp_rw [heq]
  exact Finset.single_le_sum (f := fun e : Fin m→Bool ↦ Real.exp (∑ i,if e i then 2*x i else -2*x i))
    (fun _ _ ↦ Real.exp_nonneg _) (mem_univ ε)

omit [TopologicalSpace Ω] [OpensMeasurableSpace Ω] [HasOuterApproxClosed Ω] in
theorem uniform_monomial_secondMoment_bound (μn : ℕ→ProbabilityMeasure Ω)
    {m : ℕ} (X : Fin m→Ω→ℝ) (hX : ∀ i,Measurable (X i))
    (hExp : ∀ ε : Fin m→Bool,∃ C : NNReal,∀ n,
        (∫⁻ x,ENNReal.ofReal (Real.exp (∑ i,if ε i then 2*X i x else -2*X i x))
          ∂(μn n : Measure Ω))≤C) :
    ∃ C : NNReal,∀ n,(∫⁻ x,ENNReal.ofReal ((∏ i,X i x)^2) ∂(μn n : Measure Ω))≤C := by
  choose C hC using hExp
  refine ⟨∑ ε,C ε,fun n ↦ ?_⟩
  have h (x : Ω) := monomial_sq_le_signedExp (fun i ↦ X i x)
  refine (lintegral_mono fun x ↦ ENNReal.ofReal_le_ofReal (h x)).trans ?_
  have he (x : Ω) : ENNReal.ofReal (∑ ε : Fin m→Bool,Real.exp (∑ i,if ε i then 2*X i x else -2*X i x))=
      ∑ ε : Fin m→Bool,ENNReal.ofReal (Real.exp (∑ i,if ε i then 2*X i x else -2*X i x)) :=
    ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ Real.exp_nonneg _)
  simp_rw [he]
  have hm (ε : Fin m→Bool) : Measurable fun x ↦
      ENNReal.ofReal (Real.exp (∑ i,if ε i then 2*X i x else -2*X i x)) := by
    apply ENNReal.measurable_ofReal.comp
    apply Real.measurable_exp.comp
    apply Finset.measurable_sum
    intro i _
    cases ε i <;> simp
    · exact measurable_const.mul (hX i)
    · exact measurable_const.mul (hX i)
  rw [lintegral_finsetSum _ (fun ε _ ↦ hm ε)]
  simp only [ENNReal.ofNNReal_finsetSum]
  exact Finset.sum_le_sum fun ε _ ↦ hC ε n

theorem weakLimit_monomial (μn : ℕ→ProbabilityMeasure Ω) (μ : ProbabilityMeasure Ω)
    (hμ : Tendsto μn atTop (𝓝 μ)) {m : ℕ} (X : Fin m→Ω→ℝ)
    (hX : ∀ i,Continuous (X i))
    (hExp : ∀ ε : Fin m→Bool,∃ C : NNReal,∀ n,
        (∫⁻ x,ENNReal.ofReal (Real.exp (∑ i,if ε i then 2*X i x else -2*X i x))
          ∂(μn n : Measure Ω))≤C) :
    Integrable (fun x ↦ ∏ i,X i x) (μ : Measure Ω) ∧
      Tendsto (fun n ↦ ∫ x,∏ i,X i x ∂(μn n : Measure Ω)) atTop
        (𝓝 (∫ x,∏ i,X i x ∂(μ : Measure Ω))) := by
  obtain ⟨C,hC⟩ := uniform_monomial_secondMoment_bound μn X (fun i ↦ (hX i).measurable) hExp
  exact integral_tendsto_of_uniform_secondMoment μn μ hμ _
    (continuous_finsetProd _ fun i _ ↦ hX i) C hC

theorem weakLimit_laplace (μn : ℕ→ProbabilityMeasure Ω) (μ : ProbabilityMeasure Ω)
    (hμ : Tendsto μn atTop (𝓝 μ)) (X : Ω→ℝ) (hX : Continuous X)
    (C : NNReal) (hC : ∀ n,(∫⁻ x,ENNReal.ofReal (Real.exp (2*X x)) ∂(μn n : Measure Ω))≤C) :
    Integrable (fun x ↦ Real.exp (X x)) (μ : Measure Ω) ∧
      Tendsto (fun n ↦ ∫ x,Real.exp (X x) ∂(μn n : Measure Ω)) atTop
        (𝓝 (∫ x,Real.exp (X x) ∂(μ : Measure Ω))) := by
  apply integral_tendsto_of_uniform_secondMoment μn μ hμ _ (Real.continuous_exp.comp hX) C
  intro n
  change (∫⁻ x,ENNReal.ofReal ((Real.exp (X x))^2) ∂(μn n : Measure Ω))≤C
  simp_rw [pow_two,← Real.exp_add,← two_mul]
  exact hC n

omit [HasOuterApproxClosed Ω] in
theorem weakLimit_map_invariant [BorelSpace Ω] [T2Space (ProbabilityMeasure Ω)] (μn : ℕ→ProbabilityMeasure Ω) (μ : ProbabilityMeasure Ω)
    (hμ : Tendsto μn atTop (𝓝 μ)) (T : Ω→Ω) (hT : Continuous T)
    (hinv : ∀ᶠ n in atTop,Measure.map T (μn n : Measure Ω)=(μn n : Measure Ω)) :
    Measure.map T (μ : Measure Ω)=(μ : Measure Ω) := by
  let F (ν : ProbabilityMeasure Ω) := ProbabilityMeasure.map ν T
  have hF : Continuous F := ProbabilityMeasure.continuous_map hT
  have hlim : Tendsto (fun n ↦ F (μn n)) atTop (𝓝 (F μ)) := hF.continuousAt.tendsto.comp hμ
  have hh : (fun n ↦ F (μn n)) =ᶠ[atTop] μn := hinv.mono fun n hn ↦ by
    apply Subtype.ext
    exact hn
  exact congrArg (fun ν : ProbabilityMeasure Ω ↦ (ν : Measure Ω)) (tendsto_nhds_unique hlim (hμ.congr' hh.symm))

end TruthMines.Results.ChiralCriticalQED4DGlobalScreening
