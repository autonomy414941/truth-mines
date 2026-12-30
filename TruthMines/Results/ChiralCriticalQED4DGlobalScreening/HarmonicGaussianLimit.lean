/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.ChiralCriticalQED4DGlobalScreening.GaussianCrossingKernel
public import TruthMines.Results.ChiralCriticalQED4DGlobalScreening.TwoCutNeutralTuples
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Order.Filter.AtTopBot.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Gaussian averaging of periodic finite Fourier polynomials

As the positive quadratic coefficient goes to zero, the normalized
Gaussian average of every nonzero real frequency goes to zero.
The exact finite Fourier expansion of a periodic integrand therefore
has the same limit as its normalized torus average.
-/

@[expose] public section
noncomputable section
namespace TruthMines.Results.ChiralCriticalQED4DGlobalScreening

open Finset MeasureTheory ProbabilityTheory Filter
open scoped Topology ENNReal ComplexConjugate
open TruthMines.Core.MeasureTheory.GaugeTheory

variable {ι : Type*} [Fintype ι]

def spreadingModeCoefficient (a : ι → ℝ) (n : ℕ) : ι → ℝ :=
  fun i ↦ a i / ((n+1 : ℕ) : ℝ)

omit [Fintype ι] in
theorem spreadingModeCoefficient_pos (a : ι → ℝ) (ha : ∀ i, 0<a i) (n : ℕ) :
    ∀ i, 0<spreadingModeCoefficient a n i := fun i ↦ div_pos (ha i) (by positivity)

def spreadingModeMeasure (a : ι → ℝ) (n : ℕ) : Measure (ι → ℝ) :=
  Measure.pi fun i ↦ normalModeMeasure (spreadingModeCoefficient a n i)

theorem spreadingModeMeasure_isProbability (a : ι → ℝ) (ha : ∀ i, 0<a i) (n : ℕ) :
    IsProbabilityMeasure (spreadingModeMeasure a n) := by
  have (i : ι) : IsProbabilityMeasure (normalModeMeasure (spreadingModeCoefficient a n i)) :=
    positiveMode_isProbability _ (spreadingModeCoefficient_pos a ha n i)
  unfold spreadingModeMeasure
  infer_instance

theorem spreadingMode_fourier (a : ι → ℝ) (ha : ∀ i, 0<a i) (k : ι → ℝ) (n : ℕ) :
    (∫ x, boundaryCharacter k x ∂spreadingModeMeasure a n) =
      (Real.exp (-((n+1 : ℕ) : ℝ)*(modeSumVariance a ha k : ℝ)/2) : ℂ) := by
  unfold boundaryCharacter spreadingModeMeasure
  rw [modeSum_fourier _ (spreadingModeCoefficient_pos a ha n) k]
  rw [Complex.ofReal_exp]
  congr 1
  have hv :
      (modeSumVariance (spreadingModeCoefficient a n) (spreadingModeCoefficient_pos a ha n) k : ℝ) =
        ((n+1 : ℕ) : ℝ)*(modeSumVariance a ha k : ℝ) := by
    change (∑ i, k i^2 * (2*(a i/((n+1:ℕ):ℝ)))⁻¹) =
      ((n+1:ℕ):ℝ) * ∑ i, k i^2*(2*a i)⁻¹
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hn : ((n+1:ℕ):ℝ) ≠ 0 := by positivity
    field_simp [(ha i).ne']
  rw [hv]
  push_cast
  ring

theorem modeSumVariance_pos_of_ne_zero (a : ι → ℝ) (ha : ∀ i, 0<a i) (k : ι → ℝ)
    (hk : k≠0) : 0<(modeSumVariance a ha k : ℝ) := by
  have hx : ∃ i, k i≠0 := by
    by_contra h
    push Not at h
    apply hk
    funext i
    exact h i
  obtain ⟨i,hi⟩ := hx
  change 0<∑ j, k j^2*(2*a j)⁻¹
  apply Finset.sum_pos' (fun j _ ↦ mul_nonneg (sq_nonneg _) (inv_nonneg.mpr (mul_nonneg (by norm_num) (ha j).le)))
  exact ⟨i,Finset.mem_univ _,mul_pos (sq_pos_of_ne_zero hi) (inv_pos.mpr (mul_pos two_pos (ha i)))⟩

theorem spreadingMode_character_tendsto (a : ι → ℝ) (ha : ∀ i, 0<a i) (k : ι → ℝ) :
    Tendsto (fun n ↦ ∫ x, boundaryCharacter k x ∂spreadingModeMeasure a n) atTop
      (𝓝 (if k=0 then (1:ℂ) else 0)) := by
  classical
  by_cases h : k=0
  · subst k
    simp_rw [spreadingMode_fourier a ha]
    have hz : (modeSumVariance a ha (0 : ι → ℝ) : ℝ)=0 := by
      change (∑ i, (0 : ℝ)^2 * (positiveModeVariance (a i) (ha i) : ℝ))=0
      simp
    simp [hz]
  · rw [ite_eq_right h]
    simp_rw [spreadingMode_fourier a ha]
    have hv := modeSumVariance_pos_of_ne_zero a ha k h
    have ht : Tendsto (fun n : ℕ ↦ ((n+1:ℕ):ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
    have hm : Tendsto (fun n : ℕ ↦ -(modeSumVariance a ha k : ℝ)/2 * ((n+1:ℕ):ℝ)) atTop atBot :=
      (tendsto_const_mul_atBot_of_neg (by linarith : -(modeSumVariance a ha k : ℝ)/2<0)).2 ht
    have hlim := Complex.continuous_ofReal.continuousAt.tendsto.comp (Real.tendsto_exp_atBot.comp hm)
    simpa only [Function.comp_def, Complex.ofReal_zero, show ∀ n:ℕ,
      -(modeSumVariance a ha k : ℝ)/2*((n+1:ℕ):ℝ)=
      -((n+1:ℕ):ℝ)*(modeSumVariance a ha k : ℝ)/2 by intro; ring] using hlim

/-- A finite Fourier sum, with arbitrary integer vector frequencies. -/
theorem spreadingMode_finiteFourier_tendsto (a : ι → ℝ) (ha : ∀ i, 0<a i)
    {J : Type*} (s : Finset J) (c : J → ℂ) (m : J → ι → ℤ) :
    Tendsto (fun n ↦ ∫ x, ∑ j ∈ s, c j*boundaryCharacter (fun i ↦ (m j i : ℝ)) x
      ∂spreadingModeMeasure a n) atTop
        (𝓝 (∑ j ∈ s, c j*(if m j=0 then 1 else 0))) := by
  classical
  have hi (n : ℕ) (j : J) : Integrable
      (fun x ↦ c j*boundaryCharacter (fun i ↦ (m j i : ℝ)) x) (spreadingModeMeasure a n) := by
    have := spreadingModeMeasure_isProbability a ha n
    have hc : Continuous (fun x ↦ c j*boundaryCharacter (fun i ↦ (m j i : ℝ)) x) := by
      unfold boundaryCharacter
      fun_prop
    refine Integrable.of_bound hc.aestronglyMeasurable ‖c j‖ ?_
    exact Filter.Eventually.of_forall fun x ↦ by rw [norm_mul,boundaryCharacter_norm,mul_one]
  simp_rw [integral_finsetSum _ (fun j _ ↦ hi _ j),integral_const_mul]
  apply tendsto_finsetSum
  intro j _
  have hz : (fun i ↦ (m j i : ℝ))=0 ↔ m j=0 := by
    constructor
    · intro he
      funext i
      have h0 : (m j i : ℝ)=0 := by simpa using congrFun he i
      exact_mod_cast h0
    · intro he
      funext i
      simp [he]
  simpa only [hz] using tendsto_const_nhds.mul
    (spreadingMode_character_tendsto a ha (fun i ↦ (m j i : ℝ)))

end TruthMines.Results.ChiralCriticalQED4DGlobalScreening
