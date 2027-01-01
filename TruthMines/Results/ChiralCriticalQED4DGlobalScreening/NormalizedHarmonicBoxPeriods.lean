/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.ChiralCriticalQED4DGlobalScreening.HarmonicPolynomialAverages
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Tactic.FieldSimp

/-!
# Exact invariance of normalized periodic box averages under longer periods

The original harmonic interval may be shorter than the full link
angle interval. Each longer interval is a positive integer multiple
of the actual period. This normalization is independent of the
Gaussian limiting argument.
-/

@[expose] public section
noncomputable section
namespace TruthMines.Results.ChiralCriticalQED4DGlobalScreening

open Finset MeasureTheory Filter Set
open scoped ENNReal

def normalizedInterval (T : ℝ) : Measure ℝ :=
  ENNReal.ofReal T⁻¹ • volume.restrict (Ico 0 T)

theorem normalizedInterval_probability (T : ℝ) (hT : 0<T) :
    IsProbabilityMeasure (normalizedInterval T) := by
  refine ⟨?_⟩
  rw [normalizedInterval,Measure.smul_apply,Measure.restrict_apply MeasurableSet.univ,
    Set.univ_inter,Real.volume_Ico,sub_zero,smul_eq_mul,← ENNReal.ofReal_mul (inv_nonneg.mpr hT.le),
    inv_mul_cancel₀ hT.ne',ENNReal.ofReal_one]

theorem normalizedInterval_eq_fullAngleMeasure :
    normalizedInterval (2*Real.pi)=fullAngleMeasure := rfl

theorem normalizedInterval_multiple (T : ℝ) (hT : 0<T) (m : ℕ) (hm : 0<m)
    (f : ℝ → ℂ) (hf : Continuous f) (hp : Function.Periodic f T) :
    (∫ x, f x ∂normalizedInterval ((m:ℝ)*T)) =
      ∫ x, f x ∂normalizedInterval T := by
  have hmR : 0<(m:ℝ) := by exact_mod_cast hm
  have hTm : 0<(m:ℝ)*T := mul_pos hmR hT
  simp_rw [normalizedInterval,integral_smul_measure]
  rw [ENNReal.toReal_ofReal (inv_nonneg.mpr hTm.le),ENNReal.toReal_ofReal (inv_nonneg.mpr hT.le)]
  rw [integral_Ico_eq_integral_Ioc,← intervalIntegral.integral_of_le hTm.le,
    integral_Ico_eq_integral_Ioc,← intervalIntegral.integral_of_le hT.le]
  have h := hp.intervalIntegral_add_zsmul_eq (m:ℤ) 0 (fun x y ↦ hf.intervalIntegrable x y)
  simp only [zero_add, zsmul_eq_mul, Int.cast_natCast] at h
  change (∫ x in (0:ℝ)..((m:ℝ)*T), f x) = (m:ℂ)*(∫ x in (0:ℝ)..T, f x) at h
  rw [h,Complex.real_smul,Complex.real_smul]
  push_cast
  have hmC : (m:ℂ)≠0 := by exact_mod_cast hm.ne'
  field_simp [hT.ne',hmR.ne',hmC]

variable {n : ℕ}

/-- Replace one period of a bounded continuous function of a
finite tuple without changing the normalized product average. -/
theorem normalizedBox_single_multiple (T : Fin (n+1) → ℝ) (hT : ∀ i, 0<T i)
    (i : Fin (n+1)) (m : ℕ) (hm : 0<m)
    (f : (Fin (n+1) → ℝ) → ℂ) (hf : Continuous f) (C : ℝ) (hC : ∀ x, ‖f x‖≤C)
    (hp : ∀ b : Fin n → ℝ, Function.Periodic (fun a ↦ f (i.insertNth a b)) (T i)) :
    (∫ x, f x ∂Measure.pi (fun j ↦ normalizedInterval (Function.update T i ((m:ℝ)*T i) j))) =
      ∫ x, f x ∂Measure.pi (fun j ↦ normalizedInterval (T j)) := by
  classical
  let U := Function.update T i ((m:ℝ)*T i)
  have hU (j : Fin (n+1)) : 0<U j := by
    by_cases h : j=i
    · subst j
      simpa [U] using mul_pos (Nat.cast_pos.mpr hm : 0<(m:ℝ)) (hT i)
    · simpa [U,h] using hT j
  let μ (j : Fin (n+1)) := normalizedInterval (T j)
  let ν (j : Fin (n+1)) := normalizedInterval (U j)
  have (j : Fin (n+1)) : IsProbabilityMeasure (μ j) := normalizedInterval_probability _ (hT j)
  have (j : Fin (n+1)) : IsProbabilityMeasure (ν j) := normalizedInterval_probability _ (hU j)
  let e : (ℝ × (Fin n → ℝ)) ≃ᵐ (Fin (n+1) → ℝ) :=
    (MeasurableEquiv.piFinSuccAbove (fun _ ↦ ℝ) i).symm
  let μ' := Measure.pi fun j ↦ μ (i.succAbove j)
  let ν' := Measure.pi fun j ↦ ν (i.succAbove j)
  have he : MeasurePreserving e ((μ i).prod μ') (Measure.pi μ) :=
    (measurePreserving_piFinSuccAbove μ i).symm _
  have he' : MeasurePreserving e ((ν i).prod ν') (Measure.pi ν) :=
    (measurePreserving_piFinSuccAbove ν i).symm _
  change (∫ x, f x ∂Measure.pi ν) = ∫ x, f x ∂Measure.pi μ
  rw [← he'.integral_comp' f,← he.integral_comp' f]
  have hfi : Integrable (fun z : ℝ × (Fin n → ℝ) ↦ f (e z)) ((μ i).prod μ') :=
    Integrable.of_bound (hf.measurable.comp e.measurable).aestronglyMeasurable C
      (Filter.Eventually.of_forall fun _ ↦ hC _)
  have hfi' : Integrable (fun z : ℝ × (Fin n → ℝ) ↦ f (e z)) ((ν i).prod ν') :=
    Integrable.of_bound (hf.measurable.comp e.measurable).aestronglyMeasurable C
      (Filter.Eventually.of_forall fun _ ↦ hC _)
  rw [integral_prod_symm _ hfi',integral_prod_symm _ hfi]
  have hcomp : ν'=μ' := by
    have h (j : Fin n) : ν (i.succAbove j) = μ (i.succAbove j) := by
      simp [ν,μ,U,Fin.succAbove_ne]
    unfold ν' μ'
    simp_rw [h]
  rw [hcomp]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun b ↦ by
    change (∫ x, f (i.insertNth x b) ∂normalizedInterval (U i)) =
      ∫ x, f (i.insertNth x b) ∂normalizedInterval (T i)
    rw [show U i=(m:ℝ)*T i by simp [U]]
    refine normalizedInterval_multiple _ (hT i) m hm _ (hf.comp ?_) (hp b)
    apply continuous_pi
    intro j
    refine Fin.succAboveCases i ?_ (fun k ↦ ?_) j
    · simp only [Fin.insertNth_apply_same]
      fun_prop
    · simpa using (continuous_const : Continuous fun _ : ℝ ↦ b k)

/-- Replace every interval by its own positive integer multiple. -/
theorem normalizedBox_all_multiple (T : Fin (n+1) → ℝ) (hT : ∀ i, 0<T i)
    (m : Fin (n+1) → ℕ) (hm : ∀ i, 0<m i)
    (f : (Fin (n+1) → ℝ) → ℂ) (hf : Continuous f) (C : ℝ) (hC : ∀ x, ‖f x‖≤C)
    (hp : ∀ i (b : Fin n → ℝ), Function.Periodic (fun a ↦ f (i.insertNth a b)) (T i)) :
    (∫ x, f x ∂Measure.pi (fun i ↦ normalizedInterval ((m i:ℝ)*T i))) =
      ∫ x, f x ∂Measure.pi (fun i ↦ normalizedInterval (T i)) := by
  classical
  let U (s : Finset (Fin (n+1))) (i : Fin (n+1)) := if i∈s then (m i:ℝ)*T i else T i
  have hU (s : Finset (Fin (n+1))) (i : Fin (n+1)) : 0<U s i := by
    by_cases h : i∈s
    · simp [U,h,mul_pos (Nat.cast_pos.mpr (hm i) : 0<(m i:ℝ)) (hT i)]
    · simp [U,h,hT i]
  have hstep (s : Finset (Fin (n+1))) :
      (∫ x, f x ∂Measure.pi (fun i ↦ normalizedInterval (U s i))) =
        ∫ x, f x ∂Measure.pi (fun i ↦ normalizedInterval (T i)) := by
    induction s using Finset.induction_on with
    | empty => simp [U]
    | @insert i s hi ih =>
      have h1 : U s i=T i := by simp [U,hi]
      have h2 : U (insert i s)=Function.update (U s) i ((m i:ℝ)*U s i) := by
        funext j
        by_cases h : j=i
        · subst j; simp [U,hi]
        · simp [U,h]
      rw [h2]
      refine (normalizedBox_single_multiple (U s) (hU s) i (m i) (hm i) f hf C hC ?_).trans ih
      rw [h1]
      exact hp i
  simpa [U] using hstep Finset.univ

end TruthMines.Results.ChiralCriticalQED4DGlobalScreening
