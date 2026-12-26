/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.MeasureTheory.GaugeTheory.CircularUnitaryEnsemble.Law
public import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real

/-! # Full normalized Haar orbital integration for the CUE -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Complex Set
open scoped ENNReal
namespace TruthMines.Core.MeasureTheory.GaugeTheory.CircularUnitaryEnsemble
open UnitaryWeylIntegration

open scoped CompactlySupported ContinuousMap
open TruthMines.Core.MeasureTheory.GaugeTheory.CompactHarmonic

variable {N : ℕ}

private theorem integral_conjugation_invariant [NeZero N] (f : C(UN N,ℂ)) (g : UN N) :
    (∫ U, f (g*U*g⁻¹) ∂unHaar N)=∫ U,f U ∂unHaar N := by
  rw [integral_mul_left_eq_self (fun U=>f (U*g⁻¹)),integral_mul_right_eq_self]

private def unitaryCentralAverage [NeZero N] (f : C(UN N,ℂ)) : C(UN N,ℂ) := by
  refine ⟨fun U=>∫ u,f (u*U*u⁻¹) ∂unHaar N,?_⟩
  have hc : Continuous (fun p : UN N×UN N=>f (p.2*p.1*p.2⁻¹)) :=
    f.continuous.comp ((continuous_snd.mul continuous_fst).mul continuous_snd.inv)
  simpa only [Measure.restrict_univ] using
    (continuous_parametric_integral_of_continuous (μ:=unHaar N) (s:=Set.univ) hc isCompact_univ)

private theorem unitaryCentralAverage_central [NeZero N] (f : C(UN N,ℂ)) :
    IsCentral (unitaryCentralAverage f) := by
  intro g
  ext U
  change (∫ u,f (u*(g*U*g⁻¹)*u⁻¹) ∂unHaar N)=∫ u,f (u*U*u⁻¹) ∂unHaar N
  rw [← integral_mul_right_eq_self (fun u=>f (u*U*u⁻¹)) g]
  apply integral_congr_ae
  filter_upwards [] with u
  simp [mul_assoc]

theorem unHaar_cue_orbital_integral [NeZero N] (f : C(UN N,ℂ)) :
    (∫ U,f U ∂unHaar N)=∫ p,f (conjugationParam p) ∂((unHaar N).prod (cueLaw N)) := by
  haveI := cueLaw_probability (N:=N)
  have ha : Integrable (fun p : UN N×UN N=>f (p.1*p.2*p.1⁻¹)) ((unHaar N).prod (unHaar N)) :=
    (f.continuous.comp ((continuous_fst.mul continuous_snd).mul continuous_fst.inv)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hb : Integrable (fun p : UN N×FullTorus N=>f (conjugationParam p)) ((unHaar N).prod (cueLaw N)) :=
    (f.continuous.comp continuous_conjugationParam).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  calc
    _ = ∫ u : UN N,∫ U,f (u*U*u⁻¹) ∂unHaar N ∂unHaar N := by
      simp_rw [integral_conjugation_invariant f]
      simp
    _ = ∫ U,unitaryCentralAverage f U ∂unHaar N := by
      rw [integral_integral_swap ha]
      rfl
    _ = (N.factorial:ℂ)⁻¹*∫ z,fullWeylWeight N z*unitaryCentralAverage f (diagU z) ∂fullHaar N :=
      full_weyl_class_integration (unitaryCentralAverage f) (unitaryCentralAverage_central f)
    _ = ∫ z : FullTorus N,∫ u : UN N,f (conjugationParam (u,z)) ∂unHaar N ∂cueLaw N := by
      rw [integral_cueLaw]
      rfl
    _ = _ := (integral_prod_symm _ hb).symm

theorem unHaar_eq_cue_orbital [NeZero N] :
    unHaar N=Measure.map (conjugationParam (N:=N)) ((unHaar N).prod (cueLaw N)) := by
  haveI := cueLaw_probability (N:=N)
  haveI : IsProbabilityMeasure (Measure.map (conjugationParam (N:=N)) ((unHaar N).prod (cueLaw N))) := by
    refine ⟨?_⟩
    rw [Measure.map_apply continuous_conjugationParam.measurable MeasurableSet.univ,preimage_univ,measure_univ]
  apply Measure.ext_of_integral_eq_on_compactlySupported
  intro f
  let F : C(UN N,ℂ) := ⟨fun U=>f U,Complex.continuous_ofReal.comp f.continuous⟩
  have h := unHaar_cue_orbital_integral F
  rw [← integral_map continuous_conjugationParam.measurable.aemeasurable F.continuous.aestronglyMeasurable] at h
  change (∫ U,(f U:ℂ) ∂unHaar N)=(∫ U,(f U:ℂ) ∂Measure.map (conjugationParam (N:=N))
    ((unHaar N).prod (cueLaw N))) at h
  simp_rw [integral_complex_ofReal] at h
  exact Complex.ofReal_injective h


end TruthMines.Core.MeasureTheory.GaugeTheory.CircularUnitaryEnsemble
