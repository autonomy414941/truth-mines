module

public import Mathlib.Analysis.Normed.Module.HahnBanach
public import Mathlib.LinearAlgebra.Isomorphisms
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! # Integration through a finite normed feature factor -/

@[expose] public section

set_option autoImplicit false


noncomputable section
open Module MeasureTheory Filter
open scoped Topology

namespace TruthMines.Core.OperatorTheory.OsterwalderSchrader.SchwartzIntegration.FeatureIntegral

variable {S B I : Type*} [AddCommGroup S] [Module ℂ S]
  [NormedAddCommGroup B] [NormedSpace ℂ B] [CompleteSpace B]
  [MeasurableSpace I] {μ : Measure I}

/-- A distributional pairing controlled by finitely many Banach-valued
features can be interchanged with the integral of those features.
The test space itself need not be normable. This uses an extension of
the bounded functional on the feature image, not a vector integral
in the full Schwartz topology. -/
theorem integrable_integral_factor_through_features (U : S→ₗ[ℂ]B) (D : S→ₗ[ℂ]ℂ) (C : ℝ)
    (hD : ∀ x,‖D x‖≤C*‖U x‖) (w : I→S) (s : S)
    (hI : Integrable (fun i=>U (w i)) μ)
    (hU : (∫ i,U (w i) ∂μ)=U s) :
    Integrable (fun i => D (w i)) μ ∧ (∫ i,D (w i) ∂μ)=D s := by
  have hKer : U.ker ≤ D.ker := by
    intro x hx
    have hx0 := LinearMap.mem_ker.mp hx
    have h := hD x
    rw [hx0,norm_zero,mul_zero] at h
    exact LinearMap.mem_ker.mpr (norm_eq_zero.mp (le_antisymm h (norm_nonneg _)))
  let L : U.range→ₗ[ℂ]ℂ := (U.ker.liftQ D hKer).comp U.quotKerEquivRange.symm.toLinearMap
  have hL (x : S) : L ⟨U x,⟨x,rfl⟩⟩=D x := by
    change (U.ker.liftQ D hKer) (U.quotKerEquivRange.symm ⟨U x,⟨x,rfl⟩⟩)=D x
    have h : U x∈U.range := LinearMap.mem_range.mpr ⟨x,rfl⟩
    have he := U.quotKerEquivRange_symm_apply_image x h
    rw [he]
    rfl
  have hLC (x : U.range) : ‖L x‖≤C*‖x‖ := by
    obtain ⟨u,⟨x,rfl⟩⟩ := x
    rw [hL]
    exact hD x
  let Lc := L.mkContinuous C hLC
  obtain ⟨J,hJ,_⟩ := exists_extension_norm_eq U.range Lc
  have hE (x : S) : J (U x)=D x := (hJ ⟨_,⟨x,rfl⟩⟩).trans (hL x)
  refine ⟨?_, ?_⟩
  · simpa only [Function.comp_apply,hE] using J.integrable_comp hI
  calc
    _ = ∫ i,J (U (w i)) ∂μ := by simp_rw [hE]
    _ = J (∫ i,U (w i) ∂μ) := J.integral_comp_comm hI
    _ = D s := by rw [hU,hE]

theorem integral_factor_through_features (U : S→ₗ[ℂ]B) (D : S→ₗ[ℂ]ℂ) (C : ℝ)
    (hD : ∀ x,‖D x‖≤C*‖U x‖) (w : I→S) (s : S)
    (hI : Integrable (fun i=>U (w i)) μ)
    (hU : (∫ i,U (w i) ∂μ)=U s) :
    (∫ i,D (w i) ∂μ)=D s :=
  (integrable_integral_factor_through_features U D C hD w s hI hU).2

end TruthMines.Core.OperatorTheory.OsterwalderSchrader.SchwartzIntegration.FeatureIntegral
