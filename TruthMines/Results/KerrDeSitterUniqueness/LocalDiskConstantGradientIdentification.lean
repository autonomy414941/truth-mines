/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.LocalDiskCommonGradientWeakLimit

/-! # Identification of the strong common gradient of a constant scalar limit

Local strong L1 convergence of smooth scalar functions and of their
actual planar gradients determines the weak partial derivatives of
the scalar limit. If that limit is a.e. constant, the genuine weak
derivative uniqueness theorem makes the vector gradient zero a.e.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Metric Filter MeasureTheory Function
open scoped Topology ContDiff
open TruthMines.Core.Analysis.EllipticRegularity
open TruthMines.Core.Analysis.EllipticRegularity.Frequency
namespace TruthMines.Results.KerrDeSitterUniqueness.LocalDisk

private theorem gradient_coordinate_integrable {K : Set Plane} {g : Plane→Plane}
    (hg : IntegrableOn g K volume) (i : Fin 2) :
    IntegrableOn (fun x=>g x i) K volume :=
  (PiLp.proj (𝕜:=ℝ) 2 (fun _:Fin 2=>ℝ) i).integrable_comp hg

private theorem gradient_coordinate_L1_limit (σ : ℕ→Plane→ℝ) (g : Plane→Plane)
    (hσ : ∀n,ContDiff ℝ ∞ (σ n)) {K : Set Plane} (hK : IsCompact K)
    (hg : IntegrableOn g K volume) (i : Fin 2)
    (hL : Tendsto (fun n=>∫x in K,‖planarGradient (σ n) x-g x‖) atTop (𝓝 0)) :
    Tendsto (fun n=>∫x in K,|partialDeriv i (σ n) x-g x i|) atTop (𝓝 0) := by
  have hi (n : ℕ) : IntegrableOn (planarGradient (σ n)) K :=
    (planarGradient_smooth (hσ n)).continuous.continuousOn.integrableOn_compact hK
  refine squeeze_zero (fun _=>integral_nonneg fun _=>abs_nonneg _) (fun n=>?_) hL
  have hgi := gradient_coordinate_integrable hg i
  have hσi : IntegrableOn (partialDeriv i (σ n)) K :=
    (partialDeriv_smooth (hσ n) i).continuous.continuousOn.integrableOn_compact hK
  exact setIntegral_mono_on (hσi.sub hgi).abs ((hi n).sub hg).norm hK.measurableSet
    (fun x _=>by
      simpa [planarGradient,PiLp.sub_apply,Real.norm_eq_abs] using
        PiLp.norm_apply_le (planarGradient (σ n) x-g x) i)

private theorem weak_partial_of_local_gradient_limit {U : Set Plane} (hU : IsOpen U)
    (σ : ℕ→Plane→ℝ) (v : Plane→ℝ) (g : Plane→Plane) (hσ : ∀n,ContDiff ℝ ∞ (σ n))
    (hv : ∀K:Set Plane,IsCompact K→K⊆U→IntegrableOn v K volume)
    (hg : ∀K:Set Plane,IsCompact K→K⊆U→IntegrableOn g K volume)
    (hval : ∀K:Set Plane,IsCompact K→K⊆U→Tendsto (fun n=>∫x in K,|σ n x-v x|) atTop (𝓝 0))
    (hgL : ∀K:Set Plane,IsCompact K→K⊆U→
      Tendsto (fun n=>∫x in K,‖planarGradient (σ n) x-g x‖) atTop (𝓝 0)) (i : Fin 2) :
    HasWeakPartialDerivOn U i v (fun x=>g x i) := by
  refine ⟨(locallyIntegrableOn_iff hU.isLocallyClosed).mpr (fun K hKU hK=>hv K hK hKU),
    (locallyIntegrableOn_iff hU.isLocallyClosed).mpr
      (fun K hKU hK=>gradient_coordinate_integrable (hg K hK hKU) i),?_⟩
  intro φ hφ
  let K := tsupport φ
  have hK : IsCompact K := hφ.2.1
  have hKU : K⊆U := hφ.2.2
  have hA := integral_weighted_L1_limit hK.measurableSet σ v (partialDeriv i φ)
    (hφ.continuous_partialDeriv i) (hφ.hasCompactSupport_partialDeriv i)
    (IsSmoothTestOn.tsupport_partialDeriv_subset_tsupport φ i)
    (fun n=>(hσ n).continuous.continuousOn.integrableOn_compact hK)
    (hv K hK hKU) (hval K hK hKU)
  have hB := integral_weighted_L1_limit hK.measurableSet (fun n=>partialDeriv i (σ n))
    (fun x=>g x i) φ hφ.continuous hφ.2.1 (Subset.rfl)
    (fun n=>(partialDeriv_smooth (hσ n) i).continuous.continuousOn.integrableOn_compact hK)
    (gradient_coordinate_integrable (hg K hK hKU) i)
    (gradient_coordinate_L1_limit σ g hσ hK (hg K hK hKU) i (hgL K hK hKU))
  have E (n : ℕ) : (∫x,σ n x*partialDeriv i φ x)= -(∫x,partialDeriv i (σ n) x*φ x) := by
    have H := (HasWeakPartialDerivOn.of_contDiff (U:=U) ((hσ n).of_le (by simp)) i).2.2 φ hφ
    rw [hφ.integral_mul_partialDeriv_eq i (σ n),hφ.integral_restrict_eq (partialDeriv i (σ n))] at H
    exact H
  have hB' : Tendsto (fun n=>∫x,σ n x*partialDeriv i φ x) atTop
      (𝓝 (-(∫x,g x i*φ x))) :=
    hB.neg.congr' (Eventually.of_forall fun n=>(E n).symm)
  rw [hφ.integral_mul_partialDeriv_eq i v,hφ.integral_restrict_eq (fun x=>g x i)]
  exact tendsto_nhds_unique hA hB'

/-- If both actual scalar and vector-gradient local L1 limits exist
and the scalar limit is a.e. constant, the actual gradient limit is
a.e. zero. Consequently the actual gradient norm integral tends to
zero on every compact subset of the open domain. -/
theorem strong_gradient_zero_of_constant_scalar_limit {U : Set Plane} (hU : IsOpen U)
    (σ : ℕ→Plane→ℝ) (v : Plane→ℝ) (g : Plane→Plane) (hσ : ∀n,ContDiff ℝ ∞ (σ n))
    (hv : ∀K:Set Plane,IsCompact K→K⊆U→IntegrableOn v K volume)
    (hg : ∀K:Set Plane,IsCompact K→K⊆U→IntegrableOn g K volume)
    (C : ℝ) (hconst : v=ᵐ[volume.restrict U] fun _=>C)
    (hval : ∀K:Set Plane,IsCompact K→K⊆U→Tendsto (fun n=>∫x in K,|σ n x-v x|) atTop (𝓝 0))
    (hgL : ∀K:Set Plane,IsCompact K→K⊆U→
      Tendsto (fun n=>∫x in K,‖planarGradient (σ n) x-g x‖) atTop (𝓝 0)) :
    (g=ᵐ[volume.restrict U] fun _=>0) ∧
    ∀K:Set Plane,IsCompact K→K⊆U→Tendsto (fun n=>∫x in K,‖planarGradient (σ n) x‖) atTop (𝓝 0) := by
  have hc (i : Fin 2) : HasWeakPartialDerivOn U i v (fun _=>0) := by
    have E : partialDeriv i (fun _:Plane=>C)=fun _=>0 := by
      funext x
      simp [partialDeriv]
    have H : HasWeakPartialDerivOn U i (fun _:Plane=>C) (fun _=>0) := by
      rw [←E]
      exact HasWeakPartialDerivOn.of_contDiff contDiff_const i
    exact H.congr hconst.symm EventuallyEq.rfl
  have heq (i : Fin 2) : (fun x=>g x i)=ᵐ[volume.restrict U] (fun _=>0) :=
    HasWeakPartialDerivOn.ae_eq hU
      (weak_partial_of_local_gradient_limit hU σ v g hσ hv hg hval hgL i) (hc i)
  have hz : g=ᵐ[volume.restrict U] fun _=>0 := by
    have E : ∀ᵐ x ∂volume.restrict U,∀i:Fin 2,g x i=0 := ae_all_iff.mpr heq
    filter_upwards [E] with x hx
    ext i
    exact hx i
  refine ⟨hz,?_⟩
  intro K hK hKU
  have hzK := hz.filter_mono (ae_mono (Measure.restrict_mono hKU le_rfl))
  have E (n : ℕ) : (∫x in K,‖planarGradient (σ n) x-g x‖)=
      ∫x in K,‖planarGradient (σ n) x‖ := by
    apply integral_congr_ae
    filter_upwards [hzK] with x hx
    rw [hx,sub_zero]
  have H := hgL K hK hKU
  simp_rw [E] at H
  exact H

end TruthMines.Results.KerrDeSitterUniqueness.LocalDisk
