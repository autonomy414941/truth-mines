/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.ChiralCriticalQED4DGlobalScreening.MassiveFourierSchurBound
public import TruthMines.Results.ChiralCriticalQED4DGlobalScreening.RegularizedResidualBounds

/-! # Integration of pointwise Hessian moment and Ward bounds -/

@[expose] public section
noncomputable section
namespace TruthMines.Results.ChiralCriticalQED4DGlobalScreening

open MeasureTheory Finset Filter Topology
open TruthMines.Core.MeasureTheory.GaugeTheory
variable {L : Fin 4→ℕ} [∀ μ, NeZero (L μ)]

theorem integratedKernel_moment_le {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (F : Ω→Fin 4→Fin 4→Site4D L→ℝ)
    (hI : ∀ i j z,Integrable (fun A ↦ F A i j z) μ)
    (I C : ℝ)
    (hMom : ∀ A i j, ∑ z : Site4D L,(periodicSiteL1Distance z 0:ℝ)^2*|F A i j z|≤
      C*(if i=j then 4 else 14/3)*I)
    (i j : Fin 4) :
    ∑ z : Site4D L,(periodicSiteL1Distance z 0:ℝ)^2*|∫ A,F A i j z ∂μ|≤
      C*(if i=j then 4 else 14/3)*I := by
  calc
    _ ≤ ∑ z : Site4D L,(periodicSiteL1Distance z 0:ℝ)^2*∫ A,|F A i j z| ∂μ :=
      Finset.sum_le_sum fun z _ ↦ mul_le_mul_of_nonneg_left abs_integral_le_integral_abs (sq_nonneg _)
    _ = ∫ A,∑ z : Site4D L,(periodicSiteL1Distance z 0:ℝ)^2*|F A i j z| ∂μ := by
      rw [integral_finsetSum _ (fun z _ ↦ (hI i j z).abs.const_mul _)]
      simp_rw [integral_const_mul]
    _ ≤ ∫ _ : Ω,C*(if i=j then 4 else 14/3)*I ∂μ := integral_mono
      (integrable_finsetSum _ fun z _ ↦ (hI i j z).abs.const_mul _) (integrable_const _) (fun A ↦ hMom A i j)
    _ = _ := by simp

theorem integratedKernel_rowSum_le {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (F : Ω→Fin 4→Fin 4→Site4D L→ℝ)
    (hI : ∀ i j z,Integrable (fun A ↦ F A i j z) μ)
    (B : Fin 4→ℝ) (hB : ∀ A i j,|∑ z : Site4D L,F A i j z|≤B j)
    (i j : Fin 4) :
    |∑ z : Site4D L,∫ A,F A i j z ∂μ|≤B j := by
  rw [← integral_finsetSum _ (fun z _ ↦ hI i j z)]
  calc
    _ ≤ ∫ A,|∑ z : Site4D L,F A i j z| ∂μ := abs_integral_le_integral_abs
    _ ≤ ∫ _ : Ω,B j ∂μ := integral_mono
      (integrable_finsetSum _ fun z _ ↦ hI i j z).abs (integrable_const _) (fun A ↦ hB A i j)
    _ = _ := by simp

/-- Transposing the two link axes changes the midpoint convention
without changing either of the Schur constants. -/
theorem actualKernelQuadratic_energy_bound (K : Fin 4→Fin 4→Site4D L→ℝ)
    (hK : ∀ i j z,K i j (midpointReverse j i z)=K i j z)
    (I C B : ℝ)
    (hMom : ∀ μ ν,∑ z : Site4D L,(periodicSiteL1Distance z 0:ℝ)^2*|K μ ν z|≤
      C*(if μ=ν then 4 else 14/3)*I)
    (hR : ∀ μ ν,|∑ z : Site4D L,K μ ν z|≤B)
    (v : NoncompactGaugeConfig L) :
    latticeKernelQuadratic K v≤
      (23*C*I)*(2*(maxwellAction v+gaugeFixingAction 1 v))+
      (4*B)*(∑ x : Site4D L,∑ μ : Fin 4,(v (x,μ))^2) := by
  let Kt (i j : Fin 4) (z : Site4D L) := K j i z
  have hKt (i j : Fin 4) (z : Site4D L) : Kt i j (midpointReverse i j z)=Kt i j z := hK j i z
  have hm (i j : Fin 4) : ∑ z : Site4D L,(periodicSiteL1Distance z 0:ℝ)^2*|Kt i j z|≤
      C*(if i=j then 4 else 14/3)*I := by simpa [Kt,eq_comm] using hMom j i
  have hr (i j : Fin 4) : |∑ z : Site4D L,Kt i j z|≤B := hR j i
  have h (q : Site4D L) : (∀ μ,∑ ν : Fin 4,‖latticeKernelFourierSymbol K q μ ν‖≤4*B+23*C*I*finiteMomentumSq q) ∧
      (∀ ν,∑ μ : Fin 4,‖latticeKernelFourierSymbol K q μ ν‖≤4*B+23*C*I*finiteMomentumSq q) := by
    have hh := midpointKernelSymbol_schur_rows_cols Kt hKt I C B hm hr q
    exact ⟨hh.2,hh.1⟩
  have hbound : latticeKernelQuadratic K v≤(Fintype.card (Site4D L):ℝ)⁻¹*
      ∑ q : Site4D L,(4*B+23*C*I*finiteMomentumSq q)*∑ μ : Fin 4,Complex.normSq (realLinkFourier v q μ) := by
    rw [latticeKernelQuadratic_fourier]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact Finset.sum_le_sum fun q _ ↦ complexMatrixQuadratic_le_schur
      (latticeKernelFourierSymbol K q) (realLinkFourier v q) _ (h q).1 (h q).2
  refine hbound.trans_eq ?_
  rw [maxwellAction_hodge,finiteLink_gradient_parseval,finiteLink_norm_parseval]
  have he (q : Site4D L) :
      (4*B+23*C*I*finiteMomentumSq q)*∑ μ : Fin 4,Complex.normSq (realLinkFourier v q μ) =
        4*B*(∑ μ : Fin 4,Complex.normSq (realLinkFourier v q μ))+
        (23*C*I)*(finiteMomentumSq q*∑ μ : Fin 4,Complex.normSq (realLinkFourier v q μ)) := by ring
  simp_rw [he, Finset.sum_add_distrib, ← Finset.mul_sum]
  ring


theorem actualKernelQuadratic_regularized_bound (K : Fin 4→Fin 4→Site4D L→ℝ)
    (hK : ∀ i j z,K i j (midpointReverse j i z)=K i j z)
    (I C B c : ℝ) (hC : 23*C*I≤c) (hc : 0≤c) (hB : 0≤B)
    (hMom : ∀ μ ν,∑ z : Site4D L,(periodicSiteL1Distance z 0:ℝ)^2*|K μ ν z|≤
      C*(if μ=ν then 4 else 14/3)*I)
    (hR : ∀ μ ν,|∑ z : Site4D L,K μ ν z|≤B)
    (δ : ℝ) (hδ : 0<δ) (J : NoncompactGaugeConfig L) :
    latticeKernelQuadratic K (regularizedSourcePotential δ hδ J)≤
      (c+4*B/δ)*regularizedSourceQuadratic δ hδ J := by
  let v := regularizedSourcePotential δ hδ J
  let N := ∑ x : Site4D L,∑ μ : Fin 4,(v (x,μ))^2
  let A := 2*(maxwellAction v+gaugeFixingAction 1 v)
  have hAn : 0≤A := by unfold A; rw [maxwellAction_hodge]; positivity
  have hN : 0≤N := by unfold N; positivity
  have he : A+δ*N=regularizedSourceQuadratic δ hδ J :=
    regularizedMaxwell_energy_identity δ hδ J
  have hn : N≤regularizedSourceQuadratic δ hδ J/δ := (le_div_iff₀ hδ).mpr
    (by rw [mul_comm]; exact regularizedSource_norm_le δ hδ J)
  have ha : A≤regularizedSourceQuadratic δ hδ J := by linarith [mul_nonneg hδ.le hN]
  calc
    _ ≤ (23*C*I)*A+(4*B)*N := actualKernelQuadratic_energy_bound K hK I C B hMom hR v
    _ ≤ c*regularizedSourceQuadratic δ hδ J+(4*B)*(regularizedSourceQuadratic δ hδ J/δ) :=
      add_le_add ((mul_le_mul_of_nonneg_right hC hAn).trans (mul_le_mul_of_nonneg_left ha hc))
        (mul_le_mul_of_nonneg_left hn (by positivity))
    _ = _ := by ring

def wilsonWardDensityError (L : Fin 4→ℕ) (κmax : ℝ) (Nf : ℕ) : ℝ :=
  4*wilsonWardTailConst κmax Nf*∑ ν : Fin 4,(L ν:ℝ)*(2/(1+8*κmax))^(-(L ν:ℤ))

def staggeredWardDensityError (L : Fin 4→ℕ) (mmin : ℝ) (Nf : ℕ) : ℝ :=
  4*staggeredWardTailConst mmin Nf*∑ ν : Fin 4,(L ν:ℝ)*(1+mmin/8)^(-(L ν:ℤ))

theorem wilsonWardDensityError_tendsto (L : ℕ→Fin 4→ℕ) (hL : ∀ ν,Tendsto (fun n ↦ L n ν) atTop atTop)
    (κmax : ℝ) (hκ0 : 0≤κmax) (hκmax : κmax<1/8) (Nf : ℕ) :
    Tendsto (fun n ↦ wilsonWardDensityError (L n) κmax Nf) atTop (𝓝 0) := by
  have hb : 1<2/(1+8*κmax) := by rw [lt_div_iff₀ (by positivity)]; linarith
  simpa [wilsonWardDensityError] using (tendsto_const_nhds (x := 4*wilsonWardTailConst κmax Nf)).mul
    (massiveWardTail_tendsto _ hb L hL)

theorem staggeredWardDensityError_tendsto (L : ℕ→Fin 4→ℕ) (hL : ∀ ν,Tendsto (fun n ↦ L n ν) atTop atTop)
    (mmin : ℝ) (hmmin : 0<mmin) (Nf : ℕ) :
    Tendsto (fun n ↦ staggeredWardDensityError (L n) mmin Nf) atTop (𝓝 0) := by
  have hb : 1<1+mmin/8 := by linarith
  simpa [staggeredWardDensityError] using (tendsto_const_nhds (x := 4*staggeredWardTailConst mmin Nf)).mul
    (massiveWardTail_tendsto _ hb L hL)

end TruthMines.Results.ChiralCriticalQED4DGlobalScreening
