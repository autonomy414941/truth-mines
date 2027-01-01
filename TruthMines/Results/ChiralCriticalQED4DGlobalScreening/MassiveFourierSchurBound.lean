/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.ChiralCriticalQED4DGlobalScreening.MassiveMidpointSymbol

/-! # Convolution form bound from true midpoint symmetry and row moments -/

@[expose] public section
noncomputable section
namespace TruthMines.Results.ChiralCriticalQED4DGlobalScreening

open Finset
open scoped ComplexConjugate
open TruthMines.Core.MeasureTheory.GaugeTheory
variable {L : Fin 4→ℕ} [∀ μ, NeZero (L μ)]

theorem latticeCosineRemainder_entry_le (K : Fin 4→Fin 4→Site4D L→ℝ)
    (I C : ℝ)
    (hMom : ∀ μ ν, ∑ z : Site4D L,(periodicSiteL1Distance z 0:ℝ)^2*|K μ ν z|≤
      C*(if μ=ν then 4 else 14/3)*I)
    (ω : Fin 4→ℝ) (hroot : ∀ μ,Complex.exp ((ω μ:ℂ)*Complex.I)^L μ=1)
    (μ ν : Fin 4) :
    |latticeCosineRemainder K ω μ ν|≤
      C*I*(∑ ρ : Fin 4,‖Complex.exp ((ω ρ:ℂ)*Complex.I)-1‖^2)*(if μ=ν then 2 else 7) := by
  let M : ℝ := ∑ ρ : Fin 4,‖Complex.exp ((ω ρ:ℂ)*Complex.I)-1‖^2
  have hM : 0≤M := by positivity
  let a : ℝ := if μ=ν then 1/2 else 3/2
  have ha : 0≤a := by unfold a; split <;> norm_num
  unfold latticeCosineRemainder
  calc
    _ ≤ ∑ z : Site4D L,|K μ ν z*(Real.cos (latticeHessianPhase ω z+(ω μ-ω ν)/2)-Real.cos ((ω μ-ω ν)/2))| := by
      simpa only [Real.norm_eq_abs] using norm_sum_le Finset.univ (fun z : Site4D L ↦
        K μ ν z*(Real.cos (latticeHessianPhase ω z+(ω μ-ω ν)/2)-Real.cos ((ω μ-ω ν)/2)))
    _ ≤ ∑ z : Site4D L,|K μ ν z| * (a*(periodicSiteL1Distance z 0:ℝ)^2*M) := by
      apply Finset.sum_le_sum
      intro z _
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (latticeCosine_remainder_bound ω hroot μ ν z) (abs_nonneg _)
    _ = (a*M)*∑ z : Site4D L,(periodicSiteL1Distance z 0:ℝ)^2*|K μ ν z| := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro z _
      ring
    _ ≤ (a*M)*(C*(if μ=ν then 4 else 14/3)*I) :=
      mul_le_mul_of_nonneg_left (hMom μ ν) (mul_nonneg ha hM)
    _ = _ := by unfold a M; split <;> simp_all <;> ring

theorem finiteWavevector_character_root (q : Site4D L) (μ : Fin 4) :
    Complex.exp ((finiteWavevector q μ:ℂ)*Complex.I)^L μ=1 := by
  have h (i : Fin 4) : Complex.exp ((finiteWavevector q i:ℂ)*Complex.I)=ZMod.stdAddChar (q i) := by
    have he := finiteWavehat_brillouin q i
    unfold finiteWavehat brillouinWavehat at he
    exact (sub_left_inj.mp he).symm
  exact lattice_root_of_character q (finiteWavevector q) h μ

theorem finiteWavevector_momentum_norm (q : Site4D L) :
    ∑ ρ : Fin 4,‖Complex.exp ((finiteWavevector q ρ:ℂ)*Complex.I)-1‖^2=finiteMomentumSq q := by
  unfold finiteMomentumSq
  simp_rw [finiteWavehat_brillouin,Complex.normSq_eq_norm_sq,brillouinWavehat]

theorem midpointKernelSymbol_entry_bound (K : Fin 4→Fin 4→Site4D L→ℝ)
    (hK : ∀ μ ν z,K μ ν (midpointReverse μ ν z)=K μ ν z)
    (I C B : ℝ)
    (hMom : ∀ μ ν,∑ z : Site4D L,(periodicSiteL1Distance z 0:ℝ)^2*|K μ ν z|≤
      C*(if μ=ν then 4 else 14/3)*I)
    (hR : ∀ μ ν,|∑ z : Site4D L,K μ ν z|≤B)
    (q : Site4D L) (μ ν : Fin 4) :
    ‖latticeKernelFourierSymbol K q μ ν‖≤B+C*I*finiteMomentumSq q*(if μ=ν then 2 else 7) := by
  rw [latticeKernelFourierSymbol_norm_eq_abs K hK,midpointKernelSymbol_re]
  apply (abs_add_le _ _).trans
  apply add_le_add
  · rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)).trans (hR μ ν)
  · have h := latticeCosineRemainder_entry_le K I C hMom (finiteWavevector q)
      (finiteWavevector_character_root q) μ ν
    rw [finiteWavevector_momentum_norm] at h
    exact h

theorem midpointKernelSymbol_schur_rows_cols (K : Fin 4→Fin 4→Site4D L→ℝ)
    (hK : ∀ μ ν z,K μ ν (midpointReverse μ ν z)=K μ ν z)
    (I C B : ℝ)
    (hMom : ∀ μ ν,∑ z : Site4D L,(periodicSiteL1Distance z 0:ℝ)^2*|K μ ν z|≤
      C*(if μ=ν then 4 else 14/3)*I)
    (hR : ∀ μ ν,|∑ z : Site4D L,K μ ν z|≤B)
    (q : Site4D L) :
    (∀ μ,∑ ν : Fin 4,‖latticeKernelFourierSymbol K q μ ν‖≤4*B+23*C*I*finiteMomentumSq q) ∧
      (∀ ν,∑ μ : Fin 4,‖latticeKernelFourierSymbol K q μ ν‖≤4*B+23*C*I*finiteMomentumSq q) := by
  have hs (μ : Fin 4) : (∑ ν : Fin 4,if μ=ν then (2:ℝ) else 7)=23 := by
    fin_cases μ <;> norm_num [Fin.sum_univ_four]
  constructor
  · intro μ
    refine (Finset.sum_le_sum fun ν _ ↦ midpointKernelSymbol_entry_bound K hK I C B hMom hR q μ ν).trans ?_
    rw [Finset.sum_add_distrib,← Finset.mul_sum,hs]
    simp [Finset.sum_const,nsmul_eq_mul,Fintype.card_fin]
    apply le_of_eq
    ring
  · intro ν
    refine (Finset.sum_le_sum fun μ _ ↦ midpointKernelSymbol_entry_bound K hK I C B hMom hR q μ ν).trans ?_
    rw [Finset.sum_add_distrib,← Finset.mul_sum]
    simp_rw [eq_comm (b := ν)]
    rw [hs]
    simp [Finset.sum_const,nsmul_eq_mul,Fintype.card_fin]
    apply le_of_eq
    ring

theorem latticeKernelQuadratic_spectral_bound (K : Fin 4→Fin 4→Site4D L→ℝ)
    (hK : ∀ μ ν z,K μ ν (midpointReverse μ ν z)=K μ ν z)
    (I C B : ℝ)
    (hMom : ∀ μ ν,∑ z : Site4D L,(periodicSiteL1Distance z 0:ℝ)^2*|K μ ν z|≤
      C*(if μ=ν then 4 else 14/3)*I)
    (hR : ∀ μ ν,|∑ z : Site4D L,K μ ν z|≤B)
    (v : NoncompactGaugeConfig L) :
    latticeKernelQuadratic K v≤(Fintype.card (Site4D L):ℝ)⁻¹*
      ∑ q : Site4D L,(4*B+23*C*I*finiteMomentumSq q)*∑ μ : Fin 4,Complex.normSq (realLinkFourier v q μ) := by
  rw [latticeKernelQuadratic_fourier]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact Finset.sum_le_sum fun q _ ↦ complexMatrixQuadratic_le_schur
    (latticeKernelFourierSymbol K q) (realLinkFourier v q) (4*B+23*C*I*finiteMomentumSq q)
    (midpointKernelSymbol_schur_rows_cols K hK I C B hMom hR q).1
    (midpointKernelSymbol_schur_rows_cols K hK I C B hMom hR q).2

theorem finiteLink_norm_parseval (v : NoncompactGaugeConfig L) :
    ∑ x : Site4D L,∑ μ : Fin 4,(v (x,μ))^2=
      (Fintype.card (Site4D L):ℝ)⁻¹*∑ q : Site4D L,∑ μ : Fin 4,Complex.normSq (realLinkFourier v q μ) := by
  have h := linkSourceLinear_parseval v v
  simp_rw [← starRingEnd_apply,Complex.mul_conj,Complex.ofReal_re] at h
  simpa only [linkSourceLinear,LinearMap.coe_mk,AddHom.coe_mk,pow_two] using h

theorem finiteLink_gradient_parseval (v : NoncompactGaugeConfig L) :
    ∑ x : Site4D L,∑ μ : Fin 4,∑ ν : Fin 4,(fwdDiff μ (fun y ↦ v (y,ν)) x)^2=
      (Fintype.card (Site4D L):ℝ)⁻¹*
        ∑ q : Site4D L,finiteMomentumSq q*∑ ν : Fin 4,Complex.normSq (realLinkFourier v q ν) := by
  have h (μ ν : Fin 4) :
      (∑ q : Site4D L,Complex.normSq (finiteWavehat q μ)*Complex.normSq (realLinkFourier v q ν))=
      (Fintype.card (Site4D L):ℝ)*∑ x : Site4D L,(fwdDiff μ (fun y ↦ v (y,ν)) x)^2 := by
    have he := finiteLatticeFourier_parseval (fun x ↦ (fwdDiff μ (fun y ↦ v (y,ν)) x:ℂ))
    simp_rw [finiteLatticeFourier_fwdDiff,Complex.normSq_mul,Complex.normSq_ofReal] at he
    simpa only [pow_two,realLinkFourier] using he
  have hsum :
      (∑ q : Site4D L,finiteMomentumSq q*∑ ν : Fin 4,Complex.normSq (realLinkFourier v q ν))=
      (Fintype.card (Site4D L):ℝ)*∑ x : Site4D L,∑ μ : Fin 4,∑ ν : Fin 4,(fwdDiff μ (fun y ↦ v (y,ν)) x)^2 := by
    unfold finiteMomentumSq
    simp_rw [Finset.sum_mul,Finset.mul_sum]
    rw [Finset.sum_comm (f := fun q μ ↦ ∑ ν : Fin 4,
      Complex.normSq (finiteWavehat q μ)*Complex.normSq (realLinkFourier v q ν))]
    have he (μ : Fin 4) :
        (∑ q : Site4D L,∑ ν : Fin 4,Complex.normSq (finiteWavehat q μ)*Complex.normSq (realLinkFourier v q ν))=
        ∑ ν : Fin 4,∑ q : Site4D L,Complex.normSq (finiteWavehat q μ)*Complex.normSq (realLinkFourier v q ν) :=
      Finset.sum_comm
    simp_rw [he,h,← Finset.mul_sum]
    congr 1
    have he' (μ : Fin 4) :
        (∑ ν : Fin 4,∑ x : Site4D L,(fwdDiff μ (fun y ↦ v (y,ν)) x)^2)=
        ∑ x : Site4D L,∑ ν : Fin 4,(fwdDiff μ (fun y ↦ v (y,ν)) x)^2 := Finset.sum_comm
    simp_rw [he']
    exact Finset.sum_comm
  rw [hsum,← mul_assoc,inv_mul_cancel₀ (by exact_mod_cast Fintype.card_ne_zero),one_mul]

theorem latticeKernelQuadratic_energy_bound (K : Fin 4→Fin 4→Site4D L→ℝ)
    (hK : ∀ μ ν z,K μ ν (midpointReverse μ ν z)=K μ ν z)
    (I C B : ℝ)
    (hMom : ∀ μ ν,∑ z : Site4D L,(periodicSiteL1Distance z 0:ℝ)^2*|K μ ν z|≤
      C*(if μ=ν then 4 else 14/3)*I)
    (hR : ∀ μ ν,|∑ z : Site4D L,K μ ν z|≤B)
    (v : NoncompactGaugeConfig L) :
    latticeKernelQuadratic K v≤
      (23*C*I)*(2*(maxwellAction v+gaugeFixingAction 1 v))+
      (4*B)*(∑ x : Site4D L,∑ μ : Fin 4,(v (x,μ))^2) := by
  have h := latticeKernelQuadratic_spectral_bound K hK I C B hMom hR v
  rw [maxwellAction_hodge,finiteLink_gradient_parseval,finiteLink_norm_parseval]
  refine h.trans_eq ?_
  have he (q : Site4D L) :
      (4*B+23*C*I*finiteMomentumSq q)*∑ μ : Fin 4,Complex.normSq (realLinkFourier v q μ) =
        4*B*(∑ μ : Fin 4,Complex.normSq (realLinkFourier v q μ))+
        (23*C*I)*(finiteMomentumSq q*∑ μ : Fin 4,Complex.normSq (realLinkFourier v q μ)) := by ring
  simp_rw [he, Finset.sum_add_distrib, ← Finset.mul_sum]
  ring

end TruthMines.Results.ChiralCriticalQED4DGlobalScreening
