/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.ChiralCriticalQED4DGlobalScreening.PlaquetteThermodynamicBase

/-! # The exact isotropic relation between local variance and total energy -/

@[expose] public section
noncomputable section
namespace TruthMines.Results.ChiralCriticalQED4DGlobalScreening

open MeasureTheory Finset
open TruthMines.Core.MeasureTheory.GaugeTheory

private theorem perm_pair (i j k l : Fin 4) (hij : i≠j) (hkl : k≠l) :
    ∃ σ : Equiv.Perm (Fin 4),σ i=k ∧ σ j=l := by
  let a := Equiv.swap i k
  let b := Equiv.swap (a j) l
  have ha : a i=k := Equiv.swap_apply_left i k
  have haj : a j≠k := by intro h; exact hij (a.injective (ha.trans h.symm))
  refine ⟨a.trans b,?_,?_⟩
  · change b (a i)=k
    rw [ha]
    exact Equiv.swap_apply_of_ne_of_ne haj.symm hkl
  · exact Equiv.swap_apply_left (a j) l

theorem stationaryPlaquetteKernel_isotropic (μ : Measure PlaquetteConfigZ4)
    (hP : ∀ σ : Equiv.Perm (Fin 4),Measure.map (permPlaquetteConfigZ4 σ) μ=μ)
    (i j k l : Fin 4) (hij : i≠j) (hkl : k≠l) :
    stationaryPlaquetteKernel μ i j i j 0=stationaryPlaquetteKernel μ k l k l 0 := by
  obtain ⟨σ,hi,hj⟩ := perm_pair i j k l hij hkl
  let f : PlaquetteConfigZ4→ℝ := fun F ↦ F 0 i j*F 0 i j
  have hf : Continuous f := by unfold f; fun_prop
  have h := integral_map (μ := μ) (continuous_permPlaquetteConfigZ4 σ).measurable.aemeasurable
    (hf.aestronglyMeasurable (μ := Measure.map (permPlaquetteConfigZ4 σ) μ))
  rw [hP] at h
  unfold stationaryPlaquetteKernel
  change (∫ F,f F ∂μ)=_
  rw [h]
  have hzero : (fun γ : Fin 4 ↦ (0:SiteZ4) (σ.symm γ))=0 := by funext γ; rfl
  apply integral_congr_ae
  filter_upwards with F
  change F (fun γ ↦ (0:SiteZ4) (σ.symm γ)) (σ i) (σ j)*F (fun γ ↦ (0:SiteZ4) (σ.symm γ)) (σ i) (σ j)=_
  rw [hzero,hi,hj]

theorem stationaryPlaquetteKernel_diagonal_zero (μ : Measure PlaquetteConfigZ4)
    (hA : ∀ x i j,∀ᵐ F ∂μ,F x j i= -F x i j) (i : Fin 4) :
    stationaryPlaquetteKernel μ i i i i 0=0 := by
  unfold stationaryPlaquetteKernel
  calc
    _ = ∫ F,(0:ℝ) ∂μ := by
      apply integral_congr_ae
      filter_upwards [hA 0 i i] with F hF
      have h : F 0 i i=0 := by linarith
      rw [h,zero_mul]
    _ = 0 := integral_zero _ _

theorem stationaryPlaquetteKernel_isotropic_energy (μ : Measure PlaquetteConfigZ4)
    (hP : ∀ σ : Equiv.Perm (Fin 4),Measure.map (permPlaquetteConfigZ4 σ) μ=μ)
    (hA : ∀ x i j,∀ᵐ F ∂μ,F x j i= -F x i j)
    (i j : Fin 4) (hij : i≠j) :
    (1/2:ℝ)*∑ k : Fin 4,∑ l : Fin 4,stationaryPlaquetteKernel μ k l k l 0=
      6*stationaryPlaquetteKernel μ i j i j 0 := by
  have h (k l : Fin 4) : stationaryPlaquetteKernel μ k l k l 0=
      if k=l then 0 else stationaryPlaquetteKernel μ i j i j 0 := by
    split_ifs with hkl
    · subst l; exact stationaryPlaquetteKernel_diagonal_zero μ hA k
    · exact stationaryPlaquetteKernel_isotropic μ hP k l i j hkl hij
  have he : (∑ k : Fin 4,∑ l : Fin 4,stationaryPlaquetteKernel μ k l k l 0)=
      ∑ k : Fin 4,∑ l : Fin 4,if k=l then 0 else stationaryPlaquetteKernel μ i j i j 0 := by
    apply Finset.sum_congr rfl
    intro k _
    apply Finset.sum_congr rfl
    intro l _
    exact h k l
  rw [he]
  have hsum (k : Fin 4) : (∑ l : Fin 4,if k=l then 0 else stationaryPlaquetteKernel μ i j i j 0)=
      3*stationaryPlaquetteKernel μ i j i j 0 := by
    fin_cases k <;> simp [Fin.sum_univ_four] <;> ring
  simp_rw [hsum]
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  ring

end TruthMines.Results.ChiralCriticalQED4DGlobalScreening
