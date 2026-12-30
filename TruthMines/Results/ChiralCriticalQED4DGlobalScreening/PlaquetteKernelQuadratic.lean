/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.ChiralCriticalQED4DGlobalScreening.PlaquetteLimitCovariance
public import TruthMines.Results.ChiralCriticalQED4DGlobalScreening.BrillouinBoxCovariance

/-! # Genuine quadratic forms of the stationary plaquette kernel -/

@[expose] public section
noncomputable section
namespace TruthMines.Results.ChiralCriticalQED4DGlobalScreening

open MeasureTheory Finset Filter Topology
open TruthMines.Core.MeasureTheory.GaugeTheory

def plaquetteKernelQuadratic (S : Fin 4→Fin 4→Fin 4→Fin 4→SiteZ4→ℝ)
    (supp : Finset SiteZ4) (c : SiteZ4→Fin 4→Fin 4→ℝ) : ℝ :=
  ∑ x∈supp,∑ y∈supp,∑ i : Fin 4,∑ j : Fin 4,∑ k : Fin 4,∑ l : Fin 4,
    c x i j*c y k l*S i j k l (x-y)

theorem plaquettePairingZ4_sq_integral (μ : Measure PlaquetteConfigZ4)
    (hT : ∀ a,Measure.map (translatePlaquetteConfigZ4 a) μ=μ)
    (hI : ∀ p q : PlaquetteIndexZ4,Integrable (fun F ↦ plaquetteCoordinate p F*plaquetteCoordinate q F) μ)
    (supp : Finset SiteZ4) (c : SiteZ4→Fin 4→Fin 4→ℝ) :
    (∫ F,(plaquettePairingZ4 supp c F)^2 ∂μ)=
      plaquetteKernelQuadratic (stationaryPlaquetteKernel μ) supp c := by
  let f (x : SiteZ4) (i j : Fin 4) (y : SiteZ4) (k l : Fin 4) (F : PlaquetteConfigZ4) :=
    (c x i j*c y k l)*(F x i j*F y k l)
  have hf (x : SiteZ4) (i j : Fin 4) (y : SiteZ4) (k l : Fin 4) : Integrable (f x i j y k l) μ :=
    (hI (x,i,j) (y,k,l)).const_mul _
  have he (F : PlaquetteConfigZ4) :
      (plaquettePairingZ4 supp c F)^2=
        ∑ x∈supp,∑ i : Fin 4,∑ j : Fin 4,∑ y∈supp,∑ k : Fin 4,∑ l : Fin 4,f x i j y k l F := by
    unfold plaquettePairingZ4
    simp_rw [pow_two,Finset.sum_mul,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x _
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro y _
    apply Finset.sum_congr rfl
    intro k _
    apply Finset.sum_congr rfl
    intro l _
    unfold f
    ring
  simp_rw [he]
  rw [integral_finset_sum _ (fun x _ ↦ integrable_finset_sum _ fun i _ ↦ integrable_finset_sum _ fun j _ ↦
    integrable_finset_sum _ fun y _ ↦ integrable_finset_sum _ fun k _ ↦ integrable_finset_sum _ fun l _ ↦ hf x i j y k l)]
  have h4 (x : SiteZ4) (i j : Fin 4) (y : SiteZ4) :
      Integrable (fun F ↦ ∑ k : Fin 4,∑ l : Fin 4,f x i j y k l F) μ :=
    integrable_finset_sum _ fun k _ ↦ integrable_finset_sum _ fun l _ ↦ hf x i j y k l
  have h3 (x : SiteZ4) (i j : Fin 4) :
      Integrable (fun F ↦ ∑ y∈supp,∑ k : Fin 4,∑ l : Fin 4,f x i j y k l F) μ :=
    integrable_finset_sum _ fun y _ ↦ h4 x i j y
  have h2 (x : SiteZ4) (i : Fin 4) :
      Integrable (fun F ↦ ∑ j : Fin 4,∑ y∈supp,∑ k : Fin 4,∑ l : Fin 4,f x i j y k l F) μ :=
    integrable_finset_sum _ fun j _ ↦ h3 x i j
  simp_rw [integral_finset_sum _ (fun i _ ↦ h2 _ i),
    integral_finset_sum _ (fun j _ ↦ h3 _ _ j),integral_finset_sum _ (fun y _ ↦ h4 _ _ _ y),
    integral_finset_sum _ (fun k _ ↦ integrable_finset_sum _ fun l _ ↦ hf _ _ _ _ k l),
    integral_finset_sum _ (fun l _ ↦ hf _ _ _ _ _ l)]
  simp_rw [f,integral_const_mul,stationaryPlaquetteKernel_pair μ hT]
  unfold plaquetteKernelQuadratic
  apply Finset.sum_congr rfl
  intro x _
  have hy (i : Fin 4) :
      (∑ j : Fin 4,∑ y∈supp,∑ k : Fin 4,∑ l : Fin 4,
        c x i j*c y k l*stationaryPlaquetteKernel μ i j k l (x-y))=
      ∑ y∈supp,∑ j : Fin 4,∑ k : Fin 4,∑ l : Fin 4,
        c x i j*c y k l*stationaryPlaquetteKernel μ i j k l (x-y) := Finset.sum_comm
  simp_rw [hy]
  exact Finset.sum_comm

theorem plaquetteKernelQuadratic_plane (S : Fin 4→Fin 4→Fin 4→Fin 4→SiteZ4→ℝ)
    (supp : Finset SiteZ4) (μ ν : Fin 4) (g : SiteZ4→ℝ) :
    plaquetteKernelQuadratic S supp (planePlaquetteTest μ ν g)=
      ∑ x∈supp,∑ y∈supp,g x*g y*S μ ν μ ν (x-y) := by
  classical
  unfold plaquetteKernelQuadratic planePlaquetteTest
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro y _
  rw [Finset.sum_eq_single μ]
  · rw [Finset.sum_eq_single ν]
    · rw [Finset.sum_eq_single μ]
      · rw [Finset.sum_eq_single ν]
        · simp
        · intro l _ hl; simp [hl]
        · simp
      · intro k _ hk; simp [hk]
      · simp
    · intro j _ hj; simp [hj]
    · simp
  · intro i _ hi; simp [hi]
  · simp

theorem stationaryPlaquetteKernel_abs_le (μ : Measure PlaquetteConfigZ4)
    (hT : ∀ a,Measure.map (translatePlaquetteConfigZ4 a) μ=μ)
    (hI : ∀ p q : PlaquetteIndexZ4,Integrable (fun F ↦ plaquetteCoordinate p F*plaquetteCoordinate q F) μ)
    (hdiag : ∀ i j,stationaryPlaquetteKernel μ i j i j 0≤1/2)
    (i j k l : Fin 4) (z : SiteZ4) :
    |stationaryPlaquetteKernel μ i j k l z|≤1/2 := by
  have h1 : Integrable (fun F ↦ (F z i j)^2) μ := by
    simpa only [plaquetteCoordinate,pow_two] using hI (z,i,j) (z,i,j)
  have h2 : Integrable (fun F ↦ (F 0 k l)^2) μ := by
    simpa only [plaquetteCoordinate,pow_two] using hI (0,k,l) (0,k,l)
  have h3 : Integrable (fun F ↦ F z i j*F 0 k l) μ := hI (z,i,j) (0,k,l)
  unfold stationaryPlaquetteKernel
  calc
    _ ≤ ∫ F,|F z i j*F 0 k l| ∂μ := abs_integral_le_integral_abs
    _ ≤ ∫ F,((F z i j)^2+(F 0 k l)^2)/2 ∂μ := by
      apply integral_mono h3.abs ((h1.add h2).div_const 2)
      intro F
      change |F z i j*F 0 k l|≤((F z i j)^2+(F 0 k l)^2)/2
      rw [abs_mul]
      nlinarith [sq_nonneg (|F z i j|-|F 0 k l|),sq_abs (F z i j),sq_abs (F 0 k l)]
    _ ≤ _ := by
      rw [integral_div,integral_add h1 h2]
      simp_rw [pow_two,stationaryPlaquetteKernel_pair μ hT,sub_self]
      linarith [hdiag i j,hdiag k l]

end TruthMines.Results.ChiralCriticalQED4DGlobalScreening
