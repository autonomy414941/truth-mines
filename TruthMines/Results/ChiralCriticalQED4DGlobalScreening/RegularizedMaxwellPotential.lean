/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.ChiralCriticalQED4DGlobalScreening.FiniteComplexFourier

/-! # Actual positive resolvent of the finite lattice Laplacian

The regularization is the true inverse of δI−Δ on site fields.
It is defined without any lower bound on the smallest nonzero
finite-volume frequency.
-/

@[expose] public section
noncomputable section
namespace TruthMines.Results.ChiralCriticalQED4DGlobalScreening

open Finset
open scoped ComplexConjugate
open TruthMines.Core.MeasureTheory.GaugeTheory
variable {L : Fin 4→ℕ} [∀ μ, NeZero (L μ)]

theorem finiteLatticeFourier_injective :
    Function.Injective (fun f : Site4D L→ℂ ↦ finiteLatticeFourier f) := by
  intro f g h
  funext x
  have he := congrArg (fun a : Site4D L→ℂ ↦ ∑ q : Site4D L,a q*latticeCharacter q x) h
  simp only [finiteLatticeFourier_inverse] at he
  exact mul_left_cancel₀ (by exact_mod_cast Fintype.card_ne_zero) he

def regularizedSiteOperator (δ : ℝ) : (Site4D L→ℝ)→ₗ[ℝ] (Site4D L→ℝ) :=
  δ•LinearMap.id-(gaugeDivergenceLinear L).comp (gaugeGradientLinear L)

theorem regularizedSiteOperator_apply (δ : ℝ) (f : Site4D L→ℝ) (x : Site4D L) :
    regularizedSiteOperator δ f x=δ*f x-gaugeDivergence (gaugeGradient f) x := rfl

theorem regularizedSiteOperator_fourier (δ : ℝ) (f : Site4D L→ℝ) (q : Site4D L) :
    finiteLatticeFourier (fun x ↦ (regularizedSiteOperator δ f x:ℂ)) q=
      ((δ:ℂ)+(finiteMomentumSq q:ℂ))*finiteLatticeFourier (fun x ↦ (f x:ℂ)) q := by
  have h : (fun x : Site4D L ↦ (regularizedSiteOperator δ f x:ℂ))=
      (fun x ↦ (δ:ℂ)*(f x:ℂ))-(fun x ↦ (gaugeDivergence (gaugeGradient f) x:ℂ)) := by
    funext x; simp [regularizedSiteOperator_apply]
  rw [h,finiteLatticeFourier_sub,finiteLatticeFourier_const_mul,finiteLatticeFourier_laplacian]
  ring

theorem regularizedSiteOperator_injective (δ : ℝ) (hδ : 0<δ) :
    Function.Injective (regularizedSiteOperator (L := L) δ) := by
  intro f g h
  have hh : (fun x : Site4D L ↦ (f x:ℂ)) = (fun x ↦ (g x:ℂ)) := by
    apply finiteLatticeFourier_injective
    funext q
    have he := congrArg (fun a : Site4D L→ℝ ↦ finiteLatticeFourier (fun x ↦ (a x:ℂ)) q) h
    simp only [regularizedSiteOperator_fourier] at he
    exact mul_left_cancel₀ (by
      rw [← Complex.ofReal_add]
      exact Complex.ofReal_ne_zero.mpr (add_pos_of_pos_of_nonneg hδ (finiteMomentumSq_nonneg q)).ne') he
  funext x
  exact Complex.ofReal_injective (congrFun hh x)

/-- Real inverse of the shifted finite Laplacian. -/
def regularizedSiteEquiv (δ : ℝ) (hδ : 0<δ) :
    (Site4D L→ℝ)≃ₗ[ℝ](Site4D L→ℝ) :=
  LinearEquiv.ofInjectiveEndo (regularizedSiteOperator δ) (regularizedSiteOperator_injective δ hδ)

def regularizedSiteInverse (δ : ℝ) (hδ : 0<δ) (f : Site4D L→ℝ) : Site4D L→ℝ :=
  (regularizedSiteEquiv δ hδ).symm f

theorem regularizedSiteInverse_eq (δ : ℝ) (hδ : 0<δ) (f : Site4D L→ℝ) :
    regularizedSiteOperator δ (regularizedSiteInverse δ hδ f)=f :=
  (regularizedSiteEquiv δ hδ).apply_symm_apply f

theorem regularizedSiteInverse_fourier (δ : ℝ) (hδ : 0<δ) (f : Site4D L→ℝ) (q : Site4D L) :
    finiteLatticeFourier (fun x ↦ (regularizedSiteInverse δ hδ f x:ℂ)) q=
      finiteLatticeFourier (fun x ↦ (f x:ℂ)) q/((δ:ℂ)+(finiteMomentumSq q:ℂ)) := by
  have he := regularizedSiteOperator_fourier δ (regularizedSiteInverse δ hδ f) q
  rw [regularizedSiteInverse_eq] at he
  apply (eq_div_iff (by
    rw [← Complex.ofReal_add]
    exact Complex.ofReal_ne_zero.mpr (add_pos_of_pos_of_nonneg hδ (finiteMomentumSq_nonneg q)).ne')).mpr
  rw [mul_comm]
  exact he.symm

def regularizedSourcePotential (δ : ℝ) (hδ : 0<δ) (J : NoncompactGaugeConfig L) :
    NoncompactGaugeConfig L :=
  fun p ↦ regularizedSiteInverse δ hδ (fun x ↦ J (x,p.2)) p.1

theorem regularizedSourcePotential_fourier (δ : ℝ) (hδ : 0<δ) (J : NoncompactGaugeConfig L)
    (q : Site4D L) (ν : Fin 4) :
    realLinkFourier (regularizedSourcePotential δ hδ J) q ν=
      realLinkFourier J q ν/((δ:ℂ)+(finiteMomentumSq q:ℂ)) :=
  regularizedSiteInverse_fourier δ hδ (fun x ↦ J (x,ν)) q

theorem regularizedSourcePotential_mean (δ : ℝ) (hδ : 0<δ) (J : NoncompactGaugeConfig L)
    (hJ : ∀ ν,∑ x : Site4D L,J (x,ν)=0) :
    harmonicMean L (regularizedSourcePotential δ hδ J)=0 := by
  funext ν
  have h := regularizedSourcePotential_fourier δ hδ J 0 ν
  unfold realLinkFourier at h
  rw [finiteLatticeFourier_zero,finiteLatticeFourier_zero,← Complex.ofReal_sum,← Complex.ofReal_sum,hJ] at h
  simp only [Complex.ofReal_zero,zero_div,Complex.ofReal_eq_zero] at h
  change (∑ x : Site4D L,regularizedSourcePotential δ hδ J (x,ν))/(Fintype.card (Site4D L):ℝ)=0
  rw [h,zero_div]

def regularizedPlaquetteTest (δ : ℝ) (hδ : 0<δ) (c : Site4D L→Fin 4→Fin 4→ℝ) :
    Site4D L→Fin 4→Fin 4→ℝ :=
  fun x μ ν ↦ regularizedSiteInverse δ hδ (fun y ↦ c y μ ν) x

theorem regularizedAntisymPlaquetteFourier (δ : ℝ) (hδ : 0<δ) (c : Site4D L→Fin 4→Fin 4→ℝ)
    (q : Site4D L) (μ ν : Fin 4) :
    finiteAntisymPlaquetteFourier (regularizedPlaquetteTest δ hδ c) q μ ν=
      finiteAntisymPlaquetteFourier c q μ ν/((δ:ℂ)+(finiteMomentumSq q:ℂ)) := by
  unfold finiteAntisymPlaquetteFourier regularizedPlaquetteTest
  have he (f g : Site4D L→ℝ) :
      (fun x ↦ ((f x-g x:ℝ):ℂ))=(fun x ↦ (f x:ℂ))-(fun x ↦ (g x:ℂ)) := by
    funext x; simp
  rw [he,finiteLatticeFourier_sub,regularizedSiteInverse_fourier,regularizedSiteInverse_fourier,
    he,finiteLatticeFourier_sub,sub_div]

theorem regularizedSourcePotential_plaquette (δ : ℝ) (hδ : 0<δ) (c : Site4D L→Fin 4→Fin 4→ℝ) :
    regularizedSourcePotential δ hδ (plaquetteLinkSource c)=plaquetteLinkSource (regularizedPlaquetteTest δ hδ c) := by
  funext p
  have h : (fun x : Site4D L ↦ (regularizedSourcePotential δ hδ (plaquetteLinkSource c) (x,p.2):ℂ))=
      fun x ↦ (plaquetteLinkSource (regularizedPlaquetteTest δ hδ c) (x,p.2):ℂ) := by
    apply finiteLatticeFourier_injective
    funext q
    change realLinkFourier (regularizedSourcePotential δ hδ (plaquetteLinkSource c)) q p.2=
      realLinkFourier (plaquetteLinkSource (regularizedPlaquetteTest δ hδ c)) q p.2
    rw [regularizedSourcePotential_fourier,plaquetteLinkSource_fourier,plaquetteLinkSource_fourier]
    simp_rw [regularizedAntisymPlaquetteFourier,← mul_div_assoc,Finset.sum_div]
  exact Complex.ofReal_injective (congrFun h p.1)

end TruthMines.Results.ChiralCriticalQED4DGlobalScreening
