/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.ChiralCriticalQED4DGlobalScreening.PlaquetteLimitMoments

/-! # The actual stationary two-point kernel and quadratic convergence -/

@[expose] public section
noncomputable section
namespace TruthMines.Results.ChiralCriticalQED4DGlobalScreening

open MeasureTheory Finset Filter Topology
open scoped ENNReal NNReal
open TruthMines.Core.MeasureTheory.GaugeTheory

theorem weakLimit_plaquette_square (μn : ℕ→ProbabilityMeasure PlaquetteConfigZ4)
    (μ : ProbabilityMeasure PlaquetteConfigZ4) (hμ : Tendsto μn atTop (𝓝 μ))
    (hU : UniformPlaquetteLaplace μn) (supp : Finset SiteZ4) (c : SiteZ4→Fin 4→Fin 4→ℝ) :
    Integrable (fun F ↦ (plaquettePairingZ4 supp c F)^2) (μ : Measure PlaquetteConfigZ4) ∧
      Tendsto (fun n ↦ ∫ F,(plaquettePairingZ4 supp c F)^2 ∂(μn n : Measure PlaquetteConfigZ4))
        atTop (𝓝 (∫ F,(plaquettePairingZ4 supp c F)^2 ∂(μ : Measure PlaquetteConfigZ4))) := by
  let X := plaquettePairingZ4 supp c
  have hExp (ε : Fin 2→Bool) : ∃ C : NNReal,∀ n,
      (∫⁻ F,ENNReal.ofReal (Real.exp (∑ i : Fin 2,if ε i then 2*X F else -2*X F))
        ∂(μn n : Measure PlaquetteConfigZ4))≤C := by
    let r : ℝ := ∑ i : Fin 2,if ε i then 2 else -2
    obtain ⟨C,hC⟩ := hU supp (fun x μ ν ↦ r*c x μ ν)
    refine ⟨C,fun n ↦ ?_⟩
    have he (F : PlaquetteConfigZ4) :
        (∑ i : Fin 2,if ε i then 2*X F else -2*X F)=plaquettePairingZ4 supp (fun x μ ν ↦ r*c x μ ν) F := by
      rw [plaquettePairingZ4_scale]
      unfold r X
      rw [Finset.sum_mul]
      simp_rw [ite_mul]
    simpa only [he] using hC n
  have h := weakLimit_monomial μn μ hμ (fun _ : Fin 2 ↦ X)
    (fun _ ↦ continuous_plaquettePairingZ4 supp c) hExp
  simpa [Fin.prod_univ_two,pow_two,X] using h

theorem weakLimit_plaquette_coordinate_product (μn : ℕ→ProbabilityMeasure PlaquetteConfigZ4)
    (μ : ProbabilityMeasure PlaquetteConfigZ4) (hμ : Tendsto μn atTop (𝓝 μ))
    (hU : UniformPlaquetteLaplace μn) (p q : PlaquetteIndexZ4) :
    Integrable (fun F ↦ plaquetteCoordinate p F*plaquetteCoordinate q F) (μ : Measure PlaquetteConfigZ4) ∧
      Tendsto (fun n ↦ ∫ F,plaquetteCoordinate p F*plaquetteCoordinate q F ∂(μn n : Measure PlaquetteConfigZ4))
        atTop (𝓝 (∫ F,plaquetteCoordinate p F*plaquetteCoordinate q F ∂(μ : Measure PlaquetteConfigZ4))) := by
  have h := weakLimit_all_plaquette_monomials μn μ hμ hU 2 (fun i ↦ if i=0 then p else q)
  simpa [Fin.prod_univ_two] using h

/-- True stationary-kernel candidate: the second variable is fixed at
the origin, and no covariance proxy is introduced. -/
def stationaryPlaquetteKernel (μ : Measure PlaquetteConfigZ4)
    (i j k l : Fin 4) (z : SiteZ4) : ℝ :=
  ∫ F,F z i j * F 0 k l ∂μ

theorem stationaryPlaquetteKernel_pair (μ : Measure PlaquetteConfigZ4)
    (hT : ∀ a,Measure.map (translatePlaquetteConfigZ4 a) μ=μ)
    (i j k l : Fin 4) (x y : SiteZ4) :
    (∫ F,F x i j*F y k l ∂μ)=stationaryPlaquetteKernel μ i j k l (x-y) := by
  let g : PlaquetteConfigZ4→ℝ := fun F ↦ F (x-y) i j*F 0 k l
  have hg : Continuous g := by unfold g; fun_prop
  have h := integral_map (μ := μ) (continuous_translatePlaquetteConfigZ4 y).measurable.aemeasurable
    (hg.aestronglyMeasurable (μ := Measure.map (translatePlaquetteConfigZ4 y) μ))
  rw [hT y] at h
  unfold stationaryPlaquetteKernel
  change _=∫ F,g F ∂μ
  rw [h]
  simp [g,translatePlaquetteConfigZ4,sub_add_cancel]

theorem stationaryPlaquetteKernel_flip (μ : Measure PlaquetteConfigZ4)
    (hT : ∀ a,Measure.map (translatePlaquetteConfigZ4 a) μ=μ)
    (i j k l : Fin 4) (z : SiteZ4) :
    stationaryPlaquetteKernel μ k l i j (-z)=stationaryPlaquetteKernel μ i j k l z := by
  rw [← show (0:SiteZ4)-z = -z by simp,← stationaryPlaquetteKernel_pair μ hT k l i j 0 z]
  unfold stationaryPlaquetteKernel
  simp only [mul_comm]

theorem stationaryPlaquetteKernel_antisymm (μ : Measure PlaquetteConfigZ4)
    (h : ∀ x i j,∀ᵐ F ∂μ,F x j i= -F x i j)
    (i j k l : Fin 4) (z : SiteZ4) :
    stationaryPlaquetteKernel μ j i k l z= -stationaryPlaquetteKernel μ i j k l z ∧
      stationaryPlaquetteKernel μ i j l k z= -stationaryPlaquetteKernel μ i j k l z := by
  unfold stationaryPlaquetteKernel
  constructor
  · rw [← integral_neg]
    exact integral_congr_ae ((h z i j).mono fun F hF ↦ by dsimp only; rw [hF,neg_mul])
  · rw [← integral_neg]
    exact integral_congr_ae ((h 0 k l).mono fun F hF ↦ by dsimp only; rw [hF,mul_neg])

theorem stationaryPlaquetteKernel_bianchi (μ : Measure PlaquetteConfigZ4)
    (hI : ∀ p q : PlaquetteIndexZ4,Integrable (fun F ↦ plaquetteCoordinate p F*plaquetteCoordinate q F) μ)
    (hB : ∀ x lam i j,∀ᵐ F ∂μ,bianchiDefectZ4 x lam i j F=0)
    (lam i j k l : Fin 4) (z : SiteZ4) :
    fwdDiffZ4 lam (fun w ↦ stationaryPlaquetteKernel μ i j k l w) z+
      fwdDiffZ4 i (fun w ↦ stationaryPlaquetteKernel μ j lam k l w) z+
      fwdDiffZ4 j (fun w ↦ stationaryPlaquetteKernel μ lam i k l w) z=0 := by
  have ht (x : SiteZ4) (a b : Fin 4) :=
    hI (x,a,b) (0,k,l)
  simp only [plaquetteCoordinate] at ht
  unfold fwdDiffZ4 stationaryPlaquetteKernel
  rw [← integral_sub (ht (shiftSiteZ4 z lam) i j) (ht z i j),
    ← integral_sub (ht (shiftSiteZ4 z i) j lam) (ht z j lam),
    ← integral_sub (ht (shiftSiteZ4 z j) lam i) (ht z lam i)]
  have h1 : Integrable (fun F ↦ F (shiftSiteZ4 z lam) i j*F 0 k l-F z i j*F 0 k l) μ :=
    (ht _ _ _).sub (ht _ _ _)
  have h2 : Integrable (fun F ↦ F (shiftSiteZ4 z i) j lam*F 0 k l-F z j lam*F 0 k l) μ :=
    (ht _ _ _).sub (ht _ _ _)
  have h3 : Integrable (fun F ↦ F (shiftSiteZ4 z j) lam i*F 0 k l-F z lam i*F 0 k l) μ :=
    (ht _ _ _).sub (ht _ _ _)
  have h12 : Integrable (fun F ↦ (F (shiftSiteZ4 z lam) i j*F 0 k l-F z i j*F 0 k l)+
      (F (shiftSiteZ4 z i) j lam*F 0 k l-F z j lam*F 0 k l)) μ := h1.add h2
  rw [← integral_add h1 h2,← integral_add h12 h3]
  have heq : (∫ F,(F (shiftSiteZ4 z lam) i j*F 0 k l-F z i j*F 0 k l+
      (F (shiftSiteZ4 z i) j lam*F 0 k l-F z j lam*F 0 k l)+
      (F (shiftSiteZ4 z j) lam i*F 0 k l-F z lam i*F 0 k l)) ∂μ)=∫ F,(0:ℝ) ∂μ := by
    apply integral_congr_ae
    filter_upwards [hB z lam i j] with F hF
    have h := congrArg (fun a : ℝ ↦ a*F 0 k l) hF
    unfold bianchiDefectZ4 fwdDiffZ4 at h
    nlinarith only [h]
  rw [heq,integral_zero]

end TruthMines.Results.ChiralCriticalQED4DGlobalScreening
