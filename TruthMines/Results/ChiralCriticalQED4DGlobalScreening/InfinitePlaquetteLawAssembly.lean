/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.ChiralCriticalQED4DGlobalScreening.PlaquetteKernelConsequences

/-! # Assembly of the complete weak-limit statement from finite laws

Every hypothesis below is a finite-volume law, a thermodynamic
free-kernel estimate, or a finite covariance/Stein estimate. The
actual Wilson and staggered specializations discharge these
inputs in the solution.
-/

@[expose] public section
noncomputable section
namespace TruthMines.Results.ChiralCriticalQED4DGlobalScreening

open MeasureTheory Finset Filter Topology
open TruthMines.Core.MeasureTheory.GaugeTheory

theorem infiniteVolumePlaquetteMeasureLimit_fromLaws
    (L : ℕ→Fin 4→ℕ) (e₀ : ℕ→ℝ) (zmin : ℝ) (zvalid : ℝ→Prop)
    (E_seq : ℕ→(PlaquetteConfigZ4→ℝ)→ℝ)
    (μn : ℕ→ProbabilityMeasure PlaquetteConfigZ4)
    (V : ℕ→Finset SiteZ4→(SiteZ4→Fin 4→Fin 4→ℝ)→ℝ)
    (hE : ∀ n G,Continuous G→E_seq n G=∫ F,G F ∂(μn n : Measure PlaquetteConfigZ4))
    (hV : ∀ supp c,Tendsto (fun n ↦ V n supp c) atTop (𝓝 (freeMaxwellZ4QuadraticForm supp c)))
    (hi : ∀ n supp c,Integrable (fun F ↦ Real.exp (plaquettePairingZ4 supp c F))
      (μn n : Measure PlaquetteConfigZ4))
    (hdom : ∀ n supp c,(∫ F,Real.exp (plaquettePairingZ4 supp c F) ∂(μn n : Measure PlaquetteConfigZ4))≤
      Real.exp ((1/2:ℝ)*V n supp c))
    (hvar : ∀ n supp c,(∫ F,(plaquettePairingZ4 supp c F)^2 ∂(μn n : Measure PlaquetteConfigZ4))≤V n supp c)
    (hT : ∀ n a,Measure.map (translatePlaquetteConfigZ4 a) (μn n : Measure PlaquetteConfigZ4)=μn n)
    (hR : ∀ n α,Measure.map (reflectPlaquetteConfigZ4 α) (μn n : Measure PlaquetteConfigZ4)=μn n)
    (hP : ∀ n,(∀ i j,L n i=L n j)→∀ σ : Equiv.Perm (Fin 4),
      Measure.map (permPlaquetteConfigZ4 σ) (μn n : Measure PlaquetteConfigZ4)=μn n)
    (hA : ∀ n x i j,∀ᵐ F ∂(μn n : Measure PlaquetteConfigZ4),F x j i= -F x i j)
    (hB : ∀ n x lam i j,∀ᵐ F ∂(μn n : Measure PlaquetteConfigZ4),bianchiDefectZ4 x lam i j F=0)
    (LB UB : ℕ→ℝ) (hLB : Tendsto LB atTop (𝓝 (3*zmin))) (hUB : Tendsto UB atTop (𝓝 3))
    (hEn : ∀ n,LB n≤(1/2:ℝ)*∑ i : Fin 4,∑ j : Fin 4,∫ F,(F 0 i j)^2 ∂(μn n : Measure PlaquetteConfigZ4) ∧
      (1/2:ℝ)*∑ i : Fin 4,∑ j : Fin 4,∫ F,(F 0 i j)^2 ∂(μn n : Measure PlaquetteConfigZ4)≤UB n)
    (hLoc : ∀ e_min : ℝ,0<e_min→(∀ᶠ n in atTop,e_min≤e₀ n)→∀ i j : Fin 4,i≠j→
      ∀ᶠ n in atTop,plaquetteVarianceLowerBound e_min≤∫ F,(F 0 i j)^2 ∂(μn n : Measure PlaquetteConfigZ4))
    (hOS : ∀ α supp Φ,IsPositiveHalfCylinderZ4 α supp Φ→∀ᶠ n in atTop,
      0≤(∫ F,(star (Φ (reflectPlaquetteConfigZ4 α F))*Φ F).re ∂(μn n : Measure PlaquetteConfigZ4)) ∧
      (∫ F,(star (Φ (reflectPlaquetteConfigZ4 α F))*Φ F).im ∂(μn n : Measure PlaquetteConfigZ4))=0)
    (hFejerU : ∀ S : Fin 4→Fin 4→Fin 4→Fin 4→SiteZ4→ℝ,
      (∀ supp c,0≤plaquetteKernelQuadratic S supp c ∧ plaquetteKernelQuadratic S supp c≤freeMaxwellZ4QuadraticForm supp c)→
      (∀ R q ω,0≤fejerMomentumPlaquetteZ4 S R q ω) ∧
      (∀ q ω ε,0<brillouinMomentumSq q→0<ε→∀ᶠ R in atTop,
        fejerMomentumPlaquetteZ4 S R q ω≤freeMaxwellSymbolZ4 q ω+ε))
    (hFejerL : ∀ S : Fin 4→Fin 4→Fin 4→Fin 4→SiteZ4→ℝ,∀ z : ℝ,0<z→
      (∀ supp c,z*freeMaxwellZ4QuadraticForm supp c≤plaquetteKernelQuadratic S supp c)→
      (∀ q ω ε,0<brillouinMomentumSq q→0<ε→∀ᶠ R in atTop,
        z*freeMaxwellSymbolZ4 q ω-ε≤fejerMomentumPlaquetteZ4 S R q ω))
    (hMassive : ∀ z : ℝ,zvalid z→0<z ∧ z≤1 ∧ ∀ supp c ε,0<ε →
      ∀ᶠ n in atTop,
        z*freeMaxwellZ4QuadraticForm supp c-ε≤∫ F,(plaquettePairingZ4 supp c F)^2 ∂(μn n : Measure PlaquetteConfigZ4) ∧
        |(∫ F,Real.cos (plaquettePairingZ4 supp c F) ∂(μn n : Measure PlaquetteConfigZ4))-
          Real.exp (-(1/2:ℝ)*freeMaxwellZ4QuadraticForm supp c)|≤
          Real.sqrt (((1-z)/z)*freeMaxwellZ4QuadraticForm supp c)+ε ∧
        Real.exp ((1/2:ℝ)*freeMaxwellZ4QuadraticForm supp c)-
          Real.exp (freeMaxwellZ4QuadraticForm supp c)*Real.sqrt (((1-z)/z)*freeMaxwellZ4QuadraticForm supp c)-ε≤
          ∫ F,Real.exp (plaquettePairingZ4 supp c F) ∂(μn n : Measure PlaquetteConfigZ4)) :
    IsInfiniteVolumePlaquetteMeasureLimit L e₀ zmin zvalid E_seq := by
  have hU := uniformPlaquetteLaplace_of_covariance_limit μn V hV hi hdom
  obtain ⟨μ,φ,hφ,hμ⟩ := uniformPlaquetteLaplace_exists_subseq μn hU
  let νn := fun n ↦ μn (φ n)
  let S := stationaryPlaquetteKernel (μ : Measure PlaquetteConfigZ4)
  have hU' := uniformPlaquetteLaplace_subseq μn hU φ
  have hφt := hφ.tendsto_atTop
  have ht : ∀ a,Measure.map (translatePlaquetteConfigZ4 a) (μ : Measure PlaquetteConfigZ4)=μ :=
    fun a ↦ weakLimit_map_invariant νn μ hμ _ (continuous_translatePlaquetteConfigZ4 a)
      (Eventually.of_forall fun n ↦ hT (φ n) a)
  have hr : ∀ α,Measure.map (reflectPlaquetteConfigZ4 α) (μ : Measure PlaquetteConfigZ4)=μ :=
    fun α ↦ weakLimit_map_invariant νn μ hμ _ (continuous_reflectPlaquetteConfigZ4 α)
      (Eventually.of_forall fun n ↦ hR (φ n) α)
  have hp (hiso : ∀ᶠ n in atTop,∀ i j,L n i=L n j) :
      ∀ σ : Equiv.Perm (Fin 4),Measure.map (permPlaquetteConfigZ4 σ) (μ : Measure PlaquetteConfigZ4)=μ := by
    intro σ
    exact weakLimit_map_invariant νn μ hμ _ (continuous_permPlaquetteConfigZ4 σ)
      ((hφt.eventually hiso).mono fun n h ↦ hP (φ n) h σ)
  have ha : ∀ x i j,∀ᵐ F ∂(μ : Measure PlaquetteConfigZ4),F x j i= -F x i j := by
    intro x i j
    have he := weakLimit_continuous_zero νn μ hμ (fun F ↦ F x j i+F x i j) (by fun_prop)
      (fun n ↦ (hA (φ n) x i j).mono fun F hF ↦ by linarith)
    exact he.mono fun F hF ↦ by linarith
  have hb : ∀ x lam i j,∀ᵐ F ∂(μ : Measure PlaquetteConfigZ4),bianchiDefectZ4 x lam i j F=0 :=
    fun x lam i j ↦ weakLimit_continuous_zero νn μ hμ _ (continuous_bianchiDefectZ4 x lam i j)
      (fun n ↦ hB (φ n) x lam i j)
  have hI (p q : PlaquetteIndexZ4) := (weakLimit_plaquette_coordinate_product νn μ hμ hU' p q).1
  have hQ : ∀ supp c,0≤plaquetteKernelQuadratic S supp c ∧
      plaquetteKernelQuadratic S supp c≤freeMaxwellZ4QuadraticForm supp c :=
    fun supp c ↦ weakLimit_covariance_domination νn μ hμ hU' ht supp c
      (fun n ↦ V (φ n) supp c) ((hV supp c).comp hφt) (fun n ↦ hvar (φ n) supp c)
  have hdiag := stationaryPlaquetteKernel_diagonal_le_half μ ha (fun supp c ↦ (hQ supp c).2)
  have habs := stationaryPlaquetteKernel_abs_le μ ht hI hdiag
  have hEt := weakLimit_energy_density νn μ hμ hU'
  have hEl : 3*zmin≤(1/2:ℝ)*∑ i : Fin 4,∑ j : Fin 4, S i j i j 0 :=
    le_of_tendsto_of_tendsto' (hLB.comp hφt) hEt (fun n ↦ (hEn (φ n)).1)
  have hEu : (1/2:ℝ)*∑ i : Fin 4,∑ j : Fin 4,S i j i j 0≤3 :=
    le_of_tendsto_of_tendsto' hEt (hUB.comp hφt) (fun n ↦ (hEn (φ n)).2)
  have hfejer := hFejerU S hQ
  refine ⟨φ,μ,S,hφ,inferInstance,?_,?_,ht,hr,?_,ha,hb,?_,stationaryPlaquetteKernel_pair μ ht,?_,?_,?_,
    ?_,stationaryPlaquetteKernel_bianchi μ hI hb,hQ,stationaryPlaquetteKernel_plane μ ha hQ,
    stationaryPlaquetteKernel_box μ ha hQ,hfejer.1,hfejer.2,?_,?_⟩
  · intro supp G hGc hGb _
    obtain ⟨B,hB'⟩ := hGb
    simp_rw [hE _ G hGc]
    exact weakLimit_integral_bounded νn μ hμ G hGc B hB'
  · intro m pts
    have h := weakLimit_all_plaquette_monomials νn μ hμ hU' m pts
    have hGc : Continuous (fun F : PlaquetteConfigZ4 ↦ ∏ i : Fin m,F (pts i).1 (pts i).2.1 (pts i).2.2) := by fun_prop
    simp_rw [hE _ _ hGc]
    exact h
  · intro hiso
    refine ⟨hp hiso,?_⟩
    intro i j hij
    have he := stationaryPlaquetteKernel_isotropic_energy μ (hp hiso) ha i j hij
    change (1/2:ℝ)*∑ k : Fin 4,∑ l : Fin 4,S k l k l 0=6*S i j i j 0 at he
    rw [he] at hEl hEu
    exact ⟨by linarith,by linarith⟩
  · intro supp c
    have h := weakLimit_plaquette_laplace νn μ hμ hU' supp c
    refine ⟨h.1,?_,weakLimit_laplace_domination νn μ hμ hU' supp c (fun n ↦ V (φ n) supp c)
      ((hV supp c).comp hφt) (fun n ↦ hdom (φ n) supp c)⟩
    convert h.2 using 1
    funext n
    exact hE (φ n) _ (Real.continuous_exp.comp (continuous_plaquettePairingZ4 supp c))
  · exact habs
  · exact ⟨hEl,hEu⟩
  · intro e_min he_min hmin i j hij
    exact weakLimit_coordinate_lower νn μ hμ hU' i j _ (hφt.eventually (hLoc e_min he_min hmin i j hij))
  · intro i j k l z
    exact ⟨(stationaryPlaquetteKernel_antisymm μ ha i j k l z).1,
      (stationaryPlaquetteKernel_antisymm μ ha i j k l z).2,stationaryPlaquetteKernel_flip μ ht i j k l z⟩
  · intro z hz
    obtain ⟨hz0,hz1,hzM⟩ := hMassive z hz
    have hLower (supp : Finset SiteZ4) (c : SiteZ4→Fin 4→Fin 4→ℝ) :
        z*freeMaxwellZ4QuadraticForm supp c≤plaquetteKernelQuadratic S supp c := by
      rw [← plaquettePairingZ4_sq_integral μ ht hI]
      have hv := (weakLimit_plaquette_square νn μ hμ hU' supp c).2
      by_contra! hh
      let ε := (z*freeMaxwellZ4QuadraticForm supp c-(∫ F,(plaquettePairingZ4 supp c F)^2 ∂(μ : Measure PlaquetteConfigZ4)))/2
      have hε : 0<ε := by unfold ε; linarith
      have h := ge_of_tendsto hv ((hφt.eventually (hzM supp c ε hε)).mono fun _ h ↦ h.1)
      unfold ε at h
      linarith
    refine ⟨⟨hz0,hz1,hLower,hFejerL S z hz0 hLower⟩,?_⟩
    intro supp c
    let Q := freeMaxwellZ4QuadraticForm supp c
    let B := Real.sqrt (((1-z)/z)*Q)
    have hc := weakLimit_integral_bounded νn μ hμ (fun F ↦ Real.cos (plaquettePairingZ4 supp c F))
      (Real.continuous_cos.comp (continuous_plaquettePairingZ4 supp c)) 1 (fun _ ↦ Real.abs_cos_le_one _)
    have hl := (weakLimit_plaquette_laplace νn μ hμ hU' supp c).2
    constructor
    · change |(∫ F,Real.cos (plaquettePairingZ4 supp c F) ∂(μ : Measure PlaquetteConfigZ4))-
        Real.exp (-(1/2:ℝ)*Q)|≤B
      by_contra! hh
      let ε := (|(∫ F,Real.cos (plaquettePairingZ4 supp c F) ∂(μ : Measure PlaquetteConfigZ4))-
        Real.exp (-(1/2:ℝ)*Q)|-B)/2
      have hε : 0<ε := by unfold ε; linarith
      have hv := (hc.sub (tendsto_const_nhds (x := Real.exp (-(1/2:ℝ)*Q)))).abs
      have h := le_of_tendsto hv ((hφt.eventually (hzM supp c ε hε)).mono fun _ h ↦ h.2.1)
      unfold ε at h
      linarith
    · change Real.exp ((1/2:ℝ)*Q)-Real.exp Q*B≤_
      by_contra! hh
      let ε := (Real.exp ((1/2:ℝ)*Q)-Real.exp Q*B-
        (∫ F,Real.exp (plaquettePairingZ4 supp c F) ∂(μ : Measure PlaquetteConfigZ4)))/2
      have hε : 0<ε := by unfold ε; linarith
      have h := ge_of_tendsto hl ((hφt.eventually (hzM supp c ε hε)).mono fun _ h ↦ h.2.2)
      unfold ε at h
      linarith
  · intro α supp Φ hΦ
    exact weakLimit_OS νn μ hμ α supp Φ hΦ (hφt.eventually (hOS α supp Φ hΦ))

end TruthMines.Results.ChiralCriticalQED4DGlobalScreening
