import TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.OSWForwardTubeCoreSpecProbe

noncomputable section
open Set Filter MeasureTheory Complex
open scoped Topology ContDiff SchwartzMap FourierTransform BigOperators InnerProductSpace ENNReal
open WightmanLightConeProbe

namespace OSWForwardTubeMassRegion

/-- Momentum units are those of the Fourier transform; the physical
energy threshold is 2π times μ. -/
def energyHalfSpace (μ : ℝ) (A : M→M) : Set M := {p | μ≤A p 0}

def forwardMassRegion (μ : ℝ) : Set M := {p | μ≤p 0 ∧ μ^2 ≤ intervalSquare p}

theorem energyHalfSpace_closed (μ : ℝ) {A : M→M} (hA : Continuous A) :
    IsClosed (energyHalfSpace μ A) :=
  isClosed_le continuous_const ((PiLp.continuous_apply 2 _ 0).comp hA)

theorem forwardMassRegion_eq (μ : ℝ) (hμ : 0≤μ) :
    forwardMassRegion μ=forwardCone ∩ {p : M | μ^2 ≤ intervalSquare p} := by
  ext p
  change (μ≤p 0 ∧ μ^2 ≤ intervalSquare p) ↔
    (0≤p 0 ∧ 0 ≤ intervalSquare p) ∧ μ^2 ≤ intervalSquare p
  constructor
  · rintro ⟨hE,hM⟩
    exact ⟨⟨hμ.trans hE,(sq_nonneg μ).trans hM⟩,hM⟩
  · rintro ⟨⟨hE,_⟩,hM⟩
    have he : intervalSquare p≤p 0^2 :=
      sub_le_self _ (Finset.sum_nonneg fun i _=>sq_nonneg (sp p i))
    exact ⟨le_of_sq_le_sq (hM.trans he) hE,hM⟩

/-- The geometric support target is independent of the proper
orthochronous frame; spacetime translations do not change momentum. -/
theorem forwardMassRegion_properLorentz_iff (μ : ℝ) (hμ : 0≤μ)
    (g : BorchersSchwartzProbe.ProperPoincare) (p : M) :
    BorchersSchwartzProbe.affineLinear (g:BorchersSchwartzProbe.Affine4) p ∈ forwardMassRegion μ ↔
      p∈forwardMassRegion μ := by
  rw [forwardMassRegion_eq μ hμ]
  change (BorchersSchwartzProbe.affineLinear (g:BorchersSchwartzProbe.Affine4) p∈forwardCone ∧
      μ^2 ≤ intervalSquare (BorchersSchwartzProbe.affineLinear (g:BorchersSchwartzProbe.Affine4) p)) ↔
    p∈forwardCone ∧ μ^2 ≤ intervalSquare p
  have hI : intervalSquare (BorchersSchwartzProbe.affineLinear (g:BorchersSchwartzProbe.Affine4) p)=
      intervalSquare p := g.property.2.1 p
  have hC : BorchersSchwartzProbe.affineLinear (g:BorchersSchwartzProbe.Affine4) p∈forwardCone ↔
      p∈forwardCone := g.property.2.2 p
  rw [hI,hC]

/-- A single explicit proper boost detects *every* four-momentum below
the invariant mass threshold, including lightlike momenta. No minimizing
boost or existence of a rest frame is assumed on the light cone. -/
theorem boost_separates_mass_threshold {μ : ℝ} (hμ : 0<μ)
    {p : M} (hE : μ≤p 0) (hMass : intervalSquare p<μ^2) :
    ∃ (u : Spatial) (hu : dot u u=1) (r : ℝ) (hr : 0<r),boost u hu r hr.ne' p 0<μ := by
  let z : Spatial := sp p
  let ρ := Real.sqrt (∑ i : Fin 3,z i^2)
  have hρ0 : 0≤ρ := Real.sqrt_nonneg _
  have hρsq : ρ^2=∑ i : Fin 3,z i^2 := Real.sq_sqrt (Finset.sum_nonneg fun _ _=>sq_nonneg _)
  have hpMass : p 0^2-ρ^2<μ^2 := by
    rw [hρsq]
    exact hMass
  have hU : ∃ u : Spatial,dot u u=1 ∧ dot u z= -ρ := by
    by_cases hρ : 0<ρ
    · let u : Spatial := fun i=> -z i/ρ
      have h1 : dot u u=(∑ i : Fin 3,z i^2)/ρ^2 := by
        change (∑ i : Fin 3,(-z i/ρ)*(-z i/ρ))=_
        rw [Finset.sum_div]
        apply Finset.sum_congr rfl
        intro i _
        field_simp [hρ.ne'] <;> ring
      have h2 : dot u z= -(∑ i : Fin 3,z i^2)/ρ := by
        change (∑ i : Fin 3,(-z i/ρ)*z i)=_
        rw [←Finset.sum_neg_distrib,Finset.sum_div]
        apply Finset.sum_congr rfl
        intro i _
        ring
      refine ⟨u,by rw [h1,←hρsq,div_self (by positivity)],?_⟩
      rw [h2,←hρsq,neg_div,pow_two,mul_div_cancel_right₀ _ hρ.ne']
    · have h0 : ρ=0 := le_antisymm (le_of_not_gt hρ) hρ0
      have hz : z=0 := by
        funext i
        have hi : z i^2 ≤ ∑ j : Fin 3,z j^2 :=
          Finset.single_le_sum (f:=fun j : Fin 3=>z j^2) (fun _ _=>sq_nonneg _) (Finset.mem_univ i)
        rw [←hρsq,h0,zero_pow (by decide : (2:ℕ)≠0)] at hi
        exact (_root_.sq_eq_zero_iff.mp (le_antisymm hi (sq_nonneg _)))
      let u : Spatial := fun i=>if i=0 then 1 else 0
      refine ⟨u,?_,by rw [hz,map_zero,h0,neg_zero]⟩
      change (∑ i : Fin 3,(if i=0 then (1:ℝ) else 0)*(if i=0 then 1 else 0))=1
      simp [Fin.sum_univ_succ]
  obtain ⟨u,hu,huz⟩ := hU
  let r := (p 0+ρ)/μ
  have hS : 0<p 0+ρ := by linarith
  have hr : 0<r := div_pos hS hμ
  refine ⟨u,hu,r,hr,?_⟩
  rw [time_split u hu (boost u hu r hr.ne' p),split_boost]
  change r*((p 0+dot u z)/2)+r⁻¹*((p 0-dot u z)/2)<μ
  rw [huz]
  have hL : r*((p 0+(-ρ))/2)=(p 0^2-ρ^2)/(2*μ) := by dsimp [r]; ring
  have hR : r⁻¹*((p 0-(-ρ))/2)=μ/2 := by dsimp [r]; field_simp [hμ.ne',hS.ne'] <;> ring
  rw [hL,hR]
  have hf : (p 0^2-ρ^2)/(2*μ)<μ/2 := by
    apply (div_lt_iff₀ (by positivity)).mpr
    nlinarith
  linarith

/-- The usual volume-preserving self-adjoint boost transport of support
retains a nonzero energy threshold, not just its sign. -/
theorem support_above_reparam (μ : ℝ) (f : M→ℂ) (A : M≃L[ℝ]M)
    (hA : A.toLinearMap.det=1) (hS : ∀ x y,inner ℝ (A x) y=inner ℝ x (A y))
    (h : VanishesOutside (f ∘ A) (energyHalfSpace μ id)) :
    VanishesOutside f (energyHalfSpace μ A) := by
  intro q hq
  let ψ := SchwartzMap.compCLMOfContinuousLinearEquiv ℂ A.symm q
  have hψ : tsupport (ψ:M→ℂ)⊆(energyHalfSpace μ id)ᶜ := by
    change tsupport ((q:M→ℂ) ∘ (A.symm.toHomeomorph : M→M))⊆_
    rw [tsupport_comp_eq_preimage (q:M→ℂ) A.symm.toHomeomorph]
    intro x hx
    have H := hq hx
    change ¬ μ≤A (A.symm x) 0 at H
    change ¬ μ≤x 0
    rwa [A.apply_symm_apply] at H
  have hz := h ψ hψ
  have E : (∫ t : M,(𝓕 ψ) t*(f ∘ A) t)=(∫ t : M,(𝓕 q) (A t)*f (A t)) := by
    apply integral_congr_ae
    filter_upwards with t
    exact congrArg (fun z=>z*f (A t)) (fourier_reparam A hA hS q t)
  have Mv := (preserveVolume A hA).integral_comp
    A.toHomeomorph.toMeasurableEquiv.measurableEmbedding (fun t=>(𝓕 q) t*f t)
  rwa [E,Mv] at hz

theorem forwardMassRegion_of_energy_in_frames {μ : ℝ} (hμ : 0<μ)
    (f : M→ℂ) (hf : MemLp f ∞ volume)
    (hE : VanishesOutside f (energyHalfSpace μ id))
    (hFrames : ∀ (u : Spatial) (hu : dot u u=1) (r : ℝ) (hr : 0<r),
      VanishesOutside (f ∘ (boost u hu r hr.ne' : M→M)) (energyHalfSpace μ id)) :
    Distribution.dsupport (fun q : ST=>(𝓕 (embeddedCoeff f hf)) q)⊆forwardMassRegion μ := by
  intro p hp
  have h0 := support_subset_of_testSupply f hf (energyHalfSpace_closed μ continuous_id) hE hp
  change μ≤p 0 at h0
  refine ⟨h0,?_⟩
  by_contra! hMass
  obtain ⟨u,hu,r,hr,hSep⟩ := boost_separates_mass_threshold hμ h0 hMass
  let A := (boost u hu r hr.ne').toContinuousLinearEquiv
  have hF := support_above_reparam μ f A (boost_det u hu r hr.ne') (boost_symmetric u hu r hr.ne') (hFrames u hu r hr)
  have hB := support_subset_of_testSupply f hf (energyHalfSpace_closed μ A.continuous) hF hp
  change μ≤boost u hu r hr.ne' p 0 at hB
  exact (not_lt_of_ge hB) hSep

#print axioms boost_separates_mass_threshold
#print axioms forwardMassRegion_of_energy_in_frames
end OSWForwardTubeMassRegion
