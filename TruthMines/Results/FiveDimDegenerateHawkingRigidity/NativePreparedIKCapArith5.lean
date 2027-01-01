/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.NativePreparedIKCapEstimate5

@[expose] public noncomputable section

open Filter Finset Function Matrix MeasureTheory Set
open scoped ContDiff BigOperators Real Topology
open TruthMines.Core.Geometry.Lorentzian

namespace TruthMines.Results.FiveDimDegenerateHawkingRigidity
open UnadaptedReslicing IKFive TruthMines.Core.Geometry.Lorentzian.CoordinateTensor

/-- Uniform genuine cap absorption along arbitrarily large frequencies
for every irrational angular ratio. The mean coefficient is chosen
before the desired absorption coefficient: shrinking the latter cannot
increase the former. The only small-support and rate hypotheses are
the actual geometric outer-radius and capped-rate bounds. -/
theorem nativePreparedIK_cap_estimate5
    {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}
    (D : FiveDimMeridianOrthogonalHorizonData S g Ω₁ Ω₂)
    {A : Vec5→ℝ} {B : Fin 4→Vec5→ℝ}
    (hAs : ContDiffOn ℝ ∞ A S.collarDomain5) (hBs : ∀ i,ContDiffOn ℝ ∞ (B i) S.collarDomain5)
    (hA : ∀ z∈S.collarDomain5,g z 0 0=(calR5 S g z)^2*A z)
    (hB : ∀ i z,z∈S.collarDomain5→bilinForm5 (g z) (horizonNullGen5 z) (boostTangentVec5 S i z)=calR5 S g z*B i z)
    (hΩ : Ω₁≠0) (hIrr : Irrational (Ω₂/Ω₁)) {δ : ℝ} (hδ : 0≤δ) :
    ∃ r₁>0, ∃ Cmean≥0, ∀ ε>0, ∃ η>0, ∀ T>0,∃ τ≥T,0<τ ∧
      ∀ (P : NativePreparedIK5 S g Ω₁ Ω₂) (t₀ a : ℝ) (N : ℕ),
      (∀ X∈S.U_shell,|calR4 S g X|≤Real.exp (a+1) → X∈compactNativeShell S) →
      (∀ X∈nativeLimitBand5 S g (-(N:ℝ)) (a+1),|S.r_fn X|≤r₁) →
      (∀ X∈nativeLimitBand5 S g (-(N:ℝ)) (a+1),1≤nativeCappedRate4 S g δ η τ X) →
      let v := nativePreparedCapW4 P δ η τ t₀ a N
      let b := nativePreparedCapB4 P δ η τ t₀ a N
      let μ := nativeLogDensity4 S
      (∫ X in nativeBundleCapRegion5 S g (Real.exp 1*η/τ^2),
        nativeCapMassSq5 S g δ η τ v X*μ X) ≤
        ε*((∫ X in nativeSignedShell4 S,nativeCapJetSq5 S g Ω₁ Ω₂ v X*μ X)+
          (∫ X in nativeSignedShell4 S,nativeCapMassSq5 S g δ η τ v X*μ X))+
        Cmean*(∫ X in nativeSignedShell4 S,nativeCapMassSq5 S g δ η τ b X*μ X) := by
  obtain ⟨r₁,C,hr₁,hC,hR⟩ := nativeStationaryBoost_uniform_curvature5 D hAs hBs hA hB
  obtain ⟨K₀,hK₀,hNorm⟩ := nativeCapLieEnergy_uniform5 D
  refine ⟨r₁,hr₁,50000*C^2*(Real.exp δ)^2,by positivity,?_⟩
  intro ε hε
  let ε₀ := ε/K₀
  have hε₀ : 0<ε₀ := div_pos hε hK₀
  obtain ⟨η₀,hη₀,hArith⟩ := exists_bundle_cap_scale hΩ hIrr hε₀ (by norm_num : (0:ℝ)<1)
  let η := η₀/Real.exp 1
  have hη : 0<η := div_pos hη₀ (Real.exp_pos _)
  refine ⟨η,hη,?_⟩
  intro T hT
  obtain ⟨τ,hτT,hτ,hfreq⟩:=hArith T hT
  refine ⟨τ,hτT,hτ,?_⟩
  intro P t₀ a N hsmall hrsmall hlam v b μ
  have hRC (X : Vec4) (hx : X∈nativeLimitBand5 S g (-(N:ℝ)) (a+1)) (k : Fin 5) (i : Fin 3→Fin 5) :
      |frameTensor (nativeStationaryBoostFrame5 S g Ω₁ Ω₂ (embed4_5 0 X))
        (nativeRiemannTensor5 (stationaryChartMetric5 Ω₁ Ω₂ g) (embed4_5 0 X)) k i|≤C := by
    have hs := nativeLimitBand_signed5 S g (-(N:ℝ)) (a+1) hx
    have h := hR (embed4_5 0 X) (embedSection_maps S hs.1) (embed4_5_zero _ _)
      (by rw [proj4_embed4_5];exact abs_pos.mpr hs.2)
      (by rw [proj4_embed4_5];exact hrsmall X hx)
    exact h.1 k i
  have hcap (X : Vec4) (hx : X∈nativeBundleCapRegion5 S g (Real.exp 1*η/τ^2))
      (m₁ m₂ : ℤ) (hm : m₁≠0∨m₂≠0) :
      τ^2≤ε₀*((((m₁:ℝ)*Ω₁+(m₂:ℝ)*Ω₂)/calR4 S g X)^2+
        ((m₁:ℝ)^2+(m₂:ℝ)^2)) := by
    have hr : calR4 S g X≠0 := div_ne_zero hx.1.2 (collingFactor4_pos S g X).ne'
    have he : Real.exp 1*η=η₀ := by unfold η;field_simp
    have hh := hfreq m₁ m₂ hm |calR4 S g X| (abs_pos.mpr hr) (by rw [←he];exact hx.2)
    simpa only [one_mul,div_pow,sq_abs] using hh
  have h := nativePreparedIK_cap_integrated5 D P hδ hη hτ t₀ a N hsmall hlam hC hK₀ hε₀ hRC hNorm hcap
  have he : ε₀*K₀=ε := by unfold ε₀;field_simp
  rw [he] at h
  exact h

end TruthMines.Results.FiveDimDegenerateHawkingRigidity
