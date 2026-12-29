/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.NativeMultiplierMetricBounds5

@[expose] public noncomputable section

open Filter Finset Function Matrix Set
open scoped ContDiff BigOperators InnerProductSpace Real Topology
open TruthMines.Core.Geometry.Lorentzian

namespace TruthMines.Results.FiveDimDegenerateHawkingRigidity
open UnadaptedReslicing

theorem nativeMultiplierDivergence_small4
    {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}
    (D : FiveDimMeridianOrthogonalHorizonData S g Ω₁ Ω₂)
    (hΩ : Ω₁≠0) (hsub : IsSubcriticalTwistHorizon5 S g Ω₁ Ω₂)
    {A : Vec5→ℝ} {B : Fin 4→Vec5→ℝ}
    (hAs : ContDiffOn ℝ ∞ A S.collarDomain5) (hBs : ∀ i,ContDiffOn ℝ ∞ (B i) S.collarDomain5)
    (hA : ∀ z∈S.collarDomain5,g z 0 0=(calR5 S g z)^2*A z)
    (hB : ∀ i z,z∈S.collarDomain5→bilinForm5 (g z) (horizonNullGen5 z) (boostTangentVec5 S i z)=calR5 S g z*B i z) :
    let H:=nativeReferencePrincipal5 S (nativeNormalizedPrincipal5 S g A B)
    let W:=nativeBundleMultiplierBase4 (nativeReferenceBase4 S g Ω₁ Ω₂) (nativeMultiplierCoefficient4 S H)
    ∃ C≥0,∀ X∈nativeSignedShell4 S,|S.r_fn X|<S.r₀/2→
      |nativeWeightedVectorDivergence4 (nativeLogDensity4 S) W X|≤C*|S.r_fn X| := by
  intro H W
  let E:=nativeMultiplierCoefficientError4 S g H
  let V:=nativeReferenceBase4 S g Ω₁ Ω₂
  let μ:=nativeLogDensity4 S
  have hH:=nativeReferencePrincipal_smooth5 (nativeNormalizedPrincipal_smooth5 D hAs hBs hA hB)
  obtain ⟨K₁,hK₁,h1⟩:=nativeMultiplierMetricErrors_small4 D hΩ hsub hAs hBs hA hB
  obtain ⟨K₂,hK₂,h2⟩:=nativeMultiplierCoefficientError_small4 D hΩ hsub hAs hBs hA hB
  obtain ⟨K₃,hK₃,h3⟩:=nativeReferenceSpatial_divergence_bound4 D
  refine ⟨K₁+4*(K₂+K₃*K₂),by positivity,fun X hx hr=>?_⟩
  have he : nativeWeightedVectorDivergence4 μ W X=
      nativeMultiplierTimeError4 S g Ω₁ Ω₂ H X 0+
        ∑ j : Fin 4,(fderiv ℝ (E j.succ) X (V j.succ X)+E j.succ X*nativeWeightedVectorDivergence4 μ (V j.succ) X) :=
    nativeMultiplier_divergence4 D hH hx
  rw [he]
  have hterm (j : Fin 4) : |fderiv ℝ (E j.succ) X (V j.succ X)+E j.succ X*nativeWeightedVectorDivergence4 μ (V j.succ) X|≤
      (K₂+K₃*K₂)*|S.r_fn X| := by
    apply (abs_add_le _ _).trans
    have hder:= (h2 X hx.1 hr j.succ j).2
    have hprod : |E j.succ X*nativeWeightedVectorDivergence4 μ (V j.succ) X|≤K₃*K₂*|S.r_fn X| := by
      rw [mul_comm,show V j.succ=nativeReferenceSpatialDirection4 S g (basisVec4 j) from nativeReferenceBase_succ4 S g Ω₁ Ω₂ j]
      exact nativeAbs_mul_small hK₃ (h3 X hx hr j) (h2 X hx.1 hr j.succ j).1
    rw [show V j.succ=nativeReferenceSpatialDirection4 S g (basisVec4 j) from nativeReferenceBase_succ4 S g Ω₁ Ω₂ j] at hprod ⊢
    change |fderiv ℝ (E j.succ) X (nativeReferenceSpatialDirection4 S g (basisVec4 j) X)|≤_ at hder
    nlinarith only [hder,hprod]
  have hsum:=nativeAbs_sum_small (ι:=Fin 4) hterm
  have ht := (h1 X hx hr 0 0).2
  change |nativeMultiplierTimeError4 S g Ω₁ Ω₂ H X 0|≤_ at ht
  exact (abs_add_le _ _).trans (by norm_num at hsum; nlinarith only [hsum,ht])

theorem nativeMultiplierRadial_derivative_small4
    {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}
    (D : FiveDimMeridianOrthogonalHorizonData S g Ω₁ Ω₂)
    (hΩ : Ω₁≠0) (hsub : IsSubcriticalTwistHorizon5 S g Ω₁ Ω₂)
    {A : Vec5→ℝ} {B : Fin 4→Vec5→ℝ}
    (hAs : ContDiffOn ℝ ∞ A S.collarDomain5) (hBs : ∀ i,ContDiffOn ℝ ∞ (B i) S.collarDomain5)
    (hA : ∀ z∈S.collarDomain5,g z 0 0=(calR5 S g z)^2*A z)
    (hB : ∀ i z,z∈S.collarDomain5→bilinForm5 (g z) (horizonNullGen5 z) (boostTangentVec5 S i z)=calR5 S g z*B i z) :
    let H:=nativeReferencePrincipal5 S (nativeNormalizedPrincipal5 S g A B)
    let W:=nativeBundleMultiplierBase4 (nativeReferenceBase4 S g Ω₁ Ω₂) (nativeMultiplierCoefficient4 S H)
    ∃ C≥0,∀ X∈nativeSignedShell4 S,|S.r_fn X|<S.r₀/2→
      |fderiv ℝ (nativeMultiplierRadial4 S H) X (W X)|≤C*|S.r_fn X| := by
  intro H W
  let a:=-collingCalibratedTorusTwist5 S g 0 0
  let b:=-collingCalibratedTorusTwist5 S g 0 1
  let p:=(collingPosConst5 S g)⁻¹
  let c:=nativeMultiplierCoefficient4 S H
  let E:=nativeMultiplierCoefficientError4 S g H
  let f:=nativeMultiplierRadial4 S H
  have hH:=nativeReferencePrincipal_smooth5 (nativeNormalizedPrincipal_smooth5 D hAs hBs hA hB)
  have hf:=nativeMultiplierRadial_smooth4 hH
  obtain ⟨K₁,hK₁,h1⟩:=nativeSliceRadialDerivative_small4 S hf
  obtain ⟨K₂,hK₂,h2⟩:=nativeSliceSpatialDerivative_bound4 (ι:=Unit) D (f:=fun _=>f) (fun _=>hf)
  obtain ⟨K₃,hK₃,h3⟩:=nativeMultiplierCoefficientError_small4 D hΩ hsub hAs hBs hA hB
  obtain ⟨K₄,hK₄,h4⟩:=nativeReferencePrincipal_torusLie_small5 D hAs hBs hA hB a b 2
  obtain ⟨K₅,hK₅,h5⟩:=nativeMultiplierMetricErrors_small4 D hΩ hsub hAs hBs hA hB
  obtain ⟨K₆,hK₆,h6⟩:=nativeZeroTime_slice_compact_bound4 S (nativeMultiplierCoefficient_smooth4 hH 0).continuousOn
  obtain ⟨K₇,hK₇,h7⟩:=nativeReferenceNormal_compact_bound4 S
  let K:=K₁+5*K₆*K₇*K₅+25*|p| *K₇^2*K₄+4*K₂*K₃
  refine ⟨K,by unfold K; positivity,fun X hx hr=>?_⟩
  let R:=|S.r_fn X|
  let n:=fun i=>nativeReferenceNormal4 S i X
  let L:=nativeLieContravariantMatrix5 (nativeTorusVector5 Ω₁ Ω₂) H (embed4_5 0 X)
  let Lk:=nativeLieContravariantMatrix5 (nativeTorusVector5 a b) H (embed4_5 0 X)
  have hsp : |∑ l : Fin 4,E l.succ X*fderiv ℝ f X (nativeReferenceSpatialDirection4 S g (basisVec4 l) X)|≤4*K₂*K₃*R := by
    have h:=nativeAbs_sum_small (ι:=Fin 4) (C:=K₂*K₃) (r:=R)
      (x:=fun l=>E l.succ X*fderiv ℝ f X (nativeReferenceSpatialDirection4 S g (basisVec4 l) X))
      (fun l=>by rw [mul_comm]; exact nativeAbs_mul_small (by linarith : 0≤K₂) (h2 X hx.1 hr () l) (h3 X hx.1 hr l.succ l).1)
    simpa only [Fintype.card_fin,Nat.cast_ofNat,mul_assoc] using h
  have ht : |-(c 0 X*(calR4 S g X)⁻¹)*fderiv ℝ f X (stationaryTorusGen4 Ω₁ Ω₂ X)|≤5*K₆*K₇*K₅*R := by
    rw [show fderiv ℝ f X (stationaryTorusGen4 Ω₁ Ω₂ X)=∑ j : Fin 5,(L *ᵥ n) j*n j from
      nativeMultiplierRadial_torus_deriv4 hH Ω₁ Ω₂ hx.1]
    rw [Finset.mul_sum]
    have he (j : Fin 5) : |-(c 0 X*(calR4 S g X)⁻¹)*((L *ᵥ n) j*n j)|≤(K₆*K₇*K₅)*R := by
      have he' : -(c 0 X*(calR4 S g X)⁻¹)*((L *ᵥ n) j*n j)=
          (c 0 X*n j)*nativeMultiplierTimeError4 S g Ω₁ Ω₂ H X j := by unfold nativeMultiplierTimeError4 L n; ring
      rw [he']
      have hp : |c 0 X*n j|≤K₆*K₇ := by rw [abs_mul]; exact mul_le_mul (h6 X hx.1 hr) (h7 X hx.1 hr j) (abs_nonneg _) hK₆
      exact nativeAbs_mul_small (mul_nonneg hK₆ (by linarith)) hp (h5 X hx hr j j).2
    simpa only [Fintype.card_fin,Nat.cast_ofNat,mul_assoc] using nativeAbs_sum_small (ι:=Fin 5) he
  have hk : |p*fderiv ℝ f X (calibratedDrift4 S g X)|≤25*|p| *K₇^2*K₄*R := by
    rw [show fderiv ℝ f X (calibratedDrift4 S g X)=∑ j : Fin 5,(Lk *ᵥ n) j*n j from
      nativeMultiplierRadial_torus_deriv4 hH a b hx.1]
    have hmul (j : Fin 5) : |(Lk *ᵥ n) j|≤5*K₇*K₄*R := by
      unfold Matrix.mulVec dotProduct
      have h:=nativeAbs_sum_small (ι:=Fin 5) (C:=K₇*K₄) (r:=R)
        (x:=fun i=>Lk j i*n i) (fun i=>by rw [mul_comm]; exact nativeAbs_mul_small (by linarith : 0≤K₇) (h7 X hx.1 hr i) (h4 X hx.1 hr j i).1)
      simpa only [Fintype.card_fin,Nat.cast_ofNat,mul_assoc] using h
    have hsum : |∑ j : Fin 5,(Lk *ᵥ n) j*n j|≤25*K₇^2*K₄*R := by
      have h:=nativeAbs_sum_small (ι:=Fin 5) (C:=K₇*(5*K₇*K₄)) (r:=R)
        (x:=fun j=>(Lk *ᵥ n) j*n j) (fun j=>by rw [mul_comm]; exact nativeAbs_mul_small (by linarith : 0≤K₇) (h7 X hx.1 hr j) (hmul j))
      norm_num at h
      exact h.trans (by ring_nf; rfl)
    have h:=nativeAbs_mul_small (abs_nonneg p) (le_refl |p|) hsum
    exact h.trans (by ring_nf; rfl)
  rw [show W X=nativeEulerRadial4 S X+c 0 X • nativeReferenceBase4 S g Ω₁ Ω₂ 0 X-
      p • calibratedDrift4 S g X+∑ j : Fin 4,E j.succ X • nativeReferenceBase4 S g Ω₁ Ω₂ j.succ X from
    nativeMultiplierBase_decompose4 D H hx.1]
  simp only [map_add,map_sub,map_smul,map_sum,smul_eq_mul,nativeReferenceBase_zero4,nativeReferenceBase_succ4]
  rw [show c 0 X*(-(calR4 S g X)⁻¹*fderiv ℝ f X (stationaryTorusGen4 Ω₁ Ω₂ X))=-(c 0 X*(calR4 S g X)⁻¹)*fderiv ℝ f X (stationaryTorusGen4 Ω₁ Ω₂ X) from by ring]
  change |fderiv ℝ f X (nativeEulerRadial4 S X)+
    -(c 0 X*(calR4 S g X)⁻¹)*fderiv ℝ f X (stationaryTorusGen4 Ω₁ Ω₂ X)-
    p*fderiv ℝ f X (calibratedDrift4 S g X)+
    ∑ l : Fin 4,E l.succ X*fderiv ℝ f X (nativeReferenceSpatialDirection4 S g (basisVec4 l) X)|≤K*R
  apply (abs_add_le _ _).trans
  have hrad : |fderiv ℝ f X (nativeEulerRadial4 S X)|≤K₁*R := h1 X hx.1 hr
  have hsub1:=abs_add_le (fderiv ℝ f X (nativeEulerRadial4 S X))
    (-(c 0 X*(calR4 S g X)⁻¹)*fderiv ℝ f X (stationaryTorusGen4 Ω₁ Ω₂ X))
  have hsub2:=nativeAbs_sub_le (fderiv ℝ f X (nativeEulerRadial4 S X)+
    -(c 0 X*(calR4 S g X)⁻¹)*fderiv ℝ f X (stationaryTorusGen4 Ω₁ Ω₂ X)) (p*fderiv ℝ f X (calibratedDrift4 S g X))
  unfold K
  nlinarith only [hrad,ht,hk,hsp,hsub1,hsub2]

end TruthMines.Results.FiveDimDegenerateHawkingRigidity

