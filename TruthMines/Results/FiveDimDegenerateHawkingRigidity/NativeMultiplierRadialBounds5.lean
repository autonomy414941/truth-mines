/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.NativeMultiplierDivergence5
public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.NativeMultiplierErrorBounds5

@[expose] public noncomputable section

open Filter Finset Function Matrix Set
open scoped ContDiff BigOperators InnerProductSpace Real Topology
open TruthMines.Core.Geometry.Lorentzian

namespace TruthMines.Results.FiveDimDegenerateHawkingRigidity
open UnadaptedReslicing

lemma nativeZeroTime_slice_vanish_bound4 (S : CompactT2HorizonShell3) {f : Vec4→ℝ}
    (hf : ContDiffOn ℝ ∞ f S.U_shell) (h0 : ∀ q∈S.crossSectionSet3,f q=0) :
    ∃ C≥0,∀ X∈S.U_shell,|S.r_fn X|<S.r₀/2→|f X|≤C*|S.r_fn X| := by
  obtain ⟨C,hC,hb⟩:=nativeZeroTime_horizon_vanish_bound5 S
    (hf.comp contDiff_proj4.contDiffOn fun _ hx=>hx) (fun x hx=>h0 (proj4 x) hx)
  refine ⟨C,hC,fun X hx hr=>?_⟩
  have hs : embed4_5 0 X∈S.subcollarSet5 (S.r₀/2) := by
    change proj4 (embed4_5 0 X)∈S.U_shell∧|S.r_fn (proj4 (embed4_5 0 X))|<_
    rw [proj4_embed4_5]; exact ⟨hx,hr⟩
  simpa only [Function.comp_apply,proj4_embed4_5] using hb (embed4_5 0 X) hs (embed4_5_zero 0 X)

lemma nativeReferenceNormal_compact_bound4 (S : CompactT2HorizonShell3) :
    ∃ C≥1,∀ X∈S.U_shell,|S.r_fn X|<S.r₀/2→∀ i,
      |nativeReferenceNormal4 S i X|≤C :=
  nativeSliceFamily_compact_bound4 S (fun i=>(nativeReferenceNormal_smooth4 S i).continuousOn)

lemma nativeMultiplierRadial_horizon4
    {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}
    (D : FiveDimMeridianOrthogonalHorizonData S g Ω₁ Ω₂)
    (hΩ : Ω₁≠0) (hsub : IsSubcriticalTwistHorizon5 S g Ω₁ Ω₂)
    {A : Vec5→ℝ} {B : Fin 4→Vec5→ℝ}
    (hAs : ContDiffOn ℝ ∞ A S.collarDomain5) (hBs : ∀ i,ContDiffOn ℝ ∞ (B i) S.collarDomain5)
    (hA : ∀ z∈S.collarDomain5,g z 0 0=(calR5 S g z)^2*A z)
    (hB : ∀ i z,z∈S.collarDomain5→bilinForm5 (g z) (horizonNullGen5 z) (boostTangentVec5 S i z)=calR5 S g z*B i z)
    {q : Vec4} (hq : q∈S.crossSectionSet3) :
    nativeMultiplierRadial4 S (nativeReferencePrincipal5 S (nativeNormalizedPrincipal5 S g A B)) q=1 := by
  let H:=nativeReferencePrincipal5 S (nativeNormalizedPrincipal5 S g A B)
  have hc (i : Fin 5) : nativeMultiplierCoefficient4 S H i q=nativeLeadingCoefficient4 S g i q:=
    sub_eq_zero.mp (nativeMultiplierCoefficientError_horizon4 D hΩ hsub hAs hBs hA hB i hq)
  have he : retractSection S q=q := by unfold retractSection; rw [hq.2,zero_smul,sub_zero]
  unfold nativeMultiplierRadial4
  change (∑ j,nativeMultiplierCoefficient4 S H j q*nativeReferenceNormal4 S j q)=1
  simp only [hc]
  rw [Fin.sum_univ_succ,nativeReferenceNormal_zero4,mul_zero,zero_add]
  simp only [nativeLeadingCoefficient_succ4,nativeReferenceNormal_succ4,he,sub_mul,Finset.sum_sub_distrib,mul_assoc,←Finset.mul_sum]
  have hnorm : (∑ i : Fin 4,S.gradR4 q i*S.gradR4 q i)=1 := by
    rw [←show ⟪S.gradR4 q,S.gradR4 q⟫_ℝ=(∑ i : Fin 4,S.gradR4 q i*S.gradR4 q i) from nativeVec4_inner_dot5 _ _]
    exact S.inner_gradR4_self hq.1
  have hk : (∑ i : Fin 4,calibratedDrift4 S g q i*S.gradR4 q i)=0 := by
    rw [←show ⟪calibratedDrift4 S g q,S.gradR4 q⟫_ℝ=(∑ i : Fin 4,calibratedDrift4 S g q i*S.gradR4 q i) from nativeVec4_inner_dot5 _ _,
      real_inner_comm]
    exact stationaryTorusGen4_tangent5 S hq _ _
  rw [hnorm,hk,mul_zero,sub_zero]

lemma nativeMultiplierRadial_near_one4
    {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}
    (D : FiveDimMeridianOrthogonalHorizonData S g Ω₁ Ω₂)
    (hΩ : Ω₁≠0) (hsub : IsSubcriticalTwistHorizon5 S g Ω₁ Ω₂)
    {A : Vec5→ℝ} {B : Fin 4→Vec5→ℝ}
    (hAs : ContDiffOn ℝ ∞ A S.collarDomain5) (hBs : ∀ i,ContDiffOn ℝ ∞ (B i) S.collarDomain5)
    (hA : ∀ z∈S.collarDomain5,g z 0 0=(calR5 S g z)^2*A z)
    (hB : ∀ i z,z∈S.collarDomain5→bilinForm5 (g z) (horizonNullGen5 z) (boostTangentVec5 S i z)=calR5 S g z*B i z) :
    let H:=nativeReferencePrincipal5 S (nativeNormalizedPrincipal5 S g A B)
    ∃ C≥0,∀ X∈S.U_shell,|S.r_fn X|<S.r₀/2→|nativeMultiplierRadial4 S H X-1|≤C*|S.r_fn X| := by
  intro H
  have hH:=nativeReferencePrincipal_smooth5 (nativeNormalizedPrincipal_smooth5 D hAs hBs hA hB)
  exact nativeZeroTime_slice_vanish_bound4 S ((nativeMultiplierRadial_smooth4 hH).sub contDiffOn_const)
    (fun q hq=>sub_eq_zero.mpr (nativeMultiplierRadial_horizon4 D hΩ hsub hAs hBs hA hB hq))

lemma nativeMultiplierRate_deriv4
    {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}
    (D : FiveDimMeridianOrthogonalHorizonData S g Ω₁ Ω₂)
    {H : Sym2Field5} {X : Vec4} (hx : X∈nativeSignedShell4 S) (δ η τ : ℝ) :
    let W:=nativeBundleMultiplierBase4 (nativeReferenceBase4 S g Ω₁ Ω₂) (nativeMultiplierCoefficient4 S H)
    fderiv ℝ (nativeCappedRate4 S g δ η τ) X (W X)=
      (-δ*capSlope5 (nativeCalibratedLog4 S g X-capLogRadius5 η τ)*nativeCappedRate4 S g δ η τ X)*
        nativeMultiplierRadial4 S H X := by
  intro W
  unfold W nativeBundleMultiplierBase4 nativeMultiplierRadial4
  rw [map_sum]
  simp only [map_smul,smul_eq_mul,nativeCappedRate_deriv4 D hx,Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _=>by ring

lemma nativeMultiplierConjugation_deriv4
    {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}
    (D : FiveDimMeridianOrthogonalHorizonData S g Ω₁ Ω₂)
    {H : Sym2Field5} {X : Vec4} (hx : X∈nativeSignedShell4 S) (δ η τ t₀ : ℝ) :
    let W:=nativeBundleMultiplierBase4 (nativeReferenceBase4 S g Ω₁ Ω₂) (nativeMultiplierCoefficient4 S H)
    fderiv ℝ (nativeCappedConjugation4 S g δ η τ t₀) X (W X)=
      nativeCappedConjugation4 S g δ η τ t₀ X*nativeCappedRate4 S g δ η τ X*
        nativeMultiplierRadial4 S H X := by
  intro W
  unfold W nativeBundleMultiplierBase4 nativeMultiplierRadial4
  rw [map_sum]
  simp only [map_smul,smul_eq_mul,nativeCappedConjugation_deriv4 D hx,Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _=>by ring

end TruthMines.Results.FiveDimDegenerateHawkingRigidity

