/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.NativeMultiplierTimeCommutator5
public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.NativeReferenceCoefficientBounds5

@[expose] public noncomputable section

open Filter Finset Function Matrix Set
open scoped ContDiff BigOperators InnerProductSpace Real Topology
open TruthMines.Core.Geometry.Lorentzian

namespace TruthMines.Results.FiveDimDegenerateHawkingRigidity
open UnadaptedReslicing

def nativeMultiplierCoefficient4 (S : CompactT2HorizonShell3) (H : Sym2Field5) (i : Fin 5) (X : Vec4) : ℝ :=
  ∑ j : Fin 5,H (embed4_5 0 X) i j*nativeReferenceNormal4 S j X

def nativeLeadingCoefficient4 (S : CompactT2HorizonShell3) (g : Sym2Field5) (i : Fin 5) (X : Vec4) : ℝ :=
  embed4_5 (collingPosConst5 S g)⁻¹
    (S.gradR4 (retractSection S X)-(collingPosConst5 S g)⁻¹ • calibratedDrift4 S g (retractSection S X)) i

def nativeMultiplierCoefficientError4 (S : CompactT2HorizonShell3) (g : Sym2Field5)
    (H : Sym2Field5) (i : Fin 5) (X : Vec4) : ℝ :=
  nativeMultiplierCoefficient4 S H i X-nativeLeadingCoefficient4 S g i X

lemma nativeLeadingCoefficient_zero4 (S : CompactT2HorizonShell3) (g : Sym2Field5) (X : Vec4) :
    nativeLeadingCoefficient4 S g 0 X=(collingPosConst5 S g)⁻¹ := rfl

lemma nativeLeadingCoefficient_succ4 (S : CompactT2HorizonShell3) (g : Sym2Field5) (i : Fin 4) (X : Vec4) :
    nativeLeadingCoefficient4 S g i.succ X=
      nativeReferenceNormal4 S i.succ X-(collingPosConst5 S g)⁻¹*(calibratedDrift4 S g (retractSection S X)) i := by
  rw [nativeReferenceNormal_succ4]
  fin_cases i <;> rfl

lemma nativeMultiplierCoefficient_smooth4 {S : CompactT2HorizonShell3} {H : Sym2Field5}
    (hH : ∀ i j,ContDiffOn ℝ ∞ (fun z=>H z i j) S.collarDomain5) (i : Fin 5) :
    ContDiffOn ℝ ∞ (nativeMultiplierCoefficient4 S H i) S.U_shell :=
  ContDiffOn.sum fun j _=>((hH i j).comp embedSection_smooth.contDiffOn (embedSection_maps S)).mul
    (nativeReferenceNormal_smooth4 S j)

lemma nativeLeadingCoefficient_smooth4 (S : CompactT2HorizonShell3) (g : Sym2Field5) (i : Fin 5) :
    ContDiffOn ℝ ∞ (nativeLeadingCoefficient4 S g i) S.U_shell := by
  refine Fin.cases ?_ (fun j=>?_) i
  · exact contDiffOn_const
  · have he : nativeLeadingCoefficient4 S g j.succ=fun X=>
        nativeReferenceNormal4 S j.succ X-(collingPosConst5 S g)⁻¹*(calibratedDrift4 S g (retractSection S X)) j :=
      funext fun X=>nativeLeadingCoefficient_succ4 S g j X
    rw [he]
    exact (nativeReferenceNormal_smooth4 S j.succ).sub (contDiffOn_const.mul
      ((proj4CLM j).contDiff.comp_contDiffOn ((calibratedDrift_smooth5 S g).comp_contDiffOn
        (retractSection_smooth S))))

lemma nativeMultiplierCoefficientError_smooth4 {S : CompactT2HorizonShell3} {g : Sym2Field5} {H : Sym2Field5}
    (hH : ∀ i j,ContDiffOn ℝ ∞ (fun z=>H z i j) S.collarDomain5) (i : Fin 5) :
    ContDiffOn ℝ ∞ (nativeMultiplierCoefficientError4 S g H i) S.U_shell :=
  (nativeMultiplierCoefficient_smooth4 hH i).sub (nativeLeadingCoefficient_smooth4 S g i)

lemma nativeMultiplierCoefficientError_horizon4
    {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}
    (D : FiveDimMeridianOrthogonalHorizonData S g Ω₁ Ω₂)
    (hΩ : Ω₁≠0) (hsub : IsSubcriticalTwistHorizon5 S g Ω₁ Ω₂)
    {A : Vec5→ℝ} {B : Fin 4→Vec5→ℝ}
    (hAs : ContDiffOn ℝ ∞ A S.collarDomain5) (hBs : ∀ i,ContDiffOn ℝ ∞ (B i) S.collarDomain5)
    (hA : ∀ z∈S.collarDomain5,g z 0 0=(calR5 S g z)^2*A z)
    (hB : ∀ i z,z∈S.collarDomain5→bilinForm5 (g z) (horizonNullGen5 z) (boostTangentVec5 S i z)=calR5 S g z*B i z)
    (i : Fin 5) {q : Vec4} (hq : q∈S.crossSectionSet3) :
    nativeMultiplierCoefficientError4 S g (nativeReferencePrincipal5 S (nativeNormalizedPrincipal5 S g A B)) i q=0 := by
  have he : retractSection S q=q := by unfold retractSection; rw [hq.2,zero_smul,sub_zero]
  have h:=nativeHorizonMultiplier_column5 D hΩ hsub hAs hBs hA hB hq
  have hn:=nativeReferenceNormal_vector4 S q
  rw [he] at hn
  unfold nativeMultiplierCoefficientError4 nativeMultiplierCoefficient4 nativeLeadingCoefficient4
  rw [he]
  change (nativeReferencePrincipal5 S (nativeNormalizedPrincipal5 S g A B) (embed4_5 0 q) *ᵥ
    (fun j=>nativeReferenceNormal4 S j q)) i-_=0
  rw [hn,h,sub_self]

/-- The actual multiplier coefficient error and each of its
nonsingular frame directional derivatives vanish to first order.
The compactness bounds are taken on the complete native shell. -/
theorem nativeMultiplierCoefficientError_small4
    {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}
    (D : FiveDimMeridianOrthogonalHorizonData S g Ω₁ Ω₂)
    (hΩ : Ω₁≠0) (hsub : IsSubcriticalTwistHorizon5 S g Ω₁ Ω₂)
    {A : Vec5→ℝ} {B : Fin 4→Vec5→ℝ}
    (hAs : ContDiffOn ℝ ∞ A S.collarDomain5) (hBs : ∀ i,ContDiffOn ℝ ∞ (B i) S.collarDomain5)
    (hA : ∀ z∈S.collarDomain5,g z 0 0=(calR5 S g z)^2*A z)
    (hB : ∀ i z,z∈S.collarDomain5→bilinForm5 (g z) (horizonNullGen5 z) (boostTangentVec5 S i z)=calR5 S g z*B i z) :
    let H:=nativeReferencePrincipal5 S (nativeNormalizedPrincipal5 S g A B)
    let E:=nativeMultiplierCoefficientError4 S g H
    ∃ C≥0,∀ X∈S.U_shell,|S.r_fn X|<S.r₀/2→∀ i j,
      |E i X|≤C*|S.r_fn X|∧|fderiv ℝ (E i) X (nativeReferenceSpatialDirection4 S g (basisVec4 j) X)|≤C*|S.r_fn X| := by
  intro H E
  have hH:=nativeReferencePrincipal_smooth5 (nativeNormalizedPrincipal_smooth5 D hAs hBs hA hB)
  have hE (i : Fin 5) := nativeMultiplierCoefficientError_smooth4 (g:=g) hH i
  have h0 (i : Fin 5) (q : Vec4) (hq : q∈S.crossSectionSet3) : E i q=0 :=
    nativeMultiplierCoefficientError_horizon4 D hΩ hsub hAs hBs hA hB i hq
  have h1(i : Fin 5) : ∃ C≥0,∀ X∈S.U_shell,|S.r_fn X|<S.r₀/2→|E i X|≤C*|S.r_fn X| := by
    obtain ⟨C,hC,hb⟩:=nativeZeroTime_horizon_vanish_bound5 S
      ((hE i).comp contDiff_proj4.contDiffOn fun _ hx=>hx) (fun x hx=>h0 i (proj4 x) hx)
    refine ⟨C,hC,fun X hx hr=>?_⟩
    have hs : embed4_5 0 X∈S.subcollarSet5 (S.r₀/2) := by
      change proj4 (embed4_5 0 X)∈S.U_shell∧|S.r_fn (proj4 (embed4_5 0 X))|<_
      rw [proj4_embed4_5]; exact ⟨hx,hr⟩
    simpa only [Function.comp_apply,proj4_embed4_5] using hb (embed4_5 0 X) hs (embed4_5_zero 0 X)
  have h2(p : Fin 5×Fin 4) := nativeSpatial_vanishing_derivative_bound4 D (hE p.1) (h0 p.1) (basisVec4 p.2)
  choose C₁ hC₁ hb₁ using h1
  choose C₂ hC₂ hb₂ using h2
  let C:= (∑ i,C₁ i)+∑ p,C₂ p
  have hs1:0≤∑ i,C₁ i:=Finset.sum_nonneg fun i _=>hC₁ i
  have hs2:0≤∑ p,C₂ p:=Finset.sum_nonneg fun p _=>hC₂ p
  refine ⟨C,add_nonneg hs1 hs2,fun X hx hr i j=>?_⟩
  have he₁ : C₁ i≤C:= (Finset.single_le_sum (fun k _=>hC₁ k) (Finset.mem_univ i)).trans (by unfold C; linarith)
  have he₂ : C₂ (i,j)≤C:= (Finset.single_le_sum (fun k _=>hC₂ k) (Finset.mem_univ (i,j))).trans (by unfold C; linarith)
  exact ⟨(hb₁ i X hx hr).trans (mul_le_mul_of_nonneg_right he₁ (abs_nonneg _)),
    (hb₂ (i,j) X hx hr).trans (mul_le_mul_of_nonneg_right he₂ (abs_nonneg _))⟩

end TruthMines.Results.FiveDimDegenerateHawkingRigidity
