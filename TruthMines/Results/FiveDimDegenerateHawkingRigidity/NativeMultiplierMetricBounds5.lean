/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.NativeMultiplierRadialBounds5

@[expose] public noncomputable section

open Filter Finset Function Matrix Set
open scoped ContDiff BigOperators InnerProductSpace Real Topology
open TruthMines.Core.Geometry.Lorentzian

namespace TruthMines.Results.FiveDimDegenerateHawkingRigidity
open UnadaptedReslicing

def nativeMultiplierMetricError4 (S : CompactT2HorizonShell3) (g : Sym2Field5) (Ω₁ Ω₂ : ℝ)
    (H : Sym2Field5) (X : Vec4) (i j : Fin 5) : ℝ :=
  let a:=-collingCalibratedTorusTwist5 S g 0 0
  let b:=-collingCalibratedTorusTwist5 S g 0 1
  fderiv ℝ (fun y=>H (embed4_5 0 y) i j) X (nativeEulerRadial4 S X)-
    (nativeMultiplierCoefficient4 S H 0 X*(calR4 S g X)⁻¹)*
       nativeLieContravariantMatrix5 (nativeTorusVector5 Ω₁ Ω₂) H (embed4_5 0 X) i j-
    (collingPosConst5 S g)⁻¹*nativeLieContravariantMatrix5 (nativeTorusVector5 a b) H (embed4_5 0 X) i j+
    ∑ l : Fin 4,nativeMultiplierCoefficientError4 S g H l.succ X*
      fderiv ℝ (fun y=>H (embed4_5 0 y) i j) X (nativeReferenceSpatialDirection4 S g (basisVec4 l) X)

def nativeMultiplierTimeError4 (S : CompactT2HorizonShell3) (g : Sym2Field5) (Ω₁ Ω₂ : ℝ)
    (H : Sym2Field5) (X : Vec4) (i : Fin 5) : ℝ :=
  -(calR4 S g X)⁻¹*(nativeLieContravariantMatrix5 (nativeTorusVector5 Ω₁ Ω₂) H (embed4_5 0 X) *ᵥ
    (fun j=>nativeReferenceNormal4 S j X)) i

lemma nativeMultiplierMetric_rotation4
    {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}
    (D : FiveDimMeridianOrthogonalHorizonData S g Ω₁ Ω₂)
    {H : Sym2Field5} (hH : ∀ i j,ContDiffOn ℝ ∞ (fun z=>H z i j) S.collarDomain5)
    {X : Vec4} (hx : X∈nativeSignedShell4 S) (i j : Fin 5) :
    let W:=nativeBundleMultiplierBase4 (nativeReferenceBase4 S g Ω₁ Ω₂) (nativeMultiplierCoefficient4 S H)
    let M:=H (embed4_5 0 X)
    let J:=nativeRotationGenerator5 Ω₁ Ω₂
    let K:=nativeRotationGenerator5 (-collingCalibratedTorusTwist5 S g 0 0) (-collingCalibratedTorusTwist5 S g 0 1)
    fderiv ℝ (fun y=>H (embed4_5 0 y) i j) X (W X)=
      -(nativeMultiplierCoefficient4 S H 0 X*(calR4 S g X)⁻¹)*(J*M-M*J) i j-
      (collingPosConst5 S g)⁻¹*(K*M-M*K) i j+nativeMultiplierMetricError4 S g Ω₁ Ω₂ H X i j :=
  nativeMultiplierMetric_derivative4 D hH hx i j

theorem nativeMultiplierMetricErrors_small4
    {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}
    (D : FiveDimMeridianOrthogonalHorizonData S g Ω₁ Ω₂)
    (hΩ : Ω₁≠0) (hsub : IsSubcriticalTwistHorizon5 S g Ω₁ Ω₂)
    {A : Vec5→ℝ} {B : Fin 4→Vec5→ℝ}
    (hAs : ContDiffOn ℝ ∞ A S.collarDomain5) (hBs : ∀ i,ContDiffOn ℝ ∞ (B i) S.collarDomain5)
    (hA : ∀ z∈S.collarDomain5,g z 0 0=(calR5 S g z)^2*A z)
    (hB : ∀ i z,z∈S.collarDomain5→bilinForm5 (g z) (horizonNullGen5 z) (boostTangentVec5 S i z)=calR5 S g z*B i z) :
    let H:=nativeReferencePrincipal5 S (nativeNormalizedPrincipal5 S g A B)
    ∃ C≥0,∀ X∈nativeSignedShell4 S,|S.r_fn X|<S.r₀/2→∀ i j,
      |nativeMultiplierMetricError4 S g Ω₁ Ω₂ H X i j|≤C*|S.r_fn X| ∧
      |nativeMultiplierTimeError4 S g Ω₁ Ω₂ H X i|≤C*|S.r_fn X| := by
  intro H
  let a:=-collingCalibratedTorusTwist5 S g 0 0
  let b:=-collingCalibratedTorusTwist5 S g 0 1
  let p:=(collingPosConst5 S g)⁻¹
  let f:=fun ij : Fin 5×Fin 5=>fun X=>H (embed4_5 0 X) ij.1 ij.2
  have hH:=nativeReferencePrincipal_smooth5 (nativeNormalizedPrincipal_smooth5 D hAs hBs hA hB)
  have hf (ij : Fin 5×Fin 5) : ContDiffOn ℝ ∞ (f ij) S.U_shell :=
    (hH ij.1 ij.2).comp embedSection_smooth.contDiffOn (embedSection_maps S)
  obtain ⟨K₁,hK₁,h1⟩:=nativeSliceFamily_radial_small4 S hf
  obtain ⟨K₂,hK₂,h2⟩:=nativeSliceSpatialDerivative_bound4 D hf
  obtain ⟨K₃,hK₃,h3⟩:=nativeMultiplierCoefficientError_small4 D hΩ hsub hAs hBs hA hB
  obtain ⟨K₄,hK₄,h4⟩:=nativeReferencePrincipal_torusLie_small5 D hAs hBs hA hB a b 2
  obtain ⟨K₅,hK₅,h5⟩:=nativeZeroTime_slice_compact_bound4 S (contDiffOn_collingFactor4 D).continuousOn
  obtain ⟨K₆,hK₆,h6⟩:=nativeZeroTime_slice_compact_bound4 S (nativeMultiplierCoefficient_smooth4 hH 0).continuousOn
  obtain ⟨K₇,hK₇,h7⟩:=nativeReferenceNormal_compact_bound4 S
  let K:=K₁+K₆*K₅*K₄+|p| *K₄+4*K₂*K₃+5*K₇*K₅*K₄
  have hK : 0≤K:=by unfold K; positivity
  refine ⟨K,hK,fun X hx hr i j=>?_⟩
  let R:=|S.r_fn X|
  let L:=nativeLieContravariantMatrix5 (nativeTorusVector5 Ω₁ Ω₂) H (embed4_5 0 X)
  let Lk:=nativeLieContravariantMatrix5 (nativeTorusVector5 a b) H (embed4_5 0 X)
  let E:=nativeMultiplierCoefficientError4 S g H
  let c:=nativeMultiplierCoefficient4 S H
  have hρ (i j : Fin 5) :
      |(calR4 S g X)⁻¹*L i j|≤K₅*K₄*R :=
    nativeInverseRadius_small4 hx (h4 X hx.1 hr i j).2 ((le_abs_self _).trans (h5 X hx.1 hr))
  have hprod : |(c 0 X*(calR4 S g X)⁻¹)*L i j|≤K₆*K₅*K₄*R := by
    rw [mul_assoc]
    simpa only [mul_assoc] using nativeAbs_mul_small hK₆ (h6 X hx.1 hr) (hρ i j)
  have hk : |p*Lk i j|≤|p| *K₄*R :=
    nativeAbs_mul_small (abs_nonneg _) le_rfl (h4 X hx.1 hr i j).1
  have hsp : |∑ l : Fin 4,E l.succ X*fderiv ℝ (f (i,j)) X (nativeReferenceSpatialDirection4 S g (basisVec4 l) X)|≤4*K₂*K₃*R := by
    have he:=nativeAbs_sum_small (ι:=Fin 4) (C:=K₂*K₃) (r:=R)
      (x:=fun l=>E l.succ X*fderiv ℝ (f (i,j)) X (nativeReferenceSpatialDirection4 S g (basisVec4 l) X))
      (fun l=>by rw [mul_comm]; exact nativeAbs_mul_small (by linarith : 0≤K₂) (h2 X hx.1 hr (i,j) l) (h3 X hx.1 hr l.succ l).1)
    simpa only [Fintype.card_fin,Nat.cast_ofNat,mul_assoc] using he
  have htime : |nativeMultiplierTimeError4 S g Ω₁ Ω₂ H X i|≤5*K₇*K₅*K₄*R := by
    unfold nativeMultiplierTimeError4
    simp only [Matrix.mulVec,dotProduct,Finset.mul_sum]
    have he : |∑ j : Fin 5,-(calR4 S g X)⁻¹*(L i j*nativeReferenceNormal4 S j X)|≤5*K₇*K₅*K₄*R := by
      have h:=nativeAbs_sum_small (ι:=Fin 5) (C:=K₇*(K₅*K₄)) (r:=R)
        (x:=fun j=>-(calR4 S g X)⁻¹*(L i j*nativeReferenceNormal4 S j X))
        (fun j=>by rw [←mul_assoc,neg_mul,neg_mul,abs_neg,mul_comm ((calR4 S g X)⁻¹*L i j)]
                   exact nativeAbs_mul_small (by linarith : 0≤K₇) (h7 X hx.1 hr j) (hρ i j))
      simpa only [Fintype.card_fin,Nat.cast_ofNat,mul_assoc] using h
    exact he
  refine ⟨?_,htime.trans (mul_le_mul_of_nonneg_right (by unfold K; linarith [mul_nonneg hK₆ (mul_nonneg hK₅ hK₄),mul_nonneg (abs_nonneg p) hK₄,mul_nonneg (by linarith : 0≤K₂) hK₃]) (abs_nonneg _))⟩
  change |fderiv ℝ (f (i,j)) X (nativeEulerRadial4 S X)-(c 0 X*(calR4 S g X)⁻¹)*L i j-p*Lk i j+
    ∑ l : Fin 4,E l.succ X*fderiv ℝ (f (i,j)) X (nativeReferenceSpatialDirection4 S g (basisVec4 l) X)|≤K*R
  apply (abs_add_le _ _).trans
  have hrad : |fderiv ℝ (f (i,j)) X (nativeEulerRadial4 S X)|≤K₁*R := h1 X hx.1 hr (i,j)
  have hsub1 := nativeAbs_sub_le (fderiv ℝ (f (i,j)) X (nativeEulerRadial4 S X)) ((c 0 X*(calR4 S g X)⁻¹)*L i j)
  have hsub2 := nativeAbs_sub_le (fderiv ℝ (f (i,j)) X (nativeEulerRadial4 S X)-(c 0 X*(calR4 S g X)⁻¹)*L i j) (p*Lk i j)
  unfold K
  nlinarith only [hrad,hprod,hk,hsp,hsub1,hsub2,mul_nonneg (by positivity : 0≤5*K₇*K₅*K₄) (abs_nonneg (S.r_fn X))]

end TruthMines.Results.FiveDimDegenerateHawkingRigidity

