/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.NativePreparedIKWeights5

@[expose] public noncomputable section

open Filter Finset Function Set
open scoped ContDiff BigOperators InnerProductSpace Real Topology
open TruthMines.Core.Geometry.Lorentzian

namespace TruthMines.Results.FiveDimDegenerateHawkingRigidity
open UnadaptedReslicing

variable {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}

def nativeReferenceWavePlain4 {n : ℕ} (S : CompactT2HorizonShell3) (g : Sym2Field5)
    (a b : ℝ) (H : Sym2Field5) (u : Vec4→NativeTensorFibre5 n) (X : Vec4) : NativeTensorFibre5 n :=
  nativeBundleDivergence4 (nativeLogDensity4 S) (nativeReferenceBase4 S g a b)
    (nativeReferenceSpin4 S g a b) (nativeReferenceSliceFlux5 S g a b H u) X

def nativeReferenceMultiplierDeriv4 {n : ℕ} (S : CompactT2HorizonShell3) (g : Sym2Field5)
    (a b : ℝ) (H : Sym2Field5) (u : Vec4→NativeTensorFibre5 n) (X : Vec4) : NativeTensorFibre5 n :=
  nativeBundleDirectional4 (nativeBundleMultiplierBase4 (nativeReferenceBase4 S g a b) (nativeMultiplierCoefficient4 S H))
    (nativeBundleMultiplierSpin4 (nativeReferenceSpin4 S g a b) (nativeMultiplierCoefficient4 S H)) u X

def nativeReferenceMultiplierDiv4 (S : CompactT2HorizonShell3) (g : Sym2Field5)
    (a b : ℝ) (H : Sym2Field5) (X : Vec4) : ℝ :=
  nativeWeightedVectorDivergence4 (nativeLogDensity4 S)
    (nativeBundleMultiplierBase4 (nativeReferenceBase4 S g a b) (nativeMultiplierCoefficient4 S H)) X

lemma nativePreparedWeightedWave_eq4
    (D : FiveDimMeridianOrthogonalHorizonData S g Ω₁ Ω₂)
    (P : NativePreparedIK5 S g Ω₁ Ω₂)
    {A : Vec5→ℝ} {B : Fin 4→Vec5→ℝ}
    (hAs : ContDiffOn ℝ ∞ A S.collarDomain5) (hBs : ∀ i,ContDiffOn ℝ ∞ (B i) S.collarDomain5)
    (hA : ∀ z∈S.collarDomain5,g z 0 0=(calR5 S g z)^2*A z)
    (hB : ∀ i z,z∈S.collarDomain5→bilinForm5 (g z) (horizonNullGen5 z) (boostTangentVec5 S i z)=calR5 S g z*B i z)
    (δ η τ t₀ a : ℝ) (N : ℕ) {X : Vec4} (hx : X∈nativeSignedShell4 S) :
    let H:=nativeReferencePrincipal5 S (nativeNormalizedPrincipal5 S g A B)
    let p:=nativeCappedAmplitude4 S g δ η τ t₀ X
    let χ:=nativeLimitCutoff4 S g a N X
    let χ₁:=nativeLimitCutoffRate4 S g a N X
    let χ₂:=nativeLimitCutoffRateDerivative4 S g a N X
    let u:=nativePreparedWFrame4 P
    let v:=nativePreparedWeightedW4 P δ η τ t₀ a N
    let w:=nativeReferenceMultiplierDeriv4 S g Ω₁ Ω₂ H u X
    let h:=nativeMultiplierRadial4 S H X
    let j:=nativeReferenceMultiplierDiv4 S g Ω₁ Ω₂ H X
    nativeCappedReferenceOperator4 S g Ω₁ Ω₂ H δ η τ v X=
      (p*χ) • nativePreparedWave4 P A B X+(2*p*χ₁) • w+(p*(χ₂*h+χ₁*j)) • u X := by
  intro H p χ χ₁ χ₂ u v w h j
  let U:=nativeSignedShell4 S
  let M:=fun X i j=>H (embed4_5 0 X) i j
  let V:=nativeReferenceBase4 S g Ω₁ Ω₂
  let J:=nativeReferenceSpin4 (n:=3) S g Ω₁ Ω₂
  let n:=nativeReferenceNormal4 S
  let μ:=nativeLogDensity4 S
  let Aφ:=nativeCappedAmplitude4 S g δ η τ t₀
  let pφ:=nativeCappedConjugation4 S g δ η τ t₀
  let χf:=nativeLimitCutoff4 S g a N
  let dχ:=nativeLimitCutoffRate4 S g a N
  let l:=nativeCappedRate4 S g δ η τ
  let r:=nativeCappedRateDerivative4 S g δ η τ X
  have hU:=nativeSignedShell_open4 S
  have hH:=nativeReferencePrincipal_smooth5 (nativeNormalizedPrincipal_smooth5 D hAs hBs hA hB)
  have hM (i j : Fin 5):ContDiffOn ℝ ∞ (fun Y=>M Y i j) U:=
    ((hH i j).comp embedSection_smooth.contDiffOn (embedSection_maps S)).mono fun _ h=>h.1
  have hV (i : Fin 5):ContDiffOn ℝ ∞ (V i) U:=nativeReferenceBase_smooth4 D i
  have hJ (i : Fin 5):ContDiffOn ℝ ∞ (J i) U:=nativeReferenceSpin_smooth4 D i
  have hn (i : Fin 5):ContDiffOn ℝ ∞ (n i) U:=(nativeReferenceNormal_smooth4 S i).mono fun _ h=>h.1
  have hμ:=nativeLogDensity_smooth4 S
  have hu:=nativePreparedWFrame_smooth4 D P
  have hv:=nativePreparedWeightedW_smoothOn4 D P δ η τ t₀ a N
  have hz (i : Fin 5):ContDiffOn ℝ ∞ (nativeBundleDirectional4 (V i) (J i) u) U:=
    nativeBundleDirectional_smooth4 hU (hV i) (hJ i) hu
  have hzv (i : Fin 5):ContDiffOn ℝ 1 (nativeBundleDirectional4 (V i) (J i) v) U:=
    nativeBundleDirectional_contDiff_one4 hU ((hV i).of_le (by simp)) ((hJ i).of_le (by simp)) hv
  have hχ:=nativeLimitCutoff_smoothOn4 D a N
  have hdχ:=nativeLimitCutoffRate_smoothOn4 D a N
  have hsym (i j : Fin 5):M X i j=M X j i :=
    (congrFun (congrFun (nativeReferencePrincipal_symm5 (nativeNormalizedPrincipal_symm5 D A B (embedSection_maps S hx.1))) i) j).symm
  have diffInf {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : Vec4→E} (hf : ContDiffOn ℝ ∞ f U)
      {Y : Vec4} (hy : Y∈U):DifferentiableAt ℝ f Y:=(hf.contDiffAt (hU.mem_nhds hy)).differentiableAt (by simp)
  have diff1 {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : Vec4→E} (hf : ContDiffOn ℝ 1 f U)
      {Y : Vec4} (hy : Y∈U):DifferentiableAt ℝ f Y:=(hf.contDiffAt (hU.mem_nhds hy)).differentiableAt (by norm_num)
  have diff2 {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : Vec4→E} (hf : ContDiffOn ℝ 2 f U)
      {Y : Vec4} (hy : Y∈U):DifferentiableAt ℝ f Y:=(hf.contDiffAt (hU.mem_nhds hy)).differentiableAt (by norm_num)
  have hcut := nativeBundleWave_radialCutoff4 (μ:=μ) (χ:=χf) (dχ:=dχ) (M:=M) (V:=V) (A:=J) (n:=n) (u:=u)
    hU hx (diffInf hμ hx) (diffInf hdχ hx) (fun i j=>diffInf (hM i j) hx)
    (fun i=>diffInf (hn i) hx) (fun i=>diffInf (hV i) hx) hsym
    (fun _ h=>diffInf hu h) (fun i=>diffInf (hz i) hx) (fun _ h=>diffInf hχ h)
    (fun _ h i=>nativeLimitCutoff4_reference_deriv5 D a N h i)
    (nativeLogDensity_pos4 S hx).ne' χ₂ (nativeLimitCutoffRate_deriv4 D a N hx)
  have hconj := nativeBundleWave_conjugation4 (μ:=μ) (p:=pφ) (lam:=l) (M:=M) (V:=V) (A:=J) (n:=n) (u:=v)
    hU hx (diffInf hμ hx) (diff1 (nativeCappedRate_contDiff_one4 D δ η τ) hx)
    (fun i j=>diffInf (hM i j) hx) (fun i=>diffInf (hn i) hx) (fun i=>diffInf (hV i) hx) hsym
    (fun _ h=>diff2 hv h) (fun i=>diff1 (hzv i) hx)
    (fun _ h i=>nativeCappedConjugation_deriv4 D h δ η τ t₀ i)
    (fun _ h=>diff2 (nativeCappedConjugation_contDiff_two4 D δ η τ t₀) h)
    (nativeLogDensity_pos4 S hx).ne' r (nativeCappedRate_deriv4 D hx δ η τ)
  change nativeReferenceWavePlain4 S g Ω₁ Ω₂ H (fun Y=>χf Y • u Y) X=
      χ • nativePreparedWave4 P A B X+(2*χ₁) • w+(χ₂*h+χ₁*j) • u X at hcut
  change nativeReferenceWavePlain4 S g Ω₁ Ω₂ H (fun Y=>pφ Y • v Y) X=
      pφ X • nativeCappedReferenceOperator4 S g Ω₁ Ω₂ H δ η τ v X at hconj
  have he : (fun Y=>pφ Y • v Y)=fun Y=>χf Y • u Y := by
    funext Y
    change pφ Y • ((Aφ Y*χf Y) • u Y)=_
    rw [smul_smul,←mul_assoc,mul_comm (pφ Y) (Aφ Y),
      nativeCappedAmplitude_mul_conjugation4 S g δ η τ t₀ Y,one_mul]
  rw [he,hcut] at hconj
  have hh := congrArg (fun y : NativeTensorFibre5 3=>p • y) hconj
  rw [smul_smul,show p*pφ X=1 from nativeCappedAmplitude_mul_conjugation4 S g δ η τ t₀ X,one_smul,
    smul_add,smul_add,smul_smul,smul_smul,smul_smul] at hh
  rw [←hh]
  module

end TruthMines.Results.FiveDimDegenerateHawkingRigidity

