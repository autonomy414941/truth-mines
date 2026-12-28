/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.NativeActualRellichCoercivity5
public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.NativeCappedRellichLower5
public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.NativeCappedRegularity5
public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.NativeBundleRellichIntegrated5

@[expose] public noncomputable section

open Filter Finset Function Set MeasureTheory
open scoped ContDiff BigOperators InnerProductSpace Real Topology
open TruthMines.Core.Geometry.Lorentzian

namespace TruthMines.Results.FiveDimDegenerateHawkingRigidity
open UnadaptedReslicing

def nativeCappedRateDerivative4 (S : CompactT2HorizonShell3) (g : Sym2Field5) (δ η τ : ℝ) (X : Vec4) : ℝ :=
  -δ*capSlope5 (nativeCalibratedLog4 S g X-capLogRadius5 η τ)*nativeCappedRate4 S g δ η τ X

def nativeCappedReferenceOperator4 {n : ℕ}
    (S : CompactT2HorizonShell3) (g : Sym2Field5) (Ω₁ Ω₂ : ℝ) (H : Sym2Field5)
    (δ η τ : ℝ) (u : Vec4→NativeTensorFibre5 n) (X : Vec4) : NativeTensorFibre5 n :=
  let V:=nativeReferenceBase4 S g Ω₁ Ω₂
  let A:=nativeReferenceSpin4 (n:=n) S g Ω₁ Ω₂
  let c:=nativeMultiplierCoefficient4 S H
  let W:=nativeBundleMultiplierBase4 V c
  let K:=nativeBundleMultiplierSpin4 A c
  let F:=nativeBundleMetricFlux4 (fun y i j=>H (embed4_5 0 y) i j)
    (fun i=>nativeBundleDirectional4 (V i) (A i) u)
  let lam:=nativeCappedRate4 S g δ η τ X
  let h:=nativeMultiplierRadial4 S H X
  let r:=nativeCappedRateDerivative4 S g δ η τ X
  let j:=nativeWeightedVectorDivergence4 (nativeLogDensity4 S) W X
  nativeBundleDivergence4 (nativeLogDensity4 S) V A F X+
    (2*lam) • nativeBundleDirectional4 W K u X+(lam^2*h+r*h+lam*j) • u X

def nativeCappedReferenceInterior4 {n : ℕ}
    (S : CompactT2HorizonShell3) (g : Sym2Field5) (Ω₁ Ω₂ : ℝ) (H : Sym2Field5)
    (b δ η τ : ℝ) (u : Vec4→NativeTensorFibre5 n) (X : Vec4) : ℝ :=
  let V:=nativeReferenceBase4 S g Ω₁ Ω₂
  let A:=nativeReferenceSpin4 (n:=n) S g Ω₁ Ω₂
  let c:=nativeMultiplierCoefficient4 S H
  let W:=nativeBundleMultiplierBase4 V c
  let K:=nativeBundleMultiplierSpin4 A c
  let z:=fun i=>nativeBundleDirectional4 (V i) (A i) u
  let w:=nativeBundleDirectional4 W K u
  let F:=nativeBundleMetricFlux4 (fun y i j=>H (embed4_5 0 y) i j) z
  let lam:=nativeCappedRate4 S g δ η τ
  let h:=nativeMultiplierRadial4 S H
  let r:=nativeCappedRateDerivative4 S g δ η τ
  let j:=nativeWeightedVectorDivergence4 (nativeLogDensity4 S) W X
  nativeBundleRellichInterior4 (u X) (w X) (fun i=>F i X) (fun i=>z i X)
    (fun i=>nativeBundleDirectional4 (V i) (A i) w X-nativeBundleDirectional4 W K (z i) X)
    b (lam X) (h X) (r X) j (fderiv ℝ (fun y=>lam y^2*h y) X (W X))
    (∑ i,∑ k,fderiv ℝ (fun y=>H (embed4_5 0 y) i k) X (W X)*⟪z i X,z k X⟫_ℝ)

lemma nativeCappedRateDerivative_continuousOn4
    {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}
    (D : FiveDimMeridianOrthogonalHorizonData S g Ω₁ Ω₂) (δ η τ : ℝ) :
    ContinuousOn (nativeCappedRateDerivative4 S g δ η τ) (nativeSignedShell4 S) :=
  (continuousOn_const.mul (continuous_capSlope5.comp_continuousOn
    ((nativeCalibratedLog_smooth4 D).continuousOn.sub continuousOn_const))).mul
      (nativeCappedRate_contDiff_one4 D δ η τ).continuousOn

lemma nativeCappedReference_weightDerivative4
    {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}
    (D : FiveDimMeridianOrthogonalHorizonData S g Ω₁ Ω₂)
    {H : Sym2Field5} (hH : ∀ i j,ContDiffOn ℝ ∞ (fun z=>H z i j) S.collarDomain5)
    {X : Vec4} (hx : X∈nativeSignedShell4 S) (δ η τ : ℝ) :
    let W:=nativeBundleMultiplierBase4 (nativeReferenceBase4 S g Ω₁ Ω₂) (nativeMultiplierCoefficient4 S H)
    let h:=nativeMultiplierRadial4 S H
    let lam:=nativeCappedRate4 S g δ η τ
    let r:=nativeCappedRateDerivative4 S g δ η τ
    fderiv ℝ (fun y=>lam y^2*h y) X (W X)=
      2*lam X*r X*(h X)^2+lam X^2*fderiv ℝ h X (W X) := by
  intro W h lam r
  have hlam : DifferentiableAt ℝ lam X:=((nativeCappedRate_contDiff_one4 D δ η τ).contDiffAt ((nativeSignedShell_open4 S).mem_nhds hx)).differentiableAt (by norm_num)
  have hh : DifferentiableAt ℝ h X:=((nativeMultiplierRadial_smooth4 hH).contDiffAt (S.isOpen_shell.mem_nhds hx.1)).differentiableAt (by simp)
  have hlam2 : DifferentiableAt ℝ (fun y=>lam y^2) X:=hlam.pow 2
  rw [fderiv_fun_mul hlam2 hh,_root_.add_apply,_root_.smul_apply,_root_.smul_apply,smul_eq_mul,smul_eq_mul,fderiv_fun_pow 2 hlam]
  simp only [_root_.smul_apply,smul_eq_mul]
  rw [show fderiv ℝ lam X (W X)=r X*h X from nativeMultiplierRate_deriv4 D hx δ η τ]
  ring

theorem nativeCappedReferenceRellich_integrated4 {n : ℕ}
    {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}
    (D : FiveDimMeridianOrthogonalHorizonData S g Ω₁ Ω₂)
    {A : Vec5→ℝ} {B : Fin 4→Vec5→ℝ}
    (hAs : ContDiffOn ℝ ∞ A S.collarDomain5) (hBs : ∀ i,ContDiffOn ℝ ∞ (B i) S.collarDomain5)
    (hA : ∀ z∈S.collarDomain5,g z 0 0=(calR5 S g z)^2*A z)
    (hB : ∀ i z,z∈S.collarDomain5→bilinForm5 (g z) (horizonNullGen5 z) (boostTangentVec5 S i z)=calR5 S g z*B i z)
    (b δ η τ : ℝ) {u : Vec4→NativeTensorFibre5 n}
    (hu : ContDiffOn ℝ 2 u (nativeSignedShell4 S)) (huC : HasCompactSupport u) (huS : tsupport u⊆nativeSignedShell4 S) :
    let H:=nativeReferencePrincipal5 S (nativeNormalizedPrincipal5 S g A B)
    let V:=nativeReferenceBase4 S g Ω₁ Ω₂
    let A:=nativeReferenceSpin4 (n:=n) S g Ω₁ Ω₂
    let c:=nativeMultiplierCoefficient4 S H
    let W:=nativeBundleMultiplierBase4 V c
    let K:=nativeBundleMultiplierSpin4 A c
    let w:=nativeBundleDirectional4 W K u
    let μ:=nativeLogDensity4 S
    Integrable (fun X=>μ X*nativeCappedReferenceInterior4 S g Ω₁ Ω₂ H b δ η τ u X) ∧
      (∫ X,μ X*⟪nativeCappedReferenceOperator4 S g Ω₁ Ω₂ H δ η τ u X,w X-b • u X⟫_ℝ)=
      ∫ X,μ X*nativeCappedReferenceInterior4 S g Ω₁ Ω₂ H b δ η τ u X := by
  intro H V J c W K w μ
  let U:=nativeSignedShell4 S
  have hH:=nativeReferencePrincipal_smooth5 (nativeNormalizedPrincipal_smooth5 D hAs hBs hA hB)
  have hM (i j : Fin 5) : ContDiffOn ℝ 1 (fun X=>H (embed4_5 0 X) i j) U:=
    (((hH i j).comp embedSection_smooth.contDiffOn (embedSection_maps S)).of_le (by simp)).mono fun _ hx=>hx.1
  have hV (i : Fin 5) : ContDiffOn ℝ 1 (V i) U:=(nativeReferenceBase_smooth4 D i).of_le (by simp)
  have hJ (i : Fin 5) : ContDiffOn ℝ 1 (J i) U:=(nativeReferenceSpin_smooth4 (n:=n) D i).of_le (by simp)
  have hc (i : Fin 5) : ContDiffOn ℝ 1 (c i) U := ((nativeMultiplierCoefficient_smooth4 hH i).of_le (by simp)).mono fun _ hx=>hx.1
  have hW : ContDiffOn ℝ 1 W U:=ContDiffOn.sum fun i _=>(hc i).smul (hV i)
  have hK : ContDiffOn ℝ 1 K U:=ContDiffOn.sum fun i _=>(hc i).smul (hJ i)
  have hh : ContDiffOn ℝ 1 (nativeMultiplierRadial4 S H) U:=((nativeMultiplierRadial_smooth4 hH).of_le (by simp)).mono fun _ hx=>hx.1
  have hs (X : Vec4) (hx : X∈U) (i j : Fin 5) : H (embed4_5 0 X) i j=H (embed4_5 0 X) j i :=
    (congrFun (congrFun (nativeReferencePrincipal_symm5 (nativeNormalizedPrincipal_symm5 D A B (embedSection_maps S hx.1))) i) j).symm
  have hskew (X : Vec4) (hx : X∈U) (i : Fin 5) (p q : NativeTensorFibre5 n) :
      ⟪J i X p,q⟫_ℝ+⟪p,J i X q⟫_ℝ=0 :=
    nativeReferenceSpin_skew4 S g Ω₁ Ω₂ i X p q
  exact nativeBundleRellich_integrated4 S b (nativeCappedRate_contDiff_one4 D δ η τ) hh
    (nativeCappedRateDerivative_continuousOn4 D δ η τ) hM hV hJ hW hK hu huC huS hs hskew
    (fun X hx p q=>nativeBundleMultiplier_skew4 J c X (hskew X hx) p q)

end TruthMines.Results.FiveDimDegenerateHawkingRigidity

