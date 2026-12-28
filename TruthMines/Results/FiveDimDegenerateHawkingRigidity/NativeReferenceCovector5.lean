/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.NativeReferencePrincipal5
public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.NativeStationaryPrincipal5

@[expose] public noncomputable section

open Filter Finset Function Matrix Set
open scoped ContDiff BigOperators InnerProductSpace Real
open TruthMines.Core.Geometry.Lorentzian

namespace TruthMines.Results.FiveDimDegenerateHawkingRigidity
open UnadaptedReslicing

lemma calR4_drift_zero5 {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}
    (D : FiveDimMeridianOrthogonalHorizonData S g Ω₁ Ω₂) (a b : ℝ)
    {X : Vec4} (hX : X∈S.U_shell) :
    fderiv ℝ (calR4 S g) X (stationaryTorusGen4 a b X)=0 := by
  have hd : DifferentiableAt ℝ (calR4 S g) (rotT2_4 ((0:ℝ)*a) ((0:ℝ)*b) X) := by
    simp only [zero_mul,rotT2_4_zero]
    exact ((contDiffOn_calR4 D).contDiffAt (S.isOpen_shell.mem_nhds hX)).differentiableAt (by simp)
  have he := hd.hasFDerivAt.comp_hasDerivAt 0 (hasDerivAt_rotT2_4_at_zero a b X)
  have h : HasDerivAt (fun t : ℝ=>calR4 S g (rotT2_4 (t*a) (t*b) X))
      (fderiv ℝ (calR4 S g) X (stationaryTorusGen4 a b X)) 0 := by
    change HasDerivAt (fun t : ℝ=>calR4 S g (rotT2_4 (t*a) (t*b) X)) _ 0 at he
    simpa only [zero_mul,rotT2_4_zero] using he
  have hEq : (fun t : ℝ=>calR4 S g (rotT2_4 (t*a) (t*b) X))=fun _=>calR4 S g X := by
    funext t
    unfold calR4
    rw [S.rot_invariant_r _ _ _ hX,collingFactor4_rotation5 S g _ _ hX]
  rw [hEq] at h
  exact h.unique (hasDerivAt_const (0:ℝ) _)

lemma nativeCollarCoordinates_drift5
    {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}
    (D : FiveDimMeridianOrthogonalHorizonData S g Ω₁ Ω₂) {X : Vec4} (hX : X∈S.U_shell) (a b : ℝ) :
    fderiv ℝ (nativeCollarCoordinates4 S g) X (stationaryTorusGen4 a b X)=
      (0,stationaryTorusGen4 a b (retractSection S X)) := by
  have hρ := (((contDiffOn_calR4 D).contDiffAt (S.isOpen_shell.mem_nhds hX)).differentiableAt (by simp)).hasFDerivAt
  have hR := (((retractSection_smooth S).contDiffAt (S.isOpen_shell.mem_nhds hX)).differentiableAt (by simp)).hasFDerivAt
  have h := (hρ.prodMk hR).fderiv
  change fderiv ℝ (nativeCollarCoordinates4 S g) X = _ at h
  rw [h,ContinuousLinearMap.prod_apply,calR4_drift_zero5 D a b hX,retractSection_drift S hX a b]

def nativeDifferentialVec4 (L : Vec4→L[ℝ] ℝ) : Vec4 :=
  (WithLp.equiv 2 (Fin 4→ℝ)).symm (fun i=>L (basisVec4 i))

lemma nativeDifferentialVec4_pair5 (L : Vec4→L[ℝ] ℝ) (v : Vec4) :
    (fun i=>nativeDifferentialVec4 L i) ⬝ᵥ (fun i=>v i)=L v := by
  conv_rhs=>rw [vec4_eq_sum_basis v,map_sum]
  simp only [map_smul,smul_eq_mul,dotProduct]
  exact Finset.sum_congr rfl fun j _=>mul_comm _ _

lemma nativeOriginalStationaryCovector_pair5 (a b : ℝ) (x w : Vec5) (L : Vec4→L[ℝ] ℝ) :
    (fun i=>nativeOriginalStationaryCovector5 a b x (nativeDifferentialVec4 L) i) ⬝ᵥ (fun i=>w i)=
      -(L (stationaryTorusGen4 a b (proj4 x)))*w 0+L (proj4 w) := by
  have hsum := nativeDifferentialVec4_pair5 L (stationaryTorusGen4 a b (proj4 x))
  unfold nativeOriginalStationaryCovector5
  change (fun i=>embed4_5 (-((fun i=>nativeDifferentialVec4 L i) ⬝ᵥ (fun i=>stationaryTorusGen4 a b (proj4 x) i))) (nativeDifferentialVec4 L) i) ⬝ᵥ (fun i=>w i)=_
  rw [hsum]
  have he : ∑ i : Fin 5,embed4_5 (-(L (stationaryTorusGen4 a b (proj4 x)))) (nativeDifferentialVec4 L) i*w i=
      -(L (stationaryTorusGen4 a b (proj4 x)))*w 0+(fun i=>nativeDifferentialVec4 L i) ⬝ᵥ (fun i=>proj4 w i) := by
    rw [Fin.sum_univ_succ]
    rfl
  exact he.trans (congrArg (fun s=>-(L (stationaryTorusGen4 a b (proj4 x)))*w 0+s)
    (nativeDifferentialVec4_pair5 L (proj4 w)))

/-- The differentiated stationary scalar in the reference product
variables, using the true section tangent covector and logarithmic
radial derivative. Its first component is the singular torus derivative
with the sign from the stationary rotation. -/
def nativeReferenceScalarCLM5 (S : CompactT2HorizonShell3) (g : Sym2Field5) (a b : ℝ)
    (X : Vec4) (L : (ℝ×Vec4)→L[ℝ] ℝ) : Vec5→L[ℝ] ℝ :=
  let q:=retractSection S X
  let ρ:=calR4 S g X
  let N:Vec5→L[ℝ] ℝ:=(fderiv ℝ S.r_fn q).comp spatialProj45CLM
  let P:Vec5→L[ℝ] Vec4:=(tangentProj4CLM S q).comp spatialProj45CLM
  (-(L (0,stationaryTorusGen4 a b q))/ρ) • proj5CLM 0+
    L.comp ((ρ • N).prod P)

lemma nativeReferenceScalar_apply5 (S : CompactT2HorizonShell3) (g : Sym2Field5) (a b : ℝ)
    (X : Vec4) (L : (ℝ×Vec4)→L[ℝ] ℝ) (w : Vec5) :
    nativeReferenceScalarCLM5 S g a b X L w=
      -(L (0,stationaryTorusGen4 a b (retractSection S X)))/calR4 S g X*w 0+
      L (calR4 S g X*⟪S.gradR4 (retractSection S X),proj4 w⟫_ℝ,
        S.tangentProj4 (retractSection S X) (proj4 w)) := by
  unfold nativeReferenceScalarCLM5
  simp only [_root_.add_apply,_root_.smul_apply,ContinuousLinearMap.comp_apply,ContinuousLinearMap.prod_apply,
    spatialProj45CLM_apply,radialGradient_dot,tangentProj4CLM_apply,smul_eq_mul]
  rfl

lemma nativeReferenceScalar_change5 (S : CompactT2HorizonShell3) (g : Sym2Field5) (a b : ℝ)
    {x : Vec5} (hx : x∈S.collarDomain5) (L : (ℝ×Vec4)→L[ℝ] ℝ) (w : Vec5) :
    nativeReferenceScalarCLM5 S g a b (proj4 x) L (nativeReferenceChangeCLM5 S x w)=
      -(L (0,stationaryTorusGen4 a b (retractSection S (proj4 x))))/calR5 S g x*w 0+
      L (calR5 S g x*⟪S.gradR4 (proj4 x),proj4 w⟫_ℝ,
        fderiv ℝ (retractSection S) (proj4 x) (proj4 w)) := by
  let X:=proj4 x
  let q:=retractSection S X
  let Y:=fderiv ℝ (retractSection S) X (proj4 w)
  have hq:=retractSection_mem S hx
  have hn : S.gradR4 X=S.gradR4 q := gradR4_retract_eq S hx
  have hY : S.tangentProj4 q Y=Y := by
    rw [←tangentProj4CLM_apply]
    exact retractSection_deriv_tangent S hx _
  have ht : ⟪S.gradR4 q,Y⟫_ℝ=0 := by
    have ht' := retractSection_deriv_tangent S hx (proj4 w)
    rw [tangentProj4CLM_apply] at ht'
    have he:=S.inner_gradR4_tangentProj4 hq.1 Y
    rw [ht'] at he
    exact he
  rw [nativeReferenceScalar_apply5,nativeReferenceChange_apply5,embed4_5_zero,proj4_embed4_5]
  change _+L (calR5 S g x*⟪S.gradR4 q,Y+⟪S.gradR4 X,proj4 w⟫_ℝ • S.gradR4 X⟫_ℝ,
      S.tangentProj4 q (Y+⟪S.gradR4 X,proj4 w⟫_ℝ • S.gradR4 X))=_
  rw [hn,inner_add_right,ht,real_inner_smul_right,S.inner_gradR4_self hq.1,mul_one,zero_add,
    ←tangentProj4CLM_apply,map_add,map_smul,tangentProj4CLM_normal S hq.1,smul_zero,add_zero,
    tangentProj4CLM_apply,hY]
  rfl

lemma nativeReferenceScalar_boost5
    {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}
    (D : FiveDimMeridianOrthogonalHorizonData S g Ω₁ Ω₂)
    {x : Vec5} (hx : x∈S.collarDomain5) (L : (ℝ×Vec4)→L[ℝ] ℝ) (w : Vec5) :
    let J:=L.comp (fderiv ℝ (nativeCollarCoordinates4 S g) (proj4 x))
    (fun i=>nativeOriginalStationaryCovector5 Ω₁ Ω₂ x (nativeDifferentialVec4 J) i) ⬝ᵥ
      (fun i=>calibratedBoostVector5 S g x w i)=
      nativeReferenceScalarCLM5 S g Ω₁ Ω₂ (proj4 x) L (nativeReferenceChangeCLM5 S x w) := by
  intro J
  rw [nativeOriginalStationaryCovector_pair5,nativeReferenceScalar_change5 S g Ω₁ Ω₂ hx]
  unfold J calibratedBoostVector5
  rw [embed4_5_zero,proj4_embed4_5,ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,
    nativeCollarCoordinates_drift5 D hx,nativeCollarCoordinates_boost_deriv5 D hx]
  unfold calR5
  ring

/-- Pulling the exact stationary principal symbol into calibrated
product coordinates changes only the smooth reference coefficient,
not the leading radial, angular, or singular-torus derivatives. -/
theorem nativeStationaryPrincipal_reference5
    {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}
    (D : FiveDimMeridianOrthogonalHorizonData S g Ω₁ Ω₂)
    {A : Vec5→ℝ} {B : Fin 4→Vec5→ℝ}
    (hA : ∀ z∈S.collarDomain5,g z 0 0=(calR5 S g z)^2*A z)
    (hB : ∀ i z,z∈S.collarDomain5→
      bilinForm5 (g z) (horizonNullGen5 z) (boostTangentVec5 S i z)=calR5 S g z*B i z)
    {x : Vec5} (hx : x∈S.collarDomain5) (ht : x 0=0) (hρ : calR5 S g x≠0)
    (L : (ℝ×Vec4)→L[ℝ] ℝ) :
    let G:=stationaryChartMetric5 Ω₁ Ω₂ g
    let J:=L.comp (fderiv ℝ (nativeCollarCoordinates4 S g) (proj4 x))
    let ξ:=fun i=>embed4_5 0 (nativeDifferentialVec4 J) i
    let η:=fun i=>nativeReferenceScalarCLM5 S g Ω₁ Ω₂ (proj4 x) L (basisVec5 i)
    let H:=nativeNormalizedPrincipal5 S g A B
    (collingFactor5 S g x/collingPosConst5 S g)*(ξ ⬝ᵥ ((G x)⁻¹ *ᵥ ξ))=
      η ⬝ᵥ (nativeReferencePrincipal5 S H x *ᵥ η) := by
  intro G J ξ η H
  let Q:=nativeReferenceChangeMatrix5 S x
  let v:=fun i=>nativeOriginalStationaryCovector5 Ω₁ Ω₂ x (nativeDifferentialVec4 J) i
  have he : (nativeBoostFrameMatrix5 S g x).transpose *ᵥ v=Q.transpose *ᵥ η := by
    funext i
    have h:=nativeReferenceScalar_boost5 D hx L (basisVec5 i)
    have hQ : (Q.transpose *ᵥ η) i=nativeReferenceScalarCLM5 S g Ω₁ Ω₂ (proj4 x) L
        (nativeReferenceChangeCLM5 S x (basisVec5 i)) := by
      change (∑ j : Fin 5,nativeReferenceChangeCLM5 S x (basisVec5 i) j*
        nativeReferenceScalarCLM5 S g Ω₁ Ω₂ (proj4 x) L (basisVec5 j))=_
      conv_rhs=>rw [vec5_eq_sum_proj_basis (nativeReferenceChangeCLM5 S x (basisVec5 i)),map_sum]
      simp only [map_smul,smul_eq_mul]
      rfl
    rw [hQ,←h]
    simp only [nativeBoostFrameMatrix5,Matrix.mulVec,Matrix.transpose_apply,dotProduct,nativeFrameMatrix5,
      nativeBoostFrameCLM_apply5,v]
    exact Finset.sum_congr rfl fun j _=>mul_comm _ _
  have h:=nativeStationaryPrincipal_boost5 D hA hB hx ht hρ (nativeDifferentialVec4 J)
  change ξ ⬝ᵥ ((G x)⁻¹ *ᵥ ξ)=
    ((nativeBoostFrameMatrix5 S g x).transpose *ᵥ v) ⬝ᵥ
      ((nativeBoostMetricExtension5 S g A B x)⁻¹ *ᵥ ((nativeBoostFrameMatrix5 S g x).transpose *ᵥ v)) at h
  rw [h,he]
  change _=η ⬝ᵥ ((Q*H x*Q.transpose) *ᵥ η)
  rw [←Matrix.mulVec_mulVec,←Matrix.mulVec_mulVec,←Matrix.dotProduct_transpose_mulVec Q]
  rw [dotProduct_comm (H x *ᵥ (Q.transpose *ᵥ η)) (Q.transpose *ᵥ η)]
  unfold H nativeNormalizedPrincipal5
  rw [Matrix.smul_mulVec,dotProduct_smul,smul_eq_mul]

end TruthMines.Results.FiveDimDegenerateHawkingRigidity
