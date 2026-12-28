/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.NativeMultiplierCommutator5

@[expose] public noncomputable section

open Filter Finset Function Matrix Set
open scoped ContDiff BigOperators InnerProductSpace Real Topology
open TruthMines.Core.Geometry.Lorentzian

namespace TruthMines.Results.FiveDimDegenerateHawkingRigidity
open UnadaptedReslicing

lemma nativeReferenceSpatial_bundle_vector4 {n : ℕ}
    (S : CompactT2HorizonShell3) (g : Sym2Field5) (a b : ℝ)
    (u : Vec4→NativeTensorFibre5 n) (X w : Vec4) :
    nativeBundleDirectional4 (nativeReferenceSpatialDirection4 S g w) (fun _=>0) u X=
      ∑ j : Fin 4,w j • nativeBundleDirectional4 (nativeReferenceBase4 S g a b j.succ)
        (nativeReferenceSpin4 S g a b j.succ) u X := by
  simp only [nativeReferenceBase_succ4,nativeReferenceSpin_succ4,nativeBundleDirectional4,_root_.zero_apply,add_zero]
  have he : nativeReferenceSpatialDirection4 S g w X=
      ∑ j : Fin 4,w j • nativeReferenceSpatialDirection4 S g (basisVec4 j) X := by
    conv_lhs=>rw [vec4_eq_sum_basis w,nativeReferenceSpatialDirection_sum4]
  rw [he,map_sum]
  simp only [map_smul]
  refine Finset.sum_congr rfl fun j _=>?_
  change _=w j • (fderiv ℝ u X (nativeReferenceSpatialDirection4 S g (basisVec4 j) X)+0)
  rw [add_zero]

lemma nativeRotationGenerator_spatial_entry5 (a b : ℝ) (i j : Fin 4) :
    stationaryTorusGen4 a b (basisVec4 j) i=nativeRotationGenerator5 a b i.succ j.succ := by
  fin_cases i <;> fin_cases j <;> simp [stationaryTorusGen4,mkVec4,basisVec4,EuclideanSpace.single,nativeRotationGenerator5]

lemma nativeRotationGenerator_zero_column5 (a b : ℝ) (i : Fin 5) :
    nativeRotationGenerator5 a b i 0=0 := by fin_cases i <;> rfl

lemma nativeRotationGenerator_zero_row5 (a b : ℝ) (i : Fin 5) :
    nativeRotationGenerator5 a b 0 i=0 := by fin_cases i <;> rfl

/-- Complete time-versus-reference-frame commutator, in all five
bundle directions. The terms with inverse radius are precisely
the skew rotation of the derivative index. -/
theorem nativeReferenceTime_frame_commutator4 {n : ℕ}
    {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}
    (D : FiveDimMeridianOrthogonalHorizonData S g Ω₁ Ω₂)
    {u : Vec4→NativeTensorFibre5 n} {X : Vec4} (hx : X∈nativeSignedShell4 S)
    (hu : ContDiffAt ℝ 2 u X) (j : Fin 5) :
    let V:=nativeReferenceBase4 S g Ω₁ Ω₂
    let A:=nativeReferenceSpin4 (n:=n) S g Ω₁ Ω₂
    let z:=fun j=>nativeBundleDirectional4 (V j) (A j) u
    nativeBundleDirectional4 (V 0) (A 0) (z j) X-
      nativeBundleDirectional4 (V j) (A j) (z 0) X=
      nativeReferenceNormal4 S j X • z 0 X+(calR4 S g X)⁻¹ •
        ∑ l : Fin 5,nativeRotationGenerator5 Ω₁ Ω₂ l j • z l X := by
  intro V A z
  refine Fin.cases ?_ (fun j=>?_) j
  · simp only [sub_self,nativeReferenceNormal_zero4,nativeRotationGenerator_zero_column5,zero_smul,
      Finset.sum_const_zero,smul_zero,add_zero]
  · have h:=nativeReferenceTime_spatial_commutator4 D hx hu (basisVec4 j)
    change nativeBundleDirectional4 (V 0) (A 0) (nativeBundleDirectional4 (nativeReferenceSpatialDirection4 S g (basisVec4 j)) (fun _=>0) u) X-
      nativeBundleDirectional4 (nativeReferenceSpatialDirection4 S g (basisVec4 j)) (fun _=>0) (z 0) X=
      (calR4 S g X)⁻¹ • nativeBundleDirectional4
        (nativeReferenceSpatialDirection4 S g (stationaryTorusGen4 Ω₁ Ω₂ (basisVec4 j))) (fun _=>0) u X+
      ⟪S.gradR4 (retractSection S X),basisVec4 j⟫_ℝ • z 0 X at h
    have hV : V j.succ=nativeReferenceSpatialDirection4 S g (basisVec4 j):=nativeReferenceBase_succ4 S g Ω₁ Ω₂ j
    have hA : A j.succ=fun _=>0:=nativeReferenceSpin_succ4 S g Ω₁ Ω₂ j
    rw [←hV,←hA] at h
    change nativeBundleDirectional4 (V 0) (A 0) (z j.succ) X-
      nativeBundleDirectional4 (V j.succ) (A j.succ) (z 0) X=_ at h
    rw [h,hA,nativeReferenceSpatial_bundle_vector4 S g Ω₁ Ω₂,nativeReferenceNormal_succ4]
    rw [Fin.sum_univ_succ (f:=fun l : Fin 5=>nativeRotationGenerator5 Ω₁ Ω₂ l j.succ • z l X),
      nativeRotationGenerator_zero_row5,zero_smul,zero_add]
    simp only [nativeRotationGenerator_spatial_entry5]
    have hn : ⟪S.gradR4 (retractSection S X),basisVec4 j⟫_ℝ=(S.gradR4 (retractSection S X)) j := by
      simp [PiLp.inner_apply,basisVec4,EuclideanSpace.single]
    rw [hn,add_comm]

/-- After weighting the reference vector fields by the true inverse
metric normal column, its rotating derivative cancels the singular
derivative-index rotation in the time commutator. The surviving
singular term is the native tensorial Lie error itself. -/
theorem nativeMultiplierTime_commutator4 {n : ℕ}
    {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}
    (D : FiveDimMeridianOrthogonalHorizonData S g Ω₁ Ω₂)
    {H : Sym2Field5} (hH : ∀ i j,ContDiffOn ℝ ∞ (fun z=>H z i j) S.collarDomain5)
    {u : Vec4→NativeTensorFibre5 n} {X : Vec4} (hx : X∈nativeSignedShell4 S)
    (hu : ContDiffAt ℝ 2 u X) :
    let V:=nativeReferenceBase4 S g Ω₁ Ω₂
    let A:=nativeReferenceSpin4 (n:=n) S g Ω₁ Ω₂
    let c:=fun i Y=>∑ j : Fin 5,H (embed4_5 0 Y) i j*nativeReferenceNormal4 S j Y
    let W:=nativeBundleMultiplierBase4 V c
    let K:=nativeBundleMultiplierSpin4 A c
    let z:=fun j=>nativeBundleDirectional4 (V j) (A j) u
    let w:=nativeBundleDirectional4 W K u
    let Hrad:=∑ j : Fin 5,c j X*nativeReferenceNormal4 S j X
    let e:=nativeLieContravariantMatrix5 (nativeTorusVector5 Ω₁ Ω₂) H (embed4_5 0 X) *ᵥ
      (fun j=>nativeReferenceNormal4 S j X)
    nativeBundleDirectional4 (V 0) (A 0) w X-nativeBundleDirectional4 W K (z 0) X=
      Hrad • z 0 X-(calR4 S g X)⁻¹ • ∑ j : Fin 5,e j • z j X := by
  intro V A c W K z w Hrad e
  let J:=nativeRotationGenerator5 Ω₁ Ω₂
  let ρ:=calR4 S g X
  have hM (i j : Fin 5) : DifferentiableAt ℝ (fun Y=>H (embed4_5 0 Y) i j) X :=
    (((hH i j).comp embedSection_smooth.contDiffOn (embedSection_maps S)).contDiffAt
      (S.isOpen_shell.mem_nhds hx.1)).differentiableAt (by simp)
  have hn (j : Fin 5) := ((nativeReferenceNormal_smooth4 S j).contDiffAt (S.isOpen_shell.mem_nhds hx.1)).differentiableAt (by simp)
  have hc (i : Fin 5) : DifferentiableAt ℝ (c i) X :=
    DifferentiableAt.fun_sum fun j _=>(hM i j).fun_mul (hn j)
  have hup := (nativeSignedShell_open4 S).mem_nhds hx
  have hdV (j : Fin 5) := ((nativeReferenceBase_smooth4 D j).contDiffAt hup).differentiableAt (by simp)
  have hdA (j : Fin 5) := ((nativeReferenceSpin_smooth4 (n:=n) D j).contDiffAt hup).differentiableAt (by simp)
  have hu' := hu.differentiableAt (by simp)
  have hdu := (hu.fderiv_right (by decide : 1+1≤(2:ℕ∞ω))).differentiableAt (by simp)
  have hz (j : Fin 5) : DifferentiableAt ℝ (z j) X :=
    (hdu.clm_apply (hdV j)).add ((hdA j).clm_apply hu')
  have hc0 (j : Fin 5) : fderiv ℝ (c j) X (V 0 X)=
      -ρ⁻¹*((J *ᵥ (fun l=>c l X)) j+e j) := by
    rw [show V 0=fun Y=>-(calR4 S g Y)⁻¹ • stationaryTorusGen4 Ω₁ Ω₂ Y from nativeReferenceBase_zero4 S g Ω₁ Ω₂,
      map_smul,smul_eq_mul]
    have hc' := nativeMultiplierCoefficient_torus_deriv4 hH Ω₁ Ω₂ hx.1 j
    change fderiv ℝ (c j) X (stationaryTorusGen4 Ω₁ Ω₂ X)=(J *ᵥ (fun l=>c l X)) j+e j at hc'
    rw [hc']
  have hcomm (j : Fin 5) :
      nativeBundleDirectional4 (V 0) (A 0) (z j) X-nativeBundleDirectional4 (V j) (A j) (z 0) X=
      nativeReferenceNormal4 S j X • z 0 X+ρ⁻¹ • ∑ l : Fin 5,J l j • z l X :=
    nativeReferenceTime_frame_commutator4 D hx hu j
  have h := nativeBundleMultiplier_commutator4 V A hc hz 0
  change nativeBundleDirectional4 (V 0) (A 0) w X-nativeBundleDirectional4 W K (z 0) X=_
  rw [h]
  change (∑ j : Fin 5,(fderiv ℝ (c j) X (V 0 X) • z j X+
    c j X • (nativeBundleDirectional4 (V 0) (A 0) (z j) X-nativeBundleDirectional4 (V j) (A j) (z 0) X)))=_
  simp only [hc0,hcomm,smul_add,Finset.sum_add_distrib]
  have hrot :
      (∑ j : Fin 5,c j X • (ρ⁻¹ • ∑ l : Fin 5,J l j • z l X))=
      ρ⁻¹ • ∑ j : Fin 5,(J *ᵥ (fun l=>c l X)) j • z j X := by
    simp only [Finset.smul_sum,smul_smul,Matrix.mulVec,dotProduct,Finset.sum_smul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _=>Finset.sum_congr rfl fun l _=>by congr 1; ring
  have hnorm : (∑ j : Fin 5,c j X • (nativeReferenceNormal4 S j X • z 0 X))=Hrad • z 0 X := by
    unfold Hrad
    simp only [smul_smul,Finset.sum_smul]
  -- The two identical frame rotations cancel before estimation.
  rw [hnorm,hrot]
  have hneg (f : Fin 5→ℝ) :
      (∑ j : Fin 5,(-ρ⁻¹*f j) • z j X)=-(ρ⁻¹ • ∑ j : Fin 5,f j • z j X) := by
    rw [←neg_smul,Finset.smul_sum]
    simp only [smul_smul]
  simp only [mul_add,add_smul,Finset.sum_add_distrib,hneg]
  change _=Hrad • z 0 X-ρ⁻¹ • ∑ j : Fin 5,e j • z j X
  abel

end TruthMines.Results.FiveDimDegenerateHawkingRigidity
