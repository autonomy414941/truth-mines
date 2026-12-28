/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.NativeMultiplierDecomposition5

@[expose] public noncomputable section

open Filter Finset Function Matrix Set
open scoped ContDiff BigOperators InnerProductSpace Real Topology
open TruthMines.Core.Geometry.Lorentzian

namespace TruthMines.Results.FiveDimDegenerateHawkingRigidity
open UnadaptedReslicing

def nativeMultiplierSpatialCommError4 (S : CompactT2HorizonShell3) (g : Sym2Field5)
    (H : Sym2Field5) (i : Fin 4) (j : Fin 5) (X : Vec4) : ℝ :=
  fderiv ℝ (nativeMultiplierCoefficientError4 S g H j) X (nativeReferenceSpatialDirection4 S g (basisVec4 i) X)+
    (if h : j=0 then 0 else
      ∑ l : Fin 4,nativeMultiplierCoefficientError4 S g H l.succ X*
        nativeSpatialBracketCoefficient4 S (basisVec4 i) (basisVec4 l) (retractSection S X) (j.pred h))

lemma nativeMultiplierSpatialCommError_zero4 (S : CompactT2HorizonShell3) (g : Sym2Field5)
    (H : Sym2Field5) (i : Fin 4) (X : Vec4) :
    nativeMultiplierSpatialCommError4 S g H i 0 X=
      fderiv ℝ (nativeMultiplierCoefficientError4 S g H 0) X (nativeReferenceSpatialDirection4 S g (basisVec4 i) X) := by
  simp [nativeMultiplierSpatialCommError4]

lemma nativeMultiplierSpatialCommError_succ4 (S : CompactT2HorizonShell3) (g : Sym2Field5)
    (H : Sym2Field5) (i j : Fin 4) (X : Vec4) :
    nativeMultiplierSpatialCommError4 S g H i j.succ X=
      fderiv ℝ (nativeMultiplierCoefficientError4 S g H j.succ) X (nativeReferenceSpatialDirection4 S g (basisVec4 i) X)+
      ∑ l : Fin 4,nativeMultiplierCoefficientError4 S g H l.succ X*
        nativeSpatialBracketCoefficient4 S (basisVec4 i) (basisVec4 l) (retractSection S X) j := by
  simp [nativeMultiplierSpatialCommError4]

/-- Actual spatial commutator: singular rotation is kept in its
skew-matrix form, separately from the regular horizon error. -/
theorem nativeMultiplierSpatial_commutator4 {n : ℕ}
    {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}
    (D : FiveDimMeridianOrthogonalHorizonData S g Ω₁ Ω₂)
    {H : Sym2Field5} (hH : ∀ i j,ContDiffOn ℝ ∞ (fun z=>H z i j) S.collarDomain5)
    {u : Vec4→NativeTensorFibre5 n} {X : Vec4} (hx : X∈nativeSignedShell4 S)
    (hu : ContDiffAt ℝ 2 u X) (i : Fin 4) :
    let V:=nativeReferenceBase4 S g Ω₁ Ω₂
    let A:=nativeReferenceSpin4 (n:=n) S g Ω₁ Ω₂
    let c:=nativeMultiplierCoefficient4 S H
    let W:=nativeBundleMultiplierBase4 V c
    let K:=nativeBundleMultiplierSpin4 A c
    let z:=fun j=>nativeBundleDirectional4 (V j) (A j) u
    let J:=nativeRotationGenerator5 Ω₁ Ω₂
    let Jk:=nativeRotationGenerator5 (-collingCalibratedTorusTwist5 S g 0 0) (-collingCalibratedTorusTwist5 S g 0 1)
    nativeBundleDirectional4 (V i.succ) (A i.succ) (nativeBundleDirectional4 W K u) X-
      nativeBundleDirectional4 W K (z i.succ) X=
      -(c 0 X*nativeReferenceNormal4 S i.succ X) • z 0 X-
      (c 0 X*(calR4 S g X)⁻¹) • ∑ j : Fin 5,J j i.succ • z j X-
      (collingPosConst5 S g)⁻¹ • ∑ j : Fin 5,Jk j i.succ • z j X+
      ∑ j : Fin 5,nativeMultiplierSpatialCommError4 S g H i j X • z j X := by
  intro V A c W K z J Jk
  let E:=nativeMultiplierCoefficientError4 S g H
  let L:=nativeEulerRadial4 S
  let T:=calibratedDrift4 S g
  let p:= (collingPosConst5 S g)⁻¹
  let d:=nativeBundleDirectional4 L (fun _=>0) u
  let k:=nativeBundleDirectional4 T (fun _=>0) u
  let v:=V i.succ
  let a:=A i.succ
  let M:=nativeBundleDirectional4 W K
  let N:=nativeBundleDirectional4 v a
  have hopen: nativeSignedShell4 S∈𝓝 X:=(nativeSignedShell_open4 S).mem_nhds hx
  have hU:=S.isOpen_shell.mem_nhds hx.1
  have hdV (j : Fin 5) := ((nativeReferenceBase_smooth4 D j).contDiffAt hopen).differentiableAt (by simp)
  have hdA (j : Fin 5) := ((nativeReferenceSpin_smooth4 (n:=n) D j).contDiffAt hopen).differentiableAt (by simp)
  have hc (j : Fin 5) : DifferentiableAt ℝ (c j) X := ((nativeMultiplierCoefficient_smooth4 hH j).contDiffAt hU).differentiableAt (by simp)
  have hE (j : Fin 5) : DifferentiableAt ℝ (E j) X := ((nativeMultiplierCoefficientError_smooth4 (g:=g) hH j).contDiffAt hU).differentiableAt (by simp)
  have hdL : DifferentiableAt ℝ L X := ((S.smooth_r.smul S.contDiffOn_gradR4).contDiffAt hU).differentiableAt (by simp)
  have hdT : DifferentiableAt ℝ T X := (calibratedDrift_smooth5 S g).differentiable (by simp) X
  have hu' := hu.differentiableAt (by simp)
  have hdu := (hu.fderiv_right (by decide : 1+1≤(2:ℕ∞ω))).differentiableAt (by simp)
  have hz (j : Fin 5) : DifferentiableAt ℝ (z j) X :=
    (hdu.clm_apply (hdV j)).add ((hdA j).clm_apply hu')
  have hd : DifferentiableAt ℝ d X := (hdu.clm_apply hdL).add ((differentiableAt_const _).clm_apply hu')
  have hk : DifferentiableAt ℝ k X := (hdu.clm_apply hdT).add ((differentiableAt_const _).clm_apply hu')
  have hv : v=nativeReferenceSpatialDirection4 S g (basisVec4 i) := nativeReferenceBase_succ4 S g Ω₁ Ω₂ i
  have ha : a=fun _=>0 := nativeReferenceSpin_succ4 S g Ω₁ Ω₂ i
  have hM : M u=ᶠ[𝓝 X] fun y=>d y+c 0 y • z 0 y-p • k y+∑ j : Fin 4,E j.succ y • z j.succ y := by
    filter_upwards [hU] with Y hY
    exact nativeMultiplierDirectional_decompose4 D H u hY
  have hMz : M (z i.succ) X=
      nativeBundleDirectional4 L (fun _=>0) (z i.succ) X+
      c 0 X • nativeBundleDirectional4 (V 0) (A 0) (z i.succ) X-
      p • nativeBundleDirectional4 T (fun _=>0) (z i.succ) X+
      ∑ j : Fin 4,E j.succ X • nativeBundleDirectional4 (V j.succ) (A j.succ) (z i.succ) X :=
    nativeMultiplierDirectional_decompose4 D H _ hx.1
  change N (M u) X-M (z i.succ) X=_
  rw [show N (M u) X=nativeBundleDirectional4 v a (fun y=>d y+c 0 y • z 0 y-p • k y+∑ j : Fin 4,E j.succ y • z j.succ y) X
    from nativeBundleDirectional_congr4 v a hM,hMz]
  have hp : DifferentiableAt ℝ (fun y=>p • k y) X := hk.const_smul p
  have hcz : DifferentiableAt ℝ (fun y=>c 0 y • z 0 y) X := (hc 0).smul (hz 0)
  have hdcZ : DifferentiableAt ℝ (fun y=>d y+c 0 y • z 0 y) X:=hd.fun_add hcz
  have hdck : DifferentiableAt ℝ (fun y=>d y+c 0 y • z 0 y-p • k y) X:=hdcZ.fun_sub hp
  have hEz : ∀ j : Fin 4,DifferentiableAt ℝ (fun y=>E j.succ y • z j.succ y) X :=
    fun j=>(hE j.succ).smul (hz j.succ)
  rw [nativeBundleDirectional_add4 _ _ hdck (DifferentiableAt.fun_sum fun j _=>hEz j),
    nativeBundleDirectional_sub4 _ _ hdcZ hp,nativeBundleDirectional_add4 _ _ hd hcz,
    nativeBundleDirectional_smul4 _ _ (hc 0) (hz 0),
    nativeBundleDirectional_smul4 _ _ (differentiableAt_const p) hk,
    nativeBundleDirectional_sum4 _ _ hEz]
  simp only [(hasFDerivAt_const p X).fderiv,_root_.zero_apply,zero_smul,zero_add]
  have hdcomm : N d X-nativeBundleDirectional4 L (fun _=>0) (z i.succ) X=0 := by
    unfold N d
    change nativeBundleDirectional4 v a (nativeBundleDirectional4 L (fun _=>0) u) X-
      nativeBundleDirectional4 L (fun _=>0) (nativeBundleDirectional4 v a u) X=0
    rw [ha,nativeOrdinaryDirectional_commutator4 (hdV i.succ) hdL hu,nativeReferenceBase_succ4]
    have h:=nativeReferenceSpatialDirection_euler_commute4 D hx.1 (basisVec4 i)
    unfold VectorField.lieBracket at h ⊢
    rw [sub_eq_zero.mp h,sub_self,map_zero]
  have htcomm : N k X-nativeBundleDirectional4 T (fun _=>0) (z i.succ) X=
      ∑ j : Fin 5,Jk j i.succ • z j X := by
    unfold N k
    change nativeBundleDirectional4 v a (nativeBundleDirectional4 T (fun _=>0) u) X-
      nativeBundleDirectional4 T (fun _=>0) (nativeBundleDirectional4 v a u) X=_
    rw [ha,nativeOrdinaryDirectional_commutator4 (hdV i.succ) hdT hu,nativeReferenceBase_succ4]
    have h:=nativeReferenceSpatialDirection_torus_commutator4 D hx.1
      (-collingCalibratedTorusTwist5 S g 0 0) (-collingCalibratedTorusTwist5 S g 0 1) (basisVec4 i)
    have ht : VectorField.lieBracket ℝ (nativeReferenceSpatialDirection4 S g (basisVec4 i)) T X=
        nativeReferenceSpatialDirection4 S g (T (basisVec4 i)) X := by
      change VectorField.lieBracket ℝ T (nativeReferenceSpatialDirection4 S g (basisVec4 i)) X=
        -nativeReferenceSpatialDirection4 S g (T (basisVec4 i)) X at h
      unfold VectorField.lieBracket at h ⊢
      rw [←neg_sub, h,neg_neg]
    rw [ht]
    have he := nativeReferenceSpatial_bundle_vector4 S g Ω₁ Ω₂ u X (T (basisVec4 i))
    unfold nativeBundleDirectional4 at he
    rw [_root_.zero_apply,add_zero] at he
    change fderiv ℝ u X (nativeReferenceSpatialDirection4 S g (T (basisVec4 i)) X)=
      ∑ j : Fin 4,T (basisVec4 i) j • z j.succ X at he
    rw [he,Fin.sum_univ_succ (f:=fun j : Fin 5=>Jk j i.succ • z j X)]
    have h0 : Jk 0 i.succ=0:=nativeRotationGenerator_zero_row5 _ _ _
    rw [h0,zero_smul,zero_add]
    refine Finset.sum_congr rfl fun j _=>?_
    rw [show T (basisVec4 i) j=Jk j.succ i.succ from nativeRotationGenerator_spatial_entry5 _ _ j i]
  have hscomm (j : Fin 4) :
      N (z j.succ) X-nativeBundleDirectional4 (V j.succ) (A j.succ) (z i.succ) X=
        ∑ l : Fin 4,nativeSpatialBracketCoefficient4 S (basisVec4 i) (basisVec4 j) (retractSection S X) l • z l.succ X := by
    unfold N
    change nativeBundleDirectional4 v a (nativeBundleDirectional4 (V j.succ) (A j.succ) u) X-
      nativeBundleDirectional4 (V j.succ) (A j.succ) (nativeBundleDirectional4 v a u) X=_
    rw [ha,show A j.succ=fun _=>0 from nativeReferenceSpin_succ4 S g Ω₁ Ω₂ j,
      nativeOrdinaryDirectional_commutator4 (hdV i.succ) (hdV j.succ) hu,nativeReferenceBase_succ4,nativeReferenceBase_succ4,
      nativeReferenceSpatialDirection_bracket4 D hx.1]
    have he:=nativeReferenceSpatial_bundle_vector4 S g Ω₁ Ω₂ u X
      (nativeSpatialBracketCoefficient4 S (basisVec4 i) (basisVec4 j) (retractSection S X))
    unfold nativeBundleDirectional4 at he
    rw [_root_.zero_apply,add_zero] at he
    exact he
  have htime := nativeReferenceTime_frame_commutator4 D hx hu i.succ
  change nativeBundleDirectional4 (V 0) (A 0) (z i.succ) X-N (z 0) X=
    nativeReferenceNormal4 S i.succ X • z 0 X+(calR4 S g X)⁻¹ • ∑ j : Fin 5,J j i.succ • z j X at htime
  have hdc : fderiv ℝ (c 0) X (v X)=fderiv ℝ (E 0) X (v X) := by
    unfold E nativeMultiplierCoefficientError4
    rw [fderiv_fun_sub (hc 0) ((nativeLeadingCoefficient_smooth4 S g 0).contDiffAt hU |>.differentiableAt (by simp)),
      _root_.sub_apply,show nativeLeadingCoefficient4 S g 0=fun _=>p from funext fun _=>rfl,
      (hasFDerivAt_const p X).fderiv,_root_.zero_apply,sub_zero]
  have hsum :
      (∑ j : Fin 4,nativeBundleDirectional4 v a (fun y=>E j.succ y • z j.succ y) X)-
        ∑ j : Fin 4,E j.succ X • nativeBundleDirectional4 (V j.succ) (A j.succ) (z i.succ) X=
      ∑ j : Fin 4,fderiv ℝ (E j.succ) X (v X) • z j.succ X+
      ∑ l : Fin 4,(∑ j : Fin 4,E j.succ X*nativeSpatialBracketCoefficient4 S
        (basisVec4 i) (basisVec4 j) (retractSection S X) l) • z l.succ X := by
    rw [←Finset.sum_sub_distrib]
    simp_rw [nativeBundleDirectional_smul4 v a (hE _) (hz _)]
    change (∑ j : Fin 4,(fderiv ℝ (E j.succ) X (v X) • z j.succ X+
      E j.succ X • N (z j.succ) X-
      E j.succ X • nativeBundleDirectional4 (V j.succ) (A j.succ) (z i.succ) X))=_
    simp_rw [add_sub_assoc,←smul_sub,hscomm,Finset.sum_add_distrib,Finset.smul_sum,smul_smul]
    congr 1
    rw [Finset.sum_comm]
    simp only [Finset.sum_smul]
  have herr :
      (∑ j : Fin 5,nativeMultiplierSpatialCommError4 S g H i j X • z j X)=
        fderiv ℝ (E 0) X (v X) • z 0 X+
        (∑ j : Fin 4,fderiv ℝ (E j.succ) X (v X) • z j.succ X)+
        ∑ l : Fin 4,(∑ j : Fin 4,E j.succ X*nativeSpatialBracketCoefficient4 S
          (basisVec4 i) (basisVec4 j) (retractSection S X) l) • z l.succ X := by
    rw [Fin.sum_univ_succ,nativeMultiplierSpatialCommError_zero4]
    simp only [nativeMultiplierSpatialCommError_succ4,add_smul,Finset.sum_add_distrib, E,hv]
    abel
  have htime' : N (z 0) X-nativeBundleDirectional4 (V 0) (A 0) (z i.succ) X=
      -(nativeReferenceNormal4 S i.succ X • z 0 X+(calR4 S g X)⁻¹ • ∑ j : Fin 5,J j i.succ • z j X) := by
    rw [←htime]
    abel
  change N d X+(fderiv ℝ (c 0) X (v X) • z 0 X+c 0 X • N (z 0) X)-p • N k X+
    (∑ j : Fin 4,nativeBundleDirectional4 v a (fun y=>E j.succ y • z j.succ y) X)-
    (nativeBundleDirectional4 L (fun _=>0) (z i.succ) X+c 0 X • nativeBundleDirectional4 (V 0) (A 0) (z i.succ) X-
    p • nativeBundleDirectional4 T (fun _=>0) (z i.succ) X+
    ∑ j : Fin 4,E j.succ X • nativeBundleDirectional4 (V j.succ) (A j.succ) (z i.succ) X)=_
  calc
    _ = (N d X-nativeBundleDirectional4 L (fun _=>0) (z i.succ) X)+
        fderiv ℝ (c 0) X (v X) • z 0 X+
        c 0 X • (N (z 0) X-nativeBundleDirectional4 (V 0) (A 0) (z i.succ) X)-
        p • (N k X-nativeBundleDirectional4 T (fun _=>0) (z i.succ) X)+
        ((∑ j : Fin 4,nativeBundleDirectional4 v a (fun y=>E j.succ y • z j.succ y) X)-
          ∑ j : Fin 4,E j.succ X • nativeBundleDirectional4 (V j.succ) (A j.succ) (z i.succ) X) := by
      simp only [smul_sub]
      abel
    _ = _ := by
      rw [hdcomm,htime',htcomm,hsum,herr,←hdc]
      simp only [smul_neg,smul_add,smul_smul,neg_smul,zero_add]
      abel

end TruthMines.Results.FiveDimDegenerateHawkingRigidity

