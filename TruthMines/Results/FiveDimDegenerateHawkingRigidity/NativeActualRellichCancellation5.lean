/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.NativeActualRellichMatrix5

@[expose] public noncomputable section

open Filter Finset Function Matrix Set
open scoped ContDiff BigOperators InnerProductSpace Real Topology
open TruthMines.Core.Geometry.Lorentzian

namespace TruthMines.Results.FiveDimDegenerateHawkingRigidity
open UnadaptedReslicing

/-- The full true bundle commutator in the reference frame; the only
singular terms are common rotations of the differentiation index. -/
theorem nativeMultiplier_commutator_matrix4 {n : ℕ}
    {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}
    (D : FiveDimMeridianOrthogonalHorizonData S g Ω₁ Ω₂)
    {H : Sym2Field5} (hH : ∀ i j,ContDiffOn ℝ ∞ (fun z=>H z i j) S.collarDomain5)
    {u : Vec4→NativeTensorFibre5 n} {X : Vec4} (hx : X∈nativeSignedShell4 S)
    (hu : ContDiffAt ℝ 2 u X) (i : Fin 5) :
    let V:=nativeReferenceBase4 S g Ω₁ Ω₂
    let A:=nativeReferenceSpin4 (n:=n) S g Ω₁ Ω₂
    let c:=nativeMultiplierCoefficient4 S H
    let W:=nativeBundleMultiplierBase4 V c
    let K:=nativeBundleMultiplierSpin4 A c
    let z:=fun i=>nativeBundleDirectional4 (V i) (A i) u X
    let J:=nativeRotationGenerator5 Ω₁ Ω₂
    let Jk:=nativeRotationGenerator5 (-collingCalibratedTorusTwist5 S g 0 0) (-collingCalibratedTorusTwist5 S g 0 1)
    let L:=nativeRellichRemainderMatrix5 (nativeMultiplierRadial4 S H X) (c 0 X)
      (fun i=>nativeReferenceNormal4 S i X) (nativeMultiplierCommErrorMatrix4 S g Ω₁ Ω₂ H X)
    nativeBundleDirectional4 (V i) (A i) (nativeBundleDirectional4 W K u) X-
      nativeBundleDirectional4 W K (nativeBundleDirectional4 (V i) (A i) u) X=
      (c 0 X*(calR4 S g X)⁻¹) • (∑ j : Fin 5,J i j • z j)+
      (collingPosConst5 S g)⁻¹ • (∑ j : Fin 5,Jk i j • z j)+
      ∑ j : Fin 5,L i j • z j := by
  intro V A c W K z J Jk L
  let a:=c 0 X*(calR4 S g X)⁻¹
  let p:=(collingPosConst5 S g)⁻¹
  let h:=nativeMultiplierRadial4 S H X
  let E:=nativeMultiplierCommErrorMatrix4 S g Ω₁ Ω₂ H X
  have hL (i : Fin 5) : (∑ j : Fin 5,L i j • z j)=
      ((if i=0 then h else 0)-c 0 X*nativeReferenceNormal4 S i X) • z 0+
        ∑ j : Fin 5,E i j • z j := by
    unfold L nativeRellichRemainderMatrix5
    simp only [add_smul,Finset.sum_add_distrib]
    simp only [Fin.sum_univ_five]
    norm_num
    rfl
  rw [hL]
  refine Fin.cases ?_ (fun i=>?_) i
  · have ht:=nativeMultiplierTime_commutator4 D hH hx hu
    change nativeBundleDirectional4 (V 0) (A 0) (nativeBundleDirectional4 W K u) X-
      nativeBundleDirectional4 W K (nativeBundleDirectional4 (V 0) (A 0) u) X=
      h • z 0-(calR4 S g X)⁻¹ • ∑ j : Fin 5,(nativeLieContravariantMatrix5 (nativeTorusVector5 Ω₁ Ω₂) H (embed4_5 0 X) *ᵥ
        (fun l=>nativeReferenceNormal4 S l X)) j • z j at ht
    rw [ht]
    have hJ (j : Fin 5):J 0 j=0:=nativeRotationGenerator_zero_row5 _ _ _
    have hK (j : Fin 5):Jk 0 j=0:=nativeRotationGenerator_zero_row5 _ _ _
    simp only [hJ,hK,zero_smul,Finset.sum_const_zero,smul_zero,zero_add,nativeReferenceNormal_zero4,ite_true,mul_zero,sub_zero]
    unfold E nativeMultiplierCommErrorMatrix4
    simp only [Fin.cases_zero,nativeMultiplierTimeError4,neg_mul,neg_smul,Finset.sum_neg_distrib,Finset.smul_sum,smul_smul]
    abel
  · have hs:=nativeMultiplierSpatial_commutator4 D hH hx hu i
    change nativeBundleDirectional4 (V i.succ) (A i.succ) (nativeBundleDirectional4 W K u) X-
      nativeBundleDirectional4 W K (nativeBundleDirectional4 (V i.succ) (A i.succ) u) X=
      -(c 0 X*nativeReferenceNormal4 S i.succ X) • z 0-a • (∑ j : Fin 5,J j i.succ • z j)-
      p • (∑ j : Fin 5,Jk j i.succ • z j)+
      ∑ j : Fin 5,nativeMultiplierSpatialCommError4 S g H i j X • z j at hs
    rw [hs]
    have hJ (j : Fin 5) : J j i.succ=-J i.succ j:=congrFun (congrFun (nativeRotationGenerator_skew5 Ω₁ Ω₂) i.succ) j
    have hK (j : Fin 5) : Jk j i.succ=-Jk i.succ j:=congrFun (congrFun (nativeRotationGenerator_skew5 _ _) i.succ) j
    simp only [hJ,hK,neg_smul,Finset.sum_neg_distrib,smul_neg,sub_neg_eq_add,Fin.succ_ne_zero,ite_false,zero_sub]
    unfold E nativeMultiplierCommErrorMatrix4
    simp only [Fin.cases_succ]
    change _=a • (∑ j : Fin 5,J i.succ j • z j)+p • (∑ j : Fin 5,Jk i.succ j • z j)+_
    abel

/-- Literal first-order part of the integrated Rellich interior in
the physical boost fibre, after the exact rotation cancellation. -/
theorem nativeActualRellich_firstOrder4 {n : ℕ}
    {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}
    (D : FiveDimMeridianOrthogonalHorizonData S g Ω₁ Ω₂)
    {H : Sym2Field5} (hH : ∀ i j,ContDiffOn ℝ ∞ (fun z=>H z i j) S.collarDomain5)
    {u : Vec4→NativeTensorFibre5 n} {X : Vec4} (hx : X∈nativeSignedShell4 S)
    (hu : ContDiffAt ℝ 2 u X) (hS : (H (embed4_5 0 X)).IsSymm) (b : ℝ) :
    let V:=nativeReferenceBase4 S g Ω₁ Ω₂
    let A:=nativeReferenceSpin4 (n:=n) S g Ω₁ Ω₂
    let c:=nativeMultiplierCoefficient4 S H
    let W:=nativeBundleMultiplierBase4 V c
    let K:=nativeBundleMultiplierSpin4 A c
    let z:=fun i=>nativeBundleDirectional4 (V i) (A i) u X
    let F:=fun i=>∑ j : Fin 5,H (embed4_5 0 X) i j • z j
    let comm:=fun i=>nativeBundleDirectional4 (V i) (A i) (nativeBundleDirectional4 W K u) X-
      nativeBundleDirectional4 W K (nativeBundleDirectional4 (V i) (A i) u) X
    let j:=nativeWeightedVectorDivergence4 (nativeLogDensity4 S) W X
    let dmetric:=∑ i : Fin 5,∑ k : Fin 5,fderiv ℝ (fun y=>H (embed4_5 0 y) i k) X (W X)*⟪z i,z k⟫_ℝ
    (1/2:ℝ)*dmetric+(j/2+b)*(∑ i,⟪F i,z i⟫_ℝ)-∑ i,⟪F i,comm i⟫_ℝ=
      ∑ i : Fin 5,∑ k : Fin 5,nativeActualRellichMatrix4 S g Ω₁ Ω₂ H b X i k*⟪z i,z k⟫_ℝ := by
  intro V A c W K z F comm j dmetric
  let J:=nativeRotationGenerator5 Ω₁ Ω₂
  let Jk:=nativeRotationGenerator5 (-collingCalibratedTorusTwist5 S g 0 0) (-collingCalibratedTorusTwist5 S g 0 1)
  let M:=H (embed4_5 0 X)
  let P:=nativeMultiplierMetricError4 S g Ω₁ Ω₂ H X
  let L:=nativeRellichRemainderMatrix5 (nativeMultiplierRadial4 S H X) (c 0 X)
      (fun i=>nativeReferenceNormal4 S i X) (nativeMultiplierCommErrorMatrix4 S g Ω₁ Ω₂ H X)
  let a:=c 0 X*(calR4 S g X)⁻¹
  let p:=(collingPosConst5 S g)⁻¹
  have hM (i k : Fin 5):M i k=M k i:=(congrFun (congrFun hS i) k).symm
  have hJ (i k : Fin 5):J i k= -J k i:=congrFun (congrFun (nativeRotationGenerator_skew5 Ω₁ Ω₂) k) i
  have hK (i k : Fin 5):Jk i k= -Jk k i:=congrFun (congrFun (nativeRotationGenerator_skew5 _ _) k) i
  have hc (i : Fin 5): comm i=a • (∑ k,J i k • z k)+p • (∑ k,Jk i k • z k)+∑ k,L i k • z k :=
    nativeMultiplier_commutator_matrix4 D hH hx hu i
  have hd (i k : Fin 5): fderiv ℝ (fun y=>H (embed4_5 0 y) i k) X (W X)=
      -a*(J*M-M*J) i k-p*(Jk*M-M*Jk) i k+P i k :=
    nativeMultiplierMetric_rotation4 D hH hx i k
  unfold dmetric
  simp only [hd]
  exact nativePrincipalRellich_rotation_cancel5 M J Jk P L z comm a p b j hM hJ hK hc

end TruthMines.Results.FiveDimDegenerateHawkingRigidity

