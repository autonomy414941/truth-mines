/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.NativeReferenceDivergenceBound5

@[expose] public noncomputable section

open Filter Finset Function Matrix Set
open scoped ContDiff BigOperators InnerProductSpace Real Topology
open TruthMines.Core.Geometry.Lorentzian

namespace TruthMines.Results.FiveDimDegenerateHawkingRigidity
open UnadaptedReslicing

lemma nativeMultiplierBase_decompose4
    {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}
    (D : FiveDimMeridianOrthogonalHorizonData S g Ω₁ Ω₂) (H : Sym2Field5)
    {X : Vec4} (hx : X∈S.U_shell) :
    let V:=nativeReferenceBase4 S g Ω₁ Ω₂
    let c:=nativeMultiplierCoefficient4 S H
    let E:=nativeMultiplierCoefficientError4 S g H
    nativeBundleMultiplierBase4 V c X=nativeEulerRadial4 S X+c 0 X • V 0 X-
      (collingPosConst5 S g)⁻¹ • calibratedDrift4 S g X+
      ∑ j : Fin 4,E j.succ X • V j.succ X := by
  intro V c E
  have he(j : Fin 4) : c j.succ X=nativeReferenceNormal4 S j.succ X-
      (collingPosConst5 S g)⁻¹*calibratedDrift4 S g (retractSection S X) j+E j.succ X := by
    unfold E nativeMultiplierCoefficientError4 c
    rw [nativeLeadingCoefficient_succ4]
    ring
  have hn:=nativeReferenceNormal_direction4 D hx
  unfold nativeBundleMultiplierBase4 at hn
  rw [Fin.sum_univ_succ,nativeReferenceNormal_zero4,zero_smul,zero_add] at hn
  have hk : (∑ j : Fin 4,calibratedDrift4 S g (retractSection S X) j • V j.succ X)=calibratedDrift4 S g X := by
    simp only [V,nativeReferenceBase_succ4]
    rw [←nativeReferenceSpatialDirection_sum4,←vec4_eq_sum_basis]
    unfold calibratedDrift4
    exact nativeReferenceSpatialDirection_torus4 D hx _ _
  unfold nativeBundleMultiplierBase4
  rw [Fin.sum_univ_succ]
  simp only [he,add_smul,sub_smul,mul_smul,Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.smul_sum]
  rw [hn,hk]
  abel

lemma nativeMultiplierDirectional_decompose4 {n : ℕ}
    {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}
    (D : FiveDimMeridianOrthogonalHorizonData S g Ω₁ Ω₂) (H : Sym2Field5)
    (u : Vec4→NativeTensorFibre5 n) {X : Vec4} (hx : X∈S.U_shell) :
    let V:=nativeReferenceBase4 S g Ω₁ Ω₂
    let A:=nativeReferenceSpin4 (n:=n) S g Ω₁ Ω₂
    let c:=nativeMultiplierCoefficient4 S H
    let E:=nativeMultiplierCoefficientError4 S g H
    nativeBundleDirectional4 (nativeBundleMultiplierBase4 V c) (nativeBundleMultiplierSpin4 A c) u X=
      nativeBundleDirectional4 (nativeEulerRadial4 S) (fun _=>0) u X+
      c 0 X • nativeBundleDirectional4 (V 0) (A 0) u X-
      (collingPosConst5 S g)⁻¹ • nativeBundleDirectional4 (calibratedDrift4 S g) (fun _=>0) u X+
      ∑ j : Fin 4,E j.succ X • nativeBundleDirectional4 (V j.succ) (A j.succ) u X := by
  intro V A c E
  have hspin : nativeBundleMultiplierSpin4 A c X=c 0 X • A 0 X := by
    unfold nativeBundleMultiplierSpin4
    rw [Fin.sum_univ_succ]
    have h (j : Fin 4) : A j.succ X=0:=by change nativeReferenceSpin4 (n:=n) S g Ω₁ Ω₂ j.succ X=0; rw [nativeReferenceSpin_succ4]; rfl
    simp [h]
  unfold nativeBundleDirectional4
  rw [nativeMultiplierBase_decompose4 D H hx,hspin]
  simp only [map_add,map_sub,map_smul,map_sum,_root_.smul_apply,_root_.zero_apply,add_zero,smul_add,
    Finset.sum_add_distrib]
  have h (j : Fin 4) : A j.succ X=0:=by change nativeReferenceSpin4 (n:=n) S g Ω₁ Ω₂ j.succ X=0; rw [nativeReferenceSpin_succ4]; rfl
  simp only [h,_root_.zero_apply,smul_zero,Finset.sum_const_zero,add_zero]
  abel

lemma nativeBundleDirectional_congr4 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (V : Vec4→Vec4) (A : Vec4→E→L[ℝ]E) {u v : Vec4→E} {x : Vec4}
    (h : u=ᶠ[𝓝 x] v) :
    nativeBundleDirectional4 V A u x=nativeBundleDirectional4 V A v x := by
  unfold nativeBundleDirectional4
  rw [h.fderiv_eq,h.eq_of_nhds]

lemma nativeBundleDirectional_add4 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (V : Vec4→Vec4) (A : Vec4→E→L[ℝ]E) {u v : Vec4→E} {x : Vec4}
    (hu : DifferentiableAt ℝ u x) (hv : DifferentiableAt ℝ v x) :
    nativeBundleDirectional4 V A (fun y=>u y+v y) x=
      nativeBundleDirectional4 V A u x+nativeBundleDirectional4 V A v x := by
  unfold nativeBundleDirectional4
  rw [fderiv_fun_add hu hv,_root_.add_apply,map_add]
  abel

lemma nativeBundleDirectional_sub4 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (V : Vec4→Vec4) (A : Vec4→E→L[ℝ]E) {u v : Vec4→E} {x : Vec4}
    (hu : DifferentiableAt ℝ u x) (hv : DifferentiableAt ℝ v x) :
    nativeBundleDirectional4 V A (fun y=>u y-v y) x=
      nativeBundleDirectional4 V A u x-nativeBundleDirectional4 V A v x := by
  unfold nativeBundleDirectional4
  rw [fderiv_fun_sub hu hv,_root_.sub_apply,map_sub]
  abel

lemma nativeOrdinaryDirectional_commutator4 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E]
    {X Y : Vec4→Vec4} {u : Vec4→E} {x : Vec4}
    (hX : DifferentiableAt ℝ X x) (hY : DifferentiableAt ℝ Y x)
    (hu : ContDiffAt ℝ 2 u x) :
    nativeBundleDirectional4 X (fun _=>0) (nativeBundleDirectional4 Y (fun _=>0) u) x-
      nativeBundleDirectional4 Y (fun _=>0) (nativeBundleDirectional4 X (fun _=>0) u) x=
      fderiv ℝ u x (VectorField.lieBracket ℝ X Y x) := by
  rw [nativeBundleDirectional_commutator4 hX hY (differentiableAt_const _) (differentiableAt_const _) hu]
  simp

end TruthMines.Results.FiveDimDegenerateHawkingRigidity

