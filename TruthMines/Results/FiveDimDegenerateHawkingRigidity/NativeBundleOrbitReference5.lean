/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.NativeBundleOrbitBoost5
public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.NativeReferenceBundleDirectional5
public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.NativeReferenceCoefficientBounds5

@[expose] public noncomputable section

open Filter Finset Function Matrix Set
open scoped ContDiff BigOperators InnerProductSpace Real Topology
open TruthMines.Core.Geometry.Lorentzian

namespace TruthMines.Results.FiveDimDegenerateHawkingRigidity
open TruthMines.Core.Geometry.Lorentzian.CoordinateTensor IKFive UnadaptedReslicing

/-- Actual reference first jets of the time-zero boosted section. -/
def nativeOrbitReferenceJet5 (S : CompactT2HorizonShell3) (g : Sym2Field5)
    (Ω₁ Ω₂ : ℝ) (u : Vec4 → NativeTensorFibre5 3) (X : Vec4) (j : Fin 5) :
    NativeTensorFibre5 3 :=
  nativeBundleDirectional4 (nativeReferenceBase4 S g Ω₁ Ω₂ j)
    (nativeReferenceSpin4 S g Ω₁ Ω₂ j) u X

private lemma orbitReferenceBase_zero5 (S : CompactT2HorizonShell3) (g : Sym2Field5)
    (a b : ℝ) (X : Vec4) :
    nativeReferenceBase4 S g a b 0 X =
      -(calR4 S g X)⁻¹ • stationaryTorusGen4 a b X := by
  unfold nativeReferenceBase4
  rw [nativeReferenceDerivativeCLM_apply5,proj4_embed4_5]
  have h0 : (basisVec5 0) 0 = 1 := by simp [basisVec5,EuclideanSpace.single]
  have hp : proj4 (basisVec5 0) = 0 := by
    ext i; fin_cases i <;> simp [basisVec5,EuclideanSpace.single,proj4,mkVec4]
  rw [h0,hp,one_div]
  have h : nativeReferenceSpatialDirection4 S g 0 X = 0 := by
    unfold nativeReferenceSpatialDirection4 nativeReferenceProductDirection4 CompactT2HorizonShell3.tangentProj4
    simp only [inner_zero_right,mul_zero,zero_smul,sub_zero]
    change (fderiv ℝ (nativeCalibratedRay4 S g) (nativeCollarCoordinates4 S g X)) (0 : ℝ×Vec4) = 0
    exact map_zero _
  rw [h,zero_sub,neg_smul]

private lemma orbitReferenceSpin_space5 (S : CompactT2HorizonShell3) (g : Sym2Field5)
    (a b : ℝ) (X : Vec4) (j : Fin 4) :
    nativeReferenceSpin4 (n:=3) S g a b j.succ X = 0 := by
  unfold nativeReferenceSpin4
  rw [nativeReferenceDerivativeMatrix_time_entry5]
  have h : (basisVec5 j.succ) 0 = 0 := by
    simp [basisVec5,EuclideanSpace.single]
  rw [h,zero_div]
  exact zero_smul ℝ (nativeTensorSlotCLM5 (n:=3) (nativeRotationGenerator5 a b))

private lemma orbitReferenceSpin_zero5 (S : CompactT2HorizonShell3) (g : Sym2Field5)
    (a b : ℝ) (X : Vec4) :
    nativeReferenceSpin4 (n:=3) S g a b 0 X =
      (calR4 S g X)⁻¹ • nativeTensorSlotCLM5 (nativeRotationGenerator5 a b) := by
  unfold nativeReferenceSpin4
  rw [nativeReferenceDerivativeMatrix_time_entry5]
  have h : (basisVec5 0) 0 = 1 := by simp [basisVec5,EuclideanSpace.single]
  rw [h,one_div]

private lemma nativeOrbitReferenceBase_sum5
    {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}
    (D : FiveDimMeridianOrthogonalHorizonData S g Ω₁ Ω₂)
    {X : Vec4} (hX : X∈S.U_shell) (a b : ℝ) :
    (∑ j : Fin 4, stationaryTorusGen4 a b (retractSection S X) j •
      nativeReferenceBase4 S g Ω₁ Ω₂ j.succ X) =
      stationaryTorusGen4 a b X := by
  let v := stationaryTorusGen4 a b (retractSection S X)
  let L := spatialProj45CLM.comp (nativeReferenceDerivativeCLM5 S g Ω₁ Ω₂ X)
  have hbase (j : Fin 4) : nativeReferenceBase4 S g Ω₁ Ω₂ j.succ X = L (basisVec5 j.succ) := by
    unfold nativeReferenceBase4 L
    rw [ContinuousLinearMap.comp_apply,spatialProj45CLM_apply]
  simp_rw [hbase,←map_smul]
  change (∑ j : Fin 4, L (v j • basisVec5 j.succ)) = _
  rw [←map_sum]
  have he : (∑ j : Fin 4,v j • basisVec5 j.succ)=embed4_5 0 v := by
    ext i; fin_cases i <;> simp [Fin.sum_univ_four,embed4_5,mkVec5,basisVec5,EuclideanSpace.single]
  rw [he]
  unfold L
  rw [ContinuousLinearMap.comp_apply,spatialProj45CLM_apply,nativeReferenceDerivativeCLM_apply5,proj4_embed4_5,embed4_5_zero,proj4_embed4_5,
    zero_div,zero_smul,sub_zero]
  exact nativeReferenceSpatialDirection_torus4 D hX a b

private lemma nativeOrbitLie_eq_slot5 (F : Tensor13Field5) (a b : ℝ)
    (x : Vec5) (i j k l : Fin 5) :
    lieDeriv13_5 (torusLinGen5 a b) F x i j k l =
      (∑ s : Fin 5,torusLinGen5 a b x s * pderiv5 s (fun z=>F z i j k l) x) -
      frameSlotAction5 (nativeRotationGenerator5 a b) (ikTensorField13_5 F x) i ![j,k,l] := by
  have h (p q : Fin 5) : pderiv5 q (fun z=>torusLinGen5 a b z p) x =
      nativeRotationGenerator5 a b p q := nativeRotationGenerator_entry5 a b x p q
  unfold lieDeriv13_5 frameSlotAction5
  simp only [h,Fin.sum_univ_three,ikTensorField13_5]
  have he (s : Fin 5) :
      (Function.update (![j,k,l] : Fin 3→Fin 5) 0 s)=![s,k,l] ∧
      (Function.update (![j,k,l] : Fin 3→Fin 5) 1 s)=![j,s,l] ∧
      (Function.update (![j,k,l] : Fin 3→Fin 5) 2 s)=![j,k,s] := by
    constructor
    · ext r; fin_cases r <;> simp [Function.update]
    · constructor <;> ext r <;> fin_cases r <;> simp [Function.update]
  simp_rw [(he _).1,(he _).2.1,(he _).2.2]
  have h2 (p q r : Fin 5) : (![p,q,r] : Fin 3→Fin 5) 2=r := rfl
  simp only [h2,Matrix.cons_val_zero,Matrix.cons_val_one]
  simp only [mul_comm (F x _ _ _ _) _]
  ring

private lemma nativeOrbitLie_pack5 {F : Tensor13Field5} {S : CompactT2HorizonShell3}
    (hF : ∀ i j k l, ContDiffOn ℝ (1 : ℕ∞) (fun z=>F z i j k l) S.collarDomain5)
    {X : Vec4} (hX : X∈S.U_shell) (a b : ℝ) :
    let u := fun z=>packNativeTensor5 (ikTensorField13_5 F (embed4_5 0 z))
    packNativeTensor5 (ikTensorField13_5 (lieDeriv13_5 (torusLinGen5 a b) F) (embed4_5 0 X)) =
      fderiv ℝ u X (stationaryTorusGen4 a b X) -
        nativeTensorSlotCLM5 (nativeRotationGenerator5 a b) (u X) := by
  intro u
  have hu : ContDiffOn ℝ (1 : ℕ∞) u S.U_shell := by
    refine contDiffOn_piLp' 2 fun p=>?_
    exact (hF p.1 (p.2 0) (p.2 1) (p.2 2)).comp
      (((embedSection_smooth : ContDiff ℝ ∞ (embed4_5 0)).of_le (by simp)).contDiffOn) (embedSection_maps S)
  have hdiff := (hu.contDiffAt (S.isOpen_shell.mem_nhds hX)).differentiableAt (by simp)
  ext p
  rcases p with ⟨i,v⟩
  let x := embed4_5 0 X
  have hx := embedSection_maps S hX
  have hfd := ((hF i (v 0) (v 1) (v 2)).contDiffAt (S.isOpen_collarDomain5.mem_nhds hx)).differentiableAt (by simp)
  have hv : ![v 0,v 1,v 2]=v := by ext r; fin_cases r <;> rfl
  have hZ : torusLinGen5 a b x=embed4_5 0 (stationaryTorusGen4 a b X) := by
    change nativeTorusVector5 a b x=_
    rw [nativeTorusVector_eq5,show proj4 x=X from proj4_embed4_5 _ _]
  simp only [PiLp.sub_apply,nativeTensorFibre_fderiv_apply5 hdiff,nativeTensorSlotCLM_apply5]
  change lieDeriv13_5 (torusLinGen5 a b) F x i (v 0) (v 1) (v 2) =
    fderiv ℝ (fun z=>F (embed4_5 0 z) i (v 0) (v 1) (v 2)) X (stationaryTorusGen4 a b X) -
      frameSlotAction5 (nativeRotationGenerator5 a b) (ikTensorField13_5 F x) i v
  rw [nativeOrbitLie_eq_slot5,hv,nativeReferenceSlice_fderiv5 hfd]
  rw [Fin.sum_univ_succ,hZ,embed4_5_zero,zero_mul,zero_add]
  rfl

/-- Exact reference representation of an arbitrary axial Lie derivative,
including its full fixed tensor-slot spin. -/
theorem nativeOrbitLie_reference5
    {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}
    (D : FiveDimMeridianOrthogonalHorizonData S g Ω₁ Ω₂)
    {F : Tensor13Field5}
    (hF : ∀ i j k l, ContDiffOn ℝ (1 : ℕ∞) (fun z=>F z i j k l) S.collarDomain5)
    {X : Vec4} (hX : X∈S.U_shell) (a b : ℝ) :
    let u := fun z=>packNativeTensor5 (ikTensorField13_5 F (embed4_5 0 z))
    packNativeTensor5 (ikTensorField13_5 (lieDeriv13_5 (torusLinGen5 a b) F) (embed4_5 0 X)) =
      (∑ j : Fin 4,stationaryTorusGen4 a b (retractSection S X) j •
        nativeOrbitReferenceJet5 S g Ω₁ Ω₂ u X j.succ) -
      nativeTensorSlotCLM5 (nativeRotationGenerator5 a b) (u X) := by
  intro u
  rw [nativeOrbitLie_pack5 hF hX]
  congr 1
  simp only [nativeOrbitReferenceJet5,nativeBundleDirectional4,orbitReferenceSpin_space5,
    _root_.zero_apply,add_zero,←map_smul,←map_sum]
  rw [nativeOrbitReferenceBase_sum5 D hX]

/-- The singular zeroth reference derivative is exactly minus the
stationary torus Lie derivative divided by the signed calibrated radius. -/
theorem nativeOrbitLie_stationary_eq5
    {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}
    {F : Tensor13Field5}
    (hF : ∀ i j k l, ContDiffOn ℝ (1 : ℕ∞) (fun z=>F z i j k l) S.collarDomain5)
    {X : Vec4} (hX : X∈nativeSignedShell4 S) :
    let u := fun z=>packNativeTensor5 (ikTensorField13_5 F (embed4_5 0 z))
    packNativeTensor5 (ikTensorField13_5 (lieDeriv13_5 (torusLinGen5 Ω₁ Ω₂) F) (embed4_5 0 X)) =
      -(calR4 S g X) • nativeOrbitReferenceJet5 S g Ω₁ Ω₂ u X 0 := by
  intro u
  rw [nativeOrbitLie_pack5 hF hX.1]
  unfold nativeOrbitReferenceJet5 nativeBundleDirectional4
  rw [orbitReferenceBase_zero5,orbitReferenceSpin_zero5,map_smul]
  simp only [_root_.smul_apply,smul_add,smul_smul,neg_mul,mul_neg]
  have hρ : calR4 S g X≠0 := div_ne_zero hX.2 (collingFactor4_pos S g X).ne'
  rw [mul_inv_cancel₀ hρ,neg_neg,one_smul,neg_smul,one_smul,sub_eq_add_neg]

/-- Full tensor norm estimate in nonsingular reference first jets. -/
theorem nativeOrbitLie_reference_norm_le5
    {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}
    (D : FiveDimMeridianOrthogonalHorizonData S g Ω₁ Ω₂)
    {F : Tensor13Field5}
    (hF : ∀ i j k l, ContDiffOn ℝ (1 : ℕ∞) (fun z=>F z i j k l) S.collarDomain5)
    {X : Vec4} (hX : X∈S.U_shell) (a b : ℝ) :
    let u := fun z=>packNativeTensor5 (ikTensorField13_5 F (embed4_5 0 z))
    ‖packNativeTensor5 (ikTensorField13_5 (lieDeriv13_5 (torusLinGen5 a b) F) (embed4_5 0 X))‖ ≤
      (∑ j : Fin 4,|stationaryTorusGen4 a b (retractSection S X) j| *
        ‖nativeOrbitReferenceJet5 S g Ω₁ Ω₂ u X j.succ‖) +
      ‖nativeTensorSlotCLM5 (n:=3) (nativeRotationGenerator5 a b)‖ * ‖u X‖ := by
  intro u
  rw [nativeOrbitLie_reference5 D hF hX a b]
  refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
  · refine (norm_sum_le _ _).trans ?_
    simp only [norm_smul,Real.norm_eq_abs]
    exact le_rfl
  · exact ContinuousLinearMap.le_opNorm _ _

/-- The reference comparison has a uniform constant over the entire
compact toroidal section, including the two collapsed axes. -/
theorem nativeOrbitLie_reference_uniform5
    {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}
    (D : FiveDimMeridianOrthogonalHorizonData S g Ω₁ Ω₂) (a b : ℝ) :
    ∃ C : ℝ, 0≤C ∧ ∀ (F : Tensor13Field5),
      (∀ i j k l, ContDiffOn ℝ (1 : ℕ∞) (fun z=>F z i j k l) S.collarDomain5) →
      ∀ X∈S.U_shell,
      let u := fun z=>packNativeTensor5 (ikTensorField13_5 F (embed4_5 0 z))
      ‖packNativeTensor5 (ikTensorField13_5 (lieDeriv13_5 (torusLinGen5 a b) F) (embed4_5 0 X))‖ ≤
        C*((∑ j : Fin 4,‖nativeOrbitReferenceJet5 S g Ω₁ Ω₂ u X j.succ‖)+‖u X‖) := by
  have hgen : Continuous (stationaryTorusGen4 a b) := by
    rw [←funext (nativeTorusGeneratorCLM_apply4 a b)]
    exact (nativeTorusGeneratorCLM4 a b).continuous
  have hb (j : Fin 4) : ∃ M : ℝ, ∀ q∈S.crossSectionSet3, |stationaryTorusGen4 a b q j|≤M := by
    have hf : Continuous (fun q=>stationaryTorusGen4 a b q j) := (proj4CLM j).continuous.comp hgen
    obtain ⟨M,hM⟩ := (compact_crossSection S).exists_bound_of_continuousOn hf.continuousOn
    exact ⟨M,fun q hq=>by simpa only [Real.norm_eq_abs] using hM q hq⟩
  choose M hM using hb
  let T := ‖nativeTensorSlotCLM5 (n:=3) (nativeRotationGenerator5 a b)‖
  let C := (∑ j : Fin 4,|M j|)+T
  have hC : 0≤C := add_nonneg (Finset.sum_nonneg fun j _=>abs_nonneg _) (norm_nonneg _)
  have hcoef (j : Fin 4) (q : Vec4) (hq : q∈S.crossSectionSet3) :
      |stationaryTorusGen4 a b q j|≤C := by
    refine (hM j q hq).trans ((le_abs_self _).trans ?_)
    have ht : |M j|≤∑ l : Fin 4,|M l| :=
      Finset.single_le_sum (fun l _=>abs_nonneg (M l)) (Finset.mem_univ j)
    exact ht.trans (le_add_of_nonneg_right (norm_nonneg _))
  refine ⟨C,hC,fun F hF X hX=>?_⟩
  intro u
  refine (nativeOrbitLie_reference_norm_le5 D hF hX a b).trans ?_
  change (∑ j : Fin 4, |stationaryTorusGen4 a b (retractSection S X) j| *
      ‖nativeOrbitReferenceJet5 S g Ω₁ Ω₂ u X j.succ‖) + T*‖u X‖≤_
  rw [mul_add,Finset.mul_sum]
  exact add_le_add (Finset.sum_le_sum fun j _=>mul_le_mul_of_nonneg_right
    (hcoef j _ (retractSection_mem S hX)) (norm_nonneg _))
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (Finset.sum_nonneg fun j _=>abs_nonneg (M j))) (norm_nonneg _))

end TruthMines.Results.FiveDimDegenerateHawkingRigidity
