/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.NativeRayJacobian5
public import Mathlib.Analysis.Calculus.VectorField

@[expose] public noncomputable section

open Filter Finset Function Matrix Set
open scoped ContDiff BigOperators InnerProductSpace Real Topology
open TruthMines.Core.Geometry.Lorentzian

namespace TruthMines.Results.FiveDimDegenerateHawkingRigidity
open UnadaptedReslicing

/-- The actual calibrated ray map, defined in a neighborhood of
the section also in the ambient angular variable. -/
def nativeCalibratedRay4 (S : CompactT2HorizonShell3) (g : Sym2Field5) (p : ℝ×Vec4) : Vec4 :=
  p.2+(collingFactor4 S g p.2*p.1) • S.gradR4 p.2

lemma nativeCalibratedRay_comp4 (S : CompactT2HorizonShell3) (g : Sym2Field5) {X : Vec4}
    (hx : X∈S.U_shell) : nativeCalibratedRay4 S g (nativeCollarCoordinates4 S g X)=X := by
  change retractSection S X+(collingFactor4 S g (retractSection S X)*calR4 S g X) •
    S.gradR4 (retractSection S X)=X
  rw [collingFactor4_retract5 S g hx]
  have h : collingFactor4 S g X * calR4 S g X=S.r_fn X := by
    unfold calR4
    field_simp [(collingFactor4_pos S g X).ne']
  rw [h]
  exact S.retract_ray_eq X hx

lemma nativeCalibratedRay_smooth4
    {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}
    (D : FiveDimMeridianOrthogonalHorizonData S g Ω₁ Ω₂) :
    ContDiffOn ℝ ∞ (nativeCalibratedRay4 S g) ((univ : Set ℝ)×ˢ S.U_shell) :=
  contDiffOn_snd.add ((((contDiffOn_collingFactor4 D).comp contDiffOn_snd fun _ hp=>hp.2).mul
    contDiffOn_fst).smul (S.contDiffOn_gradR4.comp contDiffOn_snd fun _ hp=>hp.2))

lemma nativeCalibratedRay_deriv_left_inverse4
    {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}
    (D : FiveDimMeridianOrthogonalHorizonData S g Ω₁ Ω₂) {X : Vec4} (hx : X∈S.U_shell) :
    (fderiv ℝ (nativeCalibratedRay4 S g) (nativeCollarCoordinates4 S g X)).comp
      (fderiv ℝ (nativeCollarCoordinates4 S g) X)=ContinuousLinearMap.id ℝ Vec4 := by
  have hp : nativeCollarCoordinates4 S g X∈(univ : Set ℝ)×ˢ S.U_shell :=
    ⟨mem_univ _, (retractSection_mem S hx).1⟩
  have h1:=(((nativeCalibratedRay_smooth4 D).contDiffAt ((isOpen_univ.prod S.isOpen_shell).mem_nhds hp)).differentiableAt (by simp))
  have h2:=(((nativeCollarCoordinates_smooth5 D).contDiffAt (S.isOpen_shell.mem_nhds hx)).differentiableAt (by simp))
  have he : nativeCalibratedRay4 S g ∘ nativeCollarCoordinates4 S g=ᶠ[𝓝 X] id := by
    filter_upwards [S.isOpen_shell.mem_nhds hx] with z hz
    exact nativeCalibratedRay_comp4 S g hz
  rw [←fderiv_comp X h1 h2,he.fderiv_eq,fderiv_id]

/-- Logarithmic radial and tangential reference derivative with
the ambient angular frame chosen once on the horizon section. -/
def nativeReferenceProductDirection4 (S : CompactT2HorizonShell3) (w : Vec4) (p : ℝ×Vec4) :
    ℝ×Vec4 :=
  (p.1*⟪S.gradR4 p.2,w⟫_ℝ,S.tangentProj4 p.2 w)

def nativeReferenceSpatialDirection4 (S : CompactT2HorizonShell3) (g : Sym2Field5) (w : Vec4)
    (X : Vec4) : Vec4 :=
  let p:=nativeCollarCoordinates4 S g X
  fderiv ℝ (nativeCalibratedRay4 S g) p (nativeReferenceProductDirection4 S w p)

lemma nativeReferenceProductDirection_smooth4 (S : CompactT2HorizonShell3) (w : Vec4) :
    ContDiffOn ℝ ∞ (nativeReferenceProductDirection4 S w) ((univ : Set ℝ)×ˢ S.U_shell) := by
  have hn : ContDiffOn ℝ ∞ (fun p : ℝ×Vec4=>S.gradR4 p.2) ((univ : Set ℝ)×ˢ S.U_shell) :=
    S.contDiffOn_gradR4.comp contDiffOn_snd fun _ hp=>hp.2
  have h := contDiffOn_fst.mul (hn.inner ℝ (contDiffOn_const (c:=w)))
  have hm : MapsTo (Prod.snd : ℝ×Vec4→Vec4) ((univ : Set ℝ)×ˢ S.U_shell) S.U_shell := fun _ hp=>hp.2
  have hP := (((tangentProj4CLM_smooth S).comp contDiffOn_snd hm).clm_apply (contDiffOn_const (c:=w)))
  change ContDiffOn ℝ ∞ (fun p : ℝ×Vec4=>(p.1*⟪S.gradR4 p.2,w⟫_ℝ,S.tangentProj4 p.2 w)) _
  simpa only [Function.comp_apply,tangentProj4CLM_apply] using h.prodMk hP

lemma nativeReferenceSpatialDirection_smooth4
    {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}
    (D : FiveDimMeridianOrthogonalHorizonData S g Ω₁ Ω₂) (w : Vec4) :
    ContDiffOn ℝ ∞ (nativeReferenceSpatialDirection4 S g w) S.U_shell := by
  have hm : MapsTo (nativeCollarCoordinates4 S g) S.U_shell ((univ : Set ℝ)×ˢ S.U_shell) :=
    fun _ hx=>⟨mem_univ _, (retractSection_mem S hx).1⟩
  exact (((nativeCalibratedRay_smooth4 D).fderiv_of_isOpen (isOpen_univ.prod S.isOpen_shell) (by simp)).comp
      (nativeCollarCoordinates_smooth5 D) hm).clm_apply
        ((nativeReferenceProductDirection_smooth4 S w).comp (nativeCollarCoordinates_smooth5 D) hm)

lemma nativeReferenceProduct_change4 (S : CompactT2HorizonShell3) (g : Sym2Field5)
    {X : Vec4} (hx : X∈S.U_shell) (w : Vec4) :
    nativeReferenceProductDirection4 S (nativeSpatialReferenceCLM4 S X w) (nativeCollarCoordinates4 S g X)=
      (calR4 S g X*⟪S.gradR4 X,w⟫_ℝ,fderiv ℝ (retractSection S) X w) := by
  let q:=retractSection S X
  let Y:=fderiv ℝ (retractSection S) X w
  have hq:=retractSection_mem S hx
  have hn : S.gradR4 X=S.gradR4 q:=gradR4_retract_eq S hx
  have hY : S.tangentProj4 q Y=Y := by
    rw [←tangentProj4CLM_apply]
    exact retractSection_deriv_tangent S hx w
  have hYt : ⟪S.gradR4 q,Y⟫_ℝ=0 := by
    have he:=S.inner_gradR4_tangentProj4 hq.1 Y
    rwa [hY] at he
  rw [nativeSpatialReferenceCLM_apply4]
  change (calR4 S g X*⟪S.gradR4 q,Y+⟪S.gradR4 X,w⟫_ℝ • S.gradR4 X⟫_ℝ,
    S.tangentProj4 q (Y+⟪S.gradR4 X,w⟫_ℝ • S.gradR4 X))=_
  rw [hn,inner_add_right,hYt,real_inner_smul_right,S.inner_gradR4_self hq.1,mul_one,zero_add,
    ←tangentProj4CLM_apply,map_add,map_smul,tangentProj4CLM_normal S hq.1,smul_zero,add_zero,tangentProj4CLM_apply,hY]

lemma nativeReferenceSpatialDirection_change4
    {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}
    (D : FiveDimMeridianOrthogonalHorizonData S g Ω₁ Ω₂) {X : Vec4} (hx : X∈S.U_shell) (w : Vec4) :
    nativeReferenceSpatialDirection4 S g (nativeSpatialReferenceCLM4 S X w) X=
      calibratedBoostSpatial4 S X (collingFactor4 S g X) (calR4 S g X) (fderiv ℝ (collingFactor4 S g) X) w := by
  simp only [nativeReferenceSpatialDirection4]
  rw [nativeReferenceProduct_change4 S g hx,←nativeCollarCoordinates_boost_deriv5 D hx w]
  rw [←ContinuousLinearMap.comp_apply,nativeCalibratedRay_deriv_left_inverse4 D hx,ContinuousLinearMap.id_apply]

lemma nativeSpatialReference_ray_right_inverse4 (S : CompactT2HorizonShell3) {X : Vec4} (hx : X∈S.U_shell) (w : Vec4) :
    nativeSpatialReferenceCLM4 S X (nativeRayJacobianCLM4 S X w)=w := by
  have h := nativeRayJacobian_inverse4 S hx
  have hI : Function.Injective (nativeSpatialReferenceCLM4 S X) := by
    intro u v huv
    have he:=congrArg (nativeRayJacobianCLM4 S X) huv
    change (nativeRayJacobianCLM4 S X).comp (nativeSpatialReferenceCLM4 S X) u=
      (nativeRayJacobianCLM4 S X).comp (nativeSpatialReferenceCLM4 S X) v at he
    rwa [h] at he
  obtain ⟨v,rfl⟩ := (LinearMap.injective_iff_surjective.mp (show Function.Injective
    ((nativeSpatialReferenceCLM4 S X).toLinearMap) from hI)) w
  change nativeSpatialReferenceCLM4 S X (((nativeRayJacobianCLM4 S X).comp (nativeSpatialReferenceCLM4 S X)) v)=_
  rw [h,ContinuousLinearMap.id_apply]
  rfl

/-- Genuine pushforward relation for the calibrated reference
direction, including the normal component and the axes. -/
lemma nativeReferenceSpatialDirection_push4
    {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}
    (D : FiveDimMeridianOrthogonalHorizonData S g Ω₁ Ω₂) {X : Vec4} (hx : X∈S.U_shell) (w : Vec4) :
    fderiv ℝ (nativeCollarCoordinates4 S g) X (nativeReferenceSpatialDirection4 S g w X)=
      nativeReferenceProductDirection4 S w (nativeCollarCoordinates4 S g X) := by
  let v:=nativeRayJacobianCLM4 S X w
  have he : nativeSpatialReferenceCLM4 S X v=w:=nativeSpatialReference_ray_right_inverse4 S hx w
  rw [←he,nativeReferenceSpatialDirection_change4 D hx,
    nativeCollarCoordinates_boost_deriv5 D hx,nativeReferenceProduct_change4 S g hx]

lemma nativeReferenceSpatialDirection_linear4 (S : CompactT2HorizonShell3) (g : Sym2Field5)
    (X u v : Vec4) (a b : ℝ) :
    nativeReferenceSpatialDirection4 S g (a • u+b • v) X=
      a • nativeReferenceSpatialDirection4 S g u X+b • nativeReferenceSpatialDirection4 S g v X := by
  simp only [nativeReferenceSpatialDirection4,nativeReferenceProductDirection4,nativeCollarCoordinates4]
  rw [inner_add_right,real_inner_smul_right,real_inner_smul_right,←tangentProj4CLM_apply,map_add,map_smul,map_smul]
  have he : (calR4 S g X*(a*⟪S.gradR4 (retractSection S X),u⟫_ℝ+
        b*⟪S.gradR4 (retractSection S X),v⟫_ℝ),
      a • tangentProj4CLM S (retractSection S X) u+b • tangentProj4CLM S (retractSection S X) v)=
      a • (calR4 S g X*⟪S.gradR4 (retractSection S X),u⟫_ℝ,S.tangentProj4 (retractSection S X) u)+
      b • (calR4 S g X*⟪S.gradR4 (retractSection S X),v⟫_ℝ,S.tangentProj4 (retractSection S X) v) := by
    ext <;> simp [tangentProj4CLM_apply,smul_eq_mul]; ring
  change fderiv ℝ (nativeCalibratedRay4 S g) (nativeCollarCoordinates4 S g X) _=_
  rw [he,map_add,map_smul,map_smul]
  rfl

end TruthMines.Results.FiveDimDegenerateHawkingRigidity

