/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.NativeReferenceTimeBrackets5
public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.NativeBundleConjugation5
public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.CappedBundleWeight5

@[expose] public noncomputable section

open Filter Finset Function Matrix Set
open scoped ContDiff BigOperators InnerProductSpace Real Topology
open TruthMines.Core.Geometry.Lorentzian

namespace TruthMines.Results.FiveDimDegenerateHawkingRigidity
open UnadaptedReslicing

def nativeReferenceNormal4 (S : CompactT2HorizonShell3) (i : Fin 5) (X : Vec4) : ℝ :=
  ⟪S.gradR4 (retractSection S X),proj4 (basisVec5 i)⟫_ℝ

lemma nativeReferenceNormal_smooth4 (S : CompactT2HorizonShell3) (i : Fin 5) :
    ContDiffOn ℝ ∞ (nativeReferenceNormal4 S i) S.U_shell :=
  (S.contDiffOn_gradR4.comp (retractSection_smooth S) (fun _ hx=>(retractSection_mem S hx).1)).inner ℝ contDiffOn_const

lemma nativeReferenceNormal_zero4 (S : CompactT2HorizonShell3) (X : Vec4) :
    nativeReferenceNormal4 S 0 X=0 := by
  have h:proj4 (basisVec5 0)=0 := by ext j; fin_cases j <;> simp [proj4,mkVec4,basisVec5,EuclideanSpace.single]
  unfold nativeReferenceNormal4
  rw [h,inner_zero_right]

lemma nativeReferenceNormal_succ4 (S : CompactT2HorizonShell3) (i : Fin 4) (X : Vec4) :
    nativeReferenceNormal4 S i.succ X=(S.gradR4 (retractSection S X)) i := by
  have h : proj4 (basisVec5 i.succ)=basisVec4 i := by
    ext j; fin_cases i <;> fin_cases j <;> simp [proj4,mkVec4,basisVec5,basisVec4,EuclideanSpace.single]
  unfold nativeReferenceNormal4
  rw [h]
  simp [PiLp.inner_apply,basisVec4,EuclideanSpace.single]

lemma nativeReferenceSpatialDirection_sum4 {ι : Type*} [Fintype ι]
    (S : CompactT2HorizonShell3) (g : Sym2Field5) (X : Vec4)
    (a : ι→ℝ) (v : ι→Vec4) :
    nativeReferenceSpatialDirection4 S g (∑ i,a i • v i) X=
      ∑ i,a i • nativeReferenceSpatialDirection4 S g (v i) X := by
  have h (s : Finset ι) : nativeReferenceSpatialDirection4 S g (∑ i∈s,a i • v i) X=
        ∑ i∈s,a i • nativeReferenceSpatialDirection4 S g (v i) X := by
    classical
    induction s using Finset.cons_induction with
    | empty => simp [nativeReferenceSpatialDirection_zero4]
    | cons j s hj ih =>
      rw [Finset.sum_cons,Finset.sum_cons,
        show a j • v j+∑ i∈s,a i • v i=a j • v j+(1:ℝ) • (∑ i∈s,a i • v i) from by rw [one_smul],
        nativeReferenceSpatialDirection_linear4,one_smul,ih]
  exact h Finset.univ

lemma nativeReferenceNormal_direction4
    {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}
    (D : FiveDimMeridianOrthogonalHorizonData S g Ω₁ Ω₂) {X : Vec4} (hx : X∈S.U_shell) :
    nativeBundleMultiplierBase4 (nativeReferenceBase4 S g Ω₁ Ω₂) (nativeReferenceNormal4 S) X=
      nativeEulerRadial4 S X := by
  unfold nativeBundleMultiplierBase4
  rw [Fin.sum_univ_succ,nativeReferenceNormal_zero4,zero_smul,zero_add]
  simp only [nativeReferenceNormal_succ4,nativeReferenceBase_succ4]
  rw [←nativeReferenceSpatialDirection_sum4,←vec4_eq_sum_basis]
  let q:=retractSection S X
  let w:=S.gradR4 q
  have hq: q∈S.U_shell:=(retractSection_mem S hx).1
  have hP : S.tangentProj4 q w=0 := by unfold w CompactT2HorizonShell3.tangentProj4; rw [S.inner_gradR4_self hq,one_smul,sub_self]
  have he:=nativeReferenceSpatialDirection_push4 D hx w
  rw [show nativeReferenceProductDirection4 S w (nativeCollarCoordinates4 S g X)=(calR4 S g X,0) from by
    change (calR4 S g X*⟪S.gradR4 q,w⟫_ℝ,S.tangentProj4 q w)=_
    rw [hP,show ⟪S.gradR4 q,w⟫_ℝ=1 from S.inner_gradR4_self hq,mul_one]] at he
  have hd:=nativeEulerRadial_push4 D hx
  change fderiv ℝ (nativeCollarCoordinates4 S g) X (nativeEulerRadial4 S X)=(calR4 S g X,0) at hd
  have h := DFunLike.congr_fun (nativeCalibratedRay_deriv_left_inverse4 D hx)
    (nativeReferenceSpatialDirection4 S g w X)
  have h' := DFunLike.congr_fun (nativeCalibratedRay_deriv_left_inverse4 D hx) (nativeEulerRadial4 S X)
  rw [ContinuousLinearMap.comp_apply,he,ContinuousLinearMap.id_apply] at h
  rw [ContinuousLinearMap.comp_apply,hd,ContinuousLinearMap.id_apply] at h'
  exact h.symm.trans h'

lemma nativeReferenceNormal_spin4 {n : ℕ}
    (S : CompactT2HorizonShell3) (g : Sym2Field5) (a b : ℝ) (X : Vec4) :
    nativeBundleMultiplierSpin4 (nativeReferenceSpin4 (n:=n) S g a b) (nativeReferenceNormal4 S) X=0 := by
  unfold nativeBundleMultiplierSpin4
  rw [Fin.sum_univ_succ,nativeReferenceNormal_zero4]
  simp only [nativeReferenceSpin_succ4,zero_smul,zero_add]
  refine Finset.sum_eq_zero fun j _=>?_
  change nativeReferenceNormal4 S j.succ X • (0:NativeTensorFibre5 n→L[ℝ]NativeTensorFibre5 n)=0
  ext v k
  simp only [_root_.smul_apply,_root_.zero_apply,PiLp.smul_apply,smul_eq_mul]
  change nativeReferenceNormal4 S j.succ X*0=0
  ring

def nativeCalibratedLog4 (S : CompactT2HorizonShell3) (g : Sym2Field5) (X : Vec4) : ℝ :=
  Real.log (calR4 S g X)

lemma nativeCalibratedLog_deriv4
    {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}
    (D : FiveDimMeridianOrthogonalHorizonData S g Ω₁ Ω₂) {X : Vec4} (hx : X∈nativeSignedShell4 S) (i : Fin 5) :
    fderiv ℝ (nativeCalibratedLog4 S g) X (nativeReferenceBase4 S g Ω₁ Ω₂ i X)=nativeReferenceNormal4 S i X := by
  have hr : calR4 S g X≠0:=div_ne_zero hx.2 (collingFactor4_pos S g X).ne'
  have hρ:=((contDiffOn_calR4 D).contDiffAt (S.isOpen_shell.mem_nhds hx.1)).differentiableAt (by simp)
  have hd : HasFDerivAt (nativeCalibratedLog4 S g) _ X:=(Real.hasDerivAt_log hr).comp_hasFDerivAt X hρ.hasFDerivAt
  rw [hd.fderiv,_root_.smul_apply,smul_eq_mul,nativeCalR_referenceBase_deriv4 D hx.1]
  unfold nativeReferenceNormal4
  field_simp [hr]

lemma nativeCalibratedLog_diff4
    {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}
    (D : FiveDimMeridianOrthogonalHorizonData S g Ω₁ Ω₂) {X : Vec4} (hx : X∈nativeSignedShell4 S) :
    DifferentiableAt ℝ (nativeCalibratedLog4 S g) X := by
  have hr : calR4 S g X≠0:=div_ne_zero hx.2 (collingFactor4_pos S g X).ne'
  exact (Real.hasDerivAt_log hr).differentiableAt.comp X
    (((contDiffOn_calR4 D).contDiffAt (S.isOpen_shell.mem_nhds hx.1)).differentiableAt (by simp))

def nativeCappedRate4 (S : CompactT2HorizonShell3) (g : Sym2Field5) (δ η τ : ℝ) (X : Vec4) : ℝ :=
  cappedLambda5 δ η τ (nativeCalibratedLog4 S g X)

def nativeCappedConjugation4 (S : CompactT2HorizonShell3) (g : Sym2Field5) (δ η τ t₀ : ℝ) (X : Vec4) : ℝ :=
  Real.exp (-cappedPhase5 δ η τ t₀ (nativeCalibratedLog4 S g X))

lemma nativeCappedRate_deriv4
    {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}
    (D : FiveDimMeridianOrthogonalHorizonData S g Ω₁ Ω₂) {X : Vec4} (hx : X∈nativeSignedShell4 S)
    (δ η τ : ℝ) (i : Fin 5) :
    fderiv ℝ (nativeCappedRate4 S g δ η τ) X (nativeReferenceBase4 S g Ω₁ Ω₂ i X)=
      (-δ*capSlope5 (nativeCalibratedLog4 S g X-capLogRadius5 η τ)*nativeCappedRate4 S g δ η τ X)*
        nativeReferenceNormal4 S i X := by
  have h : HasFDerivAt (nativeCappedRate4 S g δ η τ) _ X:=
    (cappedLambda5_deriv δ η τ _).comp_hasFDerivAt X (nativeCalibratedLog_diff4 D hx).hasFDerivAt
  rw [h.fderiv,_root_.smul_apply,smul_eq_mul,nativeCalibratedLog_deriv4 D hx]
  rfl

lemma nativeCappedConjugation_deriv4
    {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}
    (D : FiveDimMeridianOrthogonalHorizonData S g Ω₁ Ω₂) {X : Vec4} (hx : X∈nativeSignedShell4 S)
    (δ η τ t₀ : ℝ) (i : Fin 5) :
    fderiv ℝ (nativeCappedConjugation4 S g δ η τ t₀) X (nativeReferenceBase4 S g Ω₁ Ω₂ i X)=
      nativeCappedConjugation4 S g δ η τ t₀ X*nativeCappedRate4 S g δ η τ X*nativeReferenceNormal4 S i X := by
  have hd := ((cappedPhase5_deriv δ η τ t₀ (nativeCalibratedLog4 S g X)).neg.exp).comp_hasFDerivAt X
    (nativeCalibratedLog_diff4 D hx).hasFDerivAt
  change HasFDerivAt (nativeCappedConjugation4 S g δ η τ t₀) _ X at hd
  rw [hd.fderiv,_root_.smul_apply,smul_eq_mul,nativeCalibratedLog_deriv4 D hx]
  change nativeCappedConjugation4 S g δ η τ t₀ X*(- -nativeCappedRate4 S g δ η τ X)*
    nativeReferenceNormal4 S i X=_
  ring

end TruthMines.Results.FiveDimDegenerateHawkingRigidity
