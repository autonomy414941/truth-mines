/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.NativePrincipalLieBounds5

@[expose] public noncomputable section

open Filter Finset Function Matrix Set
open scoped ContDiff BigOperators InnerProductSpace Real Topology
open TruthMines.Core.Geometry.Lorentzian

namespace TruthMines.Results.FiveDimDegenerateHawkingRigidity
open UnadaptedReslicing

lemma nativeBundleDirectional_sum4 {ι E : Type*} [Fintype ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (X : Vec4→Vec4) (A : Vec4→E→L[ℝ]E) {f : ι→Vec4→E} {x : Vec4}
    (hf : ∀ i,DifferentiableAt ℝ (f i) x) :
    nativeBundleDirectional4 X A (fun z=>∑ i,f i z) x=
      ∑ i,nativeBundleDirectional4 X A (f i) x := by
  unfold nativeBundleDirectional4
  rw [fderiv_fun_sum (fun i _=>hf i),_root_.sum_apply,map_sum,Finset.sum_add_distrib]

/-- The commutator with the actual metric-weighted multiplier:
all coefficient derivatives occur once, and the ordinary
directional frame brackets are retained as genuine operators. -/
lemma nativeBundleMultiplier_commutator4 {ι E : Type*} [Fintype ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (V : ι→Vec4→Vec4) (A : ι→Vec4→E→L[ℝ]E) {c : ι→Vec4→ℝ}
    {u : Vec4→E} {x : Vec4}
    (hc : ∀ i,DifferentiableAt ℝ (c i) x)
    (hz : ∀ i,DifferentiableAt ℝ (nativeBundleDirectional4 (V i) (A i) u) x)
    (i : ι) :
    let W:=nativeBundleMultiplierBase4 V c
    let K:=nativeBundleMultiplierSpin4 A c
    let z:=fun i=>nativeBundleDirectional4 (V i) (A i) u
    nativeBundleDirectional4 (V i) (A i) (nativeBundleDirectional4 W K u) x-
      nativeBundleDirectional4 W K (z i) x=
      ∑ j,(fderiv ℝ (c j) x (V i x) • z j x+
        c j x • (nativeBundleDirectional4 (V i) (A i) (z j) x-nativeBundleDirectional4 (V j) (A j) (z i) x)) := by
  intro W K z
  have hW : nativeBundleDirectional4 W K u=fun y=>∑ j,c j y • z j y :=
    funext fun y=>nativeBundleMultiplier_directional4 V A c u y
  rw [hW,nativeBundleMultiplier_directional4,nativeBundleDirectional_sum4 _ _
    (f:=fun j y=>c j y • z j y) (fun j=>(hc j).smul (hz j)),←Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _=>?_
  rw [nativeBundleDirectional_smul4 (V i) (A i) (hc j) (hz j),smul_sub]
  abel

lemma nativeRotationGenerator_action5 (a b : ℝ) (w : Vec4) :
    nativeRotationGenerator5 a b *ᵥ (fun i=>embed4_5 0 w i)=
      fun i=>embed4_5 0 (stationaryTorusGen4 a b w) i := by
  funext i
  fin_cases i <;> simp [nativeRotationGenerator5,Matrix.mulVec,dotProduct,Fin.sum_univ_five,
    stationaryTorusGen4,embed4_5,mkVec5,mkVec4]

lemma nativeReferenceNormal_vector4 (S : CompactT2HorizonShell3) (X : Vec4) :
    (fun i=>nativeReferenceNormal4 S i X)=fun i=>embed4_5 0 (S.gradR4 (retractSection S X)) i := by
  funext i
  refine Fin.cases ?_ (fun j=>?_) i
  · rw [nativeReferenceNormal_zero4,embed4_5_zero]
  · rw [nativeReferenceNormal_succ4]
    fin_cases j <;> rfl

lemma nativeReferenceNormal_torus_deriv4 (S : CompactT2HorizonShell3) (a b : ℝ)
    {X : Vec4} (hx : X∈S.U_shell) (i : Fin 5) :
    fderiv ℝ (nativeReferenceNormal4 S i) X (stationaryTorusGen4 a b X)=
      (nativeRotationGenerator5 a b *ᵥ (fun j=>nativeReferenceNormal4 S j X)) i := by
  rw [nativeReferenceNormal_vector4,nativeRotationGenerator_action5]
  refine Fin.cases ?_ (fun j=>?_) i
  · have he : nativeReferenceNormal4 S 0=fun _=>0 := funext fun X=>nativeReferenceNormal_zero4 S X
    rw [he,(hasFDerivAt_const (0:ℝ) X).fderiv,_root_.zero_apply]
    rfl
  · have he : nativeReferenceNormal4 S j.succ=(proj4CLM j : Vec4→ℝ) ∘ S.gradR4 ∘ retractSection S :=
      funext fun X=>nativeReferenceNormal_succ4 S j X
    have hq:=((retractSection_smooth S).contDiffAt (S.isOpen_shell.mem_nhds hx)).differentiableAt (by simp)
    have hn:=((S.contDiffOn_gradR4.contDiffAt (S.isOpen_shell.mem_nhds (retractSection_mem S hx).1)).differentiableAt (by simp))
    rw [he,fderiv_comp X (proj4CLM j).differentiableAt (hn.comp X hq),ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.fderiv,fderiv_comp X hn hq,ContinuousLinearMap.comp_apply,
      retractSection_drift S hx a b,nativeNormal_torus_deriv4 S a b (retractSection_mem S hx).1]
    fin_cases j <;> rfl

/-- Exact derivative of the metric-weighted normal coefficients.
The singular torus derivative consists of the common skew rotation
and the actual tensorial Lie error, not of a componentwise
coordinate derivative with a spurious inverse-radius loss. -/
lemma nativeMultiplierCoefficient_torus_deriv4
    {S : CompactT2HorizonShell3} {H : Sym2Field5}
    (hH : ∀ i j,ContDiffOn ℝ ∞ (fun z=>H z i j) S.collarDomain5) (a b : ℝ)
    {X : Vec4} (hx : X∈S.U_shell) (i : Fin 5) :
    let c:=fun j Y=>∑ l : Fin 5,H (embed4_5 0 Y) j l*nativeReferenceNormal4 S l Y
    fderiv ℝ (c i) X (stationaryTorusGen4 a b X)=
      (nativeRotationGenerator5 a b *ᵥ (fun j=>c j X)) i+
      (nativeLieContravariantMatrix5 (nativeTorusVector5 a b) H (embed4_5 0 X) *ᵥ
        (fun j=>nativeReferenceNormal4 S j X)) i := by
  intro c
  let J:=nativeRotationGenerator5 a b
  let x:=embed4_5 0 X
  let n:=fun j=>nativeReferenceNormal4 S j X
  let L:=nativeLieContravariantMatrix5 (nativeTorusVector5 a b) H x
  have hd (j l : Fin 5) : DifferentiableAt ℝ (fun Y=>H (embed4_5 0 Y) j l) X :=
    (((hH j l).comp embedSection_smooth.contDiffOn (embedSection_maps S)).contDiffAt
      (S.isOpen_shell.mem_nhds hx)).differentiableAt (by simp)
  have hn (l : Fin 5) := ((nativeReferenceNormal_smooth4 S l).contDiffAt (S.isOpen_shell.mem_nhds hx)).differentiableAt (by simp)
  unfold c
  rw [fderiv_fun_sum (A:=fun l Y=>H (embed4_5 0 Y) i l*nativeReferenceNormal4 S l Y)
    (fun l _=>(hd i l).fun_mul (hn l)),_root_.sum_apply]
  have he (l : Fin 5) :
      fderiv ℝ (fun Y=>H (embed4_5 0 Y) i l*nativeReferenceNormal4 S l Y) X (stationaryTorusGen4 a b X)=
      ((J*H x-H x*J) i l+L i l)*n l+H x i l*(J *ᵥ n) l := by
    rw [fderiv_fun_mul (hd i l) (hn l),_root_.add_apply,_root_.smul_apply,_root_.smul_apply,smul_eq_mul,smul_eq_mul,
      nativeSlicePrincipal_torus_derivative5 hH a b hx,nativeReferenceNormal_torus_deriv4 S a b hx]
    ring
  simp only [he,Finset.sum_add_distrib,add_mul,Matrix.sub_apply,sub_mul,Finset.sum_sub_distrib]
  change (∑ l,(J*H x) i l*n l)-(∑ l,(H x*J) i l*n l)+(∑ l,L i l*n l)+
    ∑ l,H x i l*(J *ᵥ n) l=(J *ᵥ (H x *ᵥ n)) i+(L *ᵥ n) i
  have h1 : (J *ᵥ (H x *ᵥ n)) i=∑ l,(J*H x) i l*n l := by rw [Matrix.mulVec_mulVec]; rfl
  have h2 : (∑ l,H x i l*(J *ᵥ n) l)=∑ l,(H x*J) i l*n l := by
    change (H x *ᵥ (J *ᵥ n)) i=_
    rw [Matrix.mulVec_mulVec]
    rfl
  rw [h1,h2]
  change _=(∑ l,(J*H x) i l*n l)+(∑ l,L i l*n l)
  ring

end TruthMines.Results.FiveDimDegenerateHawkingRigidity
