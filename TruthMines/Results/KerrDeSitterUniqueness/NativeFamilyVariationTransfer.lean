/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeJointRegularFamily
import Mathlib.Tactic

/-! # Exact transfer from a moving family to the native variation

The target variables are only used on their physical open
rectangle. Equality on that open set transports every derivative
in the covariant system, so global regular extensions at the poles
are compatible with the genuine moving-coordinate variation.
-/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Topology ContDiff BigOperators
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular

namespace TruthMines.Results.KerrDeSitterUniqueness.BulkVariation

structure FieldsAgreeOn (U:Set OrbitPlane)(F G:Fields):Prop where
  ρ : EqOn F.ρ G.ρ U
  p : EqOn F.p G.p U
  Y : EqOn F.Y G.Y U
  Λpot : EqOn F.Λpot G.Λpot U
  P : EqOn F.P G.P U
  Z : EqOn F.Z G.Z U
  s : EqOn F.s G.s U
  v : EqOn F.v G.v U

theorem d_eqOn (μ:ℝ)(i:Fin 2){U:Set OrbitPlane}(ho:IsOpen U)
    {f g:OrbitPlane→ℝ}(E:EqOn f g U):EqOn (d μ i f) (d μ i g) U:=by
  intro p hp
  apply d_local_eq μ i
  filter_upwards [ho.mem_nhds hp] with q hq
  exact E hq

theorem laplacian_eqOn (μ:ℝ){U:Set OrbitPlane}(ho:IsOpen U)
    {f g:OrbitPlane→ℝ}(E:EqOn f g U):EqOn (laplacian μ f) (laplacian μ g) U:=by
  intro p hp
  unfold laplacian divergence
  apply Finset.sum_congr rfl
  intro i _
  exact d_eqOn μ i ho (d_eqOn μ i ho E) hp

theorem FieldsAgreeOn.equations_iff (μ:ℝ){U:Set OrbitPlane}(ho:IsOpen U){F G:Fields}
    (h:FieldsAgreeOn U F G){z:OrbitPlane}(hz:z∈U):
    EquationsAt μ F z↔EquationsAt μ G z:=by
  have B0(i:Fin 2):EqOn (B μ F i) (B μ G i) U:=by
    intro p hp
    unfold B
    rw [d_eqOn μ i ho h.Y hp,h.p hp]
  have C10(i:Fin 2):EqOn (C1 μ F i) (C1 μ G i) U:=by
    intro p hp
    unfold C1
    rw [d_eqOn μ i ho h.P hp,B0 i hp,h.Z hp]
  have C20(i:Fin 2):EqOn (C2 μ F i) (C2 μ G i) U:=by
    intro p hp
    unfold C2
    rw [d_eqOn μ i ho h.Z hp,B0 i hp,h.P hp]
  have W0(i:Fin 2):EqOn (W μ F i) (W μ G i) U:=by
    intro p hp
    unfold W
    rw [h.P hp,B0 i hp,h.Z hp,d_eqOn μ i ho h.p hp]
  have T0(i:Fin 2):EqOn (T μ F i) (T μ G i) U:=by
    intro p hp
    unfold T
    rw [d_eqOn μ i ho h.p hp,h.P hp,B0 i hp,h.Z hp]
  have R0(i:Fin 2):EqOn (R μ F i) (R μ G i) U:=by
    intro p hp
    unfold R
    rw [d_eqOn μ i ho h.v hp,h.v hp,h.ρ hp,d_eqOn μ i ho h.ρ hp]
  have D1(i:Fin 2):d μ i (fun q=>F.ρ q*C1 μ F i q) z=d μ i (fun q=>G.ρ q*C1 μ G i q) z:=
    d_eqOn μ i ho (fun p hp=>by rw [h.ρ hp,C10 i hp]) hz
  have D2(i:Fin 2):d μ i (fun q=>F.ρ q*C2 μ F i q) z=d μ i (fun q=>G.ρ q*C2 μ G i q) z:=
    d_eqOn μ i ho (fun p hp=>by rw [h.ρ hp,C20 i hp]) hz
  have T1(i:Fin 2):d μ i (fun q=>F.ρ q*T μ F i q) z=d μ i (fun q=>G.ρ q*T μ G i q) z:=
    d_eqOn μ i ho (fun p hp=>by rw [h.ρ hp,T0 i hp]) hz
  unfold EquationsAt divergence
  simp only [D1,D2,T1,B0 _ hz,C10 _ hz,C20 _ hz,W0 _ hz,R0 _ hz,
    d_eqOn μ _ ho h.p hz,laplacian_eqOn μ ho h.s hz,laplacian_eqOn μ ho h.v hz,
    h.ρ hz,h.Λpot hz,h.P hz,h.s hz,h.Z hz,h.v hz]

theorem targetEquations_congrOn (μ:ℝ){U:Set OrbitPlane}(ho:IsOpen U){A G:TargetBackground}
    (hρ:EqOn A.ρ G.ρ U)(hp:EqOn A.p G.p U)(hq:EqOn A.q G.q U)(hY:EqOn A.Y G.Y U)(hΛ:A.Λ=G.Λ)
    {z:OrbitPlane}(hz:z∈U):TargetEquationsAt μ A z↔TargetEquationsAt μ G z:=by
  have B0(i:Fin 2):EqOn (targetB μ A i) (targetB μ G i) U:=by
    intro q hq'
    unfold targetB
    rw [hp hq',d_eqOn μ i ho hY hq']
  have L0:EqOn (targetPotential A) (targetPotential G) U:=by
    intro q hq'
    unfold targetPotential
    rw [hΛ,hp hq',hq hq']
  have D0(i:Fin 2):d μ i (fun q=>A.ρ q*d μ i A.p q) z=d μ i (fun q=>G.ρ q*d μ i G.p q) z:=
    d_eqOn μ i ho (fun q h=>by rw [hρ h,d_eqOn μ i ho hp h]) hz
  have D1(i:Fin 2):d μ i (fun q=>A.ρ q*targetB μ A i q) z=d μ i (fun q=>G.ρ q*targetB μ G i q) z:=
    d_eqOn μ i ho (fun q h=>by rw [hρ h,B0 i h]) hz
  unfold TargetEquationsAt targetDivergence
  simp only [D0,D1,B0 _ hz,L0 hz,hρ hz,d_eqOn μ _ ho hp hz,
    laplacian_eqOn μ ho hρ hz,laplacian_eqOn μ ho hq hz]

namespace JointRegularFamily

variable (F:JointRegularFamily)

/-- The regular family at its reference parameter agrees with the
actual fixed-charge normalized background. -/
structure AtNative (S:Space)(Q:GlobalTwist S)(t:ℝ):Prop where
  scale_one : F.scale t=1
  r_eq : ∀p,F.r (t,p)=(nativeRegularFields S Q).r p
  a_eq : ∀p,F.a (t,p)=(nativeRegularFields S Q).a p
  b_eq : ∀p,F.b (t,p)=(nativeRegularFields S Q).b p
  W_eq : ∀p,F.W (t,p)=(nativeRegularFields S Q).W p

theorem atNative_scaled (S:Space)(Q:GlobalTwist S){t:ℝ}(h:F.AtNative S Q t)(p:OrbitPlane):
    F.R (t,p)=(nativeRegularFields S Q).r p∧
      F.A (t,p)=(nativeRegularFields S Q).a p∧
      F.C (t,p)=(nativeRegularFields S Q).b p∧
      F.Wm (t,p)=(nativeRegularFields S Q).W p:=by
  have E:F.movingCoordinate (t,p)=(t,p):=by
    unfold movingCoordinate
    rw [h.scale_one,one_mul]
  unfold R A C Wm
  simp only [Function.comp_apply,E]
  exact ⟨h.r_eq p,h.a_eq p,h.b_eq p,h.W_eq p⟩

theorem atNative_background (S:Space)(Q:GlobalTwist S){t:ℝ}(h:F.AtNative S Q t)
    {p:OrbitPlane}(hp:p∈Exterior):
    let G:=(F.physicalTarget S.Λ Q.J).slice t
    let A:=actualTargetBackground S Q
    G.ρ p=A.ρ p∧G.p p=A.p p∧G.q p=A.q p∧G.Y p=A.Y p∧G.Λ=A.Λ:=by
  let R:=nativeRegularFields S Q
  obtain ⟨hr,ha,hb,hw⟩:=F.atNative_scaled S Q h p
  rw [actualTargetBackground_eq_regular]
  dsimp only
  have E:Real.log (Real.sin p.2*Real.exp (R.a p))=Real.log (Real.sin p.2)+R.a p:=by
    rw [Real.log_mul (Real.sin_pos_of_pos_of_lt_pi hp.2.1 hp.2.2).ne' (Real.exp_ne_zero _),Real.log_exp]
  refine ⟨?_,?_,?_,?_,rfl⟩
  · change Real.sin p.2*(Real.sin (F.scale t*p.1)*Real.exp (F.R (t,p)))=R.rho p
    rw [h.scale_one,one_mul,hr]
    rfl
  · change Real.log (Real.sin p.2)+F.A (t,p)=Real.log (Real.sin p.2*Real.exp (R.a p))
    rw [ha,E]
  · change Real.log (Real.sin p.2)+F.A (t,p)+F.C (t,p)=
      Real.log (Real.sin p.2*Real.exp (R.a p))+R.b p
    rw [ha,hb,E]
  · change referenceTwist Q.J p+(Real.sin p.2)^4*F.Wm (t,p)=R.twist Q.J p
    rw [hw]
    rfl

theorem atNative_fieldsAgree (S:Space)(Q:GlobalTwist S){t:ℝ}(h:F.AtNative S Q t):
    let A:=F.physicalTarget S.Λ Q.J
    FieldsAgreeOn Exterior (variationFields (A.slice t) (A.P t) (A.Z t) (A.s t) (A.v t))
      ((F.regularVariation t).fields (actualTargetBackground S Q)):=by
  let A:=F.physicalTarget S.Λ Q.J
  have E := fun p (hp:p∈Exterior)=>F.atNative_background S Q h hp
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
  · exact fun p hp=>(E p hp).1
  · exact fun p hp=>(E p hp).2.1
  · exact fun p hp=>(E p hp).2.2.2.1
  · intro p hp
    change targetPotential (A.slice t) p=targetPotential (actualTargetBackground S Q) p
    unfold targetPotential
    rw [(E p hp).2.2.2.2,(E p hp).2.2.1,(E p hp).2.1]
  · exact fun _ hp=>F.physical_parameterP S.Λ Q.J t hp.2
  · exact fun _ hp=>F.physical_parameterZ S.Λ Q.J t hp.2
  · exact fun _ hp=>F.physical_parameters S.Λ Q.J t hp.2
  · exact fun p _=>F.physical_parameterv S.Λ Q.J t p

theorem atNative_baseEquations (S:Space)(Q:GlobalTwist S){t:ℝ}(h:F.AtNative S Q t)
    {p:OrbitPlane}(hp:p∈Exterior):
    TargetEquationsAt S.μ ((F.physicalTarget S.Λ Q.J).slice t) p:=by
  let A:=F.physicalTarget S.Λ Q.J
  let B:=actualTargetBackground S Q
  have E := fun p (hp:p∈Exterior)=>F.atNative_background S Q h hp
  apply (targetEquations_congrOn S.μ (isOpen_Ioo.prod isOpen_Ioo) (A:=A.slice t) (G:=B)
    (fun _ hp=>(E _ hp).1) (fun _ hp=>(E _ hp).2.1) (fun _ hp=>(E _ hp).2.2.1)
    (fun _ hp=>(E _ hp).2.2.2.1) (E p hp).2.2.2.2 hp).mpr
  exact actualTargetBackground_equations S Q hp

theorem atNative_covariantEquations (S:Space)(Q:GlobalTwist S){t:ℝ}(h:F.AtNative S Q t)
    {p:OrbitPlane}(hp:p∈Exterior)
    (hres:(F.physicalTarget S.Λ Q.J).TargetResidualRateZero S.μ t p):
    EquationsAt S.μ ((F.regularVariation t).fields (actualTargetBackground S Q)) p:=by
  let A:=F.physicalTarget S.Λ Q.J
  have hρ:0<A.ρ (t,p):=by
    change 0<(A.slice t).ρ p
    rw [(F.atNative_background S Q h hp).1]
    change 0<(nativeRegularFields S Q).rho p
    rw [nativeRegularFields_rho]
    exact mul_pos (U_pos S hp) (V_pos S hp)
  have E:=A.parameterCovariantEquations S.μ polarInterior_open
    (F.physicalRho_smooth S.Λ Q.J).contDiffOn (F.physicalP_smoothOn S.Λ Q.J)
    (F.physicalQ_smoothOn S.Λ Q.J) (F.physicalTwist_smooth S.Λ Q.J).contDiffOn
    (show (t,p)∈polarInterior from hp.2) hρ (F.atNative_baseEquations S Q h hp) hres
  exact ((F.atNative_fieldsAgree S Q h).equations_iff S.μ (isOpen_Ioo.prod isOpen_Ioo) hp).mp E

end JointRegularFamily
end TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
