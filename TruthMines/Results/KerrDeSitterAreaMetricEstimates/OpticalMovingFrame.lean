module

public import TruthMines.Results.KerrDeSitterAreaMetricEstimates.OpticalCurvature
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic

/-! # The actual oriented moving frame for optical wave fronts

The tangent and normal are represented by a smooth angle in the
original conformal chart. Differentiating the frame gives both the
commutator and the trace formula needed by the signed optical
curvature identity; the optical geodesic condition appears as the
ordinary tangential part of its affine connection equation. -/
@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
open Filter Set
open scoped Topology ContDiff BigOperators Matrix
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
namespace TruthMines.Results.KerrDeSitterAreaMetricEstimates.Optical
open Bochner

def frameD (T : OrbitPlane→CoV) (f:OrbitPlane→ℝ) (q:OrbitPlane) :=
  T q 0*orbitD 0 f q+T q 1*orbitD 1 f q

def tangentFrame (μ:ℝ) (k θ : OrbitPlane→ℝ) (q:OrbitPlane) (i:OrbitSlot) :=
  if i=0 then Real.exp (-k q)*Real.cos (θ q)/μ else Real.exp (-k q)*Real.sin (θ q)

def normalFrame (μ:ℝ) (k θ : OrbitPlane→ℝ) (q:OrbitPlane) (i:OrbitSlot) :=
  if i=0 then -(Real.exp (-k q)*Real.sin (θ q))/μ else Real.exp (-k q)*Real.cos (θ q)

private theorem d_cos {θ : OrbitPlane→ℝ} {q : OrbitPlane} (h : DifferentiableAt ℝ θ q) (i : OrbitSlot) :
    orbitD i (fun y=>Real.cos (θ y)) q= -Real.sin (θ q)*orbitD i θ q :=
  dir_chain (v:=planarBasis i) h (Real.hasDerivAt_cos _)

private theorem d_sin {θ : OrbitPlane→ℝ} {q : OrbitPlane} (h : DifferentiableAt ℝ θ q) (i : OrbitSlot) :
    orbitD i (fun y=>Real.sin (θ y)) q=Real.cos (θ q)*orbitD i θ q :=
  dir_chain (v:=planarBasis i) h (Real.hasDerivAt_sin _)

private theorem d_expneg {k : OrbitPlane→ℝ} {q : OrbitPlane} (h : DifferentiableAt ℝ k q) (i : OrbitSlot) :
    orbitD i (fun y=>Real.exp (-k y)) q= -Real.exp (-k q)*orbitD i k q := by
  have hφ:HasDerivAt (fun t:ℝ=>Real.exp (-t)) (-Real.exp (-k q)) (k q) := by
    simpa only [mul_neg,neg_mul,mul_one,Pi.neg_apply,id_eq] using ((hasDerivAt_id (k q)).neg.exp)
  exact dir_chain (v:=planarBasis i) h hφ

private theorem d_const_mul (c : ℝ) {f : OrbitPlane→ℝ} {q : OrbitPlane}
    (hf : DifferentiableAt ℝ f q) (i : OrbitSlot) :
    orbitD i (fun y=>c*f y) q=c*orbitD i f q := by
  change directional (planarBasis i) _ q=_
  rw [directional_mul_real _ (differentiableAt_const c) hf,directional_const]
  change 0*f q+c*orbitD i f q=_
  ring

private theorem frame_component_differentiable (μ : ℝ) {k θ : OrbitPlane→ℝ} {q:OrbitPlane}
    (hk : DifferentiableAt ℝ k q) (hθ : DifferentiableAt ℝ θ q) (i:OrbitSlot) :
    DifferentiableAt ℝ (fun y=>tangentFrame μ k θ y i) q ∧
    DifferentiableAt ℝ (fun y=>normalFrame μ k θ y i) q := by
  have dE : DifferentiableAt ℝ (fun y=>Real.exp (-k y)) q := by exact hk.neg.exp
  have dc : DifferentiableAt ℝ (fun y=>Real.exp (-k y)*Real.cos (θ y)) q := by exact dE.mul hθ.cos
  have ds : DifferentiableAt ℝ (fun y=>Real.exp (-k y)*Real.sin (θ y)) q := by exact dE.mul hθ.sin
  fin_cases i <;> norm_num [tangentFrame,normalFrame]
  · constructor
    · have H:=dc.const_mul μ⁻¹
      convert H using 1
      funext y;ring
    · have H:=ds.const_mul (-μ⁻¹)
      convert H using 1
      funext y;ring
  · exact ⟨ds,dc⟩

private theorem frame_partial_derivatives (μ : ℝ) {k θ : OrbitPlane→ℝ} {q:OrbitPlane}
    (hk : DifferentiableAt ℝ k q) (hθ : DifferentiableAt ℝ θ q) (i j:OrbitSlot) :
    orbitD i (fun y=>tangentFrame μ k θ y j) q=
      -(orbitD i k q)*tangentFrame μ k θ q j+(orbitD i θ q)*normalFrame μ k θ q j ∧
    orbitD i (fun y=>normalFrame μ k θ y j) q=
      -(orbitD i k q)*normalFrame μ k θ q j-(orbitD i θ q)*tangentFrame μ k θ q j := by
  have dE : DifferentiableAt ℝ (fun y=>Real.exp (-k y)) q := by
    simpa only [Pi.neg_apply] using hk.neg.exp
  have D1 : orbitD i (fun y=>Real.exp (-k y)*Real.cos (θ y)) q=
      -(Real.exp (-k q)*orbitD i k q)*Real.cos (θ q)+Real.exp (-k q)*(-Real.sin (θ q)*orbitD i θ q) := by
    change directional (planarBasis i) _ q=_
    rw [directional_mul_real _ dE hθ.cos,show directional (planarBasis i) (fun y=>Real.exp (-k y)) q=_ from d_expneg hk i,
      show directional (planarBasis i) (fun y=>Real.cos (θ y)) q=_ from d_cos hθ i]
    ring
  have D2 : orbitD i (fun y=>Real.exp (-k y)*Real.sin (θ y)) q=
      -(Real.exp (-k q)*orbitD i k q)*Real.sin (θ q)+Real.exp (-k q)*(Real.cos (θ q)*orbitD i θ q) := by
    change directional (planarBasis i) _ q=_
    rw [directional_mul_real _ dE hθ.sin,show directional (planarBasis i) (fun y=>Real.exp (-k y)) q=_ from d_expneg hk i,
      show directional (planarBasis i) (fun y=>Real.sin (θ y)) q=_ from d_sin hθ i]
    ring
  have dc : DifferentiableAt ℝ (fun y=>Real.exp (-k y)*Real.cos (θ y)) q := by exact dE.mul hθ.cos
  have ds : DifferentiableAt ℝ (fun y=>Real.exp (-k y)*Real.sin (θ y)) q := by exact dE.mul hθ.sin
  fin_cases j
  · norm_num [tangentFrame,normalFrame]
    constructor
    · rw [show (fun y=>Real.exp (-k y)*Real.cos (θ y)/μ)=(fun y=>μ⁻¹*(Real.exp (-k y)*Real.cos (θ y))) by funext y;ring,
        d_const_mul _ dc,D1];ring
    · rw [show (fun y=> -(Real.exp (-k y)*Real.sin (θ y))/μ)=(fun y=> (-μ⁻¹)*(Real.exp (-k y)*Real.sin (θ y))) by funext y;ring,
        d_const_mul _ ds,D2];ring
  · simp [tangentFrame,normalFrame,D1,D2];constructor <;> ring

private theorem moving_second {V W : OrbitPlane→CoV} {f:OrbitPlane→ℝ} {q:OrbitPlane}
    (hW : ∀i,DifferentiableAt ℝ (fun y=>W y i) q) (hf : ContDiffAt ℝ 2 f q) :
    frameD V (frameD W f) q =
      V q 0*(W q 0*orbitD 0 (orbitD 0 f) q+W q 1*orbitD 0 (orbitD 1 f) q)+
      V q 1*(W q 0*orbitD 1 (orbitD 0 f) q+W q 1*orbitD 1 (orbitD 1 f) q)+
      frameD V (fun y=>W y 0) q*orbitD 0 f q+
      frameD V (fun y=>W y 1) q*orbitD 1 f q := by
  have D (i:OrbitSlot):DifferentiableAt ℝ (orbitD i f) q :=
    (directional_contDiffAt (n:=1) (planarBasis i) hf).differentiableAt (by norm_num)
  have J (i j:OrbitSlot):orbitD i (fun y=>W y j*orbitD j f y) q=
      orbitD i (fun y=>W y j) q*orbitD j f q+W q j*orbitD i (orbitD j f) q :=
    directional_mul_real _ (hW j) (D j)
  have K(i:OrbitSlot):orbitD i (frameD W f) q=
      orbitD i (fun y=>W y 0*orbitD 0 f y) q+orbitD i (fun y=>W y 1*orbitD 1 f y) q :=
    directional_add_real _ ((hW 0).mul (D 0)) ((hW 1).mul (D 1))
  unfold frameD
  change V q 0*orbitD 0 (frameD W f) q+V q 1*orbitD 1 (frameD W f) q=_
  rw [K,K,J,J,J,J];ring

/-- Commutator of the actual unit tangent and normal frame. The angle
is an ordinary smooth scalar coordinate on the oriented frame bundle. -/
theorem frame_commutator (μ:ℝ) {k θ f:OrbitPlane→ℝ} {q:OrbitPlane}
    (hk : DifferentiableAt ℝ k q) (hθ : DifferentiableAt ℝ θ q) (hf : ContDiffAt ℝ 2 f q) :
    let T:=tangentFrame μ k θ
    let N:=normalFrame μ k θ
    frameD N (frameD T f) q-frameD T (frameD N f) q=
      (frameD N θ q+frameD T k q)*frameD N f q+
      (frameD T θ q-frameD N k q)*frameD T f q := by
  dsimp only
  let T:=tangentFrame μ k θ
  let N:=normalFrame μ k θ
  have dT(i:OrbitSlot) := (frame_component_differentiable μ hk hθ i).1
  have dN(i:OrbitSlot) := (frame_component_differentiable μ hk hθ i).2
  rw [moving_second dT hf,moving_second dN hf]
  have E(i j:OrbitSlot) := (frame_partial_derivatives μ hk hθ i j).1
  have F(i j:OrbitSlot) := (frame_partial_derivatives μ hk hθ i j).2
  unfold frameD
  rw [E,E,E,E,F,F,F,F,orbitD_comm_of_C2 hf 1 0]
  ring


/-- The ordinary scalar Laplacian is recovered by tracing the two
moving frame vectors, with the connection terms retained. -/
theorem frame_trace (μ:ℝ) {k θ f:OrbitPlane→ℝ} {q:OrbitPlane}
    (hk : DifferentiableAt ℝ k q) (hθ : DifferentiableAt ℝ θ q) (hf : ContDiffAt ℝ 2 f q) :
    let T:=tangentFrame μ k θ
    let N:=normalFrame μ k θ
    frameD N (frameD N f) q+frameD T (frameD T f) q=
      Real.exp (-2*k q)*conformalLaplacian μ f q-
        (frameD N θ q+frameD T k q)*frameD T f q+
        (frameD T θ q-frameD N k q)*frameD N f q := by
  dsimp only
  have dT(i:OrbitSlot) := (frame_component_differentiable μ hk hθ i).1
  have dN(i:OrbitSlot) := (frame_component_differentiable μ hk hθ i).2
  rw [moving_second dN hf,moving_second dT hf]
  have E(i j:OrbitSlot) := (frame_partial_derivatives μ hk hθ i j).1
  have F(i j:OrbitSlot) := (frame_partial_derivatives μ hk hθ i j).2
  unfold frameD
  rw [E,E,E,E,F,F,F,F]
  have hscale : Real.exp (-2*k q)=Real.exp (-k q)^2 := by rw [←Real.exp_nat_mul];congr 1;push_cast;ring
  rw [hscale]
  have hx : dxConformal (dxConformal f) q=orbitD 0 (orbitD 0 f) q := rfl
  have hy : dyConformal (dyConformal f) q=orbitD 1 (orbitD 1 f) q := rfl
  simp only [conformalLaplacian,hx,hy]
  have hT0 : tangentFrame μ k θ q 0^2+normalFrame μ k θ q 0^2=
      Real.exp (-k q)^2/μ^2 := by
    simp [tangentFrame,normalFrame]
    calc _ = Real.exp (-k q)^2/μ^2*(Real.sin (θ q)^2+Real.cos (θ q)^2) := by ring
         _ = _ := by rw [Real.sin_sq_add_cos_sq,mul_one]
  have hT1 : tangentFrame μ k θ q 1^2+normalFrame μ k θ q 1^2=
      Real.exp (-k q)^2 := by
    norm_num [tangentFrame,normalFrame]
    calc _ = Real.exp (-k q)^2*(Real.sin (θ q)^2+Real.cos (θ q)^2) := by ring
         _ = _ := by rw [Real.sin_sq_add_cos_sq,mul_one]
  have hT01 : tangentFrame μ k θ q 0*tangentFrame μ k θ q 1+
      normalFrame μ k θ q 0*normalFrame μ k θ q 1=0 := by
    norm_num [tangentFrame,normalFrame];ring
  linear_combination hT0*orbitD 0 (orbitD 0 f) q+hT1*orbitD 1 (orbitD 1 f) q+
    hT01*(orbitD 0 (orbitD 1 f) q+orbitD 1 (orbitD 0 f) q)

private theorem conformal_frame_connection {μ:ℝ} (hm:μ≠0)
    {k θ:OrbitPlane→ℝ} {q:OrbitPlane} (hk:DifferentiableAt ℝ k q) (j:OrbitSlot) :
    let T:=tangentFrame μ k θ
    let N:=normalFrame μ k θ
    (∑ i, ∑ l, T q i*T q l*horizontalΓ (conformalBase μ k) q j i l)=
      frameD T k q*T q j-frameD N k q*N q j := by
  dsimp only
  simp only [Fin.sum_univ_two,horizontal_conformal_symbol hm hk,frameD]
  fin_cases j <;> norm_num [conformalSymbols,tangentFrame,normalFrame] <;>
    field_simp [hm] <;> ring

/-- The native horizontal Hessian on the actual unit tangent. -/
theorem frame_hessian {μ:ℝ} (hm:μ≠0) {k θ f:OrbitPlane→ℝ} {q:OrbitPlane}
    (hk : DifferentiableAt ℝ k q) (hθ : DifferentiableAt ℝ θ q) (hf : ContDiffAt ℝ 2 f q) :
    let T:=tangentFrame μ k θ
    let N:=normalFrame μ k θ
    (∑ i,∑ j,T q i*T q j*orbitHess (conformalBase μ k) f i j q)=
      frameD T (frameD T f) q+(frameD N k q-frameD T θ q)*frameD N f q := by
  dsimp only
  let T:=tangentFrame μ k θ
  let N:=normalFrame μ k θ
  have dT(i:OrbitSlot) := (frame_component_differentiable μ hk hθ i).1
  rw [moving_second dT hf]
  have E(i j:OrbitSlot) := (frame_partial_derivatives μ hk hθ i j).1
  have C0:=conformal_frame_connection (θ:=θ) hm hk 0
  have C1:=conformal_frame_connection (θ:=θ) hm hk 1
  dsimp only at C0 C1
  simp only [Fin.sum_univ_two,frameD] at C0 C1
  simp only [orbitHess,Fin.sum_univ_two,frameD,E]
  linear_combination -C0*orbitD 0 f q-C1*orbitD 1 f q

/-- Signed wave-front curvature equation for actual frame derivatives.
The condition is imposed only on a local optical normal field: in the
next step it is obtained from its native geodesic equation, not a
hypothesis in the global estimate. -/
theorem wavefront_curvature_evolution (μ:ℝ) {k θ l:OrbitPlane→ℝ} {q:OrbitPlane}
    (hk : ContDiffAt ℝ 2 k q) (hθ : ContDiffAt ℝ 2 θ q)
    (optical : (fun x=>frameD (normalFrame μ k θ) θ x+frameD (tangentFrame μ k θ) k x)
      =ᶠ[𝓝 q] frameD (tangentFrame μ k θ) l) :
    let T:=tangentFrame μ k θ
    let N:=normalFrame μ k θ
    let κ:=fun x=>frameD N k x-frameD T θ x
    frameD N κ q-κ q*frameD N l q =
      Real.exp (-2*k q)*conformalLaplacian μ k q-
        (frameD T (frameD T l) q+(frameD T l q)^2+κ q*frameD N l q)-(κ q)^2 := by
  dsimp only
  let T:=tangentFrame μ k θ
  let N:=normalFrame μ k θ
  let a:=fun x=>frameD N θ x+frameD T k x
  let κ:=fun x=>frameD N k x-frameD T θ x
  have dF (V:OrbitPlane→CoV) (dV:∀i,DifferentiableAt ℝ (fun y=>V y i) q)
      {f:OrbitPlane→ℝ} (hf:ContDiffAt ℝ 2 f q) :
      DifferentiableAt ℝ (frameD V f) q := by
    have D(i:OrbitSlot):DifferentiableAt ℝ (orbitD i f) q :=
      (directional_contDiffAt (n:=1) (planarBasis i) hf).differentiableAt (by norm_num)
    exact ((dV 0).mul (D 0)).add ((dV 1).mul (D 1))
  have kd:=hk.differentiableAt (by norm_num)
  have θd:=hθ.differentiableAt (by norm_num)
  have dT(i:OrbitSlot):= (frame_component_differentiable μ kd θd i).1
  have dN(i:OrbitSlot):= (frame_component_differentiable μ kd θd i).2
  have HA : frameD T a q=frameD T (frameD T l) q := by
    have E(i:OrbitSlot): orbitD i a q=orbitD i (frameD T l) q := directional_congr (planarBasis i) optical
    simp only [frameD,E]
  have hb : frameD T a q=frameD T (frameD N θ) q+frameD T (frameD T k) q := by
    have E(i:OrbitSlot): orbitD i a q=orbitD i (frameD N θ) q+orbitD i (frameD T k) q :=
      directional_add_real (planarBasis i) (dF N dN hθ) (dF T dT hk)
    simp only [frameD,E]
    ring
  have HC : frameD N κ q=frameD N (frameD N k) q-frameD N (frameD T θ) q := by
    have E(i:OrbitSlot): orbitD i κ q=orbitD i (frameD N k) q-orbitD i (frameD T θ) q :=
      directional_sub_real (planarBasis i) (dF N dN hk) (dF T dT hθ)
    simp only [frameD,E]
    ring
  have C:=frame_commutator μ kd θd hθ
  have L:=frame_trace μ kd θd hk
  dsimp only at C L
  have A : a q=frameD T l q:=optical.self_of_nhds
  change frameD N κ q-κ q*frameD N l q=_
  rw [HC]
  dsimp only [a,κ,T,N] at HA hb A ⊢
  have Aq := congrArg (fun x:ℝ=>x^2) A
  linear_combination L-C-HA+hb-Aq


/-- Native conformal connection on the normal vector: the component in
the tangent direction is minus the optical turning expression. -/
theorem normal_frame_acceleration {μ:ℝ} (hm:μ≠0) {k θ:OrbitPlane→ℝ}
    {q:OrbitPlane} (hk:DifferentiableAt ℝ k q) (hθ:DifferentiableAt ℝ θ q)
    (j:OrbitSlot) :
    let T:=tangentFrame μ k θ
    let N:=normalFrame μ k θ
    frameD N (fun x=>N x j) q+
      (∑ i,∑ b,N q i*N q b*horizontalΓ (conformalBase μ k) q j i b)=
        -(frameD N θ q+frameD T k q)*T q j := by
  dsimp only
  have H(i:OrbitSlot):=(frame_partial_derivatives μ hk hθ i j).2
  simp only [frameD,H,Fin.sum_univ_two,horizontal_conformal_symbol hm hk]
  fin_cases j <;> norm_num [tangentFrame,normalFrame,conformalSymbols] <;> field_simp [hm] <;> ring

/-- The standard optical-normal geodesic condition yields exactly the
turning expression used in the wave-front identity, because rescaling
the unit frame by the genuine optical lapse changes both directions
by the same strictly positive factor. -/
theorem optical_normal_condition {μ:ℝ} (hm:μ≠0) {k θ l:OrbitPlane→ℝ}
    {q:OrbitPlane} (hk:DifferentiableAt ℝ k q) (hθ:DifferentiableAt ℝ θ q)
    (hl:DifferentiableAt ℝ l q)
    (geo : let b:=fun x=>k x-l x
      let N:=normalFrame μ b θ
      ∀j:OrbitSlot,frameD N (fun x=>N x j) q+
        (∑ i,∑ n,N q i*N q n*horizontalΓ (conformalBase μ b) q j i n)=0) :
    frameD (normalFrame μ k θ) θ q+frameD (tangentFrame μ k θ) k q=
      frameD (tangentFrame μ k θ) l q := by
  let b:=fun x=>k x-l x
  let T:=tangentFrame μ k θ
  let N:=normalFrame μ k θ
  let T':=tangentFrame μ b θ
  let N':=normalFrame μ b θ
  have scalar(j:OrbitSlot):-(frameD N' θ q+frameD T' b q)*T' q j=0 := by
    have H:=normal_frame_acceleration hm (hk.sub hl) hθ j
    change _=-(frameD N' θ q+frameD T' b q)*T' q j at H
    exact H.symm.trans (geo j)
  have zero : frameD N' θ q+frameD T' b q=0 := by
    by_contra h
    have vanish (j:OrbitSlot):T' q j=0 := (mul_eq_zero.mp (scalar j)).resolve_left (neg_ne_zero.mpr h)
    have H0:=vanish 0
    have H1:=vanish 1
    change Real.exp (-b q)*Real.cos (θ q)/μ=0 at H0
    change Real.exp (-b q)*Real.sin (θ q)=0 at H1
    have A:Real.cos (θ q)=0:= (mul_eq_zero.mp ((div_eq_zero_iff.mp H0).resolve_right hm)).resolve_left (Real.exp_pos _).ne'
    have B:Real.sin (θ q)=0:= (mul_eq_zero.mp H1).resolve_left (Real.exp_pos _).ne'
    have U:=Real.sin_sq_add_cos_sq (θ q)
    rw [A,B] at U
    norm_num at U
  have SC : Real.exp (-(b q))=Real.exp (l q)*Real.exp (-k q) := by
    rw [←Real.exp_add];congr 1;dsimp [b];ring
  have sT(j:OrbitSlot):T' q j=Real.exp (l q)*T q j := by
    fin_cases j <;> norm_num [T,T',tangentFrame,SC] <;> ring
  have sN(j:OrbitSlot):N' q j=Real.exp (l q)*N q j := by
    fin_cases j <;> norm_num [N,N',normalFrame,SC] <;> ring
  have db(i:OrbitSlot):orbitD i b q=orbitD i k q-orbitD i l q :=
    directional_sub_real _ hk hl
  have E:Real.exp (l q)*(frameD N θ q+frameD T k q-frameD T l q)=0 := by
    unfold frameD at zero ⊢
    rw [sT,sT,sN,sN,db,db] at zero
    linear_combination zero
  exact sub_eq_zero.mp ((mul_eq_zero.mp E).resolve_left (Real.exp_pos _).ne')

end TruthMines.Results.KerrDeSitterAreaMetricEstimates.Optical
