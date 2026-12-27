module

public import TruthMines.Results.KerrDeSitterAreaMetricEstimates.OpticalMovingFrame
import Mathlib.Tactic

/-! # Focusing sign on the actual optical normal geodesics

The optical chart has logarithmic conformal factor k−log(UV).
Its geodesic normal field is an ordinary unit frame for that positive
metric. The wave-front evolution equation is obtained without imposing
any sign condition on the curvature itself: its required combination
is the Einstein-derived quadratic optical tensor. -/
@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
open Bundle Set Filter
open scoped Topology ContDiff Manifold Matrix BigOperators
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
namespace TruthMines.Results.KerrDeSitterAreaMetricEstimates.Optical
open Bochner
local notation "I₀" => 𝓘(ℝ,SpacetimeModel)
variable {X : Type*} [TopologicalSpace X] [ChartedSpace SpacetimeModel X] [IsManifold I₀ ∞ X]

private theorem frameD_log (T:OrbitPlane→CoV) {ρ:OrbitPlane→ℝ} {q:OrbitPlane}
    (hρ:DifferentiableAt ℝ ρ q) (hp:0<ρ q) :
    frameD T (fun x=>Real.log (ρ x)) q=frameD T ρ q/ρ q := by
  have d(i:OrbitSlot):orbitD i (fun x=>Real.log (ρ x)) q=(ρ q)⁻¹*orbitD i ρ q :=
    dir_chain (v:=planarBasis i) hρ (Real.hasDerivAt_log hp.ne')
  simp only [frameD,d]
  ring

private theorem Tlog_square (μ:ℝ) {k θ ρ:OrbitPlane→ℝ} {q:OrbitPlane}
    (hk:DifferentiableAt ℝ k q) (hθ:DifferentiableAt ℝ θ q)
    (hρ:ContDiffAt ℝ 2 ρ q) (hp:0<ρ q) :
    let T:=tangentFrame μ k θ
    let l:=fun q=>Real.log (ρ q)
    frameD T (frameD T ρ) q/ρ q=
      frameD T (frameD T l) q+(frameD T l q)^2 := by
  dsimp only
  let T:=tangentFrame μ k θ
  let l:=fun q=>Real.log (ρ q)
  have L:ContDiffAt ℝ 2 l q:=hρ.log hp.ne'
  have dρ:=hρ.differentiableAt (by norm_num)
  have ld:=L.differentiableAt (by norm_num)
  have dT(i:OrbitSlot):DifferentiableAt ℝ (fun x=>T x i) q := by
    fin_cases i
    · have hE:DifferentiableAt ℝ (fun x=>Real.exp (-k x)) q:=by exact hk.neg.exp
      have B:DifferentiableAt ℝ (fun x=>Real.exp (-k x)*Real.cos (θ x)) q:=hE.mul hθ.cos
      have H:=B.const_mul μ⁻¹
      convert H using 1
      funext x
      simp [T,tangentFrame];ring
    · simpa [T,tangentFrame,Pi.neg_apply] using hk.neg.exp.mul hθ.sin
  have dL(i:OrbitSlot):DifferentiableAt ℝ (orbitD i l) q :=
    (directional_contDiffAt (n:=1) (planarBasis i) L).differentiableAt (by norm_num)
  have dTL:DifferentiableAt ℝ (frameD T l) q:=((dT 0).mul (dL 0)).add ((dT 1).mul (dL 1))
  have E:frameD T ρ=ᶠ[𝓝 q] fun x=>ρ x*frameD T l x := by
    filter_upwards [hρ.eventually (by norm_num),dρ.continuousAt.tendsto.eventually (eventually_gt_nhds hp)] with x hx hx0
    rw [show frameD T l x=frameD T ρ x/ρ x from frameD_log T (hx.differentiableAt (by norm_num)) hx0]
    field_simp [hx0.ne']
  have P(i:OrbitSlot):orbitD i (frameD T ρ) q=
      orbitD i ρ q*frameD T l q+ρ q*orbitD i (frameD T l) q := by
    exact (directional_congr (planarBasis i) E).trans (directional_mul_real _ dρ dTL)
  have S:frameD T l q=frameD T ρ q/ρ q := frameD_log T dρ hp
  change frameD T (frameD T ρ) q/ρ q=_
  unfold frameD at S ⊢
  rw [P,P]
  field_simp [hp.ne']
  linear_combination -(frameD T l q)*ρ q*S

theorem optical_tensor_in_moving_frame {μ:ℝ} (hm:μ≠0) {F:Fields} {θ:OrbitPlane→ℝ}
    {q:OrbitPlane} (hk:ContDiffAt ℝ 2 F.k q) (hθ:DifferentiableAt ℝ θ q)
    (hρ:ContDiffAt ℝ 2 (orbitRadius F) q) (ρ0:0<orbitRadius F q) :
    let T:=tangentFrame μ F.k θ
    let N:=normalFrame μ F.k θ
    let l:=fun x=>Real.log (orbitRadius F x)
    let κ:=fun x=>frameD N F.k x-frameD T θ x
    (∑ i,∑ j,T q i*T q j*opticalTensor μ F q i j)=
      gaussianCurvature μ F q+frameD T (frameD T l) q+(frameD T l q)^2+κ q*frameD N l q := by
  dsimp only
  let T:=tangentFrame μ F.k θ
  let N:=normalFrame μ F.k θ
  let l:=fun x=>Real.log (orbitRadius F x)
  let κ:=fun x=>frameD N F.k x-frameD T θ x
  have kD:=hk.differentiableAt (by norm_num)
  have H:=frame_hessian hm kD hθ hρ
  have S:=Tlog_square μ kD hθ hρ ρ0
  have L:=frameD_log N (hρ.differentiableAt (by norm_num)) ρ0
  dsimp only at H S
  have unit:(∑ i,∑ j,T q i*T q j*conformalBase μ F.k q j i)=1 := by
    simp only [Fin.sum_univ_two,conformalBase_entry]
    have e:Real.exp (2*F.k q)*Real.exp (-F.k q)^2=1 := by
      rw [←Real.exp_nat_mul,←Real.exp_add]
      rw [show 2*F.k q+(2:ℕ)*(-F.k q)=0 by norm_num;ring,Real.exp_zero]
    simp [T,flatBaseEntry,tangentFrame,Fin.isValue]
    field_simp [hm]
    nlinarith only [e, congrArg (fun x:ℝ=>μ^2*x) (Real.sin_sq_add_cos_sq (θ q)),
      congrArg (fun x:ℝ=>Real.exp (2*F.k q)*Real.exp (-F.k q)^2*μ^2*x) (Real.sin_sq_add_cos_sq (θ q))]
  have expand:(∑ i,∑ j,T q i*T q j*opticalTensor μ F q i j)=
      gaussianCurvature μ F q*(∑ i,∑ j,T q i*T q j*conformalBase μ F.k q j i)+
      (∑ i,∑ j,T q i*T q j*orbitHess (conformalBase μ F.k) (orbitRadius F) i j q)/orbitRadius F q := by
    simp only [Fin.sum_univ_two,opticalTensor];ring
  rw [expand,unit,mul_one,H]
  change gaussianCurvature μ F q+(frameD T (frameD T (orbitRadius F)) q+κ q*frameD N (orbitRadius F) q)/orbitRadius F q=_
  rw [add_div,S,show κ q*frameD N (orbitRadius F) q/orbitRadius F q=κ q*frameD N l q by rw [L];ring]
  ring

/-- The signed normal derivative of κ/ρ is nonpositive at every
regular spacetime point satisfying the circular Einstein system.
This is an all-spin identity for the actual scalar derivatives. -/
theorem focusing_sign {g : PseudoRiemannianMetric I₀ X}
    {D : CovariantDerivative I₀ SpacetimeModel (TangentSpace I₀ : X→Type _)}
    {c : OpenPartialHomeomorph X SpacetimeModel} {p : X} {F : Fields} {shift : OrbitPlane→ℝ}
    {Ω : Set OrbitPlane} {μ Λ : ℝ} (hm : 0<μ)
    (P : CircularEinsteinPoint g D c p (conformalBase μ F.conformal) F.lapse F.axial shift Ω Λ)
    (S : F.Solves μ Λ Ω) (shiftEq : F.IsShift μ shift Ω) {θ:OrbitPlane→ℝ}
    (hθ:ContDiffAt ℝ 2 θ (proj (c p)))
    (optical : let q:=proj (c p)
      (fun x=>frameD (normalFrame μ F.k θ) θ x+frameD (tangentFrame μ F.k θ) F.k x)
      =ᶠ[𝓝 q] frameD (tangentFrame μ F.k θ) (fun x=>Real.log (orbitRadius F x))) :
    let q:=proj (c p)
    let T:=tangentFrame μ F.k θ
    let N:=normalFrame μ F.k θ
    let κ:=fun x=>frameD N F.k x-frameD T θ x
    frameD N κ q-κ q*frameD N (fun x=>Real.log (orbitRadius F x)) q≤0 := by
  let q:=proj (c p)
  let T:=tangentFrame μ F.k θ
  let N:=normalFrame μ F.k θ
  let l:=fun x=>Real.log (orbitRadius F x)
  let κ:=fun x=>frameD N F.k x-frameD T θ x
  have U:=S.Ureg.contDiffAt (P.regular.isOpen.mem_nhds P.interior)
  have V:=S.Vreg.contDiffAt (P.regular.isOpen.mem_nhds P.interior)
  obtain ⟨u,v⟩:=S.positive _ P.interior
  have k : ContDiffAt ℝ 2 F.k q:=(S.Areg.contDiffAt (P.regular.isOpen.mem_nhds P.interior)).add (V.log v.ne')
  have ρ : ContDiffAt ℝ 2 (orbitRadius F) q:=U.mul V
  have ρ0:0<orbitRadius F q:=mul_pos u v
  have H:=optical_tensor_in_moving_frame hm.ne' k (hθ.differentiableAt (by norm_num)) ρ ρ0
  have E:=wavefront_curvature_evolution μ k hθ optical
  have Z:=curvature_nonneg hm P S shiftEq (T q)
  have K:Real.exp (-2*F.k q)*conformalLaplacian μ F.k q= -gaussianCurvature μ F q := by
    unfold gaussianCurvature areaLap areaScale
    rw [show -2*F.k q= -(2*F.k q) by ring,Real.exp_neg];ring
  dsimp only at H E
  rw [K] at E
  change frameD N κ q-κ q*frameD N l q≤0
  linarith only [E,H,Z,sq_nonneg (κ q)]

end TruthMines.Results.KerrDeSitterAreaMetricEstimates.Optical
