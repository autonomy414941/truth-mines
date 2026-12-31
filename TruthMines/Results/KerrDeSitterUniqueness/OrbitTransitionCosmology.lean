module

public import TruthMines.Results.KerrDeSitterUniqueness.OrbitTransitionCharges
import Mathlib.Tactic

/-! # Cosmological parameter from the true orbit area equation
After arbitrary-isometry affine rigidity, the scalar area equation
`Delta rho = -2 Lambda exp(2a) rho` identifies the cosmological
parameter without an additional coordinate-curvature axiom. -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Topology ContDiff
open TruthMines.Core.Geometry.Lorentzian.Ernst TruthMines.Core.Geometry.Lorentzian.Ernst.Prolate
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
namespace TruthMines.Results.KerrDeSitterUniqueness.Transition
variable {S T:Space}{I:Between S T}(E:Extension I)

private theorem derivative_diff (v:OrbitPlane)(f:OrbitPlane→ℝ)(hf:ContDiff ℝ ∞ f):
    Differentiable ℝ (directional v f):=by
  intro p
  have h:ContDiffAt ℝ (1+1) f p:=hf.contDiffAt.of_le (by simp)
  exact (directional_contDiffAt (n:=1) v h).differentiableAt (by simp)

private theorem second_product(v p:OrbitPlane)(f g:OrbitPlane→ℝ)
    (hf:ContDiff ℝ ∞ f)(hg:ContDiff ℝ ∞ g):
    directional v (directional v (fun z=>f z*g z)) p=
      directional v (directional v f) p*g p+
      2*directional v f p*directional v g p+f p*directional v (directional v g) p:=by
  have df:=hf.differentiable (by simp)
  have dg:=hg.differentiable (by simp)
  have ddf:=derivative_diff v f hf
  have ddg:=derivative_diff v g hg
  have e:directional v (fun z=>f z*g z)=fun z=>directional v f z*g z+f z*directional v g z:=by
    funext z
    exact directional_mul_real v (df z) (dg z)
  rw [e,directional_add_real v ((ddf p).fun_mul (dg p)) ((df p).fun_mul (ddg p)),
    directional_mul_real v (ddf p) (dg p),directional_mul_real v (df p) (ddg p)]
  ring

def areaDensity(R:Space)(p:OrbitPlane):ℝ:=R.U p*R.V p

theorem areaDensity_smooth(R:Space):ContDiff ℝ ∞ (areaDensity R):=(U_smooth R).mul (V_smooth R)

theorem area_equation(R:Space)(p:OrbitPlane)(hp:p∈Exterior):
    conformalLaplacian R.μ (areaDensity R) p=
      -2*R.Λ*Real.exp (2*R.a p)*areaDensity R p:=by
  obtain ⟨W⟩:=globalTwist_exists R
  have ev:=scalar_V R W hp
  have eu:=scalar_U R W hp
  have u0: R.U p≠0:=(U_pos R hp).ne'
  have v0: R.V p≠0:=(V_pos R hp).ne'
  have e:conformalLaplacian R.μ (areaDensity R) p=
      conformalLaplacian R.μ R.U p*R.V p+2*conformalDot R.μ R.U R.V p+
        R.U p*conformalLaplacian R.μ R.V p:=by
    unfold conformalLaplacian conformalDot areaDensity
    change R.μ⁻¹^2*directional (1,0) (directional (1,0) (fun z=>R.U z*R.V z)) p+
      directional (0,1) (directional (0,1) (fun z=>R.U z*R.V z)) p=_
    rw [second_product (1,0) p R.U R.V (U_smooth R) (V_smooth R),
      second_product (0,1) p R.U R.V (U_smooth R) (V_smooth R)]
    simp [dxConformal,dyConformal,directions,radial,polar]
    ring
  rw [e]
  calc
    _=R.V p*conformalEqU R.μ R.Λ R.U R.V R.a W.Y p+
      R.U p*conformalEqV R.μ R.Λ R.U R.V R.a W.Y p-
      2*R.Λ*Real.exp (2*R.a p)*areaDensity R p:=by
      unfold conformalEqU conformalEqV areaDensity
      field_simp [u0,v0]
      ring
    _=_:=by rw [ev,eu];ring

private theorem directional_scale(v p:OrbitPlane)(c:ℝ)(f:OrbitPlane→ℝ)(hf:DifferentiableAt ℝ f p):
    directional v (fun z=>c*f z) p=c*directional v f p:=by
  rw [directional_mul_real v (differentiableAt_const _) hf,directional_const,zero_mul,zero_add]

theorem second_dx_comp(f:OrbitPlane→ℝ)(hf:ContDiff ℝ ∞ f)(p:OrbitPlane):
    dxConformal (dxConformal (f∘affineMap E)) p=dxConformal (dxConformal f) (affineMap E p):=by
  have e:dxConformal (f∘affineMap E)=fun z=>sx E*dxConformal f (affineMap E z):=
    funext (comp_dx E f (hf.differentiable (by simp)))
  rw [e]
  change directional (1,0) (fun z=>sx E*(dxConformal f∘affineMap E) z) p=_
  have d: Differentiable ℝ (dxConformal f):=derivative_diff (1,0) f hf
  rw [directional_scale (1,0) p _ _ ((d _).comp p ((affine_smooth E).differentiable (by simp) _))]
  change sx E*dxConformal (dxConformal f∘affineMap E) p=_
  rw [comp_dx E (dxConformal f) d]
  calc _=(sx E)^2*dxConformal (dxConformal f) (affineMap E p):=by ring
       _=_:=by rw [sx_sq E,one_mul]

theorem second_dy_comp(f:OrbitPlane→ℝ)(hf:ContDiff ℝ ∞ f)(p:OrbitPlane):
    dyConformal (dyConformal (f∘affineMap E)) p=dyConformal (dyConformal f) (affineMap E p):=by
  have e:dyConformal (f∘affineMap E)=fun z=>sy E*dyConformal f (affineMap E z):=
    funext (comp_dy E f (hf.differentiable (by simp)))
  rw [e]
  change directional (0,1) (fun z=>sy E*(dyConformal f∘affineMap E) z) p=_
  have d:Differentiable ℝ (dyConformal f):=derivative_diff (0,1) f hf
  rw [directional_scale (0,1) p _ _ ((d _).comp p ((affine_smooth E).differentiable (by simp) _))]
  change sy E*dyConformal (dyConformal f∘affineMap E) p=_
  rw [comp_dy E (dyConformal f) d]
  calc _=(sy E)^2*dyConformal (dyConformal f) (affineMap E p):=by ring
       _=_:=by rw [sy_sq E,one_mul]

theorem density_eq(p:OrbitPlane)(p':p∈closedOrbitRect2):
    areaDensity S p=I.s*areaDensity T (affineMap E p):=by
  unfold areaDensity
  rw [lapse_profile E p p',axial_profile E p p']
  ring

private theorem directional_density_eq (v p:OrbitPlane)(h:p∈Exterior):
    directional v (areaDensity S) p=I.s*directional v (areaDensity T∘affineMap E) p:=by
  have ev:areaDensity S=ᶠ[𝓝 p] fun z=>I.s*(areaDensity T∘affineMap E) z:=by
    filter_upwards [(isOpen_Ioo.prod isOpen_Ioo).mem_nhds h] with z hz
    exact density_eq E z (exterior_subset_closed hz)
  rw [directional_congr v ev,directional_scale v p _ _
    (((areaDensity_smooth T).comp (affine_smooth E)).differentiable (by simp) p)]

private theorem directional_second_density_eq (v p:OrbitPlane)(h:p∈Exterior):
    directional v (directional v (areaDensity S)) p=
      I.s*directional v (directional v (areaDensity T∘affineMap E)) p:=by
  have ev:directional v (areaDensity S)=ᶠ[𝓝 p] fun z=>I.s*directional v (areaDensity T∘affineMap E) z:=by
    filter_upwards [(isOpen_Ioo.prod isOpen_Ioo).mem_nhds h] with z hz
    exact directional_density_eq E v z hz
  rw [directional_congr v ev,directional_scale v p _ _
    (derivative_diff v _ ((areaDensity_smooth T).comp (affine_smooth E)) p)]

include E in
theorem cosmology_eq:S.Λ=T.Λ:=by
  let p:OrbitPlane:=(Real.pi/2,Real.pi/2)
  have a:0<Real.pi/2:=by linarith [Real.pi_pos]
  have b:Real.pi/2<Real.pi:=by linarith [Real.pi_pos]
  have hp:p∈Exterior:=⟨⟨a,b⟩,⟨a,b⟩⟩
  let q:=affineMap E p
  have hq:q∈Exterior:=affine_interior E hp
  have e:conformalLaplacian S.μ (areaDensity S) p=I.s*conformalLaplacian T.μ (areaDensity T) q:=by
    unfold conformalLaplacian
    have x:=directional_second_density_eq E (1,0) p hp
    have y:=directional_second_density_eq E (0,1) p hp
    change dxConformal (dxConformal (areaDensity S)) p=I.s*dxConformal (dxConformal (areaDensity T∘affineMap E)) p at x
    change dyConformal (dyConformal (areaDensity S)) p=I.s*dyConformal (dyConformal (areaDensity T∘affineMap E)) p at y
    rw [second_dx_comp E _ (areaDensity_smooth T)] at x
    rw [second_dy_comp E _ (areaDensity_smooth T)] at y
    rw [x,y,(affine_orbit E).1]
    change _=I.s*(T.μ⁻¹^2*dxConformal (dxConformal (areaDensity T)) q+
      dyConformal (dyConformal (areaDensity T)) q)
    ring
  have ae:S.a p=T.a q:=conformal_profile E (exterior_subset_closed hp)
  rw [area_equation S p hp,area_equation T q hq,density_eq E p (exterior_subset_closed hp),ae] at e
  change -2*S.Λ*Real.exp (2*T.a q)*(I.s*areaDensity T q)=I.s*(-2*T.Λ*Real.exp (2*T.a q)*areaDensity T q) at e
  have c:0<Real.exp (2*T.a q)*I.s*areaDensity T q:=mul_pos
    (mul_pos (Real.exp_pos _) I.s_pos) (mul_pos (U_pos T hq) (V_pos T hq))
  apply mul_left_cancel₀ c.ne'
  linear_combination -e/2

end TruthMines.Results.KerrDeSitterUniqueness.Transition
