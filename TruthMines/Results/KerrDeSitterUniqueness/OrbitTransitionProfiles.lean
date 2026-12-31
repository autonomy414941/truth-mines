module

public import TruthMines.Results.KerrDeSitterUniqueness.OrbitTransitionAffine
import Mathlib.Tactic

/-! # Exact profile transport under any equivariant coordinate isometry
The marked orbit map is an affine reflection of the rectangle, so
the lapse, axial radius, dragging and conformal factors transport
with their true time scale and orientation. -/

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

def affineMap(p:OrbitPlane):OrbitPlane:=(x0 E+sx E*p.1,y0 E+sy E*p.2)

def affineLinear:OrbitPlane→L[ℝ]OrbitPlane:=
  (sx E • ContinuousLinearMap.fst ℝ ℝ ℝ).prod (sy E • ContinuousLinearMap.snd ℝ ℝ ℝ)

theorem affine_deriv(p:OrbitPlane):HasFDerivAt (affineMap E) (affineLinear E) p:=
  ((affineLinear E).hasFDerivAt (x:=p)).const_add (x0 E,y0 E)

theorem affine_smooth:ContDiff ℝ ∞ (affineMap E):=
  (contDiff_const (c:=(x0 E,y0 E))).add (affineLinear E).contDiff

theorem affine_eq(p:OrbitPlane)(h:p∈closedOrbitRect2):E.F p=affineMap E p:=(affine_orbit E).2 p h

theorem affine_maps:MapsTo (affineMap E) closedOrbitRect2 closedOrbitRect2:=by
  intro p hp
  rw [←affine_eq E p hp]
  exact Extension.maps I E hp

theorem affine_interior:MapsTo (affineMap E) Exterior Exterior:=by
  intro p hp
  rw [←affine_eq E p (exterior_subset_closed hp),E.eq hp]
  exact orbit_maps I hp

theorem comp_dx (f:OrbitPlane→ℝ)(hf:Differentiable ℝ f)(p:OrbitPlane):
    dxConformal (f∘affineMap E) p=sx E*dxConformal f (affineMap E p):=by
  have h:HasFDerivAt (f∘affineMap E) ((fderiv ℝ f (affineMap E p)).comp (affineLinear E)) p:=
    (hf _).hasFDerivAt.comp p (affine_deriv E p)
  change fderiv ℝ (f∘affineMap E) p (1,0)=sx E*fderiv ℝ f (affineMap E p) (1,0)
  rw [h.fderiv,ContinuousLinearMap.comp_apply]
  have e:affineLinear E (1,0)=sx E • (1,0):=by ext <;> simp [affineLinear]
  rw [e,map_smul]
  rfl

theorem comp_dy (f:OrbitPlane→ℝ)(hf:Differentiable ℝ f)(p:OrbitPlane):
    dyConformal (f∘affineMap E) p=sy E*dyConformal f (affineMap E p):=by
  have h:HasFDerivAt (f∘affineMap E) ((fderiv ℝ f (affineMap E p)).comp (affineLinear E)) p:=
    (hf _).hasFDerivAt.comp p (affine_deriv E p)
  change fderiv ℝ (f∘affineMap E) p (0,1)=sy E*fderiv ℝ f (affineMap E p) (0,1)
  rw [h.fderiv,ContinuousLinearMap.comp_apply]
  have e:affineLinear E (0,1)=sy E • (0,1):=by ext <;> simp [affineLinear]
  rw [e,map_smul]
  rfl

theorem derivative_eq(p:OrbitPlane)(h:p∈Exterior):
    dxConformal (component I 2) p=sx E ∧
    dyConformal (component I 2) p=0 ∧
    dxConformal (component I 3) p=0 ∧
    dyConformal (component I 3) p=sy E:=by
  have e2:component I 2=ᶠ[𝓝 p] Prod.fst∘affineMap E:=by
    filter_upwards [(isOpen_Ioo.prod isOpen_Ioo).mem_nhds h] with z hz
    exact congrArg Prod.fst ((E.eq hz).symm.trans (affine_eq E z (exterior_subset_closed hz)))
  have e3:component I 3=ᶠ[𝓝 p] Prod.snd∘affineMap E:=by
    filter_upwards [(isOpen_Ioo.prod isOpen_Ioo).mem_nhds h] with z hz
    exact congrArg Prod.snd ((E.eq hz).symm.trans (affine_eq E z (exterior_subset_closed hz)))
  have x2:=directional_congr (1,0) e2
  have y2:=directional_congr (0,1) e2
  have x3:=directional_congr (1,0) e3
  have y3:=directional_congr (0,1) e3
  change dxConformal (component I 2) p=dxConformal (Prod.fst∘affineMap E) p at x2
  change dyConformal (component I 2) p=dyConformal (Prod.fst∘affineMap E) p at y2
  change dxConformal (component I 3) p=dxConformal (Prod.snd∘affineMap E) p at x3
  change dyConformal (component I 3) p=dyConformal (Prod.snd∘affineMap E) p at y3
  rw [comp_dx E Prod.fst differentiable_fst] at x2
  rw [comp_dy E Prod.fst differentiable_fst] at y2
  rw [comp_dx E Prod.snd differentiable_snd] at x3
  rw [comp_dy E Prod.snd differentiable_snd] at y3
  change dxConformal (component I 2) p=sx E*directional (1,0) Prod.fst (affineMap E p) at x2
  change dyConformal (component I 2) p=sy E*directional (0,1) Prod.fst (affineMap E p) at y2
  change dxConformal (component I 3) p=sx E*directional (1,0) Prod.snd (affineMap E p) at x3
  change dyConformal (component I 3) p=sy E*directional (0,1) Prod.snd (affineMap E p) at y3
  rw [d_fst,mul_one] at x2
  rw [d_fst,mul_zero] at y2
  rw [d_snd,mul_zero] at x3
  rw [d_snd,mul_one] at y3
  exact ⟨x2,y2,x3,y3⟩

theorem conformal_profile:
    EqOn S.a (T.a∘affineMap E) closedOrbitRect2:=by
  refine (show EqOn S.a (T.a∘affineMap E) Exterior from ?_).of_subset_closure
    S.a_smooth.continuous.continuousOn
    (T.a_smooth.continuous.comp (affine_smooth E).continuous).continuousOn exterior_subset_closed
    (exterior_closure.symm ▸ Subset.rfl)
  intro p hp
  obtain ⟨_,_,_,_,_,_,_,_,e,_⟩:=metric_data I p hp
  obtain ⟨_,b,_,d⟩:=derivative_eq E p hp
  rw [b,d,sy_sq E,zero_pow two_ne_zero,mul_zero,zero_add,mul_one,
    ←E.eq hp,affine_eq E p (exterior_subset_closed hp)] at e
  change S.a p=T.a (affineMap E p)
  have e':=Real.exp_injective e
  linarith

theorem drag_profile:
    EqOn S.drag (fun p=>I.B+I.s*T.drag (affineMap E p)) closedOrbitRect2:=by
  refine (show EqOn S.drag (fun p=>I.B+I.s*T.drag (affineMap E p)) Exterior from ?_).of_subset_closure
    S.drag_smooth.continuous.continuousOn
    (continuous_const.add (continuous_const.mul (T.drag_smooth.continuous.comp (affine_smooth E).continuous))).continuousOn
    exterior_subset_closed (exterior_closure.symm ▸ Subset.rfl)
  intro p hp
  have e:orbitMap I p=affineMap E p:=(E.eq hp).symm.trans (affine_eq E p (exterior_subset_closed hp))
  change S.drag p=I.B+I.s*T.drag (affineMap E p)
  rw [←e]
  exact (metric_data I p hp).2.2.1

theorem axial_profile(p:OrbitPlane)(h:p∈closedOrbitRect2):
    S.V p=T.V (affineMap E p):=by
  rw [←affine_eq E p h]
  exact (Extension.V_eq I E h).symm

theorem lapse_profile(p:OrbitPlane)(h:p∈closedOrbitRect2):
    S.U p=I.s*T.U (affineMap E p):=by
  rw [←affine_eq E p h]
  exact (Extension.U_eq I E h).symm

theorem drag_dx(p:OrbitPlane)(h:p∈Exterior):
    dxConformal S.drag p=I.s*sx E*dxConformal T.drag (affineMap E p):=by
  have ev:S.drag=ᶠ[𝓝 p] fun z=>I.B+I.s*T.drag (affineMap E z):=by
    filter_upwards [(isOpen_Ioo.prod isOpen_Ioo).mem_nhds h] with z hz
    exact drag_profile E (exterior_subset_closed hz)
  have d:=directional_congr (1,0) ev
  change dxConformal S.drag p=dxConformal (fun z=>I.B+I.s*T.drag (affineMap E z)) p at d
  rw [d]
  have hfd:HasFDerivAt (fun z=>T.drag (affineMap E z))
      ((fderiv ℝ T.drag (affineMap E p)).comp (affineLinear E)) p:=
    ((T.drag_smooth.differentiable (by simp) _).hasFDerivAt).comp p (affine_deriv E p)
  have e:=((hfd.const_mul I.s).const_add I.B)
  change fderiv ℝ (fun z=>I.B+I.s*T.drag (affineMap E z)) p (1,0)=_
  rw [e.fderiv]
  simp only [smul_apply,ContinuousLinearMap.comp_apply,smul_eq_mul]
  have a:affineLinear E (1,0)=sx E • (1,0):=by ext <;> simp [affineLinear]
  rw [a,map_smul,smul_eq_mul]
  change _=I.s*sx E*fderiv ℝ T.drag (affineMap E p) (1,0)
  ring

end TruthMines.Results.KerrDeSitterUniqueness.Transition
