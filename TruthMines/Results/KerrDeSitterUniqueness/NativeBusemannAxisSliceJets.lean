/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeBusemannAxisJets
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic

/-! # Actual scalar vertical jets at a smooth polar axis

The axial radius is exactly sin(y) times its positive smooth
quotient. The genuine third derivative and mixed rate supply the
quadratic numerator coefficient, with the orientation sign retained.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Topology ContDiff BigOperators
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.AreaMetric

namespace TruthMines.Results.KerrDeSitterUniqueness.BusemannTarget

def axisSlice (f:OrbitPlane→ℝ)(x:ℝ):ℝ→ℝ:=fun y=>f (x,y)

theorem axisSlice_smooth {f:OrbitPlane→ℝ}(hf:ContDiff ℝ ∞ f)(x:ℝ):
    ContDiff ℝ ∞ (axisSlice f x):=hf.comp (contDiff_const.prodMk contDiff_id)

theorem axisSlice_deriv {f:OrbitPlane→ℝ}(hf:ContDiff ℝ ∞ f)(x:ℝ):
    deriv (axisSlice f x)=axisSlice (orbD 1 f) x:=
  funext fun y=>(sliceY_hasDeriv hf x y).deriv

theorem axisSlice_second {f:OrbitPlane→ℝ}(hf:ContDiff ℝ ∞ f)(x:ℝ):
    iteratedDeriv 2 (axisSlice f x)=axisSlice (orbD 1 (orbD 1 f)) x:=by
  rw [iteratedDeriv_succ (n:=1),iteratedDeriv_one,
    axisSlice_deriv hf,axisSlice_deriv (orbD_smooth hf 1)]

theorem nativeAxis_log_flat (S:Space)(T:GlobalTwist S){x y:ℝ}
    (hx:x∈Icc 0 Real.pi)(hy:y=0∨y=Real.pi):
    (nativeRegularFields S T).a (x,y)=(nativeRegularFields S T).b (x,y):=by
  change Real.log (S.v₀ (x,y))=S.a (x,y)
  rcases hy with rfl|rfl
  · rw [(S.strut_free_axes x hx).1,Real.log_exp]
  · rw [(S.strut_free_axes x hx).2,Real.log_exp]

theorem nativeAxisV_slice_jets (S:Space)(T:GlobalTwist S){x y:ℝ}
    (hx:x∈Icc 0 Real.pi)(hy:y=0∨y=Real.pi):
    let F:=nativeRegularFields S T
    let p:OrbitPlane:=(x,y)
    let e:=Real.exp (F.b p)
    let v:=axisSlice S.V x
    let vx:=axisSlice (orbD 0 S.V) x
    v y=0 ∧ deriv v y=Real.cos y*e ∧ iteratedDeriv 2 v y=0 ∧
      iteratedDeriv 3 v y=Real.cos y*e*(3*orbD 1 (orbD 1 F.a) p-1) ∧
      vx y=0 ∧ deriv vx y=Real.cos y*e*orbD 0 F.a p:=by
  let F:=nativeRegularFields S T
  let p:OrbitPlane:=(x,y)
  let a:=axisSlice F.a x
  let e:=Real.exp (F.b p)
  let ev:=Real.exp∘a
  let v:=axisSlice S.V x
  let vx:=axisSlice (orbD 0 S.V) x
  have hs:Real.sin y=0:=by rcases hy with rfl|rfl <;> simp
  have as:ContDiff ℝ ∞ a:=axisSlice_smooth F.a_smooth x
  have evs:ContDiff ℝ ∞ ev:=Real.contDiff_exp.comp as
  have hflat:a y=F.b p:=nativeAxis_log_flat S T hx hy
  have ad:deriv a y=0:=by
    rw [axisSlice_deriv F.a_smooth]
    exact reflected_derivativeY_zero F.a_smooth F.a_reflected hs
  have a2:iteratedDeriv 2 a y=orbD 1 (orbD 1 F.a) p:=by rw [axisSlice_second F.a_smooth];rfl
  have eval:ev y=e:=by change Real.exp (a y)=_;rw [hflat]
  have ed:deriv ev y=0:=by
    unfold ev
    rw [deriv_comp y Real.differentiableAt_exp (as.differentiable (by simp) y),ad,mul_zero]
  have exp2:iteratedDeriv 2 Real.exp (a y)=Real.exp (a y):=by
    simp [iteratedDeriv_succ]
  have e2:iteratedDeriv 2 ev y=e*orbD 1 (orbD 1 F.a) p:=by
    unfold ev
    have ex:ContDiffAt ℝ 2 Real.exp (a y):=Real.contDiff_exp.contDiffAt
    have ac:ContDiffAt ℝ 2 a y:=as.contDiffAt.of_le (by simp)
    rw [iteratedDeriv_comp_two ex ac,exp2,ad,a2,Real.deriv_exp,hflat]
    simp [e]
  have Vdef:v=fun t=>Real.sin t*ev t:=by
    funext t
    change S.V (x,t)=Real.sin t*Real.exp (F.a (x,t))
    rw [←nativeRegularFields_axial S T]
    rfl
  have vs:ContDiff ℝ ∞ v:=axisSlice_smooth (V_smooth S) x
  have sin2:iteratedDeriv 2 Real.sin y= -Real.sin y:=by
    simp [iteratedDeriv_succ]
  have sin3:iteratedDeriv 3 Real.sin y= -Real.cos y:=by
    simp [iteratedDeriv_succ]
  have hV0:v y=0:=by simp [Vdef,hs]
  have hV1:deriv v y=Real.cos y*e:=by
    rw [Vdef,deriv_fun_mul Real.differentiableAt_sin (evs.differentiable (by simp) y),
      Real.deriv_sin,eval,ed,hs]
    ring
  have hV2:iteratedDeriv 2 v y=0:=by
    have sc:ContDiffAt ℝ 2 Real.sin y:=Real.contDiff_sin.contDiffAt
    have ec:ContDiffAt ℝ 2 ev y:=evs.contDiffAt.of_le (by simp)
    rw [Vdef,iteratedDeriv_fun_mul sc ec]
    norm_num [Finset.sum_range_succ,iteratedDeriv_zero,iteratedDeriv_one,hs,ed,sin2,eval,Real.deriv_sin]
  have hV3:iteratedDeriv 3 v y=Real.cos y*e*(3*orbD 1 (orbD 1 F.a) p-1):=by
    have sc:ContDiffAt ℝ 3 Real.sin y:=Real.contDiff_sin.contDiffAt
    have ec:ContDiffAt ℝ 3 ev y:=evs.contDiffAt.of_le (by simp)
    rw [Vdef,iteratedDeriv_fun_mul sc ec]
    norm_num [Finset.sum_range_succ,iteratedDeriv_zero,iteratedDeriv_one,hs,ed,sin2,sin3,eval,e2,Real.deriv_sin]
    ring
  let ax:=axisSlice (orbD 0 F.a) x
  have axs:ContDiff ℝ ∞ ax:=axisSlice_smooth (orbD_smooth F.a_smooth 0) x
  have Vxdef:vx=fun t=>v t*ax t:=by
    funext t
    change orbD 0 S.V (x,t)=S.V (x,t)*orbD 0 F.a (x,t)
    rw [←nativeRegularFields_axial S T]
    change orbD 0 (sineExp 1 F.a) (x,t)=sineExp 1 F.a (x,t)*orbD 0 F.a (x,t)
    rw [sineExp_first F.a_smooth 1 0,sineCoord_first]
    simp [sineExp,sineCoord]
    ring
  have hx0:vx y=0:=by simp [Vxdef,hV0]
  have hx1:deriv vx y=Real.cos y*e*orbD 0 F.a p:=by
    rw [Vxdef,deriv_fun_mul (vs.differentiable (by simp) y) (axs.differentiable (by simp) y),
      hV1,hV0,zero_mul,add_zero]
    rfl
  exact ⟨hV0,hV1,hV2,hV3,hx0,hx1⟩

end TruthMines.Results.KerrDeSitterUniqueness.BusemannTarget
end
