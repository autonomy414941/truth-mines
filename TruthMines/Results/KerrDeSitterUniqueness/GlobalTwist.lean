module

public import TruthMines.Results.KerrDeSitterUniqueness.RegularTwistForms
import Mathlib.MeasureTheory.Integral.CurveIntegral.Poincare
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic

/-! # The normalized global twist potential and conserved Komar integral

The actual smooth one-form is globally closed. The ordinary Poincaré
lemma on the convex plane yields its genuine primitive, including
on the physical boundary. Its normalization and the frozen signed
Komar integral give the exact values on both axes. -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped ContDiff Topology Interval
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
namespace TruthMines.Results.KerrDeSitterUniqueness.RawCircular

def twistForm (S:Space)(p:OrbitPlane):OrbitPlane→L[ℝ]ℝ :=
  (twistX S p) • ContinuousLinearMap.fst ℝ ℝ ℝ+
  (twistY S p) • ContinuousLinearMap.snd ℝ ℝ ℝ

theorem twistForm_smooth (S:Space):ContDiff ℝ ∞ (twistForm S):=
  ((twistX_signed S).smooth.smul contDiff_const).add
    ((twistY_signed S).smooth.smul contDiff_const)

theorem twistForm_apply (S:Space)(p u:OrbitPlane):
    twistForm S p u=twistX S p*u.1+twistY S p*u.2:=by
  simp [twistForm]

private theorem actual_twist_deriv (S:Space)(p u v:OrbitPlane):
    fderiv ℝ (twistForm S) p u v=
      fderiv ℝ (twistX S) p u*v.1+fderiv ℝ (twistY S) p u*v.2:=by
  have dx:=((twistX_signed S).smooth.differentiable (by simp) p).hasFDerivAt
  have dy:=((twistY_signed S).smooth.differentiable (by simp) p).hasFDerivAt
  have D:HasFDerivAt (twistForm S) _ p:=
    (dx.smul (hasFDerivAt_const (ContinuousLinearMap.fst ℝ ℝ ℝ) p)).add
      (dy.smul (hasFDerivAt_const (ContinuousLinearMap.snd ℝ ℝ ℝ) p))
  rw [D.fderiv]
  simp

private theorem fderiv_plane (f:OrbitPlane→ℝ)(p u:OrbitPlane):
    fderiv ℝ f p u=u.1*orbD 0 f p+u.2*orbD 1 f p:=by
  have E:u=u.1 • planarBasis 0+u.2 • planarBasis 1:=by
    ext <;> simp [planarBasis]
  nth_rw 1 [E]
  rw [map_add,map_smul,map_smul]
  rfl

theorem twistForm_symm (S:Space)(p u v:OrbitPlane):
    fderiv ℝ (twistForm S) p u v=fderiv ℝ (twistForm S) p v u:=by
  rw [actual_twist_deriv,actual_twist_deriv]
  rw [fderiv_plane (twistX S) p u,fderiv_plane (twistY S) p u,
    fderiv_plane (twistX S) p v,fderiv_plane (twistY S) p v,twist_closed S p]
  ring

structure GlobalTwist (S:Space) where
  Y : OrbitPlane→ℝ
  J : ℝ
  smooth:ContDiff ℝ ∞ Y
  dx:∀p,orbD 0 Y p=twistX S p
  dy:∀p,orbD 1 Y p=twistY S p
  axisLeft:∀x:ℝ,Y (x,0) = -4*J
  axisRight:∀x:ℝ,Y (x,Real.pi)=4*J
  komar:∀x∈Ioo (0:ℝ) Real.pi,S.komarAngularMomentumSlice x=J

theorem globalTwist_exists (S:Space):Nonempty (GlobalTwist S):=by
  obtain ⟨Y,dY⟩:=convex_univ.exists_forall_hasFDerivAt_of_fderiv_symmetric
    isOpen_univ ((twistForm_smooth S).differentiable (by simp)).differentiableOn
    (fun p _ u v=>twistForm_symm S p u v)
  have D(p:OrbitPlane):HasFDerivAt Y (twistForm S p) p:=dY p (mem_univ _)
  have diff:Differentiable ℝ Y:=fun p=>(D p).differentiableAt
  have fY:fderiv ℝ Y=twistForm S:=funext (fun p=>(D p).fderiv)
  have smooth:ContDiff ℝ ∞ Y:=by
    apply contDiff_infty.2
    intro n
    cases n with
    | zero => exact contDiff_zero.2 diff.continuous
    | succ n =>
      rw [Nat.cast_succ,contDiff_succ_iff_fderiv,fY]
      exact ⟨diff,by simp,(twistForm_smooth S).of_le (by simp)⟩
  have dx(p:OrbitPlane):orbD 0 Y p=twistX S p:=by
    unfold orbD
    rw [fY,twistForm_apply]
    simp [planarBasis]
  have dy(p:OrbitPlane):orbD 1 Y p=twistY S p:=by
    unfold orbD
    rw [fY,twistForm_apply]
    simp [planarBasis]
  have axis(z:ℝ)(hz:Real.sin z=0)(x:ℝ):Y (x,z)=Y (0,z):=by
    apply is_const_of_deriv_eq_zero (f:=fun t=>Y (t,z))
    · exact fun t=>(sliceX_hasDeriv smooth t z).differentiableAt
    · intro t
      rw [(sliceX_hasDeriv smooth t z).deriv,dx]
      simp [twistX,hz]
  let J:ℝ:=(Y (0,Real.pi)-Y (0,0))/8
  let c:ℝ:=(Y (0,Real.pi)+Y (0,0))/2
  let Z:OrbitPlane→ℝ:=fun p=>Y p-c
  have zs:ContDiff ℝ ∞ Z:=smooth.sub contDiff_const
  have dz(a:OrbitSlot)(p:OrbitPlane):orbD a Z p=orbD a Y p:=by
    unfold Z
    rw [orbD_sub smooth contDiff_const]
    simp [orbD]
  refine ⟨⟨Z,J,zs,fun p=>by rw [dz,dx],fun p=>by rw [dz,dy],?_,?_,?_⟩⟩
  · intro x
    unfold Z J c
    rw [axis 0 Real.sin_zero x];ring
  · intro x
    unfold Z J c
    rw [axis Real.pi Real.sin_pi x];ring
  · intro x hx
    have hsin:Real.sin x≠0:=(Real.sin_pos_of_pos_of_lt_pi hx.1 hx.2).ne'
    have E(t:ℝ):twistY S (x,t)=
        -((S.μ⁻¹*S.V (x,t)^3/S.U (x,t))*pderivOrbitX S.drag (x,t)):=by
      rw [twistY_eq S hsin]
      have e:orbD 0 S.drag (x,t)=pderivOrbitX S.drag (x,t):=rfl
      rw [e];unfold weight;ring
    have hInt:IntervalIntegrable (fun t=>twistY S (x,t)) volume 0 Real.pi:=
      ((twistY_signed S).smooth.continuous.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _
    have df(t:ℝ):HasDerivAt (fun t=>Y (x,t)) (twistY S (x,t)) t:=by
      rw [←dy]
      exact sliceY_hasDeriv smooth x t
    have I:=intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _=>df t) hInt
    unfold TwoHorizonStationaryAxisymmetricDeSitterSpacetime4.komarAngularMomentumSlice
    have R:(fun t=>S.μ⁻¹*S.V (x,t)^3/S.U (x,t)*pderivOrbitX S.drag (x,t))=
      fun t=>-twistY S (x,t):=by funext t;rw [E,neg_neg]
    rw [R,intervalIntegral.integral_neg,I,axis 0 Real.sin_zero x,axis Real.pi Real.sin_pi x]
    unfold J
    ring

end TruthMines.Results.KerrDeSitterUniqueness.RawCircular
