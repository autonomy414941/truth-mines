module

public import TruthMines.Results.KerrDeSitterUniqueness.OrbitTransitionProfiles
public import TruthMines.Results.KerrDeSitterUniqueness.DotsRicciToRouthianBridge
import Mathlib.Tactic

/-! # Actual horizon area and oriented Komar invariants
These are the frozen nonlinear integrals, not assigned labels.
A possible reversal of the horizon order reverses the Komar sign. -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped Topology ContDiff Interval
open TruthMines.Core.Geometry.Lorentzian.Ernst TruthMines.Core.Geometry.Lorentzian.Ernst.Prolate
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
namespace TruthMines.Results.KerrDeSitterUniqueness.Transition
variable {S T:Space}{I:Between S T}(E:Extension I)

theorem integrate_polar_reflection(f:ℝ→ℝ):
    (∫ y in 0..Real.pi,f (y0 E+sy E*y))=∫ y in 0..Real.pi,f y:=by
  rcases y0_mem E with h|h
  · have k:sy E=1:=by unfold sy;rw [h];ring
    simp [h,k]
  · have k:sy E= -1:=by unfold sy;rw [h];field_simp [Real.pi_pos.ne'];ring
    have he:(fun y=>f (y0 E+sy E*y))=fun y=>f (Real.pi-y):=by funext y;rw [h,k];ring_nf
    rw [he,intervalIntegral.integral_comp_sub_left]
    simp

def horizonAt (R:Space)(x:ℝ):ℝ:=2*Real.pi*∫ y in 0..Real.pi,R.V (x,y)*Real.exp (R.a (x,y))

theorem horizonAt_eq(x:ℝ)(hx:x∈Icc 0 Real.pi):
    horizonAt S x=horizonAt T (x0 E+sx E*x):=by
  unfold horizonAt
  congr 1
  calc
    _=(∫ y in 0..Real.pi,T.V (x0 E+sx E*x,y0 E+sy E*y)*
          Real.exp (T.a (x0 E+sx E*x,y0 E+sy E*y))):=by
      apply intervalIntegral.integral_congr
      intro y hy
      have hy':y∈Icc 0 Real.pi:=by simpa [uIcc_of_le Real.pi_pos.le] using hy
      have hb:(x,y)∈closedOrbitRect2:=⟨hx,hy'⟩
      have e:S.a (x,y)=T.a (affineMap E (x,y)):=conformal_profile E hb
      change S.V (x,y)*Real.exp (S.a (x,y))=
        T.V (affineMap E (x,y))*Real.exp (T.a (affineMap E (x,y)))
      rw [axial_profile E _ hb,e]
    _=_:=integrate_polar_reflection E (fun y=>T.V (x0 E+sx E*x,y)*Real.exp (T.a (x0 E+sx E*x,y)))

theorem horizon_order:
    (sx E=1∧S.horizonAreaLeft=T.horizonAreaLeft∧S.horizonAreaRight=T.horizonAreaRight)∨
    (sx E= -1∧S.horizonAreaLeft=T.horizonAreaRight∧S.horizonAreaRight=T.horizonAreaLeft):=by
  have h0:=horizonAt_eq E 0 ⟨le_rfl,Real.pi_pos.le⟩
  have h1:=horizonAt_eq E Real.pi ⟨Real.pi_pos.le,le_rfl⟩
  rcases x0_mem E with h|h
  · have k:sx E=1:=by unfold sx;rw [h];ring
    rw [h,k] at h0 h1
    simp at h0 h1
    exact Or.inl ⟨k,h0,h1⟩
  · have k:sx E= -1:=by unfold sx;rw [h];field_simp [Real.pi_pos.ne'];ring
    rw [h,k] at h0 h1
    simp at h0 h1
    exact Or.inr ⟨k,h0,h1⟩

private theorem komar_integrand_eq(x:ℝ)(hx:x∈Ioo 0 Real.pi)(y:ℝ)(hy:y∈Icc 0 Real.pi):
    (S.μ⁻¹*(S.V (x,y))^3/S.U (x,y))*pderivOrbitX S.drag (x,y)=
      sx E*((T.μ⁻¹*(T.V (affineMap E (x,y)))^3/T.U (affineMap E (x,y)))*
        pderivOrbitX T.drag (affineMap E (x,y))):=by
  have hc:(x,y)∈closedOrbitRect2:=⟨Ioo_subset_Icc_self hx,hy⟩
  have a:=axial_profile E (x,y) hc
  have b:=lapse_profile E (x,y) hc
  by_cases hi:y∈Ioo 0 Real.pi
  · have h:(x,y)∈Exterior:=⟨hx,hi⟩
    have ut:0<T.U (affineMap E (x,y)):=U_pos T (affine_interior E h)
    change _*dxConformal S.drag (x,y)=sx E*(_*dxConformal T.drag (affineMap E (x,y)))
    rw [drag_dx E _ h,a,b,(affine_orbit E).1]
    field_simp [I.s_pos.ne',ut.ne']
  · have he:y=0∨y=Real.pi:=by
      by_contra! nh
      exact hi ⟨lt_of_le_of_ne hy.1 nh.1.symm,lt_of_le_of_ne hy.2 nh.2⟩
    have v:S.V (x,y)=0:=(Extension.V_zero_iff S _ hc).mpr he
    have w:T.V (affineMap E (x,y))=0:=a ▸ v
    simp [v,w]

theorem komar_transport(x:ℝ)(hx:x∈Ioo 0 Real.pi):
    S.komarAngularMomentumSlice x=sx E*T.komarAngularMomentumSlice (x0 E+sx E*x):=by
  unfold TwoHorizonStationaryAxisymmetricDeSitterSpacetime4.komarAngularMomentumSlice
  have e:(∫ y in 0..Real.pi,
        (S.μ⁻¹*(S.V (x,y))^3/S.U (x,y))*pderivOrbitX S.drag (x,y))=
      ∫ y in 0..Real.pi,sx E*((T.μ⁻¹*(T.V (affineMap E (x,y)))^3/T.U (affineMap E (x,y)))*
        pderivOrbitX T.drag (affineMap E (x,y))) :=by
    apply intervalIntegral.integral_congr
    intro y hy
    exact komar_integrand_eq E x hx y (by simpa [uIcc_of_le Real.pi_pos.le] using hy)
  rw [e,intervalIntegral.integral_const_mul]
  have h:=integrate_polar_reflection E (fun y=>
    (T.μ⁻¹*(T.V (x0 E+sx E*x,y))^3/T.U (x0 E+sx E*x,y))*
      pderivOrbitX T.drag (x0 E+sx E*x,y))
  change _*(sx E*(∫ y in 0..Real.pi,
    (T.μ⁻¹*(T.V (x0 E+sx E*x,y0 E+sy E*y))^3/T.U (x0 E+sx E*x,y0 E+sy E*y))*
      pderivOrbitX T.drag (x0 E+sx E*x,y0 E+sy E*y)))=_
  rw [h]
  ring

theorem komar_constant_transport (P:ReducedConformalRouthianPackage S)(Q:ReducedConformalRouthianPackage T):
    P.J=sx E*Q.J:=by
  let c:ℝ:=Real.pi/2
  have hc:c∈Ioo 0 Real.pi:=⟨by dsimp [c];linarith [Real.pi_pos],by dsimp [c];linarith [Real.pi_pos]⟩
  have e:=komar_transport E c hc
  have h:(x0 E+sx E*c)∈Ioo 0 Real.pi:=(affine_interior E (show (c,c)∈Exterior from ⟨hc,hc⟩)).1
  rw [P.komar_const c hc,Q.komar_const _ h] at e
  exact e

end TruthMines.Results.KerrDeSitterUniqueness.Transition
