module

public import TruthMines.Results.KerrDeSitterUniqueness.PrincipalPotentialGradients
public import TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.SmoothCompactIntegrals
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Tactic

/-! # Extension of the actual complex principal potential to the rods

The chiral gradient identity is nonsingular at the rods. We construct
the extension via line integrals of those actual metric expressions,
not by stipulating any complex coordinate on a horizon. -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped Topology ContDiff Interval
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.Prolate
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.Comparison
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
namespace TruthMines.Results.KerrDeSitterUniqueness.TypeD

variable (S:Space)(P:ReducedConformalRouthianPackage S)
namespace PrincipalPotential
variable (Q:PrincipalPotential S P)

theorem continuous_gradients :
    ContinuousOn (Q.X S P) closedOrbitRect2 ∧ ContinuousOn (Q.Y S P) closedOrbitRect2 := by
  rcases P.smooth_conformal with ⟨hm,hΛ,Ω,u0,v0,l,jx,jy,OΩ,sub,u3,v3,a3,l3,jx1,jy1,Y3,
    up,vp,Uf,Vf,lf,_⟩
  have lc:ContinuousOn P.lam closedOrbitRect2:=by
    apply ContinuousOn.mono _ sub
    exact (((Real.continuous_sin.comp continuous_fst).continuousOn.mul
      (Real.continuous_sin.comp continuous_snd).continuousOn).mul l3.continuousOn).congr lf
  have e:ContinuousOn (fun p=> (Real.exp (S.a p):ℂ)) closedOrbitRect2:=
    Complex.continuous_ofReal.comp_continuousOn (Real.continuous_exp.comp S.a_smooth.continuous).continuousOn
  have u:ContinuousOn (fun p=> (S.U p:ℂ)) closedOrbitRect2:=
    (Complex.continuous_ofReal.comp (U_smooth S).continuous).continuousOn
  have v:ContinuousOn (fun p=> (S.V p:ℂ)) closedOrbitRect2:=
    (Complex.continuous_ofReal.comp (V_smooth S).continuous).continuousOn
  have xp0:ContinuousOn (xp S P) closedOrbitRect2:=
    Complex.continuous_ofReal.comp_continuousOn (Real.continuous_exp.comp_continuousOn (lc.div_const 2))
  have xm0:ContinuousOn (xm S P) closedOrbitRect2:=
    Complex.continuous_ofReal.comp_continuousOn (Real.continuous_exp.comp_continuousOn (lc.neg.div_const 2))
  have c:ContinuousOn (Q.cyclic S P) closedOrbitRect2:=
    continuousOn_const.add (((Complex.continuous_ofReal.comp S.drag_smooth.continuous).continuousOn).mul continuousOn_const)
  have ct:ContinuousOn (fun _:OrbitPlane=>Q.cT) closedOrbitRect2:=continuousOn_const
  have ci:ContinuousOn (fun _:OrbitPlane=>Complex.I) closedOrbitRect2:=continuousOn_const
  have m:=xp0.mul ((u.mul ct).sub (v.mul c))
  have n:=xm0.mul ((u.mul ct).add (v.mul c))
  exact ⟨(e.div_const 2).mul (m.add n),((ci.mul e).div_const 2).mul (m.sub n)⟩

theorem sliceX (x y:ℝ) (hp:(x,y)∈Exterior):
    HasDerivAt (fun t=>Q.phi (t,y)) ((S.μ:ℂ)*Q.X S P (x,y)) x:=by
  obtain ⟨dr,di⟩:=Q.diff _ hp
  have h:HasDerivAt (fun t:ℝ=>(t,y)) (1,0) x:=(hasDerivAt_id x).prodMk (hasDerivAt_const x y)
  have rr:HasDerivAt (fun t=>(Q.phi (t,y)).re) (dxConformal (fun p=>(Q.phi p).re) (x,y)) x:=
    by
      change HasDerivAt ((fun p=>(Q.phi p).re) ∘ fun t=>(t,y))
        ((fderiv ℝ (fun p=>(Q.phi p).re) (x,y)) (1,0)) x
      exact dr.hasFDerivAt.comp_hasDerivAt x h
  have ii:HasDerivAt (fun t=>(Q.phi (t,y)).im) (dxConformal (fun p=>(Q.phi p).im) (x,y)) x:=
    by
      change HasDerivAt ((fun p=>(Q.phi p).im) ∘ fun t=>(t,y))
        ((fderiv ℝ (fun p=>(Q.phi p).im) (x,y)) (1,0)) x
      exact di.hasFDerivAt.comp_hasDerivAt x h
  have D:=rr.ofReal_comp.add (ii.ofReal_comp.const_mul Complex.I)
  have fn:(fun t=>(Q.phi (t,y)).re+Complex.I*(Q.phi (t,y)).im:ℝ→ℂ)=(fun t=>Q.phi (t,y)):=by
    funext t
    apply Complex.ext <;> simp
  change HasDerivAt (fun t=>(Q.phi (t,y)).re+Complex.I*(Q.phi (t,y)).im:ℝ→ℂ) _ x at D
  rw [fn] at D
  have e:=Q.principal_x S P _ hp
  have h0:(S.μ:ℂ)≠0:=Complex.ofReal_ne_zero.mpr S.μ_pos.ne'
  rw [←e]
  convert D using 1
  field_simp

theorem sliceY (x y:ℝ) (hp:(x,y)∈Exterior):
    HasDerivAt (fun t=>Q.phi (x,t)) (Q.Y S P (x,y)) y:=by
  obtain ⟨dr,di⟩:=Q.diff _ hp
  have h:HasDerivAt (fun t:ℝ=>(x,t)) (0,1) y:=(hasDerivAt_const y x).prodMk (hasDerivAt_id y)
  have rr:HasDerivAt (fun t=>(Q.phi (x,t)).re) (dyConformal (fun p=>(Q.phi p).re) (x,y)) y:=
    dr.hasFDerivAt.comp_hasDerivAt y h
  have ii:HasDerivAt (fun t=>(Q.phi (x,t)).im) (dyConformal (fun p=>(Q.phi p).im) (x,y)) y:=
    di.hasFDerivAt.comp_hasDerivAt y h
  have D:=rr.ofReal_comp.add (ii.ofReal_comp.const_mul Complex.I)
  have fn:(fun t=>(Q.phi (x,t)).re+Complex.I*(Q.phi (x,t)).im:ℝ→ℂ)=(fun t=>Q.phi (x,t)):=by
    funext t
    apply Complex.ext <;> simp
  change HasDerivAt (fun t=>(Q.phi (x,t)).re+Complex.I*(Q.phi (x,t)).im:ℝ→ℂ) _ y at D
  rw [fn] at D
  rw [←Q.principal_y S P _ hp]
  exact D

end PrincipalPotential
end TruthMines.Results.KerrDeSitterUniqueness.TypeD
