module

public import TruthMines.Results.KerrDeSitterUniqueness.GlobalTwist
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic

/-! # Reflection of the normalized stationary twist

The derivative coefficients have the exact parity. Since the
primitive is constant along the entire lower axis, its additive
constant under reflection (or translation by one period) vanishes. -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Topology ContDiff
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
namespace TruthMines.Results.KerrDeSitterUniqueness.RawCircular

theorem GlobalTwist.reflectX {S:Space}(T:GlobalTwist S)(x y:ℝ):
    T.Y (-x,y)=T.Y (x,y):=by
  let f:=fun z:ℝ=>T.Y (-x,z)-T.Y (x,z)
  have df(z:ℝ):HasDerivAt f 0 z:=by
    have A:=sliceY_hasDeriv T.smooth (-x) z
    have B:=sliceY_hasDeriv T.smooth x z
    have D:=A.sub B
    have E:orbD 1 T.Y (-x,z)=orbD 1 T.Y (x,z):=by
      rw [T.dy,T.dy,(twistY_signed S).signX,one_mul]
    rw [E,sub_self] at D
    exact D
  have E:f y=f 0:=is_const_of_deriv_eq_zero (fun z=>(df z).differentiableAt) (fun z=>(df z).deriv) y 0
  change T.Y (-x,y)-T.Y (x,y)=T.Y (-x,0)-T.Y (x,0) at E
  rw [T.axisLeft,T.axisLeft,sub_self] at E
  exact sub_eq_zero.mp E

theorem GlobalTwist.periodX {S:Space}(T:GlobalTwist S)(x y:ℝ):
    T.Y (x+2*Real.pi,y)=T.Y (x,y):=by
  let f:=fun z:ℝ=>T.Y (x+2*Real.pi,z)-T.Y (x,z)
  have df(z:ℝ):HasDerivAt f 0 z:=by
    have A:=sliceY_hasDeriv T.smooth (x+2*Real.pi) z
    have B:=sliceY_hasDeriv T.smooth x z
    have D:=A.sub B
    have E:orbD 1 T.Y (x+2*Real.pi,z)=orbD 1 T.Y (x,z):=by
      rw [T.dy,T.dy]
      have H:twistY S ((x,z)+(2*Real.pi,0))=twistY S (x,z):=(twistY_signed S).px (x,z)
      change twistY S (x+2*Real.pi,z+0)=twistY S (x,z) at H
      simpa only [add_zero] using H
    rw [E,sub_self] at D
    exact D
  have E:f y=f 0:=is_const_of_deriv_eq_zero (fun z=>(df z).differentiableAt) (fun z=>(df z).deriv) y 0
  change T.Y (x+2*Real.pi,y)-T.Y (x,y)=T.Y (x+2*Real.pi,0)-T.Y (x,0) at E
  rw [T.axisLeft,T.axisLeft,sub_self] at E
  exact sub_eq_zero.mp E

theorem GlobalTwist.reflectRight {S:Space}(T:GlobalTwist S)(x y:ℝ):
    T.Y (2*Real.pi-x,y)=T.Y (x,y):=by
  rw [show 2*Real.pi-x=-x+2*Real.pi by ring,T.periodX,T.reflectX]

end TruthMines.Results.KerrDeSitterUniqueness.RawCircular
