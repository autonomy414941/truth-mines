/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeDoubleRadialEuclidean26
public import TruthMines.Results.KerrDeSitterUniqueness.NativeSingleRadialEuclidean61
import all TruthMines.Results.KerrDeSitterUniqueness.NativeFlatRadialFourthTwist
import all TruthMines.Results.KerrDeSitterUniqueness.NativeFlatRadialDriftAlgebra
import all TruthMines.Results.KerrDeSitterUniqueness.NativeHorizonDensityLift
import all TruthMines.Results.KerrDeSitterUniqueness.NativeCornerPhysicalDensity6
import Mathlib.Tactic

/-! Continuous regular source and planar trace formulas for the true
six-normal radial lift. Positivity of q is required precisely on the
set on which the source is used. -/
@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Function
open scoped Topology ContDiff Laplacian
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular

namespace TruthMines.Results.KerrDeSitterUniqueness.RadialLift

def regularFourthTwistSource (q v z hq hv:OrbitPlane→ℝ)(p:OrbitPlane):ℝ:=
  -conformalDot 1 q z p/q p+4*conformalDot 1 v z p-
    4*z p*(hq p/q p-4*hv p)

theorem regularFourthTwistSource_continuousOn {q v z hq hv:OrbitPlane→ℝ}
    (qs:ContDiff ℝ ∞ q)(vs:ContDiff ℝ ∞ v)(zs:ContDiff ℝ ∞ z)
    (hc:Continuous hq)(hd:Continuous hv){K:Set OrbitPlane}
    (hpos:∀p∈K,0<q p):ContinuousOn (regularFourthTwistSource q v z hq hv) K:=by
  have hdot {f g:OrbitPlane→ℝ}(fs:ContDiff ℝ ∞ f)(gs:ContDiff ℝ ∞ g):
      Continuous (conformalDot 1 f g):=by
    rw [show conformalDot 1 f g=(fun p=>orbD 0 f p*orbD 0 g p+orbD 1 f p*orbD 1 g p) from
      funext (flatDot1 f g)]
    exact ((orbD_smooth fs 0).continuous.mul (orbD_smooth gs 0).continuous).add
      ((orbD_smooth fs 1).continuous.mul (orbD_smooth gs 1).continuous)
  exact ((((hdot qs zs).continuousOn.neg.div qs.continuous.continuousOn (fun p hp=>(hpos p hp).ne')).add
      (continuousOn_const.mul (hdot vs zs).continuousOn)).sub
    ((continuousOn_const.mul zs.continuous.continuousOn).mul
      ((hc.continuousOn.div qs.continuous.continuousOn (fun p hp=>(hpos p hp).ne')).sub
        (continuousOn_const.mul hd.continuousOn))))

theorem fourthTwistSource_eq {q v z hq hv:OrbitPlane→ℝ}{p:OrbitPlane}
    (qs:DifferentiableAt ℝ q p)(vs:DifferentiableAt ℝ v p)(hpos:0<q p)(hy:0<p.2)
    (hqy:orbD 1 q p=p.2*hq p)(hvy:orbD 1 v p=p.2*hv p):
    let f:=fun w=>Real.log (q w)-4*v w;
    (-conformalDot 1 f z p-4*z p/p.2*orbD 1 f p=regularFourthTwistSource q v z hq hv p):=by
  dsimp [regularFourthTwistSource]
  simp only [flatDot1,logQ_sub_v_rate qs vs hpos]
  field_simp [hy.ne',hpos.ne']
  rw [hqy,hvy]
  ring

def regularLift26Trace (gx gy:OrbitPlane→ℝ)(p:OrbitPlane):ℝ:=
  2*gx p+p.1*orbD 0 gx p+6*gy p+p.2*orbD 1 gy p

theorem regularLift26Trace_continuous {gx gy:OrbitPlane→ℝ}
    (gs:ContDiff ℝ ∞ gx)(hs:ContDiff ℝ ∞ gy):Continuous (regularLift26Trace gx gy):=
  ((((continuous_const.mul gs.continuous).add (continuous_fst.mul
    (orbD_smooth gs 0).continuous)).add (continuous_const.mul hs.continuous)).add
      (continuous_snd.mul (orbD_smooth hs 1).continuous))

theorem regularLift26Trace_eq {f gx gy:OrbitPlane→ℝ}
    (gs:ContDiff ℝ ∞ gx)(hs:ContDiff ℝ ∞ gy)
    (hg:∀p,orbD 0 f p=p.1*gx p)(hh:∀p,orbD 1 f p=p.2*gy p)
    {p:OrbitPlane}(hx:0<p.1)(hy:0<p.2):
    flatTwistRadialLaplacian true f p=regularLift26Trace gx gy p:=by
  have gxD:orbD 0 (orbD 0 f) p=gx p+p.1*orbD 0 gx p:=by
    rw [show orbD 0 f=fun p=>p.1*gx p from funext hg,
      orbD_mul contDiff_fst gs,density_coordD0,one_mul]
  have gyD:orbD 1 (orbD 1 f) p=gy p+p.2*orbD 1 gy p:=by
    rw [show orbD 1 f=fun p=>p.2*gy p from funext hh,
      orbD_mul contDiff_snd hs,coordSndD1,one_mul]
  unfold flatTwistRadialLaplacian flatRadialLaplacian
  change (1:ℝ)⁻¹^2*orbD 0 (orbD 0 f) p+orbD 1 (orbD 1 f) p+
    flatRadialCoefficientX true p*orbD 0 f p+flatRadialCoefficientY true p*orbD 1 f p+
    4*orbD 1 f p/p.2=_
  rw [gxD,gyD,hg,hh]
  simp only [inv_one,one_pow,one_mul,flatRadialCoefficientX,flatRadialCoefficientY,ite_true,regularLift26Trace]
  field_simp [hx.ne',hy.ne']
  ring

theorem regularLift61Trace_eq {f g:OrbitPlane→ℝ}
    (gs:ContDiff ℝ ∞ g)(hg:∀p,orbD 0 f p=p.1*g p)
    {p:OrbitPlane}(hx:0<p.1):
    conformalLaplacian 1 f p+5*orbD 0 f p/p.1=regularLift61Trace f g p:=by
  have gx:orbD 0 (orbD 0 f) p=g p+p.1*orbD 0 g p:=by
    rw [show orbD 0 f=fun p=>p.1*g p from funext hg,orbD_mul contDiff_fst gs,density_coordD0,one_mul]
  change (1:ℝ)⁻¹^2*orbD 0 (orbD 0 f) p+orbD 1 (orbD 1 f) p+5*orbD 0 f p/p.1=_
  rw [gx,hg]
  simp only [inv_one,one_pow,one_mul,regularLift61Trace]
  field_simp [hx.ne']
  ring

theorem continuous_twist_rect_eq {F G:OrbitPlane→ℝ}{a b c d:ℝ}
    (hab:a<b)(hcd:c<d)(hF:Continuous F)
    (hG:ContinuousOn G (Icc a b×ˢIcc c d))
    (h:EqOn F G (Ioo a b×ˢIoo c d)):
    EqOn F G (Icc a b×ˢIcc c d):=by
  refine h.of_subset_closure hF.continuousOn hG (fun _ hp=>⟨Ioo_subset_Icc_self hp.1,Ioo_subset_Icc_self hp.2⟩) ?_
  rw [closure_prod_eq,closure_Ioo hab.ne,closure_Ioo hcd.ne]

end TruthMines.Results.KerrDeSitterUniqueness.RadialLift
end
