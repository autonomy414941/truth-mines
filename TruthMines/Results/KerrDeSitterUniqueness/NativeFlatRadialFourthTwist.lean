/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeUnitPhysicalTwistZ
public import TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.TwistConjugation
import all TruthMines.Results.KerrDeSitterUniqueness.NativeFlatRadialDriftAlgebra
import all TruthMines.Results.KerrDeSitterUniqueness.NativeRelativeTwistAxis
import Mathlib.Tactic

/-! Exact fourth-order regular twist equation in the physical meridian.
The radial coefficient is 5/y, not 1/y. All calculations with singular
factors are restricted to positive inward radii. -/
@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Function
open scoped Topology ContDiff
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Core.Geometry.Lorentzian.Ernst.Prolate
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.AreaMetric
open TruthMines.Results.KerrDeSitterUniqueness.BulkVariation

namespace TruthMines.Results.KerrDeSitterUniqueness.RadialLift

def flatTwistRadialLaplacian (i:Bool)(f:OrbitPlane→ℝ)(p:OrbitPlane):ℝ:=
  flatRadialLaplacian i true f p+4*orbD 1 f p/p.2

private theorem yFourth_rate (p:OrbitPlane)(k:Fin 2):
    orbD k (fun z:OrbitPlane=>z.2^4) p=4*p.2^3*orbD k Prod.snd p:=by
  change directional (planarBasis k) (fun z:OrbitPlane=>z.2^4) p=4*p.2^3*directional (planarBasis k) Prod.snd p
  rw [dir_chain (differentiableAt_snd : DifferentiableAt ℝ (Prod.snd:OrbitPlane→ℝ) p) (hasDerivAt_pow 4 p.2)]
  rfl

private theorem snd_lap (p:OrbitPlane):conformalLaplacian 1 (Prod.snd:OrbitPlane→ℝ) p=0:=by
  change (1:ℝ)⁻¹^2*orbD 0 (orbD 0 Prod.snd) p+orbD 1 (orbD 1 Prod.snd) p=0
  rw [coordSndD0,coordSndD1]
  simp [orbD]

private theorem yFourth_lap (i:Bool){p:OrbitPlane}(hy:0<p.2):
    flatRadialLaplacian i true (fun z:OrbitPlane=>z.2^4) p=16*p.2^2:=by
  have H:HasDerivAt (fun y:ℝ=>4*y^3) (12*p.2^2) p.2:=by
    convert (hasDerivAt_pow 3 p.2).const_mul (4:ℝ) using 1
    ring
  have L:=lap_chain 1 (f:=(Prod.snd:OrbitPlane→ℝ)) (φ:=fun y:ℝ=>y^4)
    (φ':=fun y=>4*y^3) (contDiff_snd.contDiffAt)
    (Eventually.of_forall (fun y=>by simpa using hasDerivAt_pow 4 y)) H
  unfold flatRadialLaplacian
  rw [L,yFourth_rate p 0,yFourth_rate p 1,flatDot1,snd_lap,coordSndD0,coordSndD1]
  simp [flatRadialCoefficientY]
  field_simp [hy.ne']
  ring

private theorem yFourth_mul_rate {z:OrbitPlane→ℝ}{p:OrbitPlane}
    (zs:DifferentiableAt ℝ z p)(k:Fin 2):
    orbD k (fun w:OrbitPlane=>w.2^4*z w) p=
      4*p.2^3*orbD k Prod.snd p*z p+p.2^4*orbD k z p:=by
  rw [show orbD k (fun w:OrbitPlane=>w.2^4*z w) p=
      orbD k (fun w:OrbitPlane=>w.2^4) p*z p+p.2^4*orbD k z p from
    directional_mul_real (planarBasis k) (((contDiff_snd : ContDiff ℝ ∞ (Prod.snd:OrbitPlane→ℝ)).pow 4).differentiable (by simp) p) zs,
    yFourth_rate]

private theorem log_rate {f:OrbitPlane→ℝ}{p:OrbitPlane}
    (fs:DifferentiableAt ℝ f p)(hf:f p≠0)(k:Fin 2):
    orbD k (fun w=>Real.log (f w)) p=orbD k f p/f p:=by
  change directional (planarBasis k) (fun w=>Real.log (f w)) p=directional (planarBasis k) f p/f p
  rw [dir_chain fs (Real.hasDerivAt_log hf)]
  ring

private theorem v_logY_rate {v:OrbitPlane→ℝ}{p:OrbitPlane}
    (vs:DifferentiableAt ℝ v p)(hy:0<p.2)(k:Fin 2):
    orbD k (fun w=>v w+Real.log w.2) p=orbD k v p+orbD k Prod.snd p/p.2:=by
  rw [show orbD k (fun w=>v w+Real.log w.2) p=
    orbD k v p+orbD k (fun w:OrbitPlane=>Real.log w.2) p from
    directional_add_real (planarBasis k) vs
      ((Real.hasDerivAt_log hy.ne').differentiableAt.comp p differentiableAt_snd)]
  rw [log_rate differentiableAt_snd hy.ne']

private theorem logQ_sub_v_rate {q v:OrbitPlane→ℝ}{p:OrbitPlane}
    (qs:DifferentiableAt ℝ q p)(vs:DifferentiableAt ℝ v p)(hq:0<q p)(k:Fin 2):
    orbD k (fun w=>Real.log (q w)-4*v w) p=orbD k q p/q p-4*orbD k v p:=by
  rw [show orbD k (fun w=>Real.log (q w)-4*v w) p=
    orbD k (fun w=>Real.log (q w)) p-orbD k (fun w=>4*v w) p from
    directional_sub_real (planarBasis k) (qs.log hq.ne') (vs.const_mul 4),
    log_rate qs hq.ne',orbD_scale_local k 4 vs]

/-- Exact conjugation by y⁴; the pure y² term cancels in the
actual twist equation, leaving five radial directions. -/
theorem flatRadial_fourthTwist_equation (i:Bool){q v z:OrbitPlane→ℝ}{p:OrbitPlane}
    (qs:ContDiffAt ℝ 2 q p)(vs:ContDiffAt ℝ 2 v p)(zs:ContDiffAt ℝ 2 z p)
    (hq:0<q p)(hx:i=true→0<p.1)(hy:0<p.2)
    (hEq:drift 1 (fun w=>flatRadialWeight i true w*q w) (fun w=>w.2^4*z w) p=
      4*conformalDot 1 (fun w=>v w+Real.log w.2) (fun w=>w.2^4*z w) p):
    let f:=fun w=>Real.log (q w)-4*v w
    flatTwistRadialLaplacian i z p= -conformalDot 1 f z p-4*z p/p.2*orbD 1 f p:=by
  dsimp only
  have qd:=qs.differentiableAt (by norm_num)
  have vd:=vs.differentiableAt (by norm_num)
  have zd:=zs.differentiableAt (by norm_num)
  rw [flatRadialWeight_drift i true qd hq hx (fun _=>hy),
    flatRadialLaplacian_product i true ((contDiff_snd.pow 4).contDiffAt) zs,yFourth_lap i hy] at hEq
  have s0:orbD 0 Prod.snd p=0:=congrFun coordSndD0 p
  have s1:orbD 1 Prod.snd p=1:=congrFun coordSndD1 p
  simp [flatDot1,yFourth_rate,yFourth_mul_rate zd,v_logY_rate vd hy,s0,s1] at hEq
  unfold flatTwistRadialLaplacian
  simp only [flatDot1,logQ_sub_v_rate qd vd hq]
  field_simp [hy.ne',hq.ne'] at hEq ⊢
  apply mul_left_cancel₀ hy.ne'
  linear_combination hEq

/-- The genuine squared twist derivative after dividing by y⁴. -/
theorem flatRadial_fourthTwist_energy {z:OrbitPlane→ℝ}{p:OrbitPlane}
    (zs:DifferentiableAt ℝ z p)(hy:0<p.2)(v:ℝ):
    conformalDot 1 (fun w=>w.2^4*z w) (fun w=>w.2^4*z w) p/
      (4*(p.2*Real.exp v)^4)=
    Real.exp (-4*v)/4*(p.2^4*conformalDot 1 z z p+8*p.2^3*z p*orbD 1 z p+16*p.2^2*z p^2):=by
  have s0:orbD 0 Prod.snd p=0:=congrFun coordSndD0 p
  have s1:orbD 1 Prod.snd p=1:=congrFun coordSndD1 p
  simp [flatDot1,yFourth_mul_rate zs,s0,s1]
  rw [show -(4*v)= -(v+v+v+v) by ring,Real.exp_neg,Real.exp_add,Real.exp_add,Real.exp_add]
  field_simp [hy.ne',(Real.exp_pos v).ne']
  ring

end TruthMines.Results.KerrDeSitterUniqueness.RadialLift
end
