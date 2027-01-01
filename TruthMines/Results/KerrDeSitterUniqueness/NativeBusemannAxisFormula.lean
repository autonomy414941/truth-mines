/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeTargetWeightedTension
public import TruthMines.Results.KerrDeSitterUniqueness.NativeBusemannPotential
public import TruthMines.Results.KerrDeSitterUniqueness.NativeAxisCurrentGeometry
public import TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.TargetSquares
import Mathlib.Tactic

/-! # The actual regular Busemann energy expression at a polar axis

For positive V, multiply the genuine (twice-target-energy) quantity
and the inverse fourth power of the two target weights by the
matching powers of V. The normalized own-axis twist and smooth
current components give an exact, nonsingular local expression.
Elementary flatness gives its value four, including both horizon
endpoints of the polar rod. No second-order boundary sign or
global upper bound is asserted. -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Topology ContDiff BigOperators
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Core.Geometry.Lorentzian.Ernst.Prolate
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
open TruthMines.Results.KerrDeSitterUniqueness.AreaMetric
open TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.Bochner
namespace TruthMines.Results.KerrDeSitterUniqueness.BusemannTarget

def nativeBusemannRawF (S:Space)(T:GlobalTwist S)(z:OrbitPlane):ℝ:=
  2*energy S.μ (nativeAreaFields S T) z*
    (targetWeightSum (relativeAxisTwistValue T true) (relativeAxisTwistValue T false)
      (nativeHyperbolicMap S T z))⁻¹^4

def nativeBusemannSideDenom (S:Space)(T:GlobalTwist S)(north:Bool)(z:OrbitPlane):ℝ:=
  (Real.sqrt (1+(nativeAxisNormalizedTwist S T north z)^2))⁻¹+
    (S.V z)^2/Real.sqrt ((S.V z)^4+(T.Y z-relativeAxisTwistValue T (!north))^2)

def nativeBusemannRegularF (S:Space)(T:GlobalTwist S)(north:Bool)(z:OrbitPlane):ℝ:=
  4*Real.exp (-2*S.a z)*(conformalDot S.μ S.V S.V z+
    (S.V z)^2*(∑i:Fin 2,(nativeCurrentTwist S T i z)^2))/(nativeBusemannSideDenom S T north z)^4

theorem nativeBusemann_energy_formula (S:Space)(T:GlobalTwist S){z:OrbitPlane}(hv:0<S.V z):
    2*energy S.μ (nativeAreaFields S T) z=
      Real.exp (-2*S.a z)/(S.V z)^4*
        (4*conformalDot S.μ S.V S.V z+conformalDot S.μ T.Y T.Y z/(S.V z)^2):=by
  let F:=nativeAreaFields S T
  have vd:DifferentiableAt ℝ F.axial z:=(V_smooth S).differentiable (by simp) z
  have e:=energy_eq_components S.μ F vd hv
  have hScale:scale F.k z=Real.exp (-2*S.a z)/(S.V z)^2:=by
    change Real.exp (-2*(S.a z+Real.log (S.V z)))=_
    rw [show -2*(S.a z+Real.log (S.V z))=(-2*S.a z)+ -(Real.log (S.V z)+Real.log (S.V z)) by ring,
      Real.exp_add,Real.exp_neg,Real.exp_add,Real.exp_log hv]
    ring
  have H(i:OrbitSlot):orbitD i (logRadius F) z=(S.V z)⁻¹*orbitD i S.V z:=by
    change directional (planarBasis i) (fun w=>Real.log (S.V w)) z=_
    exact dir_chain vd (Real.hasDerivAt_log hv.ne')
  have hDot:conformalDot S.μ (logRadius F) (logRadius F) z=
      conformalDot S.μ S.V S.V z/(S.V z)^2:=by
    simp only [dot_forms,Bochner.dot,Bochner.d,H,div_eq_mul_inv]
    ring
  change 2*energy S.μ F z=_
  rw [e]
  unfold gradSq spinSq rotationSq
  rw [hScale,hDot]
  change 2*(2*(Real.exp (-2*S.a z)/(S.V z)^2*(conformalDot S.μ S.V S.V z/(S.V z)^2))+
    (Real.exp (-2*S.a z)/(S.V z)^2*(conformalDot S.μ T.Y T.Y z/(S.V z)^4))/2)=_
  field_simp [hv.ne']
  ring

theorem nativeCurrentTwist_square_sum (S:Space)(T:GlobalTwist S){z:OrbitPlane}(hv:0<S.V z):
    ∑ i:Fin 2,(nativeCurrentTwist S T i z)^2=conformalDot S.μ T.Y T.Y z/(4*(S.V z)^4):=by
  let A:=actualTargetBackground S T
  have pEq:A.p=fun w=>Real.log (S.V w):=by
    change (nativeRegularFields S T).logAxial=_
    unfold RegularTrialFields.logAxial
    rw [nativeRegularFields_axial]
  have h(i:Fin 2):nativeCurrentTwist S T i z=d S.μ i T.Y z/(2*(S.V z)^2):=by
    rw [nativeCurrentTwist_eq_target S T i hv]
    change targetB S.μ A i z=_
    unfold targetB
    rw [pEq,show 2*Real.log (S.V z)=Real.log (S.V z)+Real.log (S.V z) by ring,
      Real.exp_add,Real.exp_log hv,pow_two]
    rfl
  simp_rw [h]
  rw [dot_eq_dsum S.μ]
  simp only [Fin.sum_univ_two]
  field_simp [hv.ne']
  ring

theorem nativeBusemann_scaled_energy (S:Space)(T:GlobalTwist S){z:OrbitPlane}(hv:0<S.V z):
    2*energy S.μ (nativeAreaFields S T) z*(S.V z)^4=
      4*Real.exp (-2*S.a z)*(conformalDot S.μ S.V S.V z+
        (S.V z)^2*(∑i:Fin 2,(nativeCurrentTwist S T i z)^2)):=by
  rw [nativeBusemann_energy_formula S T hv,nativeCurrentTwist_square_sum S T hv]
  field_simp [hv.ne']

theorem nativeTargetWeight_eq (S:Space)(T:GlobalTwist S)(c:ℝ){z:OrbitPlane}(hv:0<S.V z):
    targetWeight c (nativeHyperbolicMap S T z)=
      S.V z/Real.sqrt ((S.V z)^4+(T.Y z-c)^2):=by
  unfold targetWeight targetP targetR nativeHyperbolicMap targetMap nativeTargetX
  rw [targetVector_zero,targetVector_one,←pow_mul]
  norm_num
  rw [Real.sqrt_div (sq_nonneg (S.V z)),Real.sqrt_sq hv.le]

theorem nativeTargetWeight_own_axis (S:Space)(T:GlobalTwist S)(north:Bool){z:OrbitPlane}
    (hv:0<S.V z):
    targetWeight (relativeAxisTwistValue T north) (nativeHyperbolicMap S T z)=
      (S.V z)⁻¹*(Real.sqrt (1+(nativeAxisNormalizedTwist S T north z)^2))⁻¹:=by
  have hs:Real.sin z.2≠0:=by
    intro h
    exact hv.ne' (by simp [TwoHorizonStationaryAxisymmetricDeSitterSpacetime4.V,h])
  have hq:=nativeAxisNormalizedTwist_eq_quotient S T north (vProfile_pos S z).ne' hs
  have H:(S.V z)^4+(T.Y z-relativeAxisTwistValue T north)^2=
      (S.V z)^4*(1+(nativeAxisNormalizedTwist S T north z)^2):=by
    rw [hq]
    field_simp [hv.ne']
  rw [nativeTargetWeight_eq S T _ hv,H,show (S.V z)^4=((S.V z)^2)^2 by ring,
    Real.sqrt_mul (sq_nonneg ((S.V z)^2)),Real.sqrt_sq (sq_nonneg (S.V z))]
  field_simp [hv.ne',Real.sqrt_ne_zero'.2 (by positivity:0<1+(nativeAxisNormalizedTwist S T north z)^2)]

theorem nativeBusemannRawF_eq_regular (S:Space)(T:GlobalTwist S)(north:Bool)
    {z:OrbitPlane}(hv:0<S.V z):nativeBusemannRawF S T z=nativeBusemannRegularF S T north z:=by
  let D:=nativeBusemannSideDenom S T north z
  have hD:0<D:=by
    unfold D nativeBusemannSideDenom
    positivity
  have hW:targetWeightSum (relativeAxisTwistValue T true) (relativeAxisTwistValue T false)
        (nativeHyperbolicMap S T z)=(S.V z)⁻¹*D:=by
    unfold targetWeightSum D nativeBusemannSideDenom
    cases north
    · simp only [Bool.not_false]
      rw [nativeTargetWeight_own_axis S T false hv,nativeTargetWeight_eq S T _ hv]
      field_simp [hv.ne']
      ring
    · simp only [Bool.not_true]
      rw [nativeTargetWeight_own_axis S T true hv,nativeTargetWeight_eq S T _ hv]
      field_simp [hv.ne']
  unfold nativeBusemannRawF nativeBusemannRegularF
  rw [hW,mul_inv_rev,inv_inv,mul_pow]
  change 2*energy S.μ (nativeAreaFields S T) z*(D⁻¹^4*(S.V z)^4)=_
  calc
    _ = (2*energy S.μ (nativeAreaFields S T) z*(S.V z)^4)*D⁻¹^4:=by ring
    _ = _ := by rw [nativeBusemann_scaled_energy S T hv]; simp [D,div_eq_mul_inv,inv_pow]

theorem nativeBusemannRegularF_smoothAt (S:Space)(T:GlobalTwist S)(north:Bool)
    {z:OrbitPlane}(hd:1+relativeAxisSign north*Real.cos z.2≠0)
    (hOpp:0<(S.V z)^4+(T.Y z-relativeAxisTwistValue T (!north))^2):
    ContDiffAt ℝ ∞ (nativeBusemannRegularF S T north) z:=by
  let b:=nativeAxisNormalizedTwist S T north
  let δ:=fun w=> (S.V w)^4+(T.Y w-relativeAxisTwistValue T (!north))^2
  have bs:=nativeAxisNormalizedTwist_smoothAt S T north (vProfile_pos S z).ne' hd
  have hs:ContDiffAt ℝ ∞ (fun w=>Real.sqrt (1+(b w)^2)) z:=
    (contDiffAt_const.add (bs.pow 2)).sqrt (by positivity: 1+(b z)^2≠0)
  have ho:ContDiffAt ℝ ∞ (fun w=>Real.sqrt (δ w)) z:=
    (((V_smooth S).contDiffAt.pow 4).add ((T.smooth.contDiffAt.sub contDiffAt_const).pow 2)).sqrt hOpp.ne'
  have hden:ContDiffAt ℝ ∞ (nativeBusemannSideDenom S T north) z:=
    (hs.inv (Real.sqrt_pos.2 (by positivity:0<1+(b z)^2)).ne').add
      (((V_smooth S).contDiffAt.pow 2).div ho (Real.sqrt_pos.2 hOpp).ne')
  have hn:0<nativeBusemannSideDenom S T north z:=by
    unfold nativeBusemannSideDenom
    positivity
  have hdot:ContDiffAt ℝ ∞ (conformalDot S.μ S.V S.V) z:=
    cd_dot S.μ (n:=∞) (V_smooth S).contDiffAt (V_smooth S).contDiffAt
  have hsum:ContDiffAt ℝ ∞ (fun w=>∑i:Fin 2,(nativeCurrentTwist S T i w)^2) z:=by
    apply ContDiffAt.sum
    intro i _
    exact (nativeCurrentTwist_smooth S T i).contDiffAt.pow 2
  exact ((contDiffAt_const.mul (Real.contDiff_exp.comp_contDiffAt z
    (contDiffAt_const.mul S.a_smooth.contDiffAt))).mul
    (hdot.add ((V_smooth S).contDiffAt.pow 2 |>.mul hsum))).div (hden.pow 4) (pow_ne_zero _ hn.ne')

theorem nativeBusemannRegularF_axis (S:Space)(T:GlobalTwist S)(north:Bool)(x:ℝ)
    (hx:x∈Icc 0 Real.pi):
    nativeBusemannRegularF S T north (x,if north then 0 else Real.pi)=4:=by
  have hB:=nativeAxisNormalizedTwist_axis S T north x
  have hV:S.V (x,if north then 0 else Real.pi)=0:=by
    cases north <;> simp [TwoHorizonStationaryAxisymmetricDeSitterSpacetime4.V]
  have hDot:conformalDot S.μ S.V S.V (x,if north then 0 else Real.pi)=
      Real.exp (S.a (x,if north then 0 else Real.pi))^2:=by
    rw [dot_eq_dsum S.μ]
    simp only [Fin.sum_univ_two,d0,d1,show dxConformal=orbD 0 from rfl,
      show dyConformal=orbD 1 from rfl,V_dx,V_dy]
    cases north <;> simp [(S.strut_free_axes x hx).1,(S.strut_free_axes x hx).2,pow_two]
  unfold nativeBusemannRegularF nativeBusemannSideDenom
  rw [hV,hB,hDot]
  simp only [zero_pow (by norm_num:2≠0),zero_pow (by norm_num:4≠0),add_zero,Real.sqrt_one,
    inv_one,zero_div,zero_mul,one_pow,div_one]
  rw [show -2*S.a (x,if north then 0 else Real.pi)=
      -(S.a (x,if north then 0 else Real.pi)+S.a (x,if north then 0 else Real.pi)) by ring,
    Real.exp_neg,Real.exp_add,pow_two]
  field_simp [Real.exp_ne_zero]

end TruthMines.Results.KerrDeSitterUniqueness.BusemannTarget
end
