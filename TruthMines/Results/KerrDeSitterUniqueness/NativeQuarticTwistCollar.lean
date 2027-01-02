/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeAwayAxisAxialBounds
public import TruthMines.Results.KerrDeSitterUniqueness.NativeAreaOpticalTensor
import all TruthMines.Results.KerrDeSitterUniqueness.NativeRelativeTwistCollar
import all TruthMines.Results.KerrDeSitterUniqueness.NativeHorocycleMaximum
import Mathlib.Tactic

/-! The actual fourth-order relative twist collar maximum.
The regular quartic quotient has a strictly positive reaction
and the true weight vanishes on all three rods. Only the fixed
outer-angle axial lower bound is required. -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Topology ContDiff BigOperators
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Core.Geometry.Lorentzian.Ernst.Prolate
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity.Routhian
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.AreaMetric
open TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.Comparison

namespace TruthMines.Results.KerrDeSitterUniqueness.BulkVariation

/-- Genuine regular fourth quotient at its own axis. -/
def nativeAxisQuarticTwist (S:Space)(T:GlobalTwist S)(north:Bool)(z:OrbitPlane):ℝ:=
  (2*T.J*(Real.cos z.2+2*relativeAxisSign north)/(1+relativeAxisSign north*Real.cos z.2)^2+
    (nativeRegularFields S T).W z)/(S.v₀ z)^4

theorem nativeAxisQuarticTwist_eq_quotient (S:Space)(T:GlobalTwist S)(north:Bool)
    {z:OrbitPlane}(hv:S.v₀ z≠0)(hy:Real.sin z.2≠0):
    nativeAxisQuarticTwist S T north z=
      (T.Y z-relativeAxisTwistValue T north)/(S.V z)^4:=by
  let k:=relativeAxisSign north
  let C:=Real.cos z.2
  have ht:Real.sin z.2^2=(1-k*C)*(1+k*C):=by
    cases north <;> simp [k,C,relativeAxisSign] <;> nlinarith [Real.sin_sq_add_cos_sq z.2]
  have h1:1-k*C≠0:=by
    intro h
    apply pow_ne_zero 2 hy
    rw [ht,h,zero_mul]
  have h2:1+k*C≠0:=by
    intro h
    apply pow_ne_zero 2 hy
    rw [ht,h,mul_zero]
  have hY:T.Y z=referenceTwist T.J z+(Real.sin z.2)^4*(nativeRegularFields S T).W z:=
    congrFun (nativeRegularFields_twist S T).symm z
  have href:referenceTwist T.J z-relativeAxisTwistValue T north=
      2*T.J*(1-k*C)^2*(C+2*k):=by
    cases north <;> simp [referenceTwist,relativeAxisTwistValue,k,C,relativeAxisSign] <;> ring
  have hnum:T.Y z-relativeAxisTwistValue T north=
      2*T.J*(1-k*C)^2*(C+2*k)+(Real.sin z.2)^4*(nativeRegularFields S T).W z:=by
    linarith only [hY,href]
  unfold nativeAxisQuarticTwist
  rw [hnum,TwoHorizonStationaryAxisymmetricDeSitterSpacetime4.V,mul_pow]
  change (2*T.J*(C+2*k)/(1+k*C)^2+(nativeRegularFields S T).W z)/(S.v₀ z)^4=_
  rw [show Real.sin z.2^4=(Real.sin z.2^2)^2 by ring,ht]
  have h1':1-C*k≠0:=by simpa only [mul_comm C k] using h1
  have h2':1+C*k≠0:=by simpa only [mul_comm C k] using h2
  field_simp [h1,h2,h1',h2',hv]

theorem nativeAxisQuarticTwist_smoothAt (S:Space)(T:GlobalTwist S)(north:Bool)
    {z:OrbitPlane}(hv:S.v₀ z≠0)(hd:1+relativeAxisSign north*Real.cos z.2≠0):
    ContDiffAt ℝ ∞ (nativeAxisQuarticTwist S T north) z:=by
  let k:=relativeAxisSign north
  have cs:ContDiffAt ℝ ∞ (fun w:OrbitPlane=>Real.cos w.2) z:=
    (Real.contDiff_cos.comp contDiff_snd).contDiffAt
  have W:ContDiffAt ℝ ∞ (nativeRegularFields S T).W z:=
    (nativeRegularFields S T).W_smooth.contDiffAt
  have d:ContDiffAt ℝ ∞ (fun w:OrbitPlane=>1+k*Real.cos w.2) z:=
    contDiffAt_const.add (contDiffAt_const.mul cs)
  have a:ContDiffAt ℝ ∞ (fun w:OrbitPlane=>2*T.J*(Real.cos w.2+2*k)) z:=
    contDiffAt_const.mul (cs.add contDiffAt_const)
  exact ((a.div (d.pow 2) (pow_ne_zero _ hd)).add W).div
    (S.v₀_smooth.contDiffAt.pow 4) (pow_ne_zero _ hv)

/-- Fourth relative twist maximum on an actual oriented collar;
on its own axis no upper bound on the regular quotient is imposed. -/
theorem nativeAxisQuarticTwist_collar_bound (S:Space)(T:GlobalTwist S)(north:Bool)
    {δ B:ℝ}(hδ:0<δ)(hδπ:δ<Real.pi)(hB:0≤B)
    (hOuter:∀x∈Icc 0 Real.pi,
      |(T.Y (x,relativeAxisCollarOuter north δ)-relativeAxisTwistValue T north)/
        (S.V (x,relativeAxisCollarOuter north δ))^4|≤B):
    ∀z∈relativeAxisCollar north δ,|nativeAxisQuarticTwist S T north z|≤B:=by
  let lo:=relativeAxisCollarLower north δ
  let hi:=relativeAxisCollarUpper north δ
  let D:=orbitRect 0 Real.pi lo hi
  let Ω:=Ioo (0:ℝ) Real.pi×ˢIoo lo hi
  let F:=nativeAreaFields S T
  let w:=fun p=>orbitRadius F p*(F.axial p)^4
  let b:=nativeAxisQuarticTwist S T north
  let C:=fun p=>4*S.Λ*Real.exp (2*F.conformal p)+2*rotationSq S.μ F p
  have hLoHi:lo<hi:=(relativeAxisCollar_bounds north hδ hδπ).2.2
  have hClosed:D⊆closedOrbitRect2:=relativeAxisCollar_closed north hδ hδπ
  have hInt:Ω⊆Exterior:=relativeAxisCollar_interior north hδ hδπ
  have ws:ContDiff ℝ ∞ w:=
    ((U_smooth S).mul (V_smooth S)).mul ((V_smooth S).pow 4)
  have wp(z:OrbitPlane)(hz:z∈Ω):0<w z:=
    mul_pos (mul_pos (U_pos S (hInt hz)) (V_pos S (hInt hz))) (pow_pos (V_pos S (hInt hz)) _)
  have bs(z:OrbitPlane)(hz:z∈D):ContDiffAt ℝ ∞ b z:=
    nativeAxisQuarticTwist_smoothAt S T north (S.quotient_pos z (hClosed hz)).2.ne'
      (relativeAxisCollar_denom_nonzero north hδ hδπ hz.2)
  have hOutY:relativeAxisCollarOuter north δ∈Ioo (0:ℝ) Real.pi:=by
    cases north
    · exact ⟨sub_pos.mpr hδπ,sub_lt_self _ hδ⟩
    · exact ⟨hδ,hδπ⟩
  have hOuterB(x:ℝ)(hx:x∈Icc 0 Real.pi):|b (x,relativeAxisCollarOuter north δ)|≤B:=by
    have hp:(x,relativeAxisCollarOuter north δ)∈closedOrbitRect2:=⟨hx,hOutY.1.le,hOutY.2.le⟩
    change |nativeAxisQuarticTwist S T north (x,relativeAxisCollarOuter north δ)|≤B
    rw [nativeAxisQuarticTwist_eq_quotient S T north (S.quotient_pos _ hp).2.ne'
      (Real.sin_pos_of_pos_of_lt_pi hOutY.1 hOutY.2).ne']
    exact hOuter x hx
  have rodW(y:ℝ):w (0,y)=0∧w (Real.pi,y)=0:=by
    simp [w,orbitRadius,F,nativeAreaFields,TwoHorizonStationaryAxisymmetricDeSitterSpacetime4.U]
  have axisW(x:ℝ):w (x,0)=0∧w (x,Real.pi)=0:=by
    simp [w,orbitRadius,F,nativeAreaFields,TwoHorizonStationaryAxisymmetricDeSitterSpacetime4.V]
  have iden(z:OrbitPlane)(hz:z∈Exterior):b z=normalizedTwist F (relativeAxisTwistValue T north) (-4) z:=by
    have hd:z∈closedOrbitRect2:=⟨Ioo_subset_Icc_self hz.1,Ioo_subset_Icc_self hz.2⟩
    unfold b
    rw [nativeAxisQuarticTwist_eq_quotient S T north (S.quotient_pos z hd).2.ne'
      (Real.sin_pos_of_pos_of_lt_pi hz.2.1 hz.2.2).ne']
    change (F.twist z-relativeAxisTwistValue T north)/(F.axial z)^4=normalizedTwist F (relativeAxisTwistValue T north) (-4) z
    simpa only [Nat.cast_ofNat] using (normalizedTwist_eq_div F (relativeAxisTwistValue T north) 4 (V_pos S hz)).symm
  have hpde(z:OrbitPlane)(hz:z∈Ω):conformalDiv S.μ w b z=w z*b z*C z:=by
    have O:IsOpen Exterior:=isOpen_Ioo.prod isOpen_Ioo
    have H:b=ᶠ[𝓝 z]normalizedTwist F (relativeAxisTwistValue T north) (-4):=
      (show ∀ᶠ p in 𝓝 z,p∈Exterior from O.mem_nhds (hInt hz)).mono iden
    rw [conformalDiv_germ_congr S.μ w H,iden z (hInt hz)]
    exact normalizedTwist_fourth_flux O (nativeAreaFields_solves S T) (hInt hz) _
  have C0(z:OrbitPlane):0<C z:=by
    have hΛ:=S.Λ_pos
    exact add_pos_of_pos_of_nonneg (by positivity) (mul_nonneg (by norm_num) (by
      unfold rotationSq conformalDot
      simp only [←sq]
      positivity))
  have bound (positive:Bool):∀z∈D,(if positive then b z else -b z)≤B:=by
    let q:OrbitPlane→ℝ:=if positive then b else fun z=> -b z
    have qr(z:OrbitPlane)(hz:z∈D):ContDiffAt ℝ ∞ q z:=by
      unfold q
      split
      · exact bs z hz
      · exact (bs z hz).neg
    have qe(z:OrbitPlane)(hz:|b z|≤B):q z≤B:=by
      unfold q
      split
      · exact (le_abs_self _).trans hz
      · exact (neg_le_abs _).trans hz
    have pq(z:OrbitPlane)(hz:z∈Ω):conformalDiv S.μ w q z=w z*q z*C z:=by
      unfold q
      split
      · exact hpde z hz
      · rw [conformalDiv_scalar_neg,hpde z hz]
        ring
    have Jreg(i:Fin 2)(z:OrbitPlane)(hz:z∈D):ContDiffAt ℝ 1
        (positivePartCurrent S.μ B w q i) z:=
      positive_part_current_smooth (ws.contDiffAt.of_le (by simp)) ((qr z hz).of_le (by simp)) i
    have xzero(y:ℝ)(_hy:y∈Icc lo hi):
        positivePartCurrent S.μ B w q 0 (0,y)=0∧
        positivePartCurrent S.μ B w q 0 (Real.pi,y)=0:=by
      simp [positivePartCurrent,(rodW y).1,(rodW y).2]
    have yzero(x:ℝ)(hx:x∈Icc 0 Real.pi):
        positivePartCurrent S.μ B w q 1 (x,lo)=0∧positivePartCurrent S.μ B w q 1 (x,hi)=0:=by
      have h:=qe _ (hOuterB x hx)
      cases north
      · change positivePartCurrent S.μ B w q 1 (x,Real.pi-δ)=0∧
          positivePartCurrent S.μ B w q 1 (x,Real.pi)=0
        have hh:q (x,Real.pi-δ)≤B:=h
        simp [positivePartCurrent,(axisW x).2,expNegInvGlue.zero_of_nonpos (sub_nonpos.mpr hh)]
      · change positivePartCurrent S.μ B w q 1 (x,0)=0∧
          positivePartCurrent S.μ B w q 1 (x,δ)=0
        have hh:q (x,δ)≤B:=h
        simp [positivePartCurrent,(axisW x).1,expNegInvGlue.zero_of_nonpos (sub_nonpos.mpr hh)]
    have H:=weighted_positive_part_maximum (μ:=S.μ) hB Real.pi_pos hLoHi
      (w:=w) (q:=q) (C:=C) (fun z hz=>(qr z hz).of_le (by simp))
      (fun z _=>ws.differentiable (by simp) z) wp
      (fun z _=>C0 z) pq Jreg xzero yzero
    intro z hz
    cases positive <;> simpa [q] using H z hz
  intro z hz
  have H:=bound true z hz
  have L:=bound false z hz
  change b z≤B at H
  change -b z≤B at L
  exact abs_le.mpr ⟨by linarith,H⟩

/-- Uniform, genuine fourth-order physical twist collar bound with
no bound assumed on the conformal modulus or on the regular axial
factor near an axis. -/
theorem fixedSpin_native_quartic_twist_collar {Λ J A δ:ℝ}
    (hΛ:0<Λ)(hJ:J≠0)(hδ:0<δ)(hδπ:δ<Real.pi/2):
    ∃K≥0,∀(S:Space)(T:GlobalTwist S),S.Λ=Λ→T.J=J→
      S.horizonAreaLeft≤A→S.horizonAreaRight≤A→∀north:Bool,
      ∀z∈relativeAxisCollar north δ,|T.Y z-relativeAxisTwistValue T north|≤K*(S.V z)^4:=by
  obtain ⟨M,hM,hAx⟩:=RadialLift.fixedSpin_awayAxis_axial_bounds (A:=A) hΛ hJ hδ hδπ
  let m:=Real.exp (-M)
  have hm:0<m:=Real.exp_pos _
  let K:=8*|J|/m^4
  have hK:0≤K:=by positivity
  refine ⟨K,hK,?_⟩
  intro S T hLS hJT hA hA' north
  have hδ':δ<Real.pi:=hδπ.trans (half_lt_self Real.pi_pos)
  have hOut(x:ℝ)(hx:x∈Icc 0 Real.pi):
      |(T.Y (x,relativeAxisCollarOuter north δ)-relativeAxisTwistValue T north)/
        (S.V (x,relativeAxisCollarOuter north δ))^4|≤K:=by
    let p:OrbitPlane:=(x,relativeAxisCollarOuter north δ)
    have hp:p∈Icc 0 Real.pi×ˢIcc δ (Real.pi-δ):=by
      refine ⟨hx,?_⟩
      cases north
      · exact ⟨by dsimp [p,relativeAxisCollarOuter];linarith,le_rfl⟩
      · exact ⟨le_rfl,by dsimp [p,relativeAxisCollarOuter];linarith⟩
    have hp':p∈closedOrbitRect2:=
      ⟨hp.1,hδ.le.trans hp.2.1,hp.2.2.trans (sub_le_self _ hδ.le)⟩
    have hy:p.2∈Ioo 0 Real.pi:=
      ⟨hδ.trans_le hp.2.1,hp.2.2.trans_lt (sub_lt_self _ hδ)⟩
    have hV:0<S.V p:=mul_pos (Real.sin_pos_of_pos_of_lt_pi hy.1 hy.2) (S.quotient_pos p hp').2
    have hb:m≤S.V p:=by
      have H:=Real.exp_le_exp.mpr (hAx S T hLS hJT hA hA' p hp).1
      rw [Real.exp_log hV] at H
      exact H
    have H:=actualTwist_relative_abs_bound S T north hp'
    rw [hJT] at H
    change |(T.Y p-relativeAxisTwistValue T north)/(S.V p)^4|≤K
    rw [abs_div,abs_of_nonneg (pow_nonneg hV.le 4)]
    exact (div_le_div_of_nonneg_right H (pow_nonneg hV.le 4)).trans
      (div_le_div_of_nonneg_left (by positivity) (pow_pos hm 4) (pow_le_pow_left₀ hm.le hb 4))
  have H:=nativeAxisQuarticTwist_collar_bound S T north hδ hδ' hK hOut
  intro z hz
  have hD:=relativeAxisCollar_closed north hδ hδ' hz
  by_cases hy:z.2∈Ioo 0 Real.pi
  · have hV:0<S.V z:=mul_pos (Real.sin_pos_of_pos_of_lt_pi hy.1 hy.2) (S.quotient_pos z hD).2
    have H':=H z hz
    rw [nativeAxisQuarticTwist_eq_quotient S T north (S.quotient_pos z hD).2.ne'
      (Real.sin_pos_of_pos_of_lt_pi hy.1 hy.2).ne',abs_div,abs_of_nonneg (pow_nonneg hV.le 4)] at H'
    exact (div_le_iff₀ (pow_pos hV 4)).mp H'
  · have hyaxis:z.2=(if north then 0 else Real.pi):=by
      cases north
      · have Z:z.2∈Icc (Real.pi-δ) Real.pi:=hz.2
        have hp:0<z.2:=by linarith [Z.1]
        by_contra h
        exact hy ⟨hp,lt_of_le_of_ne Z.2 h⟩
      · have Z:z.2∈Icc 0 δ:=hz.2
        have hp:z.2<Real.pi:=Z.2.trans_lt hδ'
        by_contra h
        exact hy ⟨lt_of_le_of_ne Z.1 (Ne.symm h),hp⟩
    have hY:T.Y z=relativeAxisTwistValue T north:=by
      rw [show z=(z.1,if north then 0 else Real.pi) from Prod.ext rfl hyaxis]
      cases north <;> simp [relativeAxisTwistValue,relativeAxisSign,T.axisLeft,T.axisRight]
    rw [hY,sub_self,abs_zero]
    positivity

end TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
end
