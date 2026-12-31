/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Results.SubsonicExtremalHorizonCollarRigidity.ReferenceMPDifferential
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Actual radial jets of the frozen Myers–Perry reference
-/
@[expose] public noncomputable section
open Set Matrix Finset Filter TruthMines.Core.Geometry.Lorentzian
open scoped ContDiff Topology
namespace TruthMines.Results.SubsonicExtremalHorizonCollarRigidity

def mpNormalLine (x : E) (t : ℝ) : E := x+t • mpN x

lemma mpNormalLine_rho {x : E} (hx : 0<rho4 x) {t : ℝ} (ht : 0<rho4 x+t) :
    rho4 (mpNormalLine x t)=rho4 x+t := by
  have hr : rho4 x^2=x 1^2+x 2^2+x 3^2+x 4^2 := Real.sq_sqrt (by positivity)
  have he (i : I) (hi : i≠0) : mpNormalLine x t i=((rho4 x+t)/rho4 x)*x i := by
    simp [mpNormalLine,mpN,mpRadialDir,hi]
    field_simp [hx.ne']
  change Real.sqrt ((mpNormalLine x t 1)^2+(mpNormalLine x t 2)^2+
    (mpNormalLine x t 3)^2+(mpNormalLine x t 4)^2)=_
  rw [he 1 (by decide),he 2 (by decide),he 3 (by decide),he 4 (by decide)]
  rw [show (((rho4 x+t)/rho4 x)*x 1)^2+(((rho4 x+t)/rho4 x)*x 2)^2+
    (((rho4 x+t)/rho4 x)*x 3)^2+(((rho4 x+t)/rho4 x)*x 4)^2=(rho4 x+t)^2 by
    rw [show (((rho4 x+t)/rho4 x)*x 1)^2+(((rho4 x+t)/rho4 x)*x 2)^2+
      (((rho4 x+t)/rho4 x)*x 3)^2+(((rho4 x+t)/rho4 x)*x 4)^2=
        ((rho4 x+t)/rho4 x)^2*(x 1^2+x 2^2+x 3^2+x 4^2) by ring,← hr]
    field_simp [hx.ne']]
  exact Real.sqrt_sq ht.le

lemma mpNormalLine_N {x : E} (hx : 0<rho4 x) {t : ℝ} (ht : 0<rho4 x+t) :
    mpN (mpNormalLine x t)=mpN x := by
  ext i
  refine Fin.cases ?_ (fun j=>?_) i
  · rfl
  · rw [mpN_spatial,mpNormalLine_rho hx ht,mpN_spatial]
    simp [mpNormalLine,mpN_spatial]
    field_simp [hx.ne',ht.ne']

lemma mpNormalLine_DN {x : E} (hx : 0<rho4 x) {t : ℝ} (ht : 0<rho4 x+t) (i j : I) :
    mpDN (mpNormalLine x t) i j=(rho4 x/(rho4 x+t))*mpDN x i j := by
  by_cases hi : i=0
  · simp [mpDN,hi]
  · simp only [mpDN,hi,ite_false,mpNormalLine_N hx ht,mpNormalLine_rho hx ht]
    field_simp [hx.ne',ht.ne']

lemma mpNormalLine_U {x : E} (hx : 0<rho4 x) {t : ℝ} (ht : 0<rho4 x+t) (a b : ℝ) :
    mpU a b (mpNormalLine x t)=mpU a b x := by simp [mpU,mpY1,mpY2,mpNormalLine_N hx ht]

lemma mpNormalLine_Gamma {x : E} (hx : 0<rho4 x) {t : ℝ} (ht : 0<rho4 x+t) (a b : ℝ) :
    mpGamma a b (mpNormalLine x t)=mpGamma a b x := by simp [mpGamma,mpNormalLine_U hx ht]

lemma mpNormalLine_F {x : E} (hx : 0<rho4 x) {t : ℝ} (ht : 0<rho4 x+t) (a b : ℝ) :
    mpF a b (mpNormalLine x t)=mpF a b x := by
  simp [mpF,mpKK,mpNormalLine_U hx ht,mpNormalLine_Gamma hx ht,mpY1,mpY2,mpNormalLine_N hx ht]

lemma mpNormalLine_H {x : E} (hx : 0<rho4 x) {t : ℝ} (ht : 0<rho4 x+t) (a b : ℝ) (j : I) :
    mpH a b (mpNormalLine x t) j=(rho4 x/(rho4 x+t))*mpH a b x j := by
  simp only [mpH,mpKFlat,mpDGamma,mpW1,mpW2,mpNormalLine_N hx ht,mpNormalLine_DN hx ht,
    mpNormalLine_U hx ht,mpNormalLine_Gamma hx ht]
  ring

lemma mpCov_time_dn (x : E) (k : I) : mpCov (mpDN x k) (e 0)=0 := by
  simp [mpCov,mpDN,e,Pi.single_apply,mpN_time]
  by_cases hk : k=0
  · simp [hk]
  · simp [hk,Ne.symm hk]
lemma mpCov_time_w1 (x : E) : mpCov (mpW1 x) (e 0)=0 := by rw [mpCov_mpW1,mpCov_time_dn,mpCov_time_dn];ring
lemma mpCov_time_w2 (x : E) : mpCov (mpW2 x) (e 0)=0 := by rw [mpCov_mpW2,mpCov_time_dn,mpCov_time_dn];ring

lemma mpReference00 (a b : ℝ) (x : E) : referenceMP a b x 0 0=(rho4 x-1)^2*mpF a b x := by
  rw [mpMetric_eq]
  simp [e,mpN_time,mpDN,mpH,mpKFlat,mpDGamma,mpW1,mpW2,mpAW,mpSignedRad]

lemma mpReference0w (a b : ℝ) (x w : E) (hw : w 0=0) :
    form (referenceMP a b x) (e 0) w=mpCov (mpN x) w+(rho4 x-1)*mpCov (mpH a b x) w := by
  rw [referenceMP_form,hw]
  simp only [show e 0 0=1 from rfl,one_mul,mul_one,zero_mul,mul_zero,zero_add,add_zero,mpCov_time_dn,
    mpCov_mpAW,mpCov_time_w1,mpCov_time_w2,mpSignedRad]

lemma mpReference_radial00 {a b : ℝ} (ha : 0<a) (hb : 0<b) {x : E} (hx : 0<rho4 x) :
    mpRadialDeriv (fun y=>referenceMP a b y 0 0) x=2*(rho4 x-1)*mpF a b x := by
  have hd := ((referenceMP_smooth ha hb 0 0).contDiffAt (mpPositiveDomain_open.mem_nhds hx)).differentiableAt (by simp)
  rw [mpRadialDeriv_line hd]
  have hpos : {t : ℝ | 0<rho4 x+t}∈𝓝 0 :=
    IsOpen.mem_nhds (isOpen_lt continuous_const (by fun_prop)) (by simpa using hx)
  have he : (fun t=>referenceMP a b (mpNormalLine x t) 0 0)=ᶠ[𝓝 0]
      fun t=>(rho4 x+t-1)^2*mpF a b x := by
    filter_upwards [hpos] with t ht
    rw [mpReference00,mpNormalLine_rho hx ht,mpNormalLine_F hx ht]
  change deriv (fun t=>referenceMP a b (mpNormalLine x t) 0 0) 0=_
  rw [he.deriv_eq]
  have h := (((hasDerivAt_id (0:ℝ)).const_add (rho4 x)).sub_const 1).pow 2
  have h' := h.mul_const (mpF a b x)
  simpa using h'.deriv

lemma mpReference_radial_radial00 {a b : ℝ} (ha : 0<a) (hb : 0<b) {x : E} (hx : 0<rho4 x) :
    mpRadialDeriv (mpRadialDeriv (fun y=>referenceMP a b y 0 0)) x=2*mpF a b x := by
  let f : E→ℝ := fun y=>2*(rho4 y-1)*mpF a b y
  have he : mpRadialDeriv (fun y=>referenceMP a b y 0 0)=ᶠ[𝓝 x] f := by
    filter_upwards [mpPositiveDomain_open.mem_nhds hx] with y hy
    exact mpReference_radial00 ha hb hy
  have hd : DifferentiableAt ℝ f x :=
    ((((contDiffOn_const.mul (mpRho4_smooth.sub contDiffOn_const)).mul (mpF_smooth ha hb)).contDiffAt
      (mpPositiveDomain_open.mem_nhds hx)).differentiableAt (by simp))
  change (∑ i,mpRadialDir x i*D i (mpRadialDeriv (fun y=>referenceMP a b y 0 0)) x)=_
  have hD (i : I) : D i (mpRadialDeriv (fun y=>referenceMP a b y 0 0)) x=D i f x :=
    Coordinate.partialAlong_congr_nhds e he i
  rw [show (∑ i,mpRadialDir x i*D i (mpRadialDeriv (fun y=>referenceMP a b y 0 0)) x)=
      mpRadialDeriv f x by
      change (∑ i,mpRadialDir x i*D i (mpRadialDeriv (fun y=>referenceMP a b y 0 0)) x)=∑ i,mpRadialDir x i*D i f x
      exact Finset.sum_congr rfl (fun i _=>congrArg (fun t=>mpRadialDir x i*t) (hD i))]
  rw [mpRadialDeriv_line hd]
  have hpos : {t : ℝ | 0<rho4 x+t}∈𝓝 0 :=
    IsOpen.mem_nhds (isOpen_lt continuous_const (by fun_prop)) (by simpa using hx)
  have hEq : (fun t=>f (mpNormalLine x t))=ᶠ[𝓝 0] fun t=>2*(rho4 x+t-1)*mpF a b x := by
    filter_upwards [hpos] with t ht
    unfold f
    rw [mpNormalLine_rho hx ht,mpNormalLine_F hx ht]
  change deriv (fun t=>f (mpNormalLine x t)) 0=_
  rw [hEq.deriv_eq]
  have h := (((hasDerivAt_id (0:ℝ)).const_add (rho4 x)).sub_const 1).const_mul 2
  simpa using (h.mul_const (mpF a b x)).deriv

lemma mpReference_radial0w {a b : ℝ} (ha : 0<a) (hb : 0<b) {x w : E}
    (hx : rho4 x=1) (h0 : w 0=0) :
    mpRadialDeriv (fun y=>form (referenceMP a b y) (e 0) w) x=mpCov (mpH a b x) w := by
  have hx' : 0<rho4 x := by rw [hx];norm_num
  have hd : DifferentiableAt ℝ (fun y=>form (referenceMP a b y) (e 0) w) x := by
    unfold form
    exact DifferentiableAt.fun_sum fun i _=>DifferentiableAt.fun_sum fun j _=>
      ((((referenceMP_smooth ha hb i j).contDiffAt
        (mpPositiveDomain_open.mem_nhds hx')).differentiableAt (by simp)).mul_const _).mul_const _
  rw [mpRadialDeriv_line hd]
  have hpos : {t : ℝ | 0<rho4 x+t}∈𝓝 0 :=
    IsOpen.mem_nhds (isOpen_lt continuous_const (by fun_prop)) (by simpa using hx')
  have he : (fun t=>form (referenceMP a b (mpNormalLine x t)) (e 0) w)=ᶠ[𝓝 0]
      (fun t=>mpCov (mpN x) w+t/(1+t)*mpCov (mpH a b x) w) := by
    filter_upwards [hpos] with t ht
    rw [mpReference0w a b _ _ h0,mpNormalLine_N hx' ht,mpNormalLine_rho hx' ht]
    simp_rw [mpCov,mpNormalLine_H hx' ht,hx]
    simp only [Finset.mul_sum]
    ring
  change deriv (fun t=>form (referenceMP a b (mpNormalLine x t)) (e 0) w) 0=_
  rw [he.deriv_eq]
  have h := (hasDerivAt_id (0:ℝ)).div ((hasDerivAt_id (0:ℝ)).const_add 1) (by norm_num)
  have h' := (h.mul_const (mpCov (mpH a b x) w)).const_add (mpCov (mpN x) w)
  simpa using h'.deriv

end TruthMines.Results.SubsonicExtremalHorizonCollarRigidity
