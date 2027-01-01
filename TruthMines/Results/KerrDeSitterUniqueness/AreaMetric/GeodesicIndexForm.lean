module

public import TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.ActualAffineIndex
public import TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.WarpedLapseIndex
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic

/-! # Transverse index form of the genuine conformal area geodesic

The normal variation is an actual fixed-endpoint curve. Its
coordinate acceleration is derived from the native Levi-Civita
equation. The longitudinal conformal contribution integrates to the
zero boundary term; the resulting transverse curvature term is the
ordinary surface index, to be combined with the retained warp. -/
@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff Interval
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
namespace TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.Comparison
local notation "Plane" => (ℝ × ℝ)

theorem normal_frame_along_derivative {μ:ℝ}(hm:μ≠0) {T:ℝ→Plane}{t A B:ℝ}
    (acc:HasDerivAt T ((-A)•T t+B•rotateTangent μ (T t)) t):
    HasDerivAt (fun s=>rotateTangent μ (T s))
      ((-A)•rotateTangent μ (T t)-B•T t) t := by
  let N:=rotateTangent μ (T t)
  have X:HasDerivAt (fun s=>(T s).1) (((-A)•T t+B•N).1) t:=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t acc
  have Y:HasDerivAt (fun s=>(T s).2) (((-A)•T t+B•N).2) t:=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t acc
  have C:=HasDerivAt.prodMk (Y.neg.div_const μ) (X.const_mul μ)
  change HasDerivAt (fun s=>rotateTangent μ (T s)) _ t at C
  convert C using 1
  ext <;> simp [N,rotateTangent] <;> field_simp [hm] <;> ring

theorem directional_along_geodesic_derivative {μ:ℝ}{q T:ℝ→Plane}{k:Plane→ℝ}{t:ℝ}
    (d:HasDerivAt q (T t) t)(reg:ContDiffAt ℝ 2 k (q t))
    (acc:HasDerivAt T
      (-(directional (T t) k (q t))•T t+
        directional (rotateTangent μ (T t)) k (q t)•rotateTangent μ (T t)) t):
    HasDerivAt (fun s=>directional (T s) k (q s))
      (directional (T t) (directional (T t) k) (q t)-
        (directional (T t) k (q t))^2+
        (directional (rotateTangent μ (T t)) k (q t))^2) t := by
  let p:=q t
  let v:=T t
  let N:=rotateTangent μ v
  let P:=directional v k p
  let Q:=directional N k p
  have dD:HasFDerivAt (fderiv ℝ k) (fderiv ℝ (fderiv ℝ k) p) p:=
    ((reg.fderiv_right (m:=1) (by norm_num)).differentiableAt (by norm_num)).hasFDerivAt
  have hd:HasDerivAt (fun s=>fderiv ℝ k (q s)) ((fderiv ℝ (fderiv ℝ k) p) v) t:=
    dD.comp_hasDerivAt t d
  have H:=hd.clm_apply acc
  change HasDerivAt (fun s=>directional (T s) k (q s)) _ t at H
  convert H using 1
  have dd:directional v (directional v k) p=((fderiv ℝ (fderiv ℝ k) p) v) v:=by
    unfold directional
    rw [(dD.clm_apply (hasFDerivAt_const v p)).fderiv]
    simp
  change _ = ((fderiv ℝ (fderiv ℝ k) p) v) v+(fderiv ℝ k p) (-P•v+Q•N)
  rw [←dd,map_add,map_smul,map_smul]
  simp only [smul_eq_mul]
  dsimp only [v,p,N,P,Q,directional]
  ring

theorem actual_geodesic_transverse_energy_trace {μ:ℝ}(hm:μ≠0){F:Fields}{O:Set Plane}
    (hO:IsOpen O)(hk:ContDiffOn ℝ ∞ F.k O)
    {q:ℝ→Plane}{φ:ℝ→ℝ}{J:Set ℝ}(hJ:IsOpen J){r:ℝ}(hr:0<r)(sub:Icc 0 r⊆J)
    (qs:ContDiffOn ℝ ∞ q J)(φs:ContDiffOn ℝ ∞ φ J)
    (img:MapsTo q (Icc 0 r) O)
    (unit:∀t∈Icc 0 r,areaMetric μ F (q t) (deriv q t) (deriv q t)=1)
    (acc:∀t∈Icc 0 r,
      let p:=q t
      let T:=deriv q t
      let N:=rotateTangent μ T
      HasDerivAt (deriv q) (-(directional T F.k p)•T+directional N F.k p•N) t)
    (cK:ContinuousOn (fun t=>gaussianCurvature μ F (q t)) (Icc 0 r))
    (φ0:φ 0=0)(φr:φ r=0):
    let W:=fun t=>φ t•rotateTangent μ (deriv q t)
    (∀t∈Icc 0 r,deriv (affineAreaEnergy μ F (q t) (deriv q t) (W t) (deriv W t)) 0=0) ∧
    (∫t in (0:ℝ)..r,deriv (deriv (affineAreaEnergy μ F (q t) (deriv q t) (W t) (deriv W t))) 0)=
      2*(∫t in (0:ℝ)..r,(deriv φ t)^2-gaussianCurvature μ F (q t)*φ t^2) := by
  let T:=deriv q
  let N:=fun t=>rotateTangent μ (T t)
  let A:=fun t=>directional (T t) F.k (q t)
  let B:=fun t=>directional (N t) F.k (q t)
  let P:=fun t=>φ t^2*A t
  let W:=fun t=>φ t•N t
  have Ts:ContDiffOn ℝ ∞ T J:=qs.deriv_of_isOpen hJ (by simp)
  have dQ(t:ℝ)(ht:t∈Icc 0 r):HasDerivAt q (T t) t:=
    ((qs.contDiffAt (hJ.mem_nhds (sub ht))).differentiableAt (by simp)).hasDerivAt
  have dφ(t:ℝ)(ht:t∈Icc 0 r):HasDerivAt φ (deriv φ t) t:=
    ((φs.contDiffAt (hJ.mem_nhds (sub ht))).differentiableAt (by simp)).hasDerivAt
  have kd(t:ℝ)(ht:t∈Icc 0 r):ContDiffAt ℝ 2 F.k (q t):=(hk.contDiffAt (hO.mem_nhds (img ht))).of_le (by simp)
  have dA(t:ℝ)(ht:t∈Icc 0 r):
      HasDerivAt A (directional (T t) (directional (T t) F.k) (q t)-(A t)^2+(B t)^2) t:=
    directional_along_geodesic_derivative (dQ t ht) (kd t ht) (acc t ht)
  have As(t:ℝ)(ht:t∈Icc 0 r):ContDiffAt ℝ ∞ A t:=
    (((hk.contDiffAt (hO.mem_nhds (img ht))).fderiv_right (m:=∞) (by simp)).comp t
      (qs.contDiffAt (hJ.mem_nhds (sub ht)))).clm_apply (Ts.contDiffAt (hJ.mem_nhds (sub ht)))
  have dW(t:ℝ)(ht:t∈Icc 0 r):
      deriv W t=(-φ t*B t)•T t+(deriv φ t-φ t*A t)•N t:=by
    have h:=((dφ t ht).smul (normal_frame_along_derivative hm (acc t ht))).deriv
    change deriv W t=_ at h
    rw [h]
    change _=_
    ext <;> simp [Prod.smul_fst,Prod.smul_snd,Prod.fst_add,Prod.snd_add,Prod.fst_sub,Prod.snd_sub,smul_eq_mul] <;> ring
  have dP(t:ℝ)(ht:t∈Icc 0 r):
      HasDerivAt P (2*φ t*deriv φ t*A t+φ t^2*deriv A t) t:=by
    have h:=((dφ t ht).pow 2).mul (dA t ht)
    change HasDerivAt P _ t at h
    convert h using 1
    rw [(dA t ht).deriv]
    simp only [Pi.pow_apply]
    ring
  have CP:ContinuousOn (deriv P) (Icc 0 r):=by
    intro t ht
    have h:ContDiffAt ℝ ∞ P t:=((φs.contDiffAt (hJ.mem_nhds (sub ht))).pow 2).mul (As t ht)
    exact ((h.continuousAt_fderiv (by simp)).clm_apply (continuousAt_const (y:=(1:ℝ)))).continuousWithinAt
  have zP:∫t in (0:ℝ)..r,deriv P t=0:=by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t ht=>((dP t (uIcc_of_le hr.le ▸ ht)).differentiableAt.hasDerivAt))
      (CP.intervalIntegrable_of_Icc hr.le)]
    simp [P,φ0,φr]
  have ID(t:ℝ)(ht:t∈uIcc (0:ℝ) r):
      deriv (deriv (affineAreaEnergy μ F (q t) (T t) (W t) (deriv W t))) 0=
      2*((deriv φ t)^2-gaussianCurvature μ F (q t)*φ t^2)-2*deriv P t :=by
    have hi:t∈Icc 0 r:=by simpa [uIcc_of_le hr.le] using ht
    have I:=endpoint_variation_trace hm (unit t hi) (kd t hi) (φ t) (deriv φ t)
    have II:=tangent_variation_second hm (unit t hi) (kd t hi) (φ t) (deriv φ t)
    dsimp only at I II
    rw [dW t hi]
    change deriv (deriv (affineAreaEnergy μ F (q t) (T t) (φ t•N t)
      ((-φ t*B t)•T t+(deriv φ t-φ t*A t)•N t))) 0=_
    have hP:deriv P t=2*φ t*deriv φ t*A t+φ t^2*(directional (T t) (directional (T t) F.k) (q t)-(A t)^2+(B t)^2):=by
      rw [(dP t hi).deriv,(dA t hi).deriv]
    rw [hP]
    dsimp only [T,N,A,B] at ⊢
    linarith only [I.2.2,II]
  have Cφ:ContinuousOn (deriv φ) (Icc 0 r):=(φs.deriv_of_isOpen (m:=∞) hJ (by simp)).continuousOn.mono sub
  have Cmain:ContinuousOn (fun t=>(deriv φ t)^2-gaussianCurvature μ F (q t)*φ t^2) (Icc 0 r):=
    (Cφ.pow 2).sub (cK.mul ((φs.continuousOn.mono sub).pow 2))
  change (∀t∈Icc 0 r,deriv (affineAreaEnergy μ F (q t) (T t) (W t) (deriv W t)) 0=0) ∧ _
  constructor
  · intro t ht
    have h:=(endpoint_variation_trace hm (unit t ht) (kd t ht) (φ t) (deriv φ t)).2.1
    rw [dW t ht]
    exact h
  rw [intervalIntegral.integral_congr ID,
    intervalIntegral.integral_sub ((Cmain.const_mul 2).intervalIntegrable_of_Icc hr.le)
      ((CP.const_mul 2).intervalIntegrable_of_Icc hr.le),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,zP, mul_zero,sub_zero]


theorem actual_geodesic_transverse_index {μ:ℝ}(hm:μ≠0){F:Fields}{D O:Set Plane}
    (hF:ContinuousOn (completionDensity F) D)(hO:IsOpen O)(OD:O⊆D)
    (pos:∀p∈O,0<F.axial p)(hk:ContDiffOn ℝ ∞ F.k O)
    {q:ℝ→Plane}{φ:ℝ→ℝ}{J:Set ℝ}(hJ:IsOpen J){r:ℝ}(hr:0<r)(sub:Icc 0 r⊆J)
    (qs:ContDiffOn ℝ ∞ q J)(φs:ContDiffOn ℝ ∞ φ J)
    (img:MapsTo q (Icc 0 r) O)
    (unit:∀t∈Icc 0 r,areaMetric μ F (q t) (deriv q t) (deriv q t)=1)
    (acc:∀t∈Icc 0 r,
      let p:=q t
      let T:=deriv q t
      let N:=rotateTangent μ T
      HasDerivAt (deriv q) (-(directional T F.k p)•T+directional N F.k p•N) t)
    (cK:ContinuousOn (fun t=>gaussianCurvature μ F (q t)) (Icc 0 r))
    (minim:finiteAreaDistance μ F D (q 0) (q r)=r)(φ0:φ 0=0)(φr:φ r=0):
    0≤∫t in (0:ℝ)..r,(deriv φ t)^2-gaussianCurvature μ F (q t)*φ t^2 := by
  let W:=fun t=>φ t•rotateTangent μ (deriv q t)
  have Ts:ContDiffOn ℝ ∞ (deriv q) J:=qs.deriv_of_isOpen hJ (by simp)
  have Ns:ContDiffOn ℝ ∞ (fun t=>rotateTangent μ (deriv q t)) J:=
    (Ts.snd.neg.div_const μ).prodMk (contDiffOn_const.mul Ts.fst)
  have Ws:ContDiffOn ℝ ∞ W J:=φs.smul Ns
  have E:=actual_affine_energy_minimum_second hF hO OD pos hk hJ hr sub qs Ws img unit minim
    (by simp [W,φ0]) (by simp [W,φr])
  have I:=(actual_geodesic_transverse_energy_trace hm hO hk hJ hr sub qs φs img unit acc cK φ0 φr).2
  change _ = _ at I
  change 0≤_ at E
  linarith only [I,E]

end TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.Comparison
