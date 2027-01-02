/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Results.KerrDeSitterUniqueness.NativeInfiniteLapseTubeHessian
public import TruthMines.Results.KerrDeSitterUniqueness.NativeLapseTubeFactorization
import all TruthMines.Results.KerrDeSitterUniqueness.NativeLapseTubeFactorization
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Tactic

/-! The actual local lapse-normal product (3.5). The two positive
lapse factors are restrictions of the original fields. The new time
coordinate is their true primitive, with a genuine local inverse.
There is no continuation or global splitting claim. -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
open Set Filter MeasureTheory Function
open scoped Topology ContDiff
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.AreaMetric
open TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.Comparison
open TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.Optical
open TruthMines.Results.KerrDeSitterUniqueness.RadialLift
namespace TruthMines.Results.KerrDeSitterUniqueness.BulkVariation

def infiniteTubeLapse (U:E₂→ℝ)(φ:OrbitPlane→OrbitPlane)(z:OrbitPlane):ℝ:=
  U (microscopicEuclidean (φ z))

def infiniteTubeLogRate (U:E₂→ℝ)(φ:OrbitPlane→OrbitPlane)(z:OrbitPlane):ℝ:=
  orbitD 1 (infiniteTubeLapse U φ) z/infiniteTubeLapse U φ z

def infiniteTubeTimeFactor (U:E₂→ℝ)(φ:OrbitPlane→OrbitPlane)(t:ℝ):ℝ:=
  infiniteTubeLapse U φ ((1/2:ℝ),t)/infiniteTubeLapse U φ ((1/2:ℝ),0)

def infiniteTubeTimeCoordinate (U:E₂→ℝ)(φ:OrbitPlane→OrbitPlane)(t:ℝ):ℝ:=
  ∫r in (0:ℝ)..t,infiniteTubeTimeFactor U φ r

variable {σ U V Y:E₂→ℝ}{O:Set E₂}{β:ℝ→OrbitPlane}{φ:OrbitPlane→OrbitPlane}{δ:ℝ}
variable (D:InfiniteLapseTubeData σ U V Y O β φ δ)
include D

theorem InfiniteLapseTubeData.lapse_regular {z:OrbitPlane}(hz:z∈infiniteTubeOpen δ):
    ContDiffAt ℝ 2 (infiniteTubeLapse U φ) z:=D.pull_regular D.lapse_smooth hz

theorem InfiniteLapseTubeData.lapse_pos {z:OrbitPlane}(hz:z∈infiniteTubeOpen δ):
    0 < infiniteTubeLapse U φ z:=(D.positive z hz).1

theorem InfiniteLapseTubeData.lograte_space_zero {z:OrbitPlane}
    (hz:z∈infiniteTubeOpen δ):
    HasDerivAt (fun s=>infiniteTubeLogRate U φ (s,z.2)) 0 z.1 := by
  let u:=infiniteTubeLapse U φ
  have reg:=D.lapse_regular hz
  have d1:DifferentiableAt ℝ (orbitD 1 u) z:=
    (directional_contDiffAt (n:=1) (planarBasis 1) reg).differentiableAt (by norm_num)
  have e0:=tube_scalar_space_section (reg.differentiableAt (by norm_num))
  have e1:=tube_scalar_space_section d1
  have nz: u z≠0:=(D.lapse_pos hz).ne'
  have Hdiv:=e1.div e0 nz
  have H:=D.lapse_mixed_rate hz
  change orbitD 0 (orbitD 1 u) z=orbitD 0 u z/u z*orbitD 1 u z at H
  change HasDerivAt (fun s=>infiniteTubeLogRate U φ (s,z.2))
    ((orbitD 0 (orbitD 1 u) z*u z-orbitD 1 u z*orbitD 0 u z)/(u z)^2) z.1 at Hdiv
  rw [H,show (orbitD 0 u z/u z*orbitD 1 u z*u z-orbitD 1 u z*orbitD 0 u z)=0 by
    field_simp [nz];ring,zero_div] at Hdiv
  exact Hdiv

theorem InfiniteLapseTubeData.lapse_factorization
    {z:OrbitPlane}(hz:z∈infiniteTubeOpen δ):
    infiniteTubeLapse U φ z=infiniteTubeLapse U φ (z.1,0)*
      (infiniteTubeLapse U φ ((1/2:ℝ),z.2)/infiniteTubeLapse U φ ((1/2:ℝ),0)) := by
  let u:=infiniteTubeLapse U φ
  let m:ℝ:=1/2
  have mI:m∈Ioo (0:ℝ) 1:=by norm_num [m]
  have h0:(0:ℝ)∈Ioo (-δ) δ:=⟨neg_lt_zero.mpr D.optical.time_pos,D.optical.time_pos⟩
  have E(t:ℝ)(ht:t∈Ioo (-δ) δ):
      infiniteTubeLogRate U φ (z.1,t)=infiniteTubeLogRate U φ (m,t):=
    eq_of_zero_interval_derivative (f:=fun s=>infiniteTubeLogRate U φ (s,t))
      (fun s hs=>D.lograte_space_zero (show (s,t)∈infiniteTubeOpen δ from ⟨hs,ht⟩))
      hz.1 mI
  have dU(s t:ℝ)(hs:s∈Ioo 0 1)(ht:t∈Ioo (-δ) δ):
      HasDerivAt (fun r=>u (s,r)) (orbitD 1 u (s,t)) t :=
    orbitD_time_section ((D.lapse_regular (show (s,t)∈infiniteTubeOpen δ from
      ⟨hs,ht⟩)).differentiableAt (by norm_num))
  have p(s t:ℝ)(hs:s∈Ioo 0 1)(ht:t∈Ioo (-δ) δ):u (s,t)≠0:=
    (D.lapse_pos (show (s,t)∈infiniteTubeOpen δ from ⟨hs,ht⟩)).ne'
  have d(t:ℝ)(ht:t∈Ioo (-δ) δ):HasDerivAt (fun r=>u (z.1,r)/u (m,r)) 0 t:=by
    have h:=(dU z.1 t hz.1 ht).div (dU m t mI ht) (p m t mI ht)
    have e:=E t ht
    change orbitD 1 u (z.1,t)/u (z.1,t)=orbitD 1 u (m,t)/u (m,t) at e
    field_simp [p _ _ hz.1 ht,p _ _ mI ht] at e
    rw [show (orbitD 1 u (z.1,t)*u (m,t)-u (z.1,t)*orbitD 1 u (m,t))=0 by
      linarith only [e],zero_div] at h
    exact h
  have e:=eq_of_zero_interval_derivative d hz.2 h0
  change u z=u (z.1,0)*(u (m,z.2)/u (m,0))
  field_simp [p _ _ mI hz.2,p _ _ mI h0] at e ⊢
  linarith only [e]

theorem InfiniteLapseTubeData.time_factor_pos {t:ℝ}(ht:t∈Ioo (-δ) δ):
    0 < infiniteTubeTimeFactor U φ t:=by
  have h:(1/2:ℝ)∈Ioo 0 1:=by norm_num
  exact div_pos (D.lapse_pos (show ((1/2:ℝ),t)∈Ioo 0 1×ˢIoo (-δ) δ from ⟨h,ht⟩))
    (D.lapse_pos (show ((1/2:ℝ),0)∈Ioo 0 1×ˢIoo (-δ) δ from
      ⟨h,neg_lt_zero.mpr D.optical.time_pos,D.optical.time_pos⟩))

theorem InfiniteLapseTubeData.time_derivative {t:ℝ}(ht:t∈Ioo (-δ) δ):
    HasDerivAt (infiniteTubeTimeCoordinate U φ) (infiniteTubeTimeFactor U φ t) t:=by
  have h:(1/2:ℝ)∈Ioo 0 1:=by norm_num
  have h0:(0:ℝ)∈Ioo (-δ) δ:=⟨neg_lt_zero.mpr D.optical.time_pos,D.optical.time_pos⟩
  have C:ContinuousOn (infiniteTubeTimeFactor U φ) (Ioo (-δ) δ):=by
    intro r hr
    have R:ContinuousAt (fun a=>infiniteTubeLapse U φ ((1/2:ℝ),a)) r:=
      (D.lapse_regular (show ((1/2:ℝ),r)∈Ioo 0 1×ˢIoo (-δ) δ from ⟨h,hr⟩)).continuousAt.comp
        (continuous_const.prodMk continuous_id).continuousAt
    exact (R.div_const _).continuousWithinAt
  have sub:uIcc (0:ℝ) t⊆Ioo (-δ) δ:=by
    rcases le_total 0 t with H|H
    · rw [uIcc_of_le H];exact fun r hr=>⟨h0.1.trans_le hr.1,hr.2.trans_lt ht.2⟩
    · rw [uIcc_of_ge H];exact fun r hr=>⟨ht.1.trans_le hr.1,hr.2.trans_lt h0.2⟩
  exact intervalIntegral.integral_hasDerivAt_right
    ((C.mono sub).intervalIntegrable) (C.stronglyMeasurableAtFilter isOpen_Ioo t ht)
    (C.continuousAt (isOpen_Ioo.mem_nhds ht))


theorem InfiniteLapseTubeData.time_factor_regular {t:ℝ}(ht:t∈Ioo (-δ) δ):
    ContDiffAt ℝ 2 (infiniteTubeTimeFactor U φ) t:=by
  have h:(1/2:ℝ)∈Ioo 0 1:=by norm_num
  exact ((D.lapse_regular (show ((1/2:ℝ),t)∈infiniteTubeOpen δ from ⟨h,ht⟩)).comp t
    (contDiffAt_const.prodMk contDiffAt_id)).div_const _

theorem InfiniteLapseTubeData.time_coordinate_regular {t:ℝ}(ht:t∈Ioo (-δ) δ):
    ContDiffAt ℝ 2 (infiniteTubeTimeCoordinate U φ) t:=by
  have C:ContDiffOn ℝ 2 (infiniteTubeTimeCoordinate U φ) (Ioo (-δ) δ):=by
    rw [show (2:ℕ∞ω)=1+1 by norm_num,contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo]
    exact ⟨fun r hr=>(D.time_derivative hr).differentiableAt.differentiableWithinAt,by simp,
      (show ContDiffOn ℝ 1 (infiniteTubeTimeFactor U φ) (Ioo (-δ) δ) from
        fun r hr=>((D.time_factor_regular hr).of_le (by norm_num)).contDiffWithinAt).congr
          (fun r hr=>(D.time_derivative hr).deriv)⟩
  exact C.contDiffAt (isOpen_Ioo.mem_nhds ht)

/-- The original lapse equals the two literal positive restrictions.
The actual time-coordinate transformation yields the diagonal
product coefficient before taking its inverse. -/
theorem InfiniteLapseTubeData.product_coefficients {z:OrbitPlane}(hz:z∈infiniteTubeOpen δ):
    let α:=infiniteTubeLapse U φ (z.1,0)
    let f:=infiniteTubeTimeFactor U φ z.2
    let G:=infiniteTubeMetric (σ∘microscopicEuclidean) φ
    0<α∧0<f∧HasDerivAt (infiniteTubeTimeCoordinate U φ) f z.2∧
    infiniteTubeLapse U φ z=α*f∧
    G z 0 0=G (z.1,0) 0 0∧G z 0 1=0∧G z 1 0=0∧G z 1 1=α^2*f^2∧
    V (microscopicEuclidean (φ z))=V (microscopicEuclidean (φ (z.1,0)))∧
    Y (microscopicEuclidean (φ z))=Y (microscopicEuclidean (φ (z.1,0))):=by
  dsimp only
  have h0: (0:ℝ)∈Ioo (-δ) δ:=⟨neg_lt_zero.mpr D.optical.time_pos,D.optical.time_pos⟩
  have hα:=D.lapse_pos (show (z.1,0)∈infiniteTubeOpen δ from ⟨hz.1,h0⟩)
  have E:=D.lapse_factorization hz
  have M:=D.metric_orth hz
  refine ⟨hα,D.time_factor_pos hz.2,D.time_derivative hz.2,E,D.leaf_metric z hz,M.1,M.2.1,?_,
    D.leaf_axial z hz,D.leaf_twist z hz⟩
  rw [M.2.2]
  change (infiniteTubeLapse U φ z)^2=_
  rw [E]
  simp only [infiniteTubeTimeFactor,mul_pow]

omit D in
/-- Literal coefficients in the reparametrized coordinates, evaluated
on the actual image of the normal tube. -/
structure InfiniteTubeProductAt (σ U V Y:E₂→ℝ)(φ:OrbitPlane→OrbitPlane)(I:ℝ→ℝ)(w:OrbitPlane):Prop where
  regular:ContDiffAt ℝ 2 (fun q:OrbitPlane=>φ (q.1,I q.2)) w
  metric_ss:infiniteTubeMetric (σ∘microscopicEuclidean) (fun q=>φ (q.1,I q.2)) w 0 0=
    infiniteTubeMetric (σ∘microscopicEuclidean) φ (w.1,0) 0 0
  metric_st:infiniteTubeMetric (σ∘microscopicEuclidean) (fun q=>φ (q.1,I q.2)) w 0 1=0
  metric_ts:infiniteTubeMetric (σ∘microscopicEuclidean) (fun q=>φ (q.1,I q.2)) w 1 0=0
  metric_tt:infiniteTubeMetric (σ∘microscopicEuclidean) (fun q=>φ (q.1,I q.2)) w 1 1=
    (infiniteTubeLapse U φ (w.1,0))^2
  lapse:U (microscopicEuclidean (φ (w.1,I w.2)))=
    infiniteTubeLapse U φ (w.1,0)*infiniteTubeTimeFactor U φ (I w.2)
  axial:V (microscopicEuclidean (φ (w.1,I w.2)))=V (microscopicEuclidean (φ (w.1,0)))
  twist:Y (microscopicEuclidean (φ (w.1,I w.2)))=Y (microscopicEuclidean (φ (w.1,0)))

theorem InfiniteLapseTubeData.reparam_product_at {I:ℝ→ℝ}{w:OrbitPlane}
    (hz:(w.1,I w.2)∈infiniteTubeOpen δ)(hI:ContDiffAt ℝ 2 I w.2)
    (hd:HasDerivAt I (infiniteTubeTimeFactor U φ (I w.2))⁻¹ w.2):
    InfiniteTubeProductAt σ U V Y φ I w:=by
  let z:OrbitPlane:=(w.1,I w.2)
  let Φ:OrbitPlane→OrbitPlane:=fun q=>φ (q.1,I q.2)
  let α:=infiniteTubeLapse U φ (w.1,0)
  let f:=infiniteTubeTimeFactor U φ (I w.2)
  have fp:0<f:=D.time_factor_pos hz.2
  have P:Φ w=φ z:=rfl
  have RC:ContDiffAt ℝ 2 Φ w:=
    (D.regular hz).comp w (contDiffAt_fst.prodMk (hI.comp w contDiffAt_snd))
  have ds:planeD 0 Φ w=planeD 0 φ z:=by
    have H:=planeD_space_section ((D.regular hz).differentiableAt (by norm_num))
    have H':HasDerivAt (fun r=>Φ (r,w.2)) (planeD 0 φ z) w.1:=H
    exact (planeD_space_section (RC.differentiableAt (by norm_num))).unique H'
  have dt:planeD 1 Φ w=f⁻¹•planeD 1 φ z:=by
    have H:=planeD_time_section ((D.regular hz).differentiableAt (by norm_num))
    have H':HasDerivAt (fun r=>Φ (w.1,r)) (f⁻¹•planeD 1 φ z) w.2:=
      H.scomp w.2 hd
    exact (planeD_time_section (RC.differentiableAt (by norm_num))).unique H'
  obtain ⟨_,_,_,hU,hss,hst,hts,htt,hV,hY⟩:=D.product_coefficients hz
  refine ⟨RC,?_,?_,?_,?_,hU,hV,hY⟩
  · change infiniteTubeMetric (σ∘microscopicEuclidean) Φ w 0 0=_
    simpa only [infiniteTubeMetric,P,ds] using hss
  · change infiniteTubeMetric (σ∘microscopicEuclidean) Φ w 0 1=0
    unfold infiniteTubeMetric
    rw [P,ds,dt,map_smul]
    change f⁻¹*infiniteTubeMetric (σ∘microscopicEuclidean) φ z 0 1=0
    rw [hst,mul_zero]
  · change infiniteTubeMetric (σ∘microscopicEuclidean) Φ w 1 0=0
    unfold infiniteTubeMetric
    rw [P,ds,dt,map_smul,smul_apply]
    change f⁻¹*infiniteTubeMetric (σ∘microscopicEuclidean) φ z 1 0=0
    rw [hts,mul_zero]
  · change infiniteTubeMetric (σ∘microscopicEuclidean) Φ w 1 1=α^2
    unfold infiniteTubeMetric
    rw [P,dt]
    simp only [map_smul,smul_apply,smul_eq_mul]
    change f⁻¹*(f⁻¹*infiniteTubeMetric (σ∘microscopicEuclidean) φ z 1 1)=α^2
    rw [htt]
    change f⁻¹*(f⁻¹*(α^2*f^2))=α^2
    field_simp [fp.ne']

/-- A true inverse germ of the time coordinate. The same actual
reparametrized map has the product coefficients throughout a
neighborhood, not merely at the central point. -/
theorem InfiniteLapseTubeData.local_product {z:OrbitPlane}(hz:z∈infiniteTubeOpen δ):
    let τ:=infiniteTubeTimeCoordinate U φ
    let f:=infiniteTubeTimeFactor U φ z.2
    let w:OrbitPlane:=(z.1,τ z.2)
    ∃I:ℝ→ℝ,ContDiffAt ℝ 2 I (τ z.2)∧
      (∀ᶠ t in 𝓝 z.2,I (τ t)=t)∧(∀ᶠ t in 𝓝 (τ z.2),τ (I t)=t)∧
      HasDerivAt I f⁻¹ (τ z.2)∧φ (w.1,I w.2)=φ z∧
      (∀ᶠ p in 𝓝 w,(p.1,I p.2)∈infiniteTubeOpen δ∧InfiniteTubeProductAt σ U V Y φ I p):=by
  let τ:=infiniteTubeTimeCoordinate U φ
  let f:=infiniteTubeTimeFactor U φ z.2
  let w:OrbitPlane:=(z.1,τ z.2)
  have fp:0<f:=D.time_factor_pos hz.2
  have d:HasDerivAt τ f z.2:=D.time_derivative hz.2
  have reg:=D.time_coordinate_regular hz.2
  let L:=d.hasFDerivAt_equiv fp.ne'
  let I:=reg.localInverse L (by norm_num)
  have IL:∀ᶠ t in 𝓝 z.2,I (τ t)=t:=(reg.hasStrictFDerivAt' L (by norm_num)).eventually_left_inverse
  have IR:∀ᶠ t in 𝓝 (τ z.2),τ (I t)=t:=(reg.hasStrictFDerivAt' L (by norm_num)).eventually_right_inverse
  have I0:I (τ z.2)=z.2:=IL.self_of_nhds
  have IC:ContDiffAt ℝ 2 I (τ z.2):=reg.to_localInverse L (by norm_num)
  have di:HasDerivAt I (deriv I (τ z.2)) (τ z.2):=(IC.differentiableAt (by norm_num)).hasDerivAt
  have e:(deriv I (τ z.2))*f=1:=(di.comp z.2 d).unique ((hasDerivAt_id z.2).congr_of_eventuallyEq IL)
  have Id:HasDerivAt I f⁻¹ (τ z.2):=by
    rw [show deriv I (τ z.2)=f⁻¹ by rw [←one_div];exact (eq_div_iff fp.ne').2 e] at di
    exact di
  have P0:(w.1,I w.2)=z:=Prod.ext rfl I0
  have IR':(τ∘I)=ᶠ[𝓝 (τ z.2)] id:=IR
  have hin:∀ᶠ t in 𝓝 (τ z.2),I t∈Ioo (-δ) δ:=by
    have hi:=IC.continuousAt.tendsto
    rw [I0] at hi
    exact hi.eventually (isOpen_Ioo.mem_nhds hz.2)
  have hlocal:∀ᶠ t in 𝓝 (τ z.2),I t∈Ioo (-δ) δ ∧ ContDiffAt ℝ 2 I t ∧
      HasDerivAt I (infiniteTubeTimeFactor U φ (I t))⁻¹ t:=by
    filter_upwards [hin,IC.eventually (by norm_num),IR'.eventuallyEq_nhds] with t ht hC hE
    have ff:0 < infiniteTubeTimeFactor U φ (I t):=D.time_factor_pos ht
    have dI:HasDerivAt I (deriv I t) t:=(hC.differentiableAt (by norm_num)).hasDerivAt
    have q:infiniteTubeTimeFactor U φ (I t)*deriv I t=1:=
      ((D.time_derivative ht).comp t dI).unique ((hasDerivAt_id t).congr_of_eventuallyEq hE)
    refine ⟨ht,hC,?_⟩
    rw [show deriv I t=(infiniteTubeTimeFactor U φ (I t))⁻¹ by
      rw [←one_div];exact (eq_div_iff ff.ne').2 (by simpa only [mul_comm] using q)] at dI
    exact dI
  refine ⟨I,IC,IL,IR,Id,congrArg φ P0,?_⟩
  filter_upwards [continuous_snd.continuousAt.tendsto.eventually hlocal,
    continuous_fst.continuousAt.tendsto.eventually (isOpen_Ioo.mem_nhds hz.1)] with p ht hs
  have hp:(p.1,I p.2)∈infiniteTubeOpen δ:=⟨hs,ht.1⟩
  exact ⟨hp,D.reparam_product_at hp ht.2.1 ht.2.2⟩

end TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
end
