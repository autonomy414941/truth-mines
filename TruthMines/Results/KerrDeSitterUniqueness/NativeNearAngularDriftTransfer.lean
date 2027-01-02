/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeNearAngularPatchMoments
import Mathlib.Tactic

/-! Exact logarithmic derivative and fifth moment under an affine
unit meridian dilation. The two optional positive radial factors have
explicit bounded logarithmic derivatives on the admitted patch. -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Function Metric MeasureTheory
open scoped Topology ContDiff ENNReal
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterUniqueness.LocalDisk

namespace TruthMines.Results.KerrDeSitterUniqueness.RadialLift

/-- A measurable affine meridian isometry, expressed by its actual
linear part and physical translation. A norm bound suffices for
gradient control. -/
structure AngularMeridianAffine where
  equiv : E₂ ≃ᵐ E₂
  linear : E₂ →L[ℝ]E₂
  offset : E₂
  apply_eq : ∀z,equiv z=linear z+offset
  norm_linear : ‖linear‖≤1
  preserves : MeasurePreserving equiv volume volume

theorem AngularMeridianAffine.smooth (e:AngularMeridianAffine):ContDiff ℝ ∞ e.equiv:=by
  rw [show (e.equiv:E₂ → E₂)=fun z=>e.linear z+e.offset from funext e.apply_eq]
  exact e.linear.contDiff.add contDiff_const

/-- A local chain rule only: the base density need not be positive
outside the actual meridional image. -/
theorem AngularMeridianAffine.scaled_log_grad_le (e:AngularMeridianAffine)
    {r:ℝ}(hr:0<r){q:E₂ → ℝ}{z:E₂}
    (hq:DifferentiableAt ℝ q (e.equiv (r•z)))(hp:0<q (e.equiv (r•z))):
    ‖fderiv ℝ (fun x=>Real.log (q (e.equiv (r•x)))) z‖≤
      r*‖fderiv ℝ (fun x=>Real.log (q x)) (e.equiv (r•z))‖:=by
  have he:HasFDerivAt (fun x=>e.equiv (r•x)) (r•e.linear) z:=by
    have H:HasFDerivAt (fun x=> (r•e.linear) x+e.offset) (r•e.linear) z:=
      (r•e.linear).hasFDerivAt.add_const _
    convert H using 1
    funext x
    rw [e.apply_eq,map_smul]
    rfl
  have H:HasFDerivAt (fun x=>Real.log (q (e.equiv (r•x))))
      ((fderiv ℝ (fun x=>Real.log (q x)) (e.equiv (r•z))).comp (r•e.linear)) z:=by
    have hD:DifferentiableAt ℝ (fun x=>Real.log (q x)) (e.equiv (r•z)):=
      (hq.hasFDerivAt.log hp.ne').differentiableAt
    exact hD.hasFDerivAt.comp z he
  rw [H.fderiv]
  calc
    _≤‖fderiv ℝ (fun x=>Real.log (q x)) (e.equiv (r•z))‖*‖r•e.linear‖:=
      ContinuousLinearMap.opNorm_comp_le _ _
    _≤‖fderiv ℝ (fun x=>Real.log (q x)) (e.equiv (r•z))‖*r:=by
      rw [norm_smul,Real.norm_of_nonneg hr.le]
      exact mul_le_mul_of_nonneg_left (by simpa using mul_le_mul_of_nonneg_left e.norm_linear hr.le) (norm_nonneg _)
    _=_:=mul_comm _ _

/-- Genuine L5 control of the actual logarithmic density after
multiplication by at most two regular positive coordinate factors.
The hypothesis on those factors is pointwise on the actual patch. -/
theorem scaledAngular_logDensity_moment_le {r M:ℝ}(hr:0<r)(hr1:r≤1)(hM:0≤M)
    (e:AngularMeridianAffine){D K:Set E₂}(hD:MeasurableSet D)(hK:MeasurableSet K)
    (hDb:D⊆ball 0 1)(q qD a b:E₂ → ℝ)
    (qs:ContDiff ℝ ∞ q)(as:ContDiff ℝ ∞ a)(bs:ContDiff ℝ ∞ b)
    (hEq:∀z,qD z=a z*b z*q (e.equiv (r•z)))
    (hmap:MapsTo (fun z=>e.equiv (r•z)) D K)
    (hpos:∀z∈D,0<q (e.equiv (r•z)) ∧ 0<a z ∧ 0<b z)
    (ha:∀z∈D,‖fderiv ℝ (fun x=>Real.log (a x)) z‖≤1)
    (hb:∀z∈D,‖fderiv ℝ (fun x=>Real.log (b x)) z‖≤1)
    (hI:IntegrableOn (fun z=>‖fderiv ℝ (fun x=>Real.log (q x)) z‖^5) K)
    (hM0:(∫z in K,‖fderiv ℝ (fun x=>Real.log (q x)) z‖^5)≤M):
    IntegrableOn (fun z=>‖fderiv ℝ (fun x=>Real.log (qD x)) z‖^5) D ∧
      (∫z in D,‖fderiv ℝ (fun x=>Real.log (qD x)) z‖^5)≤32*(M+32*Real.pi):=by
  let F:=fun z=>‖fderiv ℝ (fun x=>Real.log (q x)) z‖^5
  let G:=fun z=>‖fderiv ℝ (fun x=>Real.log (qD x)) z‖^5
  obtain ⟨HI,HB⟩:=scaledMeridian_integral_le hr e.equiv e.preserves hD hK F
    (fun z=>pow_nonneg (norm_nonneg _) _) hI hmap
  let k:=fun z=>q (e.equiv (r•z))
  have ks:ContDiff ℝ ∞ k:=qs.comp (e.smooth.comp (contDiff_id.const_smul r))
  have hpoint(z:E₂)(hz:z∈D):G z≤32*(r^5*F (e.equiv (r•z))+32):=by
    obtain ⟨hq,hpa,hpb⟩:=hpos z hz
    have hlog:(fun x=>Real.log (qD x))=ᶠ[𝓝 z]
        fun x=>Real.log (a x)+Real.log (b x)+Real.log (k x):=by
      filter_upwards [as.continuous.continuousAt.tendsto.eventually (Ioi_mem_nhds hpa),
        bs.continuous.continuousAt.tendsto.eventually (Ioi_mem_nhds hpb),
        ks.continuous.continuousAt.tendsto.eventually (Ioi_mem_nhds hq)] with x pa pb pq
      rw [hEq,Real.log_mul (mul_pos pa pb).ne' pq.ne',Real.log_mul pa.ne' pb.ne']
    have da:DifferentiableAt ℝ (fun x=>Real.log (a x)) z:=
      ((as.differentiable (by simp) z).hasFDerivAt.log hpa.ne').differentiableAt
    have db:DifferentiableAt ℝ (fun x=>Real.log (b x)) z:=
      ((bs.differentiable (by simp) z).hasFDerivAt.log hpb.ne').differentiableAt
    have dk:DifferentiableAt ℝ (fun x=>Real.log (k x)) z:=
      ((ks.differentiable (by simp) z).hasFDerivAt.log hq.ne').differentiableAt
    have H:‖fderiv ℝ (fun x=>Real.log (qD x)) z‖≤
        r*‖fderiv ℝ (fun x=>Real.log (q x)) (e.equiv (r•z))‖+2:=by
      rw [hlog.fderiv_eq]
      change ‖fderiv ℝ (((fun x=>Real.log (a x))+(fun x=>Real.log (b x)))+(fun x=>Real.log (k x))) z‖≤_
      rw [((da.hasFDerivAt.add db.hasFDerivAt).add dk.hasFDerivAt).fderiv]
      exact (norm_add_le _ _).trans (by
        have H1:=norm_add_le (fderiv ℝ (fun x=>Real.log (a x)) z) (fderiv ℝ (fun x=>Real.log (b x)) z)
        have H2:=e.scaled_log_grad_le hr (qs.differentiable (by simp) _) hq
        change ‖fderiv ℝ (fun x=>Real.log (k x)) z‖≤_ at H2
        linarith [ha z hz,hb z hz])
    have H5:=pow_le_pow_left₀ (norm_nonneg _) H 5
    let t:=r*‖fderiv ℝ (fun x=>Real.log (q x)) (e.equiv (r•z))‖
    have ht:0≤t:=mul_nonneg hr.le (norm_nonneg _)
    change G z≤(t+2)^5 at H5
    have hmax:t+2≤2*max t 2:=by
      have H1:=le_max_left t (2:ℝ);have H2:=le_max_right t (2:ℝ);linarith
    have Hm:=pow_le_pow_left₀ (by linarith : 0≤t+2) hmax 5
    have HT:(max t 2)^5≤t^5+32:=by
      rcases le_total t 2 with h|h
      · rw [max_eq_right h];nlinarith [pow_nonneg ht 5]
      · rw [max_eq_left h];linarith
    calc
      _≤(t+2)^5:=H5
      _≤(2*max t 2)^5:=Hm
      _=32*(max t 2)^5:=by rw [mul_pow];norm_num
      _≤32*(t^5+32):=mul_le_mul_of_nonneg_left HT (by norm_num)
      _=_:=by unfold t F; rw [mul_pow]
  have hvol:volume D≤volume (ball (0:E₂) 1):=measure_mono hDb
  have hfin:volume D≠⊤:=ne_top_of_le_ne_top measure_ball_lt_top.ne hvol
  have h32:IntegrableOn (fun _:E₂=>(32:ℝ)) D:=integrableOn_const hfin
  have hdom:IntegrableOn (fun z=>32*(r^5*F (e.equiv (r•z))+32)) D:=
    ((HI.const_mul (r^5)).add h32).const_mul _
  have hGm:Measurable G:=((measurable_fderiv ℝ _).norm).pow_const 5
  have hG:IntegrableOn G D:=hdom.mono' hGm.aestronglyMeasurable (by
    filter_upwards [ae_restrict_mem hD] with z hz
    rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) _)]
    exact hpoint z hz)
  have hG0:∀z,0≤G z:=fun z=>pow_nonneg (norm_nonneg _) _
  have hVol:(volume:Measure E₂).real D≤Real.pi:=by
    rw [←show (volume:Measure E₂).real (ball 0 1)=Real.pi by
      simpa using plane_ball_real_volume (0:E₂) (R:=1) zero_le_one]
    exact ENNReal.toReal_mono measure_ball_lt_top.ne hvol
  have Hsmall:(r^5)*(∫z in D,F (e.equiv (r•z)))≤M:=by
    calc
      _≤r^5*((r^2)⁻¹*(∫z in K,F z)):=mul_le_mul_of_nonneg_left HB (pow_nonneg hr.le _)
      _=r^3*(∫z in K,F z):=by field_simp [hr.ne']
      _≤r^3*M:=mul_le_mul_of_nonneg_left hM0 (pow_nonneg hr.le _)
      _≤M:=by
        have H:=pow_le_pow_left₀ hr.le hr1 3
        simpa using mul_le_mul_of_nonneg_right H hM
  refine ⟨hG,?_⟩
  calc
    _≤∫z in D,32*(r^5*F (e.equiv (r•z))+32):=
      setIntegral_mono_on hG hdom hD hpoint
    _=32*(r^5*(∫z in D,F (e.equiv (r•z)))+32*(volume:Measure E₂).real D):=by
      rw [integral_const_mul,integral_add (HI.const_mul (r^5)) h32,integral_const_mul,setIntegral_const,smul_eq_mul, mul_comm ((volume:Measure E₂).real D)]
    _≤_:=by linarith

end TruthMines.Results.KerrDeSitterUniqueness.RadialLift
end
