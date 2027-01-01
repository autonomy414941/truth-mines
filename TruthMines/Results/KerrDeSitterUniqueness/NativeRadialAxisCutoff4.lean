/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeStaticDensityRadialEnergy
public import TruthMines.Results.KerrDeSitterUniqueness.NativeCornerAngularCutoff
import Mathlib.Tactic

/-! # Four-dimensional radial-axis cutoffs and their vanishing energy

The true cutoff depends on the squared norm of the three radial
coordinates. Its derivative has the inverse scale bound and is
supported in the actual three-dimensional radial tube. The tube
volume is cubic in its radius, so its gradient square integral
is of order the scale. -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Function Metric MeasureTheory
open scoped Topology ContDiff ENNReal BigOperators
open TruthMines.Core.Analysis.EllipticRegularity
open TruthMines.Core.Analysis.EllipticRegularity.Frequency
open TruthMines.Results.KerrDeSitterUniqueness.BulkVariation

namespace TruthMines.Results.KerrDeSitterUniqueness.RadialLift

def radialAxisScale4 (n:ℕ):ℝ:=1/((n:ℝ)+1)

theorem radialAxisScale4_pos (n:ℕ):0<radialAxisScale4 n:=by
  unfold radialAxisScale4
  positivity

theorem radialAxisScale4_tendsto:Tendsto radialAxisScale4 atTop (𝓝 0):=
  tendsto_one_div_add_atTop_nhds_zero_nat

def radialAxisArg4 (ε:ℝ)(z:E₄):ℝ:=((z 0)^2+(z 1)^2+(z 2)^2-ε^2)/(3*ε^2)

def radialAxisCutoff4 (ε:ℝ)(z:E₄):ℝ:=Real.smoothTransition (radialAxisArg4 ε z)

private theorem radialAxisArg4_smooth (ε:ℝ):ContDiff ℝ ∞ (radialAxisArg4 ε):=
  (((((EuclideanSpace.proj (𝕜:=ℝ) (0:Fin 4)).contDiff.pow 2).add
    ((EuclideanSpace.proj (𝕜:=ℝ) (1:Fin 4)).contDiff.pow 2)).add
    ((EuclideanSpace.proj (𝕜:=ℝ) (2:Fin 4)).contDiff.pow 2)).sub contDiff_const).div_const _

theorem radialAxisCutoff4_smooth (ε:ℝ):ContDiff ℝ ∞ (radialAxisCutoff4 ε):=
  Real.smoothTransition.contDiff.comp (radialAxisArg4_smooth ε)

theorem radialAxisCutoff4_bounds (ε:ℝ)(z:E₄):
    0≤radialAxisCutoff4 ε z∧radialAxisCutoff4 ε z≤1:=
  ⟨Real.smoothTransition.nonneg _,Real.smoothTransition.le_one _⟩

theorem radialAxisCutoff4_zero {ε:ℝ}(hε:0<ε){z:E₄}(hz:‖radialProj4 z‖≤ε):
    radialAxisCutoff4 ε z=0:=by
  apply Real.smoothTransition.zero_of_nonpos
  unfold radialAxisArg4
  apply div_nonpos_of_nonpos_of_nonneg _ (by positivity)
  rw [←radialNorm4_sq]
  nlinarith [norm_nonneg (radialProj4 z)]

theorem radialAxisCutoff4_one {ε:ℝ}(hε:0<ε){z:E₄}(hz:2*ε≤‖radialProj4 z‖):
    radialAxisCutoff4 ε z=1:=by
  apply Real.smoothTransition.one_of_one_le
  unfold radialAxisArg4
  apply (le_div_iff₀ (by positivity : 0<3*ε^2)).mpr
  rw [←radialNorm4_sq]
  nlinarith [norm_nonneg (radialProj4 z)]

theorem radialAxisCutoff4_tendsto {z:E₄}(hz:radialProj4 z≠0):
    Tendsto (fun n=>radialAxisCutoff4 (radialAxisScale4 n) z) atTop (𝓝 1):=by
  apply tendsto_const_nhds.congr'
  have h:=radialAxisScale4_tendsto.eventually (Iio_mem_nhds
    (show (0:ℝ)<‖radialProj4 z‖/2 by positivity [norm_pos_iff.mpr hz]))
  filter_upwards [h] with n hn
  symm
  exact radialAxisCutoff4_one (radialAxisScale4_pos n) (by linarith)

private theorem radialAxisArg4_partial (ε:ℝ)(z:E₄)(i:Fin 4):
    partialDeriv i (radialAxisArg4 ε) z=
      (2*(stdBasis i 0*z 0+stdBasis i 1*z 1+stdBasis i 2*z 2))/(3*ε^2):=by
  let f:=fun w:E₄=>(w 0)^2+(w 1)^2+(w 2)^2-ε^2
  have hd(k:Fin 4):DifferentiableAt ℝ (fun w:E₄=>w k) z:=
    (EuclideanSpace.proj (𝕜:=ℝ) k).differentiableAt
  have hdp(k:Fin 4):DifferentiableAt ℝ (fun w:E₄=>(w k)^2) z:=(hd k).pow 2
  have hdS01:DifferentiableAt ℝ (fun w:E₄=>(w 0)^2+(w 1)^2) z:=(hdp 0).add (hdp 1)
  have hdS:DifferentiableAt ℝ (fun w:E₄=>(w 0)^2+(w 1)^2+(w 2)^2) z:=hdS01.add (hdp 2)
  have hf:DifferentiableAt ℝ f z:=hdS.sub (differentiableAt_const (ε^2))
  have F(k:Fin 4):partialDeriv i (fun w:E₄=>w k) z=stdBasis i k:=by
    change fderiv ℝ (EuclideanSpace.proj (𝕜:=ℝ) k) z (stdBasis i)=_
    rw [ContinuousLinearMap.fderiv];rfl
  have D:partialDeriv i f z=2*z 0*stdBasis i 0+2*z 1*stdBasis i 1+2*z 2*stdBasis i 2:=by
    unfold f
    rw [partialDeriv_sub hdS (differentiableAt_const (ε^2)),
      partialDeriv_add hdS01 (hdp 2),
      partialDeriv_add (hdp 0) (hdp 1),partialDeriv_sq (hd 0),partialDeriv_sq (hd 1),
      partialDeriv_sq (hd 2),partialDeriv_const,F,F,F,sub_zero]
  change partialDeriv i (fun w=>f w/(3*ε^2)) z=_
  simp_rw [div_eq_mul_inv,mul_comm (f _) _]
  rw [partialDeriv_smul hf,D]
  ring

private theorem radialAxisCutoff4_partial (ε:ℝ)(z:E₄)(i:Fin 4):
    partialDeriv i (radialAxisCutoff4 ε) z=
      deriv Real.smoothTransition (radialAxisArg4 ε z)*
        (2*(stdBasis i 0*z 0+stdBasis i 1*z 1+stdBasis i 2*z 2))/(3*ε^2):=by
  have h:HasDerivAt Real.smoothTransition (deriv Real.smoothTransition (radialAxisArg4 ε z))
      (radialAxisArg4 ε z):=
    ((Real.smoothTransition.contDiff:ContDiff ℝ ∞ Real.smoothTransition).differentiable (by simp) _).hasDerivAt
  have hf:HasFDerivAt (radialAxisArg4 ε) (fderiv ℝ (radialAxisArg4 ε) z) z:=
    ((radialAxisArg4_smooth ε).differentiable (by simp) z).hasFDerivAt
  change fderiv ℝ (Real.smoothTransition∘radialAxisArg4 ε) z (stdBasis i)=_
  rw [(h.comp_hasFDerivAt z hf).fderiv]
  change deriv Real.smoothTransition (radialAxisArg4 ε z)*partialDeriv i (radialAxisArg4 ε) z=_
  rw [radialAxisArg4_partial]
  ring

theorem radialAxisCutoff4_partial_zero {ε:ℝ}(hε:0<ε){z:E₄}(hz:3*ε≤‖radialProj4 z‖)
    (i:Fin 4):partialDeriv i (radialAxisCutoff4 ε) z=0:=by
  have he:radialAxisCutoff4 ε=ᶠ[𝓝 z] (fun _=>1):=by
    filter_upwards [(isOpen_Ioi.preimage radialProj4.continuous.norm).mem_nhds
      (show 2*ε<‖radialProj4 z‖ by linarith)] with w hw
    exact radialAxisCutoff4_one hε (show 2*ε<‖radialProj4 w‖ from hw).le
  unfold partialDeriv
  rw [he.fderiv_eq]
  simp

theorem exists_radialAxisCutoff4_partial_bound:
    ∃C≥0,∀ε>0,∀z:E₄,∀i:Fin 4,|partialDeriv i (radialAxisCutoff4 ε) z|≤C/ε:=by
  obtain ⟨M,hM,hder⟩:=exists_bound_deriv_smoothTransition
  refine ⟨2*M,by positivity,?_⟩
  intro ε hε z i
  by_cases hz:3*ε≤‖radialProj4 z‖
  · rw [radialAxisCutoff4_partial_zero hε hz,abs_zero]
    positivity
  have h0:|z 0|≤‖radialProj4 z‖:=by
    have H:=radialNorm4_sq z
    nlinarith [norm_nonneg (radialProj4 z),abs_nonneg (z 0),sq_abs (z 0),sq_nonneg (z 1),sq_nonneg (z 2)]
  have h1:|z 1|≤‖radialProj4 z‖:=by
    have H:=radialNorm4_sq z
    nlinarith [norm_nonneg (radialProj4 z),abs_nonneg (z 1),sq_abs (z 1),sq_nonneg (z 0),sq_nonneg (z 2)]
  have h2:|z 2|≤‖radialProj4 z‖:=by
    have H:=radialNorm4_sq z
    nlinarith [norm_nonneg (radialProj4 z),abs_nonneg (z 2),sq_abs (z 2),sq_nonneg (z 0),sq_nonneg (z 1)]
  have hb:|stdBasis i 0*z 0+stdBasis i 1*z 1+stdBasis i 2*z 2|≤3*ε:=by
    fin_cases i <;> simp [stdBasis] <;> linarith
  rw [radialAxisCutoff4_partial,abs_div,abs_mul,abs_mul,abs_of_nonneg (by norm_num : 0≤(2:ℝ)),
    abs_of_nonneg (by positivity : 0≤3*ε^2)]
  apply (div_le_iff₀ (by positivity : 0<3*ε^2)).mpr
  have H:=mul_le_mul (hder (radialAxisArg4 ε z)) (mul_le_mul_of_nonneg_left hb (by norm_num : 0≤(2:ℝ)))
    (by positivity) hM.le
  calc
    _≤M*(2*(3*ε)):=H
    _=(2*M/ε)*(3*ε^2):=by field_simp [hε.ne']

theorem radialAxisCutoff4_test {Z:Set E₄}{φ:E₄→ℝ}(hφ:IsSmoothTestOn Z φ)
    {ε:ℝ}(hε:0<ε):
    IsSmoothTestOn (Z∩{z|radialProj4 z≠0}) (fun z=>radialAxisCutoff4 ε z*φ z):=by
  have H:=hφ.mul_left_of_contDiff (radialAxisCutoff4_smooth ε)
  refine ⟨H.1,H.2.1,?_⟩
  have hsup:tsupport (fun z=>radialAxisCutoff4 ε z*φ z)⊆{z:E₄|ε≤‖radialProj4 z‖}:=by
    apply closure_minimal _ (isClosed_le continuous_const radialProj4.continuous.norm)
    intro z hz
    by_contra nh
    apply hz
    change radialAxisCutoff4 ε z*φ z=0
    rw [radialAxisCutoff4_zero hε (le_of_lt (lt_of_not_ge nh)),zero_mul]
  intro z hz
  have Hrad:ε≤‖radialProj4 z‖:=hsup hz
  exact ⟨H.2.2 hz,norm_pos_iff.mp (hε.trans_le Hrad)⟩

theorem radialOpenCylinder4_eq (r a b:ℝ):
    radialOpenCylinder4 r a b=radialSplit4 ⁻¹' (ball (0:E₃) r×ˢIoo a b):=by
  ext z
  simp [radialOpenCylinder4,radialSplit4,mem_ball,dist_zero_right]

theorem radialOpenCylinder4_measure_ne_top (r a b:ℝ):
    volume (radialOpenCylinder4 r a b)≠⊤:=by
  rw [radialOpenCylinder4_eq,radialSplit4_volume.measure_preimage
    (measurableSet_ball.prod measurableSet_Ioo).nullMeasurableSet,Measure.prod_prod]
  exact ENNReal.mul_ne_top measure_ball_lt_top.ne measure_Ioo_lt_top.ne

/-- True cubic radial tube volume in four-dimensional Haar measure. -/
theorem radialOpenCylinder4_volume {r a b:ℝ}(hr:0<r)(hab:a≤b):
    volume.real (radialOpenCylinder4 r a b)=(4*Real.pi/3)*r^3*(b-a):=by
  rw [radialOpenCylinder4_eq,measureReal_def,radialSplit4_volume.measure_preimage
    (measurableSet_ball.prod measurableSet_Ioo).nullMeasurableSet,
    ←measureReal_def,measureReal_prod_prod,Real.volume_real_Ioo_of_le hab,
    measureReal_def,EuclideanSpace.volume_ball_fin_three,←ENNReal.ofReal_pow hr.le,
    ←ENNReal.ofReal_mul (by positivity:0≤r^3),ENNReal.toReal_ofReal (by positivity)]
  ring

/-- The capacity cost of the actual radial cutoff tends to zero in
four dimensions, with an explicit order-one-in-scale bound for each
classical coordinate derivative. -/
theorem radialAxisCutoff4_energy_bound (r a b:ℝ)(hab:a≤b):
    ∃D≥0,∀ε>0,∀i:Fin 4,
      IntegrableOn (fun z=>(partialDeriv i (radialAxisCutoff4 ε) z)^2) (radialOpenCylinder4 r a b)∧
      (∫z in radialOpenCylinder4 r a b,(partialDeriv i (radialAxisCutoff4 ε) z)^2)≤D*ε:=by
  obtain ⟨C,hC,HC⟩:=exists_radialAxisCutoff4_partial_bound
  refine ⟨36*Real.pi*(b-a)*C^2,by positivity,?_⟩
  intro ε hε i
  let Z:=radialOpenCylinder4 r a b
  let W:=radialOpenCylinder4 (3*ε) a b
  let K:=Z∩W
  let μ:=volume.restrict Z
  let d:=partialDeriv i (radialAxisCutoff4 ε)
  have hZ:MeasurableSet Z:=(radialOpenCylinder4_open _ _ _).measurableSet
  have hW:MeasurableSet W:=(radialOpenCylinder4_open _ _ _).measurableSet
  have hK:MeasurableSet K:=hZ.inter hW
  have hf:volume Z≠⊤:=radialOpenCylinder4_measure_ne_top _ _ _
  have hCε:0≤C/ε:=div_nonneg hC hε.le
  have hd:Continuous d:=(partialDeriv_smooth (radialAxisCutoff4_smooth ε) i).continuous
  have hb(z:E₄):d z^2≤(C/ε)^2:=by
    rw [←sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (HC ε hε z i) _
  have hI:IntegrableOn (fun z=>d z^2) Z:=by
    have hconst:IntegrableOn (fun _:E₄=>(C/ε)^2) Z:=integrableOn_const hf
    apply hconst.mono' (hd.pow 2).aestronglyMeasurable
    filter_upwards with z
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    exact hb z
  refine ⟨hI,?_⟩
  have hEq:(fun z=>d z^2)=ᵐ[μ] K.indicator (fun z=>d z^2):=by
    filter_upwards [ae_restrict_mem (μ:=(volume:Measure E₄)) hZ] with z hz
    by_cases hk:z∈K
    · rw [indicator_of_mem hk]
    · have hrad:3*ε≤‖radialProj4 z‖:=by
        by_contra hn
        exact hk ⟨hz,⟨lt_of_not_ge hn,hz.2⟩⟩
      rw [indicator_of_notMem hk,show d z=0 from radialAxisCutoff4_partial_zero hε hrad i,zero_pow (by norm_num)]
  have E:(∫z in Z,d z^2)=∫z in K,d z^2:=by
    rw [integral_congr_ae hEq,integral_indicator hK]
    rw [show μ=volume.restrict Z by rfl,Measure.restrict_restrict hK,inter_eq_left.mpr (show K⊆Z from inter_subset_left)]
  rw [E]
  have hKfin:volume K≠⊤:=ne_top_of_le_ne_top hf (measure_mono inter_subset_left)
  have hJ:IntegrableOn (fun _:E₄=>(C/ε)^2) K:=integrableOn_const hKfin
  have HI:=setIntegral_mono_on (hI.mono_set (show K⊆Z from inter_subset_left)) hJ hK (fun z _=>hb z)
  rw [setIntegral_const,smul_eq_mul] at HI
  have HV:volume.real K≤(4*Real.pi/3)*(3*ε)^3*(b-a):=
    (measureReal_mono inter_subset_right (radialOpenCylinder4_measure_ne_top _ _ _)).trans
      (radialOpenCylinder4_volume (by positivity) hab).le
  calc
    _≤volume.real K*(C/ε)^2:=HI
    _≤((4*Real.pi/3)*(3*ε)^3*(b-a))*(C/ε)^2:=
      mul_le_mul_of_nonneg_right HV (sq_nonneg _)
    _=(36*Real.pi*(b-a)*C^2)*ε:=by field_simp [hε.ne'];ring

end TruthMines.Results.KerrDeSitterUniqueness.RadialLift
end
