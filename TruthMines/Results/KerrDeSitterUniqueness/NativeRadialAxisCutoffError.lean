/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeRadialAxisCutoff
public import TruthMines.Results.KerrDeSitterUniqueness.NativeMoserBallPoincareAux
import Mathlib.Tactic

/-! # Vanishing cutoff errors in the actual radial cylinder

A shrinking genuine tube has ordinary volume bounded by a constant
times the square of its radius. The given L² mass of a function on
the cylinder tends to zero on these tubes, since their limiting axis
is null. Cauchy--Schwarz therefore makes its pairing with the
inverse-radius cutoff derivative vanish. -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Function Metric MeasureTheory
open scoped Topology ContDiff ENNReal BigOperators
open TruthMines.Core.Analysis.EllipticRegularity
open TruthMines.Results.KerrDeSitterUniqueness.MoserLocal
namespace TruthMines.Results.KerrDeSitterUniqueness.RadialLift

def radialAxisThinPart (r a b:ℝ)(n:ℕ):Set E₃:=
  radialOpenCylinder r a b∩radialThinCylinder (3*radialAxisScale n) a b

private theorem radialAxisThinPart_measurable (r a b:ℝ)(n:ℕ):
    MeasurableSet (radialAxisThinPart r a b n):=
  (radialOpenCylinder_open r a b).measurableSet.inter (radialThinCylinder_measurable _ _ _)

private theorem radialAxisThinPart_volume_ne_top (r a b:ℝ)(n:ℕ):
    volume (radialAxisThinPart r a b n)≠⊤:=
  ne_top_of_le_ne_top (radialThinCylinder_measure_ne_top _ _ _) (measure_mono inter_subset_right)

private theorem radialAxisThinPart_volume_le (r a b:ℝ)(hab:a≤b)(n:ℕ):
    volume.real (radialAxisThinPart r a b n)≤Real.pi*(3*radialAxisScale n)^2*(b-a):=by
  exact (measureReal_mono inter_subset_right (radialThinCylinder_measure_ne_top _ _ _)).trans
    (radialThinCylinder_volume (by positivity [radialAxisScale_pos n]) hab).le

private theorem radialAxisThinPart_eventually_notMem (r a b:ℝ){z:E₃}(hz:radialProj z≠0):
    ∀ᶠ n in atTop,z∉radialAxisThinPart r a b n:=by
  have H:=radialAxisScale_tendsto.eventually (Iio_mem_nhds
    (show (0:ℝ)<‖radialProj z‖/3 by positivity [norm_pos_iff.mpr hz]))
  filter_upwards [H] with n hn
  intro h
  have hk:‖radialProj z‖∈Ico 0 (3*radialAxisScale n)∧z 2∈Icc a b:=h.2
  linarith [hk.1.2]

/-- Dominated convergence with the true radial cutoff on any ordinary
integrable cylinder function. -/
theorem radialAxisCutoff_integral_tendsto (r a b:ℝ){f:E₃→ℝ}
    (hf:IntegrableOn f (radialOpenCylinder r a b)):
    Tendsto (fun n=>∫z in radialOpenCylinder r a b,radialAxisCutoff (radialAxisScale n) z*f z)
      atTop (𝓝 (∫z in radialOpenCylinder r a b,f z)):=by
  let μ:=volume.restrict (radialOpenCylinder r a b)
  apply tendsto_integral_of_dominated_convergence (fun z=>‖f z‖)
  · intro n
    exact (radialAxisCutoff_smooth _).continuous.aestronglyMeasurable.mul hf.aestronglyMeasurable
  · exact hf.norm
  · intro n
    filter_upwards with z
    rw [norm_mul,Real.norm_eq_abs,abs_of_nonneg (radialAxisCutoff_bounds _ _).1]
    exact mul_le_of_le_one_left (norm_nonneg _) (radialAxisCutoff_bounds _ _).2
  · filter_upwards [ae_restrict_of_ae radialProj_ae_ne_zero] with z hz
    simpa only [one_mul] using (radialAxisCutoff_tendsto hz).mul
      (tendsto_const_nhds : Tendsto (fun _ : ℕ=>f z) atTop (𝓝 (f z)))

private theorem radialAxisThinPart_sq_tendsto (r a b:ℝ){f:E₃→ℝ}
    (hf:IntegrableOn (fun z=>(f z)^2) (radialOpenCylinder r a b)):
    Tendsto (fun n=>∫z in radialAxisThinPart r a b n,(f z)^2) atTop (𝓝 0):=by
  let μ:=volume.restrict (radialOpenCylinder r a b)
  let K:=radialAxisThinPart r a b
  have E(n:ℕ):(∫z in K n,(f z)^2)=
      ∫z,(K n).indicator (fun z=>(f z)^2) z ∂μ:=by
    rw [integral_indicator (radialAxisThinPart_measurable _ _ _ _)]
    change _=∫z,(f z)^2 ∂(volume.restrict (radialOpenCylinder r a b)).restrict (K n)
    rw [Measure.restrict_restrict (radialAxisThinPart_measurable _ _ _ _),
      inter_eq_left.mpr (show K n⊆radialOpenCylinder r a b from inter_subset_left)]
  change Tendsto (fun n=>∫z in K n,(f z)^2) atTop (𝓝 0)
  simp_rw [E]
  rw [show (0:ℝ)=∫ _z:E₃,(0:ℝ) ∂μ by simp]
  apply tendsto_integral_of_dominated_convergence (fun z=>(f z)^2)
  · intro n
    exact hf.aestronglyMeasurable.indicator (radialAxisThinPart_measurable _ _ _ _)
  · exact hf
  · intro n
    filter_upwards with z
    by_cases hz:z∈K n
    · rw [indicator_of_mem hz,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    · rw [indicator_of_notMem hz,norm_zero]
      exact sq_nonneg _
  · filter_upwards [ae_restrict_of_ae radialProj_ae_ne_zero] with z hz
    apply tendsto_const_nhds.congr'
    filter_upwards [radialAxisThinPart_eventually_notMem r a b hz] with n hn
    symm
    exact indicator_of_notMem hn _

/-- The inverse-radius scaled L¹ mass on the actual shrinking tube
vanishes from a true L² moment. -/
theorem radialAxisThinPart_scaled_abs_tendsto (r a b:ℝ)(hab:a≤b){f:E₃→ℝ}
    (hf:MemLp f 2 (volume.restrict (radialOpenCylinder r a b))):
    Tendsto (fun n=>(∫z in radialAxisThinPart r a b n,|f z|)/radialAxisScale n)
      atTop (𝓝 0):=by
  let Z:=radialOpenCylinder r a b
  let : IsFiniteMeasure (volume.restrict Z):=isFiniteMeasure_restrict.mpr (radialOpenCylinder_measure_ne_top _ _ _)
  have hfI:IntegrableOn f Z:=hf.integrable (by norm_num)
  have hf2:IntegrableOn (fun z=>(f z)^2) Z:=hf.integrable_sq
  let K:=radialAxisThinPart r a b
  let A:=fun n=>∫z in K n,|f z|
  let B:=fun n=>∫z in K n,(f z)^2
  have hA(n:ℕ):0≤A n:=integral_nonneg fun _=>abs_nonneg _
  have hB(n:ℕ):0≤B n:=integral_nonneg fun _=>sq_nonneg _
  have hsq(n:ℕ):(A n/radialAxisScale n)^2≤9*Real.pi*(b-a)*B n:=by
    let ν:=volume.restrict (K n)
    let :IsFiniteMeasure ν:=isFiniteMeasure_restrict.mpr (radialAxisThinPart_volume_ne_top _ _ _ _)
    have hsub:K n⊆Z:=inter_subset_left
    have hi:Integrable (fun z=>|f z|) ν:=(hfI.mono_set hsub).abs
    have hi2':Integrable (fun z=>(f z)^2) ν:=hf2.mono_set hsub
    have hi2:Integrable (fun z=>(|f z|)^2) ν:=by
      simpa only [sq_abs] using hi2'
    have H:=sq_integral_le_mass_mul_integral_sq ν (fun z=>|f z|) hi hi2
    simp only [ν,sq_abs,measureReal_restrict_apply_univ] at H
    have hC:A n^2≤volume.real (K n)*B n:=H
    have hV:=radialAxisThinPart_volume_le r a b hab n
    have hp:=radialAxisScale_pos n
    calc
      _=A n^2/(radialAxisScale n)^2:=by ring
      _≤(volume.real (K n)*B n)/(radialAxisScale n)^2:=
        div_le_div_of_nonneg_right hC (sq_nonneg _)
      _≤(Real.pi*(3*radialAxisScale n)^2*(b-a)*B n)/(radialAxisScale n)^2:=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hV (hB n)) (sq_nonneg _)
      _=_:=by field_simp [hp.ne'];ring
  have hlim:Tendsto B atTop (𝓝 0):=radialAxisThinPart_sq_tendsto r a b hf2
  have hLim:Tendsto (fun n=>Real.sqrt (9*Real.pi*(b-a)*B n)) atTop (𝓝 0):=by
    simpa [Function.comp_def] using Real.continuous_sqrt.continuousAt.tendsto.comp (hlim.const_mul (9*Real.pi*(b-a)))
  exact squeeze_zero (fun n=>div_nonneg (hA n) (radialAxisScale_pos n).le)
    (fun n=>by
      rw [←Real.sqrt_sq (div_nonneg (hA n) (radialAxisScale_pos n).le)]
      exact Real.sqrt_le_sqrt (hsq n)) hLim

/-- Vanishing paired cutoff error with any actual L² cylinder
function. This is the term needed in weak testing across the axis. -/
theorem radialAxisCutoff_error_tendsto (r a b:ℝ)(hab:a≤b){f:E₃→ℝ}
    (hf:MemLp f 2 (volume.restrict (radialOpenCylinder r a b)))(i:Fin 3):
    Tendsto (fun n=>∫z in radialOpenCylinder r a b,
      f z*partialDeriv i (radialAxisCutoff (radialAxisScale n)) z) atTop (𝓝 0):=by
  let Z:=radialOpenCylinder r a b
  let μ:=volume.restrict Z
  let :IsFiniteMeasure μ:=isFiniteMeasure_restrict.mpr (radialOpenCylinder_measure_ne_top _ _ _)
  have hfI:IntegrableOn f Z:=hf.integrable (by norm_num)
  obtain ⟨C,hC,hCbound⟩:=exists_radialAxisCutoff_partial_bound
  let K:=radialAxisThinPart r a b
  let k:=fun n=>partialDeriv i (radialAxisCutoff (radialAxisScale n))
  have hZ:MeasurableSet Z:=(radialOpenCylinder_open r a b).measurableSet
  have hI(n:ℕ):IntegrableOn (fun z=>f z*k n z) Z:=by
    have hm:AEStronglyMeasurable (k n) μ:=
      (((radialAxisCutoff_smooth _).of_le (by simp)).continuous_fderiv one_ne_zero
        |>.clm_apply continuous_const).aestronglyMeasurable
    refine (((hfI.norm.const_mul (C/radialAxisScale n))).mono'
      (hfI.aestronglyMeasurable.mul hm) (Eventually.of_forall fun z=>?_))
    rw [norm_mul,Real.norm_eq_abs]
    change ‖f z‖*|k n z|≤(C/radialAxisScale n)*‖f z‖
    rw [mul_comm (C/radialAxisScale n)]
    exact mul_le_mul_of_nonneg_left (hCbound _ (radialAxisScale_pos n) z i) (norm_nonneg _)
  have hlim:=radialAxisThinPart_scaled_abs_tendsto r a b hab hf
  have H(n:ℕ):‖∫z in Z,f z*k n z‖≤C*((∫z in K n,|f z|)/radialAxisScale n):=by
    have hK:MeasurableSet (K n):=radialAxisThinPart_measurable _ _ _ _
    have hsub:K n⊆Z:=inter_subset_left
    have he:(fun z=>‖f z*k n z‖)=ᵐ[μ](K n).indicator (fun z=>‖f z*k n z‖):=by
      filter_upwards [ae_restrict_mem hZ] with z hz
      by_cases hk:z∈K n
      · rw [indicator_of_mem hk]
      · have hrad:3*radialAxisScale n≤‖radialProj z‖:=by
          by_contra hn
          apply hk
          refine ⟨hz,?_⟩
          change ‖radialProj z‖∈Ico 0 (3*radialAxisScale n)∧z 2∈Icc a b
          exact ⟨⟨norm_nonneg _,lt_of_not_ge hn⟩,Ioo_subset_Icc_self hz.2⟩
        rw [indicator_of_notMem hk,show k n z=0 from radialAxisCutoff_partial_zero (radialAxisScale_pos n) hrad i,
          mul_zero,norm_zero]
    have E:(∫z in Z,‖f z*k n z‖)=(∫z in K n,‖f z*k n z‖):=by
      rw [integral_congr_ae he,integral_indicator hK]
      rw [show μ=volume.restrict Z by rfl,Measure.restrict_restrict hK,inter_eq_left.mpr hsub]
    have hle:(∫z in K n,‖f z*k n z‖)≤
        (C/radialAxisScale n)*(∫z in K n,|f z|):=by
      rw [←integral_const_mul]
      have hnorm : IntegrableOn (fun z=>‖f z*k n z‖) Z:=(hI n).norm
      have habs : IntegrableOn (fun z=>|f z|) Z:=hfI.abs
      apply setIntegral_mono_on (hnorm.mono_set hsub) ((habs.mono_set hsub).const_mul _) hK
      intro z hz
      rw [norm_mul,Real.norm_eq_abs,Real.norm_eq_abs,mul_comm (C/radialAxisScale n)]
      exact mul_le_mul_of_nonneg_left (hCbound _ (radialAxisScale_pos n) z i) (abs_nonneg _)
    calc
      _≤∫z in Z,‖f z*k n z‖:=norm_integral_le_integral_norm _
      _=∫z in K n,‖f z*k n z‖:=E
      _≤_:=hle.trans (by ring_nf;exact le_rfl)
  have hCzero:Tendsto (fun n=>C*((∫z in K n,|f z|)/radialAxisScale n)) atTop (𝓝 0):=by
    simpa using hlim.const_mul C
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  exact squeeze_zero (fun _=>norm_nonneg _) H hCzero

end TruthMines.Results.KerrDeSitterUniqueness.RadialLift
