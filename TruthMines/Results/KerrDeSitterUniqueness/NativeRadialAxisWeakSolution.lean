/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeRadialAxisCutoffError
public import TruthMines.Core.Analysis.EllipticRegularity.Frequency.ConductivityRellich
import TruthMines.Core.Analysis.EllipticRegularity.Caccioppoli
import TruthMines.Core.Analysis.HolderSpaces.CompactExtension
import Mathlib.Tactic

/-! # Weak axis removal on a genuine radial cylinder

For the actual smooth fields away from the null axis, finite value
and gradient square moments suffice to pass classical integration by
parts through the radial cutoffs. The same argument with the bounded
conductivity flux and an integrable source gives the ordinary weak
conductivity equation, with the native weak H¹ gradient. The conclusion
is only weak: no regularity at the radial origin is asserted. -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Function Metric MeasureTheory
open scoped Topology ContDiff ENNReal BigOperators
open TruthMines.Core.Analysis.EllipticRegularity
open TruthMines.Core.Analysis.EllipticRegularity.Frequency
open TruthMines.Core.Analysis.HolderSpaces
namespace TruthMines.Results.KerrDeSitterUniqueness.RadialLift

def radialOpenCylinderOffAxis (r a b:ℝ):Set E₃:=
  radialOpenCylinder r a b∩{z|radialProj z≠0}

theorem radialOpenCylinderOffAxis_open (r a b:ℝ):IsOpen (radialOpenCylinderOffAxis r a b):=
  (radialOpenCylinder_open r a b).inter
    ((isClosed_singleton (X:=E₂) (x:=0)).isOpen_compl.preimage radialProj.continuous)

theorem radialOpenCylinder_restrict_off_axis (r a b:ℝ):
    (volume:Measure E₃).restrict (radialOpenCylinder r a b)=
      volume.restrict (radialOpenCylinderOffAxis r a b):=by
  apply Measure.restrict_congr_set
  filter_upwards [radialProj_ae_ne_zero] with z hz
  simp [radialOpenCylinderOffAxis,hz]

private theorem radialAxis_local_IBP {V Z:Set E₃}(hV:IsOpen V)(hsub:V⊆Z)
    {v ψ:E₃→ℝ}(hv:ContDiffOn ℝ ∞ v V)(hψ:IsSmoothTestOn V ψ)(i:Fin 3):
    IntegrableOn (fun z=>v z*partialDeriv i ψ z) Z∧
      IntegrableOn (fun z=>partialDeriv i v z*ψ z) Z∧
      (∫z in Z,v z*partialDeriv i ψ z)= -(∫z in Z,partialDeriv i v z*ψ z):=by
  obtain ⟨Q,hQ,_,hE⟩:=exists_compact_smooth_extension hψ.2.1 hV hψ.2.2
    (fun z hz=>hv.contDiffAt (hV.mem_nhds hz))
  have E0:(fun z=>v z*partialDeriv i ψ z)=fun z=>Q z*partialDeriv i ψ z:=by
    funext z
    by_cases hz:z∈tsupport ψ
    · rw [(hE z hz).eq_of_nhds]
    · have hd:partialDeriv i ψ z=0:=image_eq_zero_of_notMem_tsupport
        (fun h=>hz (IsSmoothTestOn.tsupport_partialDeriv_subset_tsupport ψ i h))
      rw [hd,mul_zero,mul_zero]
  have E1:(fun z=>partialDeriv i v z*ψ z)=fun z=>partialDeriv i Q z*ψ z:=by
    funext z
    by_cases hz:z∈tsupport ψ
    · rw [show partialDeriv i Q z=partialDeriv i v z from by
        unfold partialDeriv;rw [(hE z hz).fderiv_eq]]
    · rw [image_eq_zero_of_notMem_tsupport hz,mul_zero,mul_zero]
  rw [E0,E1]
  have hψZ:=hψ.mono hsub
  have H:=HasWeakPartialDerivOn.of_contDiff (U:=Z) (hQ.of_le (by simp)) i
  exact ⟨((hψZ.partialDeriv_test i).mul_left_of_contDiff hQ).integrable.integrableOn,
    (hψZ.mul_left_of_contDiff (partialDeriv_smooth hQ i)).integrable.integrableOn,
    H.2.2 ψ hψZ⟩

private theorem radialAxis_test_mul_lp {Z:Set E₃}{f φ:E₃→ℝ}
    (hf:MemLp f 2 (volume.restrict Z))(hφ:IsSmoothTestOn Z φ):
    MemLp (fun z=>f z*φ z) 2 (volume.restrict Z):=by
  obtain ⟨C,hC,hbd⟩:=hφ.exists_bound
  simpa only [mul_comm] using memLp_mul_of_bounded hC hφ.continuous.aestronglyMeasurable hbd hf

/-- Pairing an actual L² cylinder function with the derivative of a
cutoff test converges to its pairing with the derivative of the original
test. This is the tested product rule, not an assumed weak derivative. -/
theorem radialAxisCutoff_partial_pairing_tendsto (r a b:ℝ)(hab:a≤b)
    {f φ:E₃→ℝ}(hf:MemLp f 2 (volume.restrict (radialOpenCylinder r a b)))
    (hφ:IsSmoothTestOn (radialOpenCylinder r a b) φ)(i:Fin 3):
    Tendsto (fun n=>∫z in radialOpenCylinder r a b,
      f z*partialDeriv i (fun w=>radialAxisCutoff (radialAxisScale n) w*φ w) z)
      atTop (𝓝 (∫z in radialOpenCylinder r a b,f z*partialDeriv i φ z)):=by
  let Z:=radialOpenCylinder r a b
  let μ:=volume.restrict Z
  let :IsFiniteMeasure μ:=isFiniteMeasure_restrict.mpr (radialOpenCylinder_measure_ne_top _ _ _)
  let v:=fun z=>f z*φ z
  let w:=fun z=>f z*partialDeriv i φ z
  have hv:MemLp v 2 μ:=radialAxis_test_mul_lp hf hφ
  have hw:MemLp w 2 μ:=radialAxis_test_mul_lp hf (hφ.partialDeriv_test i)
  have hErr:=radialAxisCutoff_error_tendsto r a b hab hv i
  have hMain:=radialAxisCutoff_integral_tendsto r a b (hw.integrable (by norm_num))
  have hLim:=hErr.add hMain
  obtain ⟨C,hC,hCb⟩:=exists_radialAxisCutoff_partial_bound
  have E(n:ℕ):(∫z in Z,f z*partialDeriv i (fun w=>radialAxisCutoff (radialAxisScale n) w*φ w) z)=
      (∫z in Z,v z*partialDeriv i (radialAxisCutoff (radialAxisScale n)) z)+
        ∫z in Z,radialAxisCutoff (radialAxisScale n) z*w z:=by
    let χ:=radialAxisCutoff (radialAxisScale n)
    have hs:=radialAxisCutoff_smooth (radialAxisScale n)
    have hp:=radialAxisScale_pos n
    have hm:AEStronglyMeasurable (partialDeriv i χ) μ:=
      (partialDeriv_smooth hs i).continuous.aestronglyMeasurable
    have hI:IntegrableOn (fun z=>v z*partialDeriv i χ z) Z:=by
      change Integrable (fun z=>v z*partialDeriv i χ z) μ
      simpa only [mul_comm] using
        (memLp_mul_of_bounded (div_nonneg hC hp.le) hm (hCb _ hp · i) hv).integrable (by norm_num)
    have hJ:IntegrableOn (fun z=>χ z*w z) Z:=
      (memLp_mul_of_bounded zero_le_one hs.continuous.aestronglyMeasurable (fun z=>by
        rw [abs_of_nonneg (radialAxisCutoff_bounds _ _).1];exact (radialAxisCutoff_bounds _ _).2) hw).integrable (by norm_num)
    rw [←integral_add hI hJ]
    apply integral_congr_ae
    filter_upwards with z
    rw [partialDeriv_mul (hs.differentiable (by simp) z) (hφ.1.differentiable (by simp) z)]
    dsimp [v,w,χ]
    ring
  change Tendsto (fun n=>∫z in Z,f z*partialDeriv i (fun w=>radialAxisCutoff (radialAxisScale n) w*φ w) z)
    atTop (𝓝 (∫z in Z,w z))
  simp_rw [E]
  simpa only [zero_add] using hLim

private theorem radialAxis_memLp_data (r a b:ℝ){u:E₃→ℝ}
    (hu:ContDiffOn ℝ ∞ u (radialOpenCylinderOffAxis r a b))
    (hu0:IntegrableOn (fun z=>(u z)^2) (radialOpenCylinder r a b))
    (hgrad:IntegrableOn (gradSq u) (radialOpenCylinder r a b)):
    MemLp u 2 (volume.restrict (radialOpenCylinder r a b))∧
      ∀i:Fin 3,MemLp (partialDeriv i u) 2 (volume.restrict (radialOpenCylinder r a b)):=by
  let Z:=radialOpenCylinder r a b
  let V:=radialOpenCylinderOffAxis r a b
  have hV:=radialOpenCylinderOffAxis_open r a b
  have hμ:volume.restrict Z=volume.restrict V:=radialOpenCylinder_restrict_off_axis r a b
  have hm:AEStronglyMeasurable u (volume.restrict Z):=by
    rw [hμ]
    exact hu.continuousOn.aestronglyMeasurable hV.measurableSet
  refine ⟨(memLp_two_iff_integrable_sq hm).2 hu0,fun i=>?_⟩
  have hD:ContinuousOn (partialDeriv i u) V:=by
    intro z hz
    have hs:=hu.contDiffAt (hV.mem_nhds hz)
    exact (((hs.fderiv_right (m:=∞) (by simp)).clm_apply contDiffAt_const).continuousAt).continuousWithinAt
  have hdm:AEStronglyMeasurable (partialDeriv i u) (volume.restrict Z):=by
    rw [hμ]
    exact hD.aestronglyMeasurable hV.measurableSet
  have hD2:AEStronglyMeasurable (fun z=>(partialDeriv i u z)^2) (volume.restrict Z):=by
    rw [hμ]
    exact (hD.pow 2).aestronglyMeasurable hV.measurableSet
  apply (memLp_two_iff_integrable_sq hdm).2
  apply hgrad.mono' hD2
  filter_upwards with z
  rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
  unfold gradSq
  exact Finset.single_le_sum (fun j _=>sq_nonneg (partialDeriv j u z)) (Finset.mem_univ i)

/-- Actual finite off-axis classical energy implies a genuine weak
H¹ gradient on the full cylinder, including the null radial axis. -/
theorem radialOpenCylinder_axis_H1 (r a b:ℝ)(hab:a≤b){u:E₃→ℝ}
    (hu:ContDiffOn ℝ ∞ u (radialOpenCylinderOffAxis r a b))
    (hu0:IntegrableOn (fun z=>(u z)^2) (radialOpenCylinder r a b))
    (hgrad:IntegrableOn (gradSq u) (radialOpenCylinder r a b)):
    HasH1GradOn (radialOpenCylinder r a b) u (fun i=>partialDeriv i u):=by
  let Z:=radialOpenCylinder r a b
  let V:=radialOpenCylinderOffAxis r a b
  let :IsFiniteMeasure (volume.restrict Z):=isFiniteMeasure_restrict.mpr (radialOpenCylinder_measure_ne_top _ _ _)
  obtain ⟨huLp,hduLp⟩:=radialAxis_memLp_data r a b hu hu0 hgrad
  have hV:=radialOpenCylinderOffAxis_open r a b
  refine ⟨huLp,fun i=>⟨hduLp i,locallyIntegrableOn_of_memLp (by norm_num) huLp,
    locallyIntegrableOn_of_memLp (by norm_num) (hduLp i),fun φ hφ=>?_⟩⟩
  let ψ:=fun n z=>radialAxisCutoff (radialAxisScale n) z*φ z
  have ht(n:ℕ):IsSmoothTestOn V (ψ n):=radialAxisCutoff_test hφ (radialAxisScale_pos n)
  have hI(n:ℕ): (∫z in Z,u z*partialDeriv i (ψ n) z)=
      -(∫z in Z,partialDeriv i u z*ψ n z):=
    (radialAxis_local_IBP hV (show V⊆Z from inter_subset_left) hu (ht n) i).2.2
  have hL:=radialAxisCutoff_partial_pairing_tendsto r a b hab huLp hφ i
  have hR:=radialAxisCutoff_integral_tendsto r a b
    ((radialAxis_test_mul_lp (hduLp i) hφ).integrable (by norm_num))
  have E(n:ℕ):(∫z in Z,partialDeriv i u z*ψ n z)=
      ∫z in Z,radialAxisCutoff (radialAxisScale n) z*(partialDeriv i u z*φ z):=by
    apply integral_congr_ae
    filter_upwards with z
    dsimp [ψ]
    ring
  have hR' : Tendsto (fun n=>-(∫z in Z,partialDeriv i u z*ψ n z))
      atTop (𝓝 (-(∫z in Z,partialDeriv i u z*φ z))) := by
    simp_rw [E]
    exact hR.neg
  exact tendsto_nhds_unique hL (hR'.congr' (Eventually.of_forall fun n=>(hI n).symm))

/-- Weak removal of the null radial axis for the actual conductivity
equation. The sign convention is that the classical conductivity
divergence is minus the weak forcing. The H¹ and weak equation
conclusions use the existing native predicates, with actual tested
integrability on both sides. -/
theorem radialOpenCylinder_axis_weak_solution
    {r a b M:ℝ}(_hr:0<r)(hab:a<b)(hM:0≤M)
    (u coeff F:E₃→ℝ)
    (hu:ContDiffOn ℝ ∞ u (radialOpenCylinderOffAxis r a b))
    (ha:ContDiffOn ℝ ∞ coeff (radialOpenCylinderOffAxis r a b))
    (hcoeff:∀z∈radialOpenCylinderOffAxis r a b,|coeff z|≤M)
    (hu0:IntegrableOn (fun z=>(u z)^2) (radialOpenCylinder r a b))
    (hgrad:IntegrableOn (gradSq u) (radialOpenCylinder r a b))
    (hF:IntegrableOn F (radialOpenCylinder r a b))
    (hPDE:∀z∈radialOpenCylinderOffAxis r a b,conductivityDiv coeff u z= -F z):
    HasH1GradOn (radialOpenCylinder r a b) u (fun i=>partialDeriv i u)∧
      (scalarConductivityOperator coeff).IsWeakSolutionWithGradOn
        (radialOpenCylinder r a b) F u (fun i=>partialDeriv i u):=by
  let Z:=radialOpenCylinder r a b
  let V:=radialOpenCylinderOffAxis r a b
  let μ:=volume.restrict Z
  let :IsFiniteMeasure μ:=isFiniteMeasure_restrict.mpr (radialOpenCylinder_measure_ne_top _ _ _)
  have hV:=radialOpenCylinderOffAxis_open r a b
  have hZ:MeasurableSet Z:=(radialOpenCylinder_open r a b).measurableSet
  have hH1:=radialOpenCylinder_axis_H1 r a b hab.le hu hu0 hgrad
  have hm:AEStronglyMeasurable coeff μ:=by
    rw [show μ=volume.restrict Z by rfl,radialOpenCylinder_restrict_off_axis]
    exact ha.continuousOn.aestronglyMeasurable hV.measurableSet
  have hbd:∀ᵐ z∂μ,|coeff z|≤M:=by
    filter_upwards [ae_restrict_mem hZ,ae_restrict_of_ae radialProj_ae_ne_zero] with z hz hz0
    exact hcoeff z ⟨hz,hz0⟩
  let v:=fun i z=>coeff z*partialDeriv i u z
  have hvLp(i:Fin 3):MemLp (v i) 2 μ:=by
    have hLp:MemLp (partialDeriv i u) 2 μ:=(hH1.2 i).1
    refine (hLp.const_mul M).mono (hm.mul hLp.aestronglyMeasurable) (hbd.mono fun z hz=>?_ )
    simp only [v,Real.norm_eq_abs,abs_mul,abs_of_nonneg hM]
    exact mul_le_mul_of_nonneg_right hz (abs_nonneg _)
  have hv(i:Fin 3):ContDiffOn ℝ ∞ (v i) V:=ha.mul (fun z hz=>
    (((hu.contDiffAt (hV.mem_nhds hz)).fderiv_right (m:=∞) (by simp)).clm_apply contDiffAt_const).contDiffWithinAt)
  refine ⟨hH1,hH1,fun φ hφ=>?_⟩
  let ψ:=fun n z=>radialAxisCutoff (radialAxisScale n) z*φ z
  have ht(n:ℕ):IsSmoothTestOn V (ψ n):=radialAxisCutoff_test hφ (radialAxisScale_pos n)
  have hI(n:ℕ)(i:Fin 3):IntegrableOn (fun z=>v i z*partialDeriv i (ψ n) z) Z∧
      IntegrableOn (fun z=>partialDeriv i (v i) z*ψ n z) Z∧
      (∫z in Z,v i z*partialDeriv i (ψ n) z)= -(∫z in Z,partialDeriv i (v i) z*ψ n z):=
    radialAxis_local_IBP hV (show V⊆Z from inter_subset_left) (hv i) (ht n) i
  have hE(n:ℕ):(∑ i:Fin 3,∫z in Z,v i z*partialDeriv i (ψ n) z)=∫z in Z,F z*ψ n z:=by
    calc
      _ = ∑ i:Fin 3,-(∫z in Z,partialDeriv i (v i) z*ψ n z) := by
        apply Finset.sum_congr rfl
        intro i hi
        exact (hI n i).2.2
      _ = _ := by
        rw [Finset.sum_neg_distrib,←integral_finsetSum _ (fun i _=>(hI n i).2.1),←integral_neg]
        apply integral_congr_ae
        filter_upwards with z
        rw [←Finset.sum_mul]
        by_cases hz:z∈V
        · change -(conductivityDiv coeff u z*ψ n z)=_
          rw [hPDE z hz]
          ring
        · rw [(ht n).eq_zero_of_notMem hz,mul_zero,mul_zero,neg_zero]
  obtain ⟨C,hC,hCφ⟩:=hφ.exists_bound
  have hFφ:IntegrableOn (fun z=>F z*φ z) Z:=by
    refine (hF.norm.const_mul C).mono' (hF.aestronglyMeasurable.mul hφ.continuous.aestronglyMeasurable)
      (Eventually.of_forall fun z=>?_ )
    rw [norm_mul,Real.norm_eq_abs]
    change ‖F z‖*|φ z|≤C*‖F z‖
    rw [mul_comm C]
    exact mul_le_mul_of_nonneg_left (hCφ z) (norm_nonneg _)
  have hL:=tendsto_finsetSum (Finset.univ:Finset (Fin 3)) (fun i _=>
    radialAxisCutoff_partial_pairing_tendsto r a b hab.le (hvLp i) hφ i)
  have E(n:ℕ):(∫z in Z,F z*ψ n z)=∫z in Z,radialAxisCutoff (radialAxisScale n) z*(F z*φ z):=by
    apply integral_congr_ae
    filter_upwards with z
    dsimp [ψ]
    ring
  have hR:Tendsto (fun n=>∫z in Z,F z*ψ n z) atTop (𝓝 (∫z in Z,F z*φ z)):=by
    simp_rw [E]
    exact radialAxisCutoff_integral_tendsto r a b hFφ
  have hEq:(∑ i:Fin 3,∫z in Z,v i z*partialDeriv i φ z)=∫z in Z,F z*φ z:=
    tendsto_nhds_unique hL (hR.congr' (Eventually.of_forall fun n=>(hE n).symm))
  have hφI(i:Fin 3):IntegrableOn (fun z=>v i z*partialDeriv i φ z) Z:=
    (radialAxis_test_mul_lp (hvLp i) (hφ.partialDeriv_test i)).integrable (by norm_num)
  have Eint:(fun z=>(scalarConductivityOperator coeff).bilinearIntegrand u
      (fun i=>partialDeriv i u) φ (fun j=>partialDeriv j φ) z)=
      fun z=>∑ i:Fin 3,v i z*partialDeriv i φ z:=by
    funext z
    exact scalarConductivity_bilinearIntegrand coeff u φ z
  refine ⟨?_,hFφ,?_⟩
  · change Integrable (fun z=>(scalarConductivityOperator coeff).bilinearIntegrand u
      (fun i=>partialDeriv i u) φ (fun j=>partialDeriv j φ) z) μ
    rw [Eint]
    exact integrable_finsetSum _ fun i _=>hφI i
  · unfold DivergenceEllipticOp.bilinearFormOn
    change (∫z in Z,(scalarConductivityOperator coeff).bilinearIntegrand u
      (fun i=>partialDeriv i u) φ (fun j=>partialDeriv j φ) z)=_
    rw [Eint,integral_finsetSum _ (fun i _=>hφI i)]
    exact hEq

end TruthMines.Results.KerrDeSitterUniqueness.RadialLift
