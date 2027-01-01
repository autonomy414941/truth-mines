/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeRadialAxisCutoff4
public import TruthMines.Core.Analysis.EllipticRegularity.Frequency.ConductivityRellich
import TruthMines.Core.Analysis.EllipticRegularity.Caccioppoli
import TruthMines.Core.Analysis.HolderSpaces.CompactExtension
import Mathlib.Tactic

/-! # Weak removal of the four-dimensional radial axis

Actual finite classical off-axis energy and the classical Laplacian
equation pass through the radial cutoffs. All products are ordinary
integrals. The cubic radial volume makes the cutoff gradient small
in L², so the true Cauchy--Schwarz inequality removes its error.
No regularity at the axis is claimed.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Function Metric MeasureTheory
open scoped Topology ContDiff ENNReal BigOperators Laplacian
open TruthMines.Core.Analysis.EllipticRegularity
open TruthMines.Core.Analysis.EllipticRegularity.Frequency
open TruthMines.Core.Analysis.HolderSpaces
namespace TruthMines.Results.KerrDeSitterUniqueness.RadialLift

/-- The true positive-radius part of the open four-dimensional cylinder. -/
def radialOpenCylinder4OffAxis (r a b:ℝ):Set E₄ :=
  radialOpenCylinder4 r a b∩{z|radialProj4 z≠0}

theorem radialOpenCylinder4OffAxis_open (r a b:ℝ):IsOpen (radialOpenCylinder4OffAxis r a b):=
  (radialOpenCylinder4_open r a b).inter
    ((isClosed_singleton (X:=E₃) (x:=0)).isOpen_compl.preimage radialProj4.continuous)

theorem radialOpenCylinder4_restrict_off_axis (r a b:ℝ):
    (volume:Measure E₄).restrict (radialOpenCylinder4 r a b)=
      volume.restrict (radialOpenCylinder4OffAxis r a b):=by
  apply Measure.restrict_congr_set
  filter_upwards [radialProj4_ae_ne_zero] with z hz
  simp [radialOpenCylinder4OffAxis,hz]

/-- The actual cutoff has ordinary integral convergence against any
integrable function on the true cylinder. -/
theorem radialAxisCutoff4_integral_tendsto (r a b:ℝ){f:E₄→ℝ}
    (hf:IntegrableOn f (radialOpenCylinder4 r a b)):
    Tendsto (fun n=>∫z in radialOpenCylinder4 r a b,radialAxisCutoff4 (radialAxisScale4 n) z*f z)
      atTop (𝓝 (∫z in radialOpenCylinder4 r a b,f z)):=by
  let μ:=volume.restrict (radialOpenCylinder4 r a b)
  apply tendsto_integral_of_dominated_convergence (fun z=>‖f z‖)
  · intro n
    exact (radialAxisCutoff4_smooth _).continuous.aestronglyMeasurable.mul hf.aestronglyMeasurable
  · exact hf.norm
  · intro n
    filter_upwards with z
    rw [norm_mul,Real.norm_eq_abs,abs_of_nonneg (radialAxisCutoff4_bounds _ _).1]
    exact mul_le_of_le_one_left (norm_nonneg _) (radialAxisCutoff4_bounds _ _).2
  · filter_upwards [ae_restrict_of_ae radialProj4_ae_ne_zero] with z hz
    simpa only [one_mul] using (radialAxisCutoff4_tendsto hz).mul
      (tendsto_const_nhds : Tendsto (fun _ : ℕ=>f z) atTop (𝓝 (f z)))

/-- True vanishing derivative pairing with every L² cylinder function. -/
theorem radialAxisCutoff4_error_tendsto (r a b:ℝ)(hab:a≤b){f:E₄→ℝ}
    (hf:MemLp f 2 (volume.restrict (radialOpenCylinder4 r a b)))(i:Fin 4):
    Tendsto (fun n=>∫z in radialOpenCylinder4 r a b,
      f z*partialDeriv i (radialAxisCutoff4 (radialAxisScale4 n)) z) atTop (𝓝 0):=by
  let Z:=radialOpenCylinder4 r a b
  let d:=fun n=>partialDeriv i (radialAxisCutoff4 (radialAxisScale4 n))
  obtain ⟨D,hD,HD⟩:=radialAxisCutoff4_energy_bound r a b hab
  have hI(n:ℕ):MemLp (d n) 2 (volume.restrict Z):=
    (memLp_two_iff_integrable_sq
      (partialDeriv_smooth (radialAxisCutoff4_smooth _) i).continuous.aestronglyMeasurable).2
        (HD (radialAxisScale4 n) (radialAxisScale4_pos n) i).1
  have H(n:ℕ):‖∫z in Z,f z*d n z‖≤
      Real.sqrt (∫z in Z,f z^2)*Real.sqrt (D*radialAxisScale4 n):=by
    calc
      _≤∫z in Z,|f z*d n z|:=by
        simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (μ:=volume.restrict Z) (fun z=>f z*d n z)
      _≤Real.sqrt (∫z in Z,f z^2)*Real.sqrt (∫z in Z,(d n z)^2):=DivergenceEllipticOp.integral_abs_mul_le_sqrt hf (hI n)
      _≤_:=mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (HD (radialAxisScale4 n) (radialAxisScale4_pos n) i).2)
        (Real.sqrt_nonneg _)
  have hLim:Tendsto (fun n=>Real.sqrt (∫z in Z,f z^2)*Real.sqrt (D*radialAxisScale4 n)) atTop (𝓝 0):=by
    have E:=Real.continuous_sqrt.continuousAt.tendsto.comp (radialAxisScale4_tendsto.const_mul D)
    simpa [Function.comp_def] using E.const_mul (Real.sqrt (∫z in Z,f z^2))
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  exact squeeze_zero (fun _=>norm_nonneg _) H hLim

private theorem radialAxis4_local_IBP {V Z:Set E₄}(hV:IsOpen V)(hsub:V⊆Z)
    {v ψ:E₄→ℝ}(hv:ContDiffOn ℝ ∞ v V)(hψ:IsSmoothTestOn V ψ)(i:Fin 4):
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

private theorem radialAxis4_test_mul_lp {Z:Set E₄}{f φ:E₄→ℝ}
    (hf:MemLp f 2 (volume.restrict Z))(hφ:IsSmoothTestOn Z φ):
    MemLp (fun z=>f z*φ z) 2 (volume.restrict Z):=by
  obtain ⟨C,hC,hbd⟩:=hφ.exists_bound
  simpa only [mul_comm] using memLp_mul_of_bounded hC hφ.continuous.aestronglyMeasurable hbd hf

/-- Pairing an actual L² cylinder function with the derivative of a
cutoff test converges to its pairing with the derivative of the original
test. This is the tested product rule, not an assumed weak derivative. -/
theorem radialAxisCutoff4_partial_pairing_tendsto (r a b:ℝ)(hab:a≤b)
    {f φ:E₄→ℝ}(hf:MemLp f 2 (volume.restrict (radialOpenCylinder4 r a b)))
    (hφ:IsSmoothTestOn (radialOpenCylinder4 r a b) φ)(i:Fin 4):
    Tendsto (fun n=>∫z in radialOpenCylinder4 r a b,
      f z*partialDeriv i (fun w=>radialAxisCutoff4 (radialAxisScale4 n) w*φ w) z)
      atTop (𝓝 (∫z in radialOpenCylinder4 r a b,f z*partialDeriv i φ z)):=by
  let Z:=radialOpenCylinder4 r a b
  let μ:=volume.restrict Z
  let :IsFiniteMeasure μ:=isFiniteMeasure_restrict.mpr (radialOpenCylinder4_measure_ne_top _ _ _)
  let v:=fun z=>f z*φ z
  let w:=fun z=>f z*partialDeriv i φ z
  have hv:MemLp v 2 μ:=radialAxis4_test_mul_lp hf hφ
  have hw:MemLp w 2 μ:=radialAxis4_test_mul_lp hf (hφ.partialDeriv_test i)
  have hErr:=radialAxisCutoff4_error_tendsto r a b hab hv i
  have hMain:=radialAxisCutoff4_integral_tendsto r a b (hw.integrable (by norm_num))
  have hLim:=hErr.add hMain
  obtain ⟨C,hC,hCb⟩:=exists_radialAxisCutoff4_partial_bound
  have E(n:ℕ):(∫z in Z,f z*partialDeriv i (fun w=>radialAxisCutoff4 (radialAxisScale4 n) w*φ w) z)=
      (∫z in Z,v z*partialDeriv i (radialAxisCutoff4 (radialAxisScale4 n)) z)+
        ∫z in Z,radialAxisCutoff4 (radialAxisScale4 n) z*w z:=by
    let χ:=radialAxisCutoff4 (radialAxisScale4 n)
    have hs:=radialAxisCutoff4_smooth (radialAxisScale4 n)
    have hp:=radialAxisScale4_pos n
    have hm:AEStronglyMeasurable (partialDeriv i χ) μ:=
      (partialDeriv_smooth hs i).continuous.aestronglyMeasurable
    have hI:IntegrableOn (fun z=>v z*partialDeriv i χ z) Z:=by
      change Integrable (fun z=>v z*partialDeriv i χ z) μ
      simpa only [mul_comm] using
        (memLp_mul_of_bounded (div_nonneg hC hp.le) hm (hCb _ hp · i) hv).integrable (by norm_num)
    have hJ:IntegrableOn (fun z=>χ z*w z) Z:=
      (memLp_mul_of_bounded zero_le_one hs.continuous.aestronglyMeasurable (fun z=>by
        rw [abs_of_nonneg (radialAxisCutoff4_bounds _ _).1];exact (radialAxisCutoff4_bounds _ _).2) hw).integrable (by norm_num)
    rw [←integral_add hI hJ]
    apply integral_congr_ae
    filter_upwards with z
    rw [partialDeriv_mul (hs.differentiable (by simp) z) (hφ.1.differentiable (by simp) z)]
    dsimp [v,w,χ]
    ring
  change Tendsto (fun n=>∫z in Z,f z*partialDeriv i (fun w=>radialAxisCutoff4 (radialAxisScale4 n) w*φ w) z)
    atTop (𝓝 (∫z in Z,w z))
  simp_rw [E]
  simpa only [zero_add] using hLim

private theorem radialAxis4_memLp_data (r a b:ℝ){u:E₄→ℝ}
    (hu:ContDiffOn ℝ ∞ u (radialOpenCylinder4OffAxis r a b))
    (hu0:IntegrableOn (fun z=>(u z)^2) (radialOpenCylinder4 r a b))
    (hgrad:IntegrableOn (gradSq u) (radialOpenCylinder4 r a b)):
    MemLp u 2 (volume.restrict (radialOpenCylinder4 r a b))∧
      ∀i:Fin 4,MemLp (partialDeriv i u) 2 (volume.restrict (radialOpenCylinder4 r a b)):=by
  let Z:=radialOpenCylinder4 r a b
  let V:=radialOpenCylinder4OffAxis r a b
  have hV:=radialOpenCylinder4OffAxis_open r a b
  have hμ:volume.restrict Z=volume.restrict V:=radialOpenCylinder4_restrict_off_axis r a b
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
theorem radialOpenCylinder4_axis_H1 (r a b:ℝ)(hab:a≤b){u:E₄→ℝ}
    (hu:ContDiffOn ℝ ∞ u (radialOpenCylinder4OffAxis r a b))
    (hu0:IntegrableOn (fun z=>(u z)^2) (radialOpenCylinder4 r a b))
    (hgrad:IntegrableOn (gradSq u) (radialOpenCylinder4 r a b)):
    HasH1GradOn (radialOpenCylinder4 r a b) u (fun i=>partialDeriv i u):=by
  let Z:=radialOpenCylinder4 r a b
  let V:=radialOpenCylinder4OffAxis r a b
  let :IsFiniteMeasure (volume.restrict Z):=isFiniteMeasure_restrict.mpr (radialOpenCylinder4_measure_ne_top _ _ _)
  obtain ⟨huLp,hduLp⟩:=radialAxis4_memLp_data r a b hu hu0 hgrad
  have hV:=radialOpenCylinder4OffAxis_open r a b
  refine ⟨huLp,fun i=>⟨hduLp i,locallyIntegrableOn_of_memLp (by norm_num) huLp,
    locallyIntegrableOn_of_memLp (by norm_num) (hduLp i),fun φ hφ=>?_⟩⟩
  let ψ:=fun n z=>radialAxisCutoff4 (radialAxisScale4 n) z*φ z
  have ht(n:ℕ):IsSmoothTestOn V (ψ n):=radialAxisCutoff4_test hφ (radialAxisScale4_pos n)
  have hI(n:ℕ): (∫z in Z,u z*partialDeriv i (ψ n) z)=
      -(∫z in Z,partialDeriv i u z*ψ n z):=
    (radialAxis4_local_IBP hV (show V⊆Z from inter_subset_left) hu (ht n) i).2.2
  have hL:=radialAxisCutoff4_partial_pairing_tendsto r a b hab huLp hφ i
  have hR:=radialAxisCutoff4_integral_tendsto r a b
    ((radialAxis4_test_mul_lp (hduLp i) hφ).integrable (by norm_num))
  have E(n:ℕ):(∫z in Z,partialDeriv i u z*ψ n z)=
      ∫z in Z,radialAxisCutoff4 (radialAxisScale4 n) z*(partialDeriv i u z*φ z):=by
    apply integral_congr_ae
    filter_upwards with z
    dsimp [ψ]
    ring
  have hR' : Tendsto (fun n=>-(∫z in Z,partialDeriv i u z*ψ n z))
      atTop (𝓝 (-(∫z in Z,partialDeriv i u z*φ z))) := by
    simp_rw [E]
    exact hR.neg
  exact tendsto_nhds_unique hL (hR'.congr' (Eventually.of_forall fun n=>(hI n).symm))


private theorem radialAxis4_laplacian_partial_sum {u:E₄→ℝ}{z:E₄}(hu:ContDiffAt ℝ ∞ u z):
    Δ u z=∑i:Fin 4,partialDeriv i (partialDeriv i u) z:=by
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis
    u (EuclideanSpace.basisFun (Fin 4) ℝ)]
  have hd:DifferentiableAt ℝ (fderiv ℝ u) z:=
    (hu.fderiv_right (m:=∞) (by simp)).differentiableAt (by simp)
  apply Finset.sum_congr rfl
  intro i _
  rw [iteratedFDeriv_two_apply,EuclideanSpace.basisFun_apply]
  unfold partialDeriv
  rw [fderiv_clm_apply hd (differentiableAt_const (stdBasis i))]
  simp [ContinuousLinearMap.flip_apply]

/-- Weak removal of the null radial axis for the actual Laplacian.
The source is ordinary L¹ and the classical equation is assumed only
away from zero radius. The conclusion is the native H¹ weak equation
with the actual a.e. classical derivative, not axis regularity. -/
theorem radialOpenCylinder4_axis_weak_solution
    {r a b:ℝ}(_hr:0<r)(hab:a<b)
    (u F:E₄→ℝ)
    (hu:ContDiffOn ℝ ∞ u (radialOpenCylinder4OffAxis r a b))
    (hu0:IntegrableOn (fun z=>(u z)^2) (radialOpenCylinder4 r a b))
    (hgrad:IntegrableOn (gradSq u) (radialOpenCylinder4 r a b))
    (hF:IntegrableOn F (radialOpenCylinder4 r a b))
    (hPDE:∀z∈radialOpenCylinder4OffAxis r a b,Δ u z= -F z):
    HasH1GradOn (radialOpenCylinder4 r a b) u (fun i=>partialDeriv i u)∧
      (scalarConductivityOperator (fun _ : E₄=>1)).IsWeakSolutionWithGradOn
        (radialOpenCylinder4 r a b) F u (fun i=>partialDeriv i u):=by
  let Z:=radialOpenCylinder4 r a b
  let V:=radialOpenCylinder4OffAxis r a b
  let μ:=volume.restrict Z
  let :IsFiniteMeasure μ:=isFiniteMeasure_restrict.mpr (radialOpenCylinder4_measure_ne_top _ _ _)
  have hV:=radialOpenCylinder4OffAxis_open r a b
  have hH1:=radialOpenCylinder4_axis_H1 r a b hab.le hu hu0 hgrad
  have hv(i:Fin 4):ContDiffOn ℝ ∞ (partialDeriv i u) V:=
    (hu.fderiv_of_isOpen hV (m:=∞) (by simp)).clm_apply contDiffOn_const
  refine ⟨hH1,hH1,fun φ hφ=>?_⟩
  let ψ:=fun n z=>radialAxisCutoff4 (radialAxisScale4 n) z*φ z
  have ht(n:ℕ):IsSmoothTestOn V (ψ n):=radialAxisCutoff4_test hφ (radialAxisScale4_pos n)
  have hI(n:ℕ)(i:Fin 4):
      IntegrableOn (fun z=>partialDeriv i u z*partialDeriv i (ψ n) z) Z∧
      IntegrableOn (fun z=>partialDeriv i (partialDeriv i u) z*ψ n z) Z∧
      (∫z in Z,partialDeriv i u z*partialDeriv i (ψ n) z)=
        -(∫z in Z,partialDeriv i (partialDeriv i u) z*ψ n z):=
    radialAxis4_local_IBP hV (show V⊆Z from inter_subset_left) (hv i) (ht n) i
  have hE(n:ℕ):(∑ i:Fin 4,∫z in Z,partialDeriv i u z*partialDeriv i (ψ n) z)=∫z in Z,F z*ψ n z:=by
    calc
      _ = ∑ i:Fin 4,-(∫z in Z,partialDeriv i (partialDeriv i u) z*ψ n z) := by
        apply Finset.sum_congr rfl
        intro i hi
        exact (hI n i).2.2
      _ = _ := by
        rw [Finset.sum_neg_distrib,←integral_finsetSum _ (fun i _=>(hI n i).2.1),←integral_neg]
        apply integral_congr_ae
        filter_upwards with z
        rw [←Finset.sum_mul]
        by_cases hz:z∈V
        · rw [←radialAxis4_laplacian_partial_sum (hu.contDiffAt (hV.mem_nhds hz)),hPDE z hz]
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
  have hL:=tendsto_finsetSum (Finset.univ:Finset (Fin 4)) (fun i _=>
    radialAxisCutoff4_partial_pairing_tendsto r a b hab.le (hH1.2 i).1 hφ i)
  have E(n:ℕ):(∫z in Z,F z*ψ n z)=∫z in Z,radialAxisCutoff4 (radialAxisScale4 n) z*(F z*φ z):=by
    apply integral_congr_ae
    filter_upwards with z
    dsimp [ψ]
    ring
  have hR:Tendsto (fun n=>∫z in Z,F z*ψ n z) atTop (𝓝 (∫z in Z,F z*φ z)):=by
    simp_rw [E]
    exact radialAxisCutoff4_integral_tendsto r a b hFφ
  have hEq:(∑ i:Fin 4,∫z in Z,partialDeriv i u z*partialDeriv i φ z)=∫z in Z,F z*φ z:=
    tendsto_nhds_unique hL (hR.congr' (Eventually.of_forall fun n=>(hE n).symm))
  have hφI(i:Fin 4):IntegrableOn (fun z=>partialDeriv i u z*partialDeriv i φ z) Z:=
    (radialAxis4_test_mul_lp (hH1.2 i).1 (hφ.partialDeriv_test i)).integrable (by norm_num)
  have Eint:(fun z=>(scalarConductivityOperator (fun _ : E₄=>1)).bilinearIntegrand u
      (fun i=>partialDeriv i u) φ (fun j=>partialDeriv j φ) z)=
      fun z=>∑ i:Fin 4,partialDeriv i u z*partialDeriv i φ z:=by
    funext z
    rw [scalarConductivity_bilinearIntegrand]
    simp
  refine ⟨?_,hFφ,?_⟩
  · change Integrable (fun z=>(scalarConductivityOperator (fun _ : E₄=>1)).bilinearIntegrand u
      (fun i=>partialDeriv i u) φ (fun j=>partialDeriv j φ) z) μ
    rw [Eint]
    exact integrable_finsetSum _ fun i _=>hφI i
  · unfold DivergenceEllipticOp.bilinearFormOn
    change (∫z in Z,(scalarConductivityOperator (fun _ : E₄=>1)).bilinearIntegrand u
      (fun i=>partialDeriv i u) φ (fun j=>partialDeriv j φ) z)=_
    rw [Eint,integral_finsetSum _ (fun i _=>hφI i)]
    exact hEq

end TruthMines.Results.KerrDeSitterUniqueness.RadialLift
end
