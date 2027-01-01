/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.Analysis.HolderSpaces.AffineAverage
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Integral.PeakFunction
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! # Compact polynomial approximate identities

On a fixed Euclidean ball the kernel is the literal polynomial
`(1 - ‖x‖²/R²)^(n+1)`, and outside it is zero. Its normalized measures
concentrate at the origin. Averaging translations preserves uniform big
Hölder bounds. For compactly supported data and a fixed compact region
the same kernel can be evaluated by its polynomial expression there.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000

open Set Filter MeasureTheory Metric Function
open scoped NNReal ENNReal Topology ContDiff

namespace TruthMines.Core.Analysis.EllipticRegularity.Schauder

open TruthMines.Core.Analysis.HolderSpaces

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {R : ℝ}

def compactPolynomialKernel (R : ℝ) (n : ℕ) (z : E) : ℝ≥0 :=
  (1-‖z‖^2/R^2).toNNReal^(n+1)

omit [InnerProductSpace ℝ E] in
theorem compactPolynomialKernel_continuous (R : ℝ) (n : ℕ) :
    Continuous (compactPolynomialKernel (E:=E) R n) := by
  unfold compactPolynomialKernel
  fun_prop

omit [InnerProductSpace ℝ E] in
theorem compactPolynomialKernel_le_one (R : ℝ) (n : ℕ) (z : E) :
    compactPolynomialKernel R n z≤1 := by
  unfold compactPolynomialKernel
  apply pow_le_one₀ (by positivity)
  exact Real.toNNReal_le_iff_le_coe.mpr (by simp; exact div_nonneg (sq_nonneg _) (sq_nonneg _))

omit [InnerProductSpace ℝ E] in
theorem compactPolynomialKernel_zero (hR : 0<R) (n : ℕ) {z : E} (hz : R≤‖z‖) :
    compactPolynomialKernel R n z=0 := by
  have h : (1-‖z‖^2/R^2).toNNReal=0 := Real.toNNReal_eq_zero.mpr
    (by apply sub_nonpos.mpr; apply (le_div_iff₀ (sq_pos_of_pos hR)).2; nlinarith)
  simp [compactPolynomialKernel,h]

omit [InnerProductSpace ℝ E] in
theorem compactPolynomialKernel_of_le (hR : 0<R) (n : ℕ) {z : E} (hz : ‖z‖≤R) :
    (compactPolynomialKernel R n z:ℝ)=(1-‖z‖^2/R^2)^(n+1) := by
  rw [compactPolynomialKernel,NNReal.coe_pow,Real.coe_toNNReal]
  apply sub_nonneg.mpr
  apply (div_le_iff₀ (sq_pos_of_pos hR)).2
  nlinarith [norm_nonneg z]

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

def compactPolynomialRawMeasure (R : ℝ) (n : ℕ) : Measure E :=
  volume.withDensity fun z=>(compactPolynomialKernel R n z:ℝ≥0∞)

omit [MeasurableSpace E] [BorelSpace E] in
private theorem compactPolynomial_support (hR : 0<R) (n : ℕ) :
    HasCompactSupport (fun z : E=>(compactPolynomialKernel R n z:ℝ)) := by
  have hs : support (fun z : E=>(compactPolynomialKernel R n z:ℝ))⊆Metric.closedBall (0:E) R := by
    intro z hz
    by_contra! hn
    have h := compactPolynomialKernel_zero hR n (z:=z)
      (le_of_lt (by simpa only [mem_closedBall,dist_zero_right,not_le] using hn))
    exact hz (by simp [h])
  exact (isCompact_closedBall _ _).of_isClosed_subset isClosed_closure
    (closure_minimal hs isClosed_closedBall)

private theorem compactPolynomial_integrable (hR : 0<R) (n : ℕ) :
    Integrable (fun z : E=>(compactPolynomialKernel R n z:ℝ)) :=
  (NNReal.continuous_coe.comp (compactPolynomialKernel_continuous R n)).integrable_of_hasCompactSupport
    (compactPolynomial_support hR n)

theorem compactPolynomialRaw_mass (hR : 0<R) (n : ℕ) :
    compactPolynomialRawMeasure (E:=E) R n univ =
      ENNReal.ofReal (∫ z : E,(compactPolynomialKernel R n z:ℝ)) := by
  rw [compactPolynomialRawMeasure,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]
  exact lintegral_coe_eq_integral _ (compactPolynomial_integrable hR n)

theorem compactPolynomialRaw_finite (hR : 0<R) (n : ℕ) :
    compactPolynomialRawMeasure (E:=E) R n univ < (∞ : ℝ≥0∞) := by
  rw [compactPolynomialRaw_mass hR n]
  exact ENNReal.ofReal_lt_top

theorem compactPolynomialRaw_pos (hR : 0<R) (n : ℕ) :
    0<compactPolynomialRawMeasure (E:=E) R n univ := by
  rw [compactPolynomialRaw_mass hR n]
  apply ENNReal.ofReal_pos.mpr
  have hc : Continuous (fun z : E=>(compactPolynomialKernel R n z:ℝ)) :=
    NNReal.continuous_coe.comp (compactPolynomialKernel_continuous R n)
  exact hc.integral_pos_of_hasCompactSupport_nonneg_nonzero (compactPolynomial_support hR n)
    (fun _=>NNReal.coe_nonneg _) (x:=(0:E)) (by simp [compactPolynomialKernel])

def compactPolynomialProbability (R : ℝ) (n : ℕ) : Measure E :=
  (compactPolynomialRawMeasure (E:=E) R n univ)⁻¹ • compactPolynomialRawMeasure R n

theorem compactPolynomialProbability_isProbability (hR : 0<R) (n : ℕ) :
    IsProbabilityMeasure (compactPolynomialProbability (E:=E) R n) := by
  constructor
  rw [compactPolynomialProbability,Measure.smul_apply,smul_eq_mul,ENNReal.inv_mul_cancel]
  · exact (compactPolynomialRaw_pos hR n).ne'
  · exact (compactPolynomialRaw_finite hR n).ne

theorem compactPolynomialProbability_integral (R : ℝ) (n : ℕ)
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] (f : E→F) :
    ∫ z,f z ∂compactPolynomialProbability R n =
      (compactPolynomialRawMeasure (E:=E) R n univ).toReal⁻¹ •
        ∫ z,(compactPolynomialKernel R n z:ℝ) • f z := by
  rw [compactPolynomialProbability,integral_smul_measure,ENNReal.toReal_inv,compactPolynomialRawMeasure]
  rw [integral_withDensity_eq_integral_smul (compactPolynomialKernel_continuous (E:=E) R n).measurable]
  rfl

/-- The peak-function theorem is applied directly to the genuine
polynomial density on its fixed compact support. -/
theorem compactPolynomialProbability_tendsto (hR : 0<R)
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {f : E→F} (hf : Continuous f) :
    Tendsto (fun n=>∫ z,f z ∂compactPolynomialProbability R n) atTop (𝓝 (f 0)) := by
  let c : E→ℝ := fun z=>1-‖z‖^2/R^2
  let B := Metric.closedBall (0:E) R
  have hcont : Continuous c := by dsimp [c]; fun_prop
  have hpeak : ∀ y∈B,y≠0 → c y<c 0 := by
    intro y hy hne
    dsimp [c]
    simp only [norm_zero,zero_pow (by decide : (2:ℕ)≠0),zero_div,sub_zero]
    exact sub_lt_self _ (div_pos (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hne)) (sq_pos_of_pos hR))
  have hnonneg : ∀ y∈B,0≤c y := by
    intro y hy
    have h := (mem_closedBall.mp hy)
    rw [dist_zero_right] at h
    dsimp [c]
    apply sub_nonneg.mpr
    exact (div_le_iff₀ (sq_pos_of_pos hR)).2 (by nlinarith [norm_nonneg y])
  have hzero : 0<c 0 := by simp [c]
  have hB : (0:E)∈closure (interior B) := subset_closure
    (mem_interior_iff_mem_nhds.mpr (closedBall_mem_nhds _ hR))
  have hT := tendsto_setIntegral_pow_smul_of_unique_maximum_of_isCompact_of_continuousOn
    (μ:=(volume:Measure E)) (isCompact_closedBall (0:E) R) hcont.continuousOn hpeak hnonneg hzero hB hf.continuousOn
  have he (n : ℕ) : ∫ z : E,(compactPolynomialKernel R n z:ℝ) =
      ∫ z in B,c z^(n+1) := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s:=B)
      (fun z hz=>show (compactPolynomialKernel R n z:ℝ)=0 by
        rw [compactPolynomialKernel_zero hR n (le_of_lt (by
          simpa only [B,mem_closedBall,dist_zero_right,not_le] using hz))]; rfl)]
    apply setIntegral_congr_fun measurableSet_closedBall
    intro z hz
    exact compactPolynomialKernel_of_le hR n (by simpa only [mem_closedBall,dist_zero_right] using hz)
  have he' (n : ℕ) : ∫ z,(compactPolynomialKernel R n z:ℝ) • f z =
      ∫ z in B,c z^(n+1) • f z := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s:=B)
      (fun z hz=>show (compactPolynomialKernel R n z:ℝ) • f z=0 by
        rw [compactPolynomialKernel_zero hR n (le_of_lt (by
          simpa only [B,mem_closedBall,dist_zero_right,not_le] using hz)),NNReal.coe_zero,zero_smul])]
    apply setIntegral_congr_fun measurableSet_closedBall
    intro z hz
    change (compactPolynomialKernel R n z:ℝ) • f z=c z^(n+1) • f z
    rw [compactPolynomialKernel_of_le hR n (by simpa only [mem_closedBall,dist_zero_right] using hz)]
  have he'' (n : ℕ) : ∫ z,f z ∂compactPolynomialProbability R n =
      (∫ z in B,c z^(n+1))⁻¹ • ∫ z in B,c z^(n+1) • f z := by
    rw [compactPolynomialProbability_integral,compactPolynomialRaw_mass hR n,
      ENNReal.toReal_ofReal (integral_nonneg fun _=>NNReal.coe_nonneg _),he,he']
  simpa only [he'',Function.comp_def] using hT.comp (tendsto_add_atTop_nat 1)

end TruthMines.Core.Analysis.EllipticRegularity.Schauder
end
