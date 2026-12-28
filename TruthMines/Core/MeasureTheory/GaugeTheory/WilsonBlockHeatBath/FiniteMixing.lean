module

public import TruthMines.Core.MeasureTheory.GaugeTheory.WilsonBlockHeatBath.ProbabilityKernel
public import TruthMines.Core.Probability.DoeblinL2
public import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
public import Mathlib.MeasureTheory.Measure.Regular

/-!
# Finite-volume alternating Wilson block mixing by minorization

For a disjoint two-block cover of the entire finite torus the strictly
positive Wilson density gives a Doeblin minorization of the sweep. The
result is a genuine application of the general Doeblin uniform-ergodicity
and square-integrable-observable theorems.
Its explicit constant deteriorates with volume and coupling; it is not
a thermodynamic-limit mixing estimate.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace TruthMines.Core.MeasureTheory.GaugeTheory

open _root_.MeasureTheory Filter Finset Set
open scoped ENNReal ProbabilityTheory

/-- Two-family alternating block heat-bath sweep. -/
def alternatingBlockSweep (N : ℕ) {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (β : ℝ) (B_even B_odd : Finset (Link4D L))
    (F : GaugeConfig N L → ℝ) : GaugeConfig N L → ℝ :=
  blockHeatBath N β B_odd (blockHeatBath N β B_even F)

/-- Alternating sweep expectations are exactly the action of the composed
native Markov kernels, with the order reversed on observables. -/
theorem integral_alternatingBlockSweep_kernel (N : ℕ) {L : Fin 4 → ℕ}
    [∀ μ, NeZero (L μ)] (β : ℝ) (B C : Finset (Link4D L))
    {F : GaugeConfig N L → ℝ} (hF : Continuous F) (U : GaugeConfig N L) :
    (∫ X, F X ∂(blockHeatBathKernel N β B ∘ₖ blockHeatBathKernel N β C) U) =
      alternatingBlockSweep N β B C F U := by
  have hf : Integrable F ((blockHeatBathKernel N β B ∘ₖ blockHeatBathKernel N β C) U) :=
    hF.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [ProbabilityTheory.Kernel.integral_comp hf]
  simp_rw [integral_blockHeatBathKernel N β B _ hF]
  exact integral_blockHeatBathKernel N β C U (continuous_blockHeatBath N β B hF)

private def actionBound (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)] (β : ℝ) : ℝ :=
  |β| * (2 * (Fintype.card (Plaquette4D L) : ℝ))

private def refreshRatio (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)] (β : ℝ) : ℝ :=
  Real.exp (-actionBound L β) / Real.exp (actionBound L β)

private theorem refreshRatio_pos (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)] (β : ℝ) :
    0 < refreshRatio L β := div_pos (Real.exp_pos _) (Real.exp_pos _)

private theorem refreshRatio_le_one (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)] (β : ℝ) :
    refreshRatio L β ≤ 1 := by
  refine (div_le_one (Real.exp_pos _)).2 (Real.exp_le_exp.mpr ?_)
  have h : 0 ≤ actionBound L β := by unfold actionBound; positivity
  linarith

/-- A finite-torus minorization coefficient; strictly positive at every real coupling. -/
def wilsonSweepMinorization (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)] (β : ℝ) : ℝ :=
  (Real.exp (-(|β| * (2 * (Fintype.card (Plaquette4D L) : ℝ)))) /
    Real.exp (|β| * (2 * (Fintype.card (Plaquette4D L) : ℝ)))) ^ 3

theorem wilsonSweepMinorization_pos (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)] (β : ℝ) :
    0 < wilsonSweepMinorization L β := pow_pos (refreshRatio_pos L β) _

theorem wilsonSweepMinorization_le_one (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)] (β : ℝ) :
    wilsonSweepMinorization L β ≤ 1 :=
  pow_le_one₀ (refreshRatio_pos L β).le (refreshRatio_le_one L β)

private theorem haar_integrable_continuous {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    {F : GaugeConfig N L → ℝ} (hF : Continuous F) :
    Integrable F (configHaar N L) :=
  hF.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private theorem blockHeatBath_ge_haar (N : ℕ) {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (β : ℝ) (B : Finset (Link4D L)) {F : GaugeConfig N L → ℝ}
    (hF : Continuous F) (hF₀ : ∀ X, 0 ≤ F X) (U : GaugeConfig N L) :
    refreshRatio L β * (∫ W, F (spliceConfig B W U) ∂configHaar N L) ≤
      blockHeatBath N β B F U := by
  let m := Real.exp (-actionBound L β)
  let M := Real.exp (actionBound L β)
  let Z := blockPartition N β B U
  let f : GaugeConfig N L → ℝ := fun W => F (spliceConfig B W U)
  let w : GaugeConfig N L → ℝ := fun W => boltzmannWeight β (spliceConfig B W U)
  have hs : Continuous (fun W : GaugeConfig N L => spliceConfig B W U) :=
    (continuous_spliceConfig B).comp (continuous_id.prodMk continuous_const)
  have hf : Continuous f := hF.comp hs
  have hw : Continuous w := (continuous_boltzmannWeight β).comp hs
  have hI : 0 ≤ ∫ W, f W ∂configHaar N L := integral_nonneg fun W => hF₀ _
  have hwm (W : GaugeConfig N L) : m ≤ w W := exp_neg_le_boltzmannWeight β _
  have hwM (W : GaugeConfig N L) : w W ≤ M := boltzmannWeight_le_exp β _
  have hZ : Z ≤ M := by
    change (∫ W, w W ∂configHaar N L) ≤ M
    simpa only [integral_const, Measure.real, measure_univ, ENNReal.toReal_one, one_smul] using
      (integral_mono (haar_integrable_continuous hw) (integrable_const M) hwM)
  have hn : m * (∫ W, f W ∂configHaar N L) ≤
      ∫ W, w W * f W ∂configHaar N L := by
    rw [← integral_const_mul]
    exact integral_mono (haar_integrable_continuous (continuous_const.mul hf))
      (haar_integrable_continuous (hw.mul hf))
      (fun W => mul_le_mul_of_nonneg_right (hwm W) (hF₀ _))
  have hnum : 0 ≤ ∫ W, w W * f W ∂configHaar N L :=
    (mul_nonneg (Real.exp_pos _).le hI).trans hn
  change (m / M) * (∫ W, f W ∂configHaar N L) ≤
    (∫ W, w W * f W ∂configHaar N L) / Z
  calc
    _ = (m * (∫ W, f W ∂configHaar N L)) / M := by ring
    _ ≤ (∫ W, w W * f W ∂configHaar N L) / M :=
      div_le_div_of_nonneg_right hn (Real.exp_pos _).le
    _ ≤ _ := div_le_div_of_nonneg_left hnum (blockPartition_pos N β B U) hZ

private theorem integral_wilsonMeasure_le_haar (N : ℕ) {L : Fin 4 → ℕ}
    [∀ μ, NeZero (L μ)] (β : ℝ) {F : GaugeConfig N L → ℝ}
    (hF : Continuous F) (hF₀ : ∀ X, 0 ≤ F X) :
    (∫ U, F U ∂wilsonMeasure N L β) ≤
      (refreshRatio L β)⁻¹ * (∫ U, F U ∂configHaar N L) := by
  let m := Real.exp (-actionBound L β)
  let M := Real.exp (actionBound L β)
  have hZ : m ≤ partitionFunction N L β := by
    unfold partitionFunction
    simpa only [integral_const, Measure.real, measure_univ, ENNReal.toReal_one, one_smul] using
      (integral_mono (integrable_const m)
        (haar_integrable_continuous (continuous_boltzmannWeight β))
        (exp_neg_le_boltzmannWeight (N := N) (L := L) β))
  have hn : (∫ U, F U * boltzmannWeight β U ∂configHaar N L) ≤
      (∫ U, F U ∂configHaar N L) * M := by
    rw [← integral_mul_const]
    exact integral_mono (haar_integrable_continuous (hF.mul (continuous_boltzmannWeight β)))
      (haar_integrable_continuous (hF.mul continuous_const))
      (fun U => mul_le_mul_of_nonneg_left (boltzmannWeight_le_exp β U) (hF₀ U))
  have hp : 0 ≤ ∫ U, F U * boltzmannWeight β U ∂configHaar N L :=
    integral_nonneg fun U => mul_nonneg (hF₀ U) (boltzmannWeight_pos β U).le
  rw [integral_wilsonMeasure]
  change (∫ U, F U * boltzmannWeight β U ∂configHaar N L) / partitionFunction N L β ≤
    (m / M)⁻¹ * (∫ U, F U ∂configHaar N L)
  calc
    _ ≤ (∫ U, F U * boltzmannWeight β U ∂configHaar N L) / m :=
      div_le_div_of_nonneg_left hp (Real.exp_pos _) hZ
    _ ≤ ((∫ U, F U ∂configHaar N L) * M) / m :=
      div_le_div_of_nonneg_right hn (Real.exp_pos _).le
    _ = _ := by rw [inv_div]; ring

/-- Genuine minorization against the finite-volume Wilson law for a disjoint block cover. -/
theorem alternatingBlockSweep_minorization (N : ℕ) {L : Fin 4 → ℕ}
    [∀ μ, NeZero (L μ)] (β : ℝ) {B C : Finset (Link4D L)}
    (hdisj : Disjoint B C) (hcover : B ∪ C = Finset.univ)
    {F : GaugeConfig N L → ℝ} (hF : Continuous F) (hF₀ : ∀ X, 0 ≤ F X)
    (U : GaugeConfig N L) :
    wilsonSweepMinorization L β * (∫ X, F X ∂wilsonMeasure N L β) ≤
      alternatingBlockSweep N β B C F U := by
  let r := refreshRatio L β
  have hr := refreshRatio_pos L β
  have h₁ := blockHeatBath_ge_haar N β C (continuous_blockHeatBath N β B hF)
    (fun X => blockHeatBath_nonneg N β B hF₀ X) U
  let K : GaugeConfig N L → ℝ := fun W =>
    ∫ V : GaugeConfig N L, F (spliceConfig B V (spliceConfig C W U)) ∂configHaar N L
  have hK : Continuous K := by
    have hc : Continuous (fun p : GaugeConfig N L × GaugeConfig N L =>
        F (spliceConfig B p.2 (spliceConfig C p.1 U))) :=
      hF.comp ((continuous_spliceConfig B).comp (continuous_snd.prodMk
        ((continuous_spliceConfig C).comp (continuous_fst.prodMk continuous_const))))
    simpa only [K, Measure.restrict_univ] using
      (continuous_parametric_integral_of_continuous (μ := configHaar N L)
        (s := Set.univ) hc isCompact_univ)
  have hh : (∫ W, r * K W ∂configHaar N L) ≤
      ∫ W, blockHeatBath N β B F (spliceConfig C W U) ∂configHaar N L := by
    refine integral_mono (haar_integrable_continuous (continuous_const.mul hK))
      (haar_integrable_continuous ((continuous_blockHeatBath N β B hF).comp
        ((continuous_spliceConfig C).comp (continuous_id.prodMk continuous_const)))) ?_
    intro W
    exact blockHeatBath_ge_haar N β B hF hF₀ (spliceConfig C W U)
  have hK_int : (∫ W, K W ∂configHaar N L) = ∫ X, F X ∂configHaar N L := by
    dsimp only [K]
    simp_rw [spliceConfig_comm_of_disjoint hdisj]
    rw [integral_configHaar_double_splice hdisj.symm hF U, Finset.union_comm, hcover]
    congr 1
    funext W
    congr 1
    funext e
    exact Finset.piecewise_eq_of_mem Finset.univ W U (Finset.mem_univ e)
  rw [integral_const_mul, hK_int] at hh
  have hμ := integral_wilsonMeasure_le_haar N β hF hF₀
  have he : r ^ 3 * r⁻¹ = r * r := by field_simp
  calc
    _ ≤ r ^ 3 * (r⁻¹ * (∫ X, F X ∂configHaar N L)) :=
      mul_le_mul_of_nonneg_left hμ (pow_nonneg hr.le _)
    _ = r * (r * (∫ X, F X ∂configHaar N L)) := by rw [← mul_assoc, he, mul_assoc]
    _ ≤ r * (∫ W, blockHeatBath N β B F (spliceConfig C W U) ∂configHaar N L) :=
      mul_le_mul_of_nonneg_left hh hr.le
    _ ≤ _ := h₁

/-- Continuous nonnegative tests determine order of finite regular measures
on a compact metrizable space, by closed-set approximation. -/
private theorem le_measure_of_continuous_nonneg {Y : Type*} [TopologicalSpace Y]
    [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    [TopologicalSpace.PseudoMetrizableSpace Y]
    (μ ν : Measure Y) [IsFiniteMeasure μ] [IsFiniteMeasure ν] [Measure.WeaklyRegular μ]
    (h : ∀ F : Y → ℝ, Continuous F → (∀ x, 0 ≤ F x) →
      (∫ x, F x ∂μ) ≤ ∫ x, F x ∂ν) : μ ≤ ν := by
  apply Measure.le_iff.mpr
  intro A hA
  rw [hA.measure_eq_iSup_isClosed_of_ne_top (measure_ne_top μ A)]
  refine iSup_le fun F => iSup_le fun hFA => iSup_le fun hF => ?_
  refine (le_of_tendsto_of_tendsto (HasOuterApproxClosed.tendsto_lintegral_apprSeq hF μ)
    (HasOuterApproxClosed.tendsto_lintegral_apprSeq hF ν) ?_).trans (measure_mono hFA)
  apply Eventually.of_forall
  intro n
  let g : Y → ℝ := fun x => (hF.apprSeq n x : ℝ)
  have hg : Continuous g := continuous_subtype_val.comp (hF.apprSeq n).continuous
  have hgi (m : Measure Y) [IsFiniteMeasure m] : Integrable g m :=
    hg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  change (∫⁻ x, (hF.apprSeq n x : ℝ≥0∞) ∂μ) ≤ ∫⁻ x, (hF.apprSeq n x : ℝ≥0∞) ∂ν
  rw [lintegral_coe_eq_integral _ (hgi μ), lintegral_coe_eq_integral _ (hgi ν)]
  exact ENNReal.ofReal_le_ofReal (h g hg fun x => (hF.apprSeq n x).property)

/-- The composed Wilson block heat baths satisfy the actual all-event
Doeblin minorization, with the Wilson law as minorizing probability. -/
theorem alternatingBlockSweep_measure_minorization (N : ℕ) {L : Fin 4 → ℕ}
    [∀ μ, NeZero (L μ)] (β : ℝ) {B C : Finset (Link4D L)}
    (hdisj : Disjoint B C) (hcover : B ∪ C = Finset.univ) (U : GaugeConfig N L) :
    ENNReal.ofReal (wilsonSweepMinorization L β) • wilsonMeasure N L β ≤
      (blockHeatBathKernel N β B ∘ₖ blockHeatBathKernel N β C) U := by
  letI : IsFiniteMeasure (ENNReal.ofReal (wilsonSweepMinorization L β) • wilsonMeasure N L β) :=
    (wilsonMeasure N L β).smul_finite ENNReal.ofReal_ne_top
  letI : Measure.WeaklyRegular (ENNReal.ofReal (wilsonSweepMinorization L β) • wilsonMeasure N L β) :=
    Measure.WeaklyRegular.smul ENNReal.ofReal_ne_top
  apply le_measure_of_continuous_nonneg
  intro F hF hF₀
  rw [integral_smul_measure, ENNReal.toReal_ofReal (wilsonSweepMinorization_pos L β).le,
    smul_eq_mul, integral_alternatingBlockSweep_kernel N β B C hF U]
  exact alternatingBlockSweep_minorization N β hdisj hcover hF hF₀ U

/-- The composition is stationary for the actual Wilson law. -/
theorem alternatingBlockSweep_stationary (N : ℕ) {L : Fin 4 → ℕ}
    [∀ μ, NeZero (L μ)] (β : ℝ) (B C : Finset (Link4D L)) :
    (blockHeatBathKernel N β B ∘ₖ blockHeatBathKernel N β C) ∘ₘ wilsonMeasure N L β =
      wilsonMeasure N L β := by
  rw [← Measure.comp_assoc, blockHeatBathKernel_stationary, blockHeatBathKernel_stationary]

open TruthMines.Core.Probability in
/-- True uniform eventwise convergence of the finite-volume heat-bath
chain from any initial probability, by the general Doeblin theorem. -/
theorem alternatingBlockSweep_uniform_ergodicity (N : ℕ) {L : Fin 4 → ℕ}
    [∀ μ, NeZero (L μ)] (β : ℝ) {B C : Finset (Link4D L)}
    (hdisj : Disjoint B C) (hcover : B ∪ C = Finset.univ)
    (μ : Measure (GaugeConfig N L)) [IsProbabilityMeasure μ]
    (n : ℕ) {A : Set (GaugeConfig N L)} (hA : MeasurableSet A) :
    let P := blockHeatBathKernel N β B ∘ₖ blockHeatBathKernel N β C
    let r := 1 - ENNReal.ofReal (wilsonSweepMinorization L β)
    ((P^n) ∘ₘ μ) A ≤ wilsonMeasure N L β A + r^n ∧
      wilsonMeasure N L β A ≤ ((P^n) ∘ₘ μ) A + r^n := by
  letI : IsFiniteMeasure (ENNReal.ofReal (wilsonSweepMinorization L β) • wilsonMeasure N L β) :=
    (wilsonMeasure N L β).smul_finite ENNReal.ofReal_ne_top
  simpa only [Measure.smul_apply, measure_univ, smul_eq_mul, mul_one] using
    doeblin_uniform_ergodicity (blockHeatBathKernel N β B ∘ₖ blockHeatBathKernel N β C)
      (ENNReal.ofReal (wilsonSweepMinorization L β) • wilsonMeasure N L β)
      (alternatingBlockSweep_measure_minorization N β hdisj hcover)
      (wilsonMeasure N L β) (alternatingBlockSweep_stationary N β B C) μ n hA

open TruthMines.Core.Probability in
/-- Strict L² contraction at fixed volume, now directly using the generic
stationary minorization theorem. -/
theorem alternatingBlockSweep_sq_le (N : ℕ) {L : Fin 4 → ℕ}
    [∀ μ, NeZero (L μ)] (β : ℝ) {B C : Finset (Link4D L)}
    (hdisj : Disjoint B C) (hcover : B ∪ C = Finset.univ)
    {F : GaugeConfig N L → ℝ} (hF : Continuous F)
    (hmean : ∫ X, F X ∂wilsonMeasure N L β = 0) :
    (∫ X, (alternatingBlockSweep N β B C F X)^2 ∂wilsonMeasure N L β) ≤
      (1-wilsonSweepMinorization L β) * (∫ X, F X^2 ∂wilsonMeasure N L β) := by
  have hf : MemLp F 2 (wilsonMeasure N L β) :=
    (memLp_two_iff_integrable_sq hF.aestronglyMeasurable).2
      ((hF.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
  have h := doeblin_centered_sq_le (blockHeatBathKernel N β B ∘ₖ blockHeatBathKernel N β C)
    (wilsonMeasure N L β) (alternatingBlockSweep_stationary N β B C)
    (wilsonSweepMinorization_pos L β).le (wilsonSweepMinorization_le_one L β)
    (alternatingBlockSweep_measure_minorization N β hdisj hcover) hf hmean
  exact (by simpa only [kernelAverage, integral_alternatingBlockSweep_kernel N β B C hF] using h.2.2)

open TruthMines.Core.Probability in
/-- Exponential covariance contraction in sweep count for the stationary
Wilson heat-bath Markov chain (not spatial clustering of the Gibbs field). -/
theorem alternatingBlockSweep_covariance_le (N : ℕ) {L : Fin 4 → ℕ}
    [∀ μ, NeZero (L μ)] (β : ℝ) {B C : Finset (Link4D L)}
    (hdisj : Disjoint B C) (hcover : B ∪ C = Finset.univ)
    {F G : GaugeConfig N L → ℝ}
    (hF : MemLp F 2 (wilsonMeasure N L β)) (hG : MemLp G 2 (wilsonMeasure N L β))
    (hGmean : ∫ X, G X ∂wilsonMeasure N L β = 0) (n : ℕ) :
    let P := blockHeatBathKernel N β B ∘ₖ blockHeatBathKernel N β C
    |∫ X, F X * (∫ Y, G Y ∂(P^n) X) ∂wilsonMeasure N L β| ≤
      Real.sqrt ((1-wilsonSweepMinorization L β)^n) *
        Real.sqrt (∫ X, F X^2 ∂wilsonMeasure N L β) *
        Real.sqrt (∫ X, G X^2 ∂wilsonMeasure N L β) :=
  doeblin_covariance_le (blockHeatBathKernel N β B ∘ₖ blockHeatBathKernel N β C)
    (wilsonMeasure N L β) (alternatingBlockSweep_stationary N β B C)
    (wilsonSweepMinorization_pos L β).le (wilsonSweepMinorization_le_one L β)
    (alternatingBlockSweep_measure_minorization N β hdisj hcover) hF hG hGmean n

/-- The actual finite-volume contraction constant of a disjoint covering sweep. -/
def wilsonSweepTheta (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)] (β : ℝ) : ℝ :=
  Real.sqrt (1-wilsonSweepMinorization L β)

theorem wilsonSweepTheta_nonneg (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)] (β : ℝ) :
    0 ≤ wilsonSweepTheta L β := Real.sqrt_nonneg _

theorem wilsonSweepTheta_lt_one (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)] (β : ℝ) :
    wilsonSweepTheta L β < 1 := by
  unfold wilsonSweepTheta
  exact (Real.sqrt_lt' (by norm_num : (0:ℝ) < 1)).2 (by
    nlinarith [wilsonSweepMinorization_pos L β])

theorem wilsonSweepTheta_sq (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)] (β : ℝ) :
    (wilsonSweepTheta L β)^2 = 1-wilsonSweepMinorization L β :=
  Real.sq_sqrt (sub_nonneg.mpr (wilsonSweepMinorization_le_one L β))

end TruthMines.Core.MeasureTheory.GaugeTheory
