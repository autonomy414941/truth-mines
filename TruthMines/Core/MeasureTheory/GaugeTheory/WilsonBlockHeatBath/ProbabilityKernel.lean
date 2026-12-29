module

public import TruthMines.Core.MeasureTheory.GaugeTheory.WilsonBlockHeatBath.Kernel
public import TruthMines.Core.Probability.StatMech.Gibbs.ProductWeights
public import Mathlib.Probability.Kernel.Composition.IntegralCompProd
public import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
public import Mathlib.MeasureTheory.Measure.OpenPos
public import TruthMines.Core.MeasureTheory.GaugeTheory.GaugeTransform

/-!
# The Wilson block heat-bath as a probability kernel

The explicit normalized Haar formula is a native Markov kernel, not only
an operator on continuous test functions. We prove its integral formula,
gauge covariance, separated composition, exterior measurability, proper
boundary property, and nested consistency. The resulting native Gibbs
specification has the finite-volume Wilson measure as a Gibbs measure.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace TruthMines.Core.MeasureTheory.GaugeTheory

open _root_.MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal ProbabilityTheory

/-- Positive normalized resampling density on the auxiliary full Haar configuration. -/
def blockHeatBathDensity (N : ℕ) {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (β : ℝ) (B : Finset (Link4D L)) (U W : GaugeConfig N L) : ℝ≥0∞ :=
  ENNReal.ofReal (boltzmannWeight β (spliceConfig B W U) / blockPartition N β B U)

theorem continuous_blockHeatBathDensity (N : ℕ) {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (β : ℝ) (B : Finset (Link4D L)) :
    Continuous (fun p : GaugeConfig N L × GaugeConfig N L =>
      blockHeatBathDensity N β B p.1 p.2) := by
  unfold blockHeatBathDensity
  exact ENNReal.continuous_ofReal.comp
    (((continuous_boltzmannWeight β).comp
      ((continuous_spliceConfig B).comp (continuous_snd.prodMk continuous_fst))).div
      ((continuous_blockPartition N β B).comp continuous_fst)
      (fun p => (blockPartition_pos N β B p.1).ne'))

/-- Resample the block using the normalized Haar density and keep the exterior fixed. -/
def blockHeatBathMeasure (N : ℕ) {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (β : ℝ) (B : Finset (Link4D L)) (U : GaugeConfig N L) : Measure (GaugeConfig N L) :=
  Measure.map (fun W => spliceConfig B W U)
    ((configHaar N L).withDensity (blockHeatBathDensity N β B U))

set_option maxHeartbeats 800000 in
theorem integral_blockHeatBathMeasure (N : ℕ) {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (β : ℝ) (B : Finset (Link4D L)) (U : GaugeConfig N L)
    {F : GaugeConfig N L → ℝ} (hF : Continuous F) :
    (∫ X, F X ∂blockHeatBathMeasure N β B U) = blockHeatBath N β B F U := by
  have hsplice : Continuous (fun W : GaugeConfig N L => spliceConfig B W U) :=
    (continuous_spliceConfig B).comp (continuous_id.prodMk continuous_const)
  have hc : Continuous (fun W : GaugeConfig N L => boltzmannWeight β (spliceConfig B W U)) :=
    (continuous_boltzmannWeight β).comp hsplice
  have hd : Continuous (blockHeatBathDensity N β B U) := by
    unfold blockHeatBathDensity
    exact ENNReal.continuous_ofReal.comp (hc.div_const (blockPartition N β B U))
  unfold blockHeatBathMeasure
  rw [integral_map hsplice.measurable.aemeasurable hF.aestronglyMeasurable]
  rw [integral_withDensity_eq_integral_toReal_smul₀ hd.aemeasurable
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  unfold blockHeatBathDensity blockHeatBath
  simp_rw [ENNReal.toReal_ofReal (div_nonneg (boltzmannWeight_pos β _).le
    (blockPartition_pos N β B U).le), smul_eq_mul]
  calc
    _ = ∫ W : GaugeConfig N L, (blockPartition N β B U)⁻¹ *
        (boltzmannWeight β (spliceConfig B W U) * F (spliceConfig B W U))
          ∂(configHaar N L) := by
      apply integral_congr_ae
      exact Eventually.of_forall fun _ => by ring
    _ = _ := by rw [integral_const_mul]; ring

instance instIsProbabilityMeasureBlockHeatBathMeasure (N : ℕ) {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (β : ℝ) (B : Finset (Link4D L)) (U : GaugeConfig N L) :
    IsProbabilityMeasure (blockHeatBathMeasure N β B U) := by
  constructor
  have he := integral_blockHeatBathMeasure N β B U
    (F := fun _ => (1:ℝ)) continuous_const
  rw [blockHeatBath_const] at he
  simp only [integral_const, Measure.real, smul_eq_mul, mul_one] at he
  exact (ENNReal.toReal_eq_one_iff _).mp he

theorem blockHeatBathMeasure_apply (N : ℕ) {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (β : ℝ) (B : Finset (Link4D L)) (U : GaugeConfig N L)
    {A : Set (GaugeConfig N L)} (hA : MeasurableSet A) :
    blockHeatBathMeasure N β B U A =
      ∫⁻ W, (Set.preimage (fun W => spliceConfig B W U) A).indicator
        (blockHeatBathDensity N β B U) W ∂(configHaar N L) := by
  have hsplice : Measurable (fun W : GaugeConfig N L => spliceConfig B W U) :=
    ((continuous_spliceConfig B).comp (continuous_id.prodMk continuous_const)).measurable
  unfold blockHeatBathMeasure
  rw [Measure.map_apply hsplice hA, withDensity_apply _ (hA.preimage hsplice),
    lintegral_indicator (hA.preimage hsplice)]

theorem measurable_blockHeatBathMeasure (N : ℕ) {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (β : ℝ) (B : Finset (Link4D L)) : Measurable (blockHeatBathMeasure N β B) := by
  apply Measure.measurable_of_measurable_coe
  intro A hA
  simp_rw [blockHeatBathMeasure_apply N β B _ hA]
  apply Measurable.lintegral_prod_right
  let S : Set (GaugeConfig N L × GaugeConfig N L) :=
    (fun p => spliceConfig B p.2 p.1) ⁻¹' A
  have hs : MeasurableSet S := hA.preimage
    (((continuous_spliceConfig B).comp (continuous_snd.prodMk continuous_fst)).measurable)
  have hh := (continuous_blockHeatBathDensity N β B).measurable.indicator hs
  convert hh using 1
  funext p
  rfl

/-- The native probability kernel on full gauge configurations. -/
def blockHeatBathKernel (N : ℕ) {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (β : ℝ) (B : Finset (Link4D L)) :
    Kernel (GaugeConfig N L) (GaugeConfig N L) :=
  ⟨blockHeatBathMeasure N β B, measurable_blockHeatBathMeasure N β B⟩

instance instIsMarkovKernelBlockHeatBathKernel (N : ℕ) {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (β : ℝ) (B : Finset (Link4D L)) :
    IsMarkovKernel (blockHeatBathKernel N β B) :=
  ⟨fun U => instIsProbabilityMeasureBlockHeatBathMeasure N β B U⟩

theorem integral_blockHeatBathKernel (N : ℕ) {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (β : ℝ) (B : Finset (Link4D L)) (U : GaugeConfig N L)
    {F : GaugeConfig N L → ℝ} (hF : Continuous F) :
    (∫ X, F X ∂blockHeatBathKernel N β B U) = blockHeatBath N β B F U :=
  integral_blockHeatBathMeasure N β B U hF

/-- The probability distribution of all exterior links is an exact Dirac measure
at the given exterior boundary, for every boundary configuration. -/
theorem map_blockHeatBathKernel_exterior (N : ℕ) {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (β : ℝ) (B : Finset (Link4D L)) (U : GaugeConfig N L) :
    Measure.map (fun X : GaugeConfig N L => fun e : {e : Link4D L // e ∉ B} => X e.val)
      (blockHeatBathKernel N β B U) =
      Measure.dirac (fun e : {e : Link4D L // e ∉ B} => U e.val) := by
  let π (X : GaugeConfig N L) := fun e : {e : Link4D L // e ∉ B} => X e.val
  have hπ : Measurable π := measurable_pi_iff.mpr fun e => measurable_pi_apply e.val
  have hsplice : Measurable (fun W : GaugeConfig N L => spliceConfig B W U) :=
    ((continuous_spliceConfig B).comp (continuous_id.prodMk continuous_const)).measurable
  change Measure.map π (blockHeatBathMeasure N β B U) = Measure.dirac (π U)
  unfold blockHeatBathMeasure
  rw [Measure.map_map hπ hsplice]
  have heq : π ∘ (fun W => spliceConfig B W U) = fun _ : GaugeConfig N L => π U := by
    funext W e
    exact Finset.piecewise_eq_of_notMem B W U e.prop
  rw [heq, Measure.map_const]
  have hprob := instIsProbabilityMeasureBlockHeatBathMeasure N β B U
  have ht : ((configHaar N L).withDensity (blockHeatBathDensity N β B U)) univ = 1 := by
    have h := hprob.measure_univ
    rwa [blockHeatBathMeasure, Measure.map_apply hsplice MeasurableSet.univ, Set.preimage_univ] at h
  rw [ht, one_smul]

/-- Gauge covariance as an equality of probability measures. -/
theorem map_blockHeatBathKernel_gaugeTransform (N : ℕ) {L : Fin 4 → ℕ}
    [∀ μ, NeZero (L μ)] (β : ℝ) (B : Finset (Link4D L))
    (g : Site4D L → SUN N) (U : GaugeConfig N L) :
    Measure.map (gaugeTransform g) (blockHeatBathKernel N β B U) =
      blockHeatBathKernel N β B (gaugeTransform g U) := by
  apply MeasureTheory.ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro F
  rw [integral_map (continuous_gaugeTransform g).measurable.aemeasurable
    F.continuous.aestronglyMeasurable]
  have hFg : Continuous (fun X : GaugeConfig N L => F (gaugeTransform g X)) :=
    F.continuous.comp (continuous_gaugeTransform g)
  rw [integral_blockHeatBathKernel N β B U hFg,
    integral_blockHeatBathKernel N β B (gaugeTransform g U) F.continuous]
  exact (blockHeatBath_gaugeTransform N β B F g U).symm

/-- Native composition, with the order of kernels opposite to their action on observables. -/
theorem blockHeatBathKernel_union_eq_comp (N : ℕ) {L : Fin 4 → ℕ}
    [∀ μ, NeZero (L μ)] (β : ℝ) {B₁ B₂ : Finset (Link4D L)}
    (hsep : PlaquetteSeparated B₁ B₂) (U : GaugeConfig N L) :
    blockHeatBathKernel N β (B₁ ∪ B₂) U =
      (blockHeatBathKernel N β B₂ ∘ₖ blockHeatBathKernel N β B₁) U := by
  apply MeasureTheory.ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro F
  have hf : Integrable F
      ((blockHeatBathKernel N β B₂ ∘ₖ blockHeatBathKernel N β B₁) U) :=
    F.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [integral_blockHeatBathKernel N β (B₁ ∪ B₂) U F.continuous,
    ProbabilityTheory.Kernel.integral_comp hf]
  simp_rw [integral_blockHeatBathKernel N β B₂ _ F.continuous]
  rw [integral_blockHeatBathKernel N β B₁ U (continuous_blockHeatBath N β B₂ F.continuous)]
  exact blockHeatBath_union_eq_comp N β hsep F.continuous U

theorem blockHeatBathMeasure_spliceConfig_right (N : ℕ) {L : Fin 4 → ℕ}
    [∀ μ, NeZero (L μ)] (β : ℝ) (B : Finset (Link4D L))
    (W U : GaugeConfig N L) :
    blockHeatBathMeasure N β B (spliceConfig B W U) = blockHeatBathMeasure N β B U := by
  have hd : blockHeatBathDensity N β B (spliceConfig B W U) = blockHeatBathDensity N β B U := by
    funext V
    simp only [blockHeatBathDensity, blockPartition, Finset.piecewise_idem_right]
  simp only [blockHeatBathMeasure, Finset.piecewise_idem_right, hd]

theorem measurable_exterior_blockHeatBathMeasure (N : ℕ) {L : Fin 4 → ℕ}
    [∀ μ, NeZero (L μ)] (β : ℝ) (B : Finset (Link4D L)) :
    Measurable[cylinderEvents (B : Set (Link4D L))ᶜ] (blockHeatBathMeasure N β B) := by
  have hf : Measurable[cylinderEvents (B : Set (Link4D L))ᶜ]
      (fun U : GaugeConfig N L => spliceConfig B (1 : GaugeConfig N L) U) := by
    rw [@measurable_pi_iff]
    intro e
    by_cases he : e ∈ B
    · simp_rw [Finset.piecewise_eq_of_mem B _ _ he]
      exact measurable_const
    · simp_rw [Finset.piecewise_eq_of_notMem B _ _ he]
      exact measurable_cylinderEvent_apply he
  have hm := (measurable_blockHeatBathMeasure N β B).comp hf
  simpa only [Function.comp_def, blockHeatBathMeasure_spliceConfig_right] using hm

private theorem measurePreserving_linkRestrict (N : ℕ) {L : Fin 4 → ℕ}
    [∀ μ, NeZero (L μ)] (B : Finset (Link4D L)) :
    MeasurePreserving (fun W : GaugeConfig N L => B.restrict W) (configHaar N L)
      (Measure.pi (fun _ : B => sunHaar N)) := by
  have h := measurePreserving_piEquivPiSubtypeProd
    (fun _ : Link4D L => sunHaar N) (fun e => e ∈ B)
  have he := measurePreserving_fst.comp h
  convert he using 2 <;> rfl

private theorem extendSpin_restrict_eq_splice {N : ℕ} {L : Fin 4 → ℕ} (B : Finset (Link4D L))
    (W U : GaugeConfig N L) :
    TruthMines.Core.Probability.StatMech.extendSpin B U (B.restrict W) = spliceConfig B W U := by
  funext e
  by_cases he : e ∈ B
  · simp [TruthMines.Core.Probability.StatMech.extendSpin_of_mem he, spliceConfig, Finset.piecewise, he, Finset.restrict]
  · simp [TruthMines.Core.Probability.StatMech.extendSpin_of_notMem he, spliceConfig, Finset.piecewise, he]

private theorem productWeightNormalizer_wilson (N : ℕ) {L : Fin 4 → ℕ}
    [∀ μ, NeZero (L μ)] (β : ℝ) (B : Finset (Link4D L)) (U : GaugeConfig N L) :
    TruthMines.Core.Probability.StatMech.productWeightNormalizer (sunHaar N)
      (fun X : GaugeConfig N L => ENNReal.ofReal (boltzmannWeight β X)) B U =
      ENNReal.ofReal (blockPartition N β B U) := by
  let hs := TruthMines.Core.Probability.StatMech.measurable_extendSpin_right (S:=SUN N) B U
  have hh : Measurable (fun τ : B → SUN N => ENNReal.ofReal
      (boltzmannWeight β (TruthMines.Core.Probability.StatMech.extendSpin B U τ))) :=
    (ENNReal.continuous_ofReal.comp (continuous_boltzmannWeight β)).measurable.comp hs
  unfold TruthMines.Core.Probability.StatMech.productWeightNormalizer blockPartition
  rw [← (measurePreserving_linkRestrict N B).lintegral_comp hh]
  simp_rw [extendSpin_restrict_eq_splice]
  have hc : Continuous (fun W : GaugeConfig N L => boltzmannWeight β (spliceConfig B W U)) :=
    (continuous_boltzmannWeight β).comp
      ((continuous_spliceConfig B).comp (continuous_id.prodMk continuous_const))
  exact (ofReal_integral_eq_lintegral_ofReal
    (hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (Eventually.of_forall fun W => (boltzmannWeight_pos β _).le)).symm

/-- The Wilson heat-bath is the actual general product-density resampling
kernel specialized to Haar reference law and the Boltzmann weight. -/
theorem blockHeatBathMeasure_eq_productWeightMeasure (N : ℕ) {L : Fin 4 → ℕ}
    [∀ μ, NeZero (L μ)] (β : ℝ) (B : Finset (Link4D L)) (U : GaugeConfig N L) :
    blockHeatBathMeasure N β B U =
      TruthMines.Core.Probability.StatMech.productWeightMeasure (sunHaar N)
        (fun X : GaugeConfig N L => ENNReal.ofReal (boltzmannWeight β X)) B U := by
  classical
  apply Measure.ext
  intro A hA
  rw [blockHeatBathMeasure_apply N β B U hA,
    TruthMines.Core.Probability.StatMech.productWeightMeasure_apply (sunHaar N) B U hA]
  have hw : Measurable (fun X : GaugeConfig N L => ENNReal.ofReal (boltzmannWeight β X)) :=
    (ENNReal.continuous_ofReal.comp (continuous_boltzmannWeight β)).measurable
  have hf : Measurable (fun τ : B → SUN N => A.indicator (fun X : GaugeConfig N L =>
      ENNReal.ofReal (boltzmannWeight β X))
        (TruthMines.Core.Probability.StatMech.extendSpin B U τ) /
      TruthMines.Core.Probability.StatMech.productWeightNormalizer (sunHaar N)
        (fun X : GaugeConfig N L => ENNReal.ofReal (boltzmannWeight β X)) B U) :=
    ((hw.indicator hA).comp
      (TruthMines.Core.Probability.StatMech.measurable_extendSpin_right B U)).div_const _
  rw [← (measurePreserving_linkRestrict N B).lintegral_comp hf]
  simp_rw [extendSpin_restrict_eq_splice, productWeightNormalizer_wilson N β B U]
  apply lintegral_congr
  intro W
  by_cases h : spliceConfig B W U ∈ A
  · simp [h, blockHeatBathDensity, ENNReal.ofReal_div_of_pos (blockPartition_pos N β B U)]
  · simp [h, div_eq_mul_inv]

/-- Exact interior gauge symmetry of the native star-block probability
transition, including for gauge-variant tests. -/
theorem map_blockHeatBathKernel_starLinks_interior_gauge (N : ℕ) {L : Fin 4 → ℕ}
    [∀ μ, NeZero (L μ)] (β : ℝ) (V_B : Finset (Site4D L))
    {g : Site4D L → SUN N} (hg : ∀ x ∉ V_B, g x = 1) (U : GaugeConfig N L) :
    Measure.map (gaugeTransform g) (blockHeatBathKernel N β (starLinks V_B) U) =
      blockHeatBathKernel N β (starLinks V_B) U := by
  apply MeasureTheory.ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro F
  rw [integral_map (continuous_gaugeTransform g).measurable.aemeasurable
    F.continuous.aestronglyMeasurable]
  have hFg : Continuous (fun X : GaugeConfig N L => F (gaugeTransform g X)) :=
    F.continuous.comp (continuous_gaugeTransform g)
  rw [integral_blockHeatBathKernel N β (starLinks V_B) U hFg,
    integral_blockHeatBathKernel N β (starLinks V_B) U F.continuous]
  exact blockHeatBath_starLinks_interior_gauge N β V_B hg F U

/-- The actual Wilson block distributions form a Gibbs specification, as an
instance of the general positive-density product law on arbitrary sites
(Georgii, 2nd ed., Definition 1.31 and Remark 1.32). -/
theorem isSpecification_WilsonBlockHeatBath (N : ℕ) (L : Fin 4 → ℕ)
    [∀ μ, NeZero (L μ)] (β : ℝ) :
    TruthMines.Core.Probability.StatMech.IsSpecification (blockHeatBathMeasure N β
      : Finset (Link4D L) → GaugeConfig N L → Measure (GaugeConfig N L)) := by
  have he : blockHeatBathMeasure N β =
      fun B U => TruthMines.Core.Probability.StatMech.productWeightMeasure (sunHaar N)
        (fun X : GaugeConfig N L => ENNReal.ofReal (boltzmannWeight β X)) B U := by
    funext B U
    exact blockHeatBathMeasure_eq_productWeightMeasure N β B U
  rw [he]
  apply TruthMines.Core.Probability.StatMech.isSpecification_productWeightMeasure (sunHaar N)
    (w := fun _ (X : GaugeConfig N L) => ENNReal.ofReal (boltzmannWeight β X))
  · intro B
    exact (ENNReal.continuous_ofReal.comp (continuous_boltzmannWeight β)).measurable
  · intro B U
    rw [productWeightNormalizer_wilson N β B U]
    exact (ENNReal.ofReal_pos.mpr (blockPartition_pos N β B U)).ne'
  · intro B U
    rw [productWeightNormalizer_wilson N β B U]
    exact ENNReal.ofReal_ne_top
  · intro B C hBC U ρ
    exact mul_comm _ _

theorem blockHeatBathKernel_nested (N : ℕ) {L : Fin 4 → ℕ}
    [∀ μ, NeZero (L μ)] (β : ℝ) {B C : Finset (Link4D L)} (hBC : B ⊆ C)
    (U : GaugeConfig N L) :
    (blockHeatBathKernel N β B ∘ₖ blockHeatBathKernel N β C) U =
      blockHeatBathKernel N β C U := by
  apply Measure.ext
  intro A hA
  rw [ProbabilityTheory.Kernel.comp_apply' _ _ _ hA]
  exact (isSpecification_WilsonBlockHeatBath N L β).lintegral_apply hBC U hA

/-- Nested expectation consistency for every boundary configuration, now a
direct consequence of the general measure-valued specification. -/
theorem blockHeatBath_nested (N : ℕ) {L : Fin 4 → ℕ}
    [∀ μ, NeZero (L μ)] (β : ℝ) {B C : Finset (Link4D L)} (hBC : B ⊆ C)
    {F : GaugeConfig N L → ℝ} (hF : Continuous F) (U : GaugeConfig N L) :
    blockHeatBath N β C (blockHeatBath N β B F) U = blockHeatBath N β C F U := by
  have he := congrArg (fun μ : Measure (GaugeConfig N L) => ∫ X, F X ∂μ)
    (blockHeatBathKernel_nested N β hBC U)
  have hf : Integrable F ((blockHeatBathKernel N β B ∘ₖ blockHeatBathKernel N β C) U) :=
    hF.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [ProbabilityTheory.Kernel.integral_comp hf] at he
  simp_rw [integral_blockHeatBathKernel N β B _ hF] at he
  rw [integral_blockHeatBathKernel N β C U (continuous_blockHeatBath N β B hF),
    integral_blockHeatBathKernel N β C U hF] at he
  exact he

/-- Updating no links is the identity transition. -/
theorem blockHeatBathKernel_empty (N : ℕ) {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (β : ℝ) (U : GaugeConfig N L) :
    blockHeatBathKernel N β ∅ U = Measure.dirac U := by
  apply MeasureTheory.ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro F
  rw [integral_blockHeatBathKernel N β ∅ U F.continuous, integral_dirac]
  exact blockHeatBath_of_indep N β ∅ (fun W X => by
    congr 1) U

/-- Updating every link samples the full Wilson distribution independently
of the boundary configuration. -/
theorem blockHeatBathKernel_univ (N : ℕ) {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (β : ℝ) (U : GaugeConfig N L) :
    blockHeatBathKernel N β Finset.univ U = wilsonMeasure N L β := by
  have hs (W : GaugeConfig N L) : spliceConfig Finset.univ W U = W := by
    funext e
    exact Finset.piecewise_eq_of_mem Finset.univ W U (Finset.mem_univ e)
  change blockHeatBathMeasure N β Finset.univ U = wilsonMeasure N L β
  unfold blockHeatBathMeasure blockHeatBathDensity blockPartition wilsonMeasure
    wilsonDensityENN partitionFunction
  simp_rw [hs]
  exact Measure.map_id

/-- Stationarity is the general specification consistency law with outer block
equal to all links. Thus the subsequent mixing application uses the general
specification directly. -/
theorem blockHeatBathKernel_stationary (N : ℕ) {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (β : ℝ) (B : Finset (Link4D L)) :
    blockHeatBathKernel N β B ∘ₘ wilsonMeasure N L β = wilsonMeasure N L β := by
  have he := blockHeatBathKernel_nested N β (Finset.subset_univ B) (1 : GaugeConfig N L)
  rw [ProbabilityTheory.Kernel.comp_apply, blockHeatBathKernel_univ] at he
  exact he

/-- Stationarity of the Wilson integral, from the native measure equality. -/
theorem integral_wilsonMeasure_blockHeatBath (N : ℕ) {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (β : ℝ) (B : Finset (Link4D L)) {F : GaugeConfig N L → ℝ} (hF : Continuous F) :
    ∫ U, blockHeatBath N β B F U ∂(wilsonMeasure N L β) =
      ∫ U, F U ∂(wilsonMeasure N L β) := by
  have he := congrArg (fun m : Measure (GaugeConfig N L) => ∫ X, F X ∂m)
    (blockHeatBathKernel_stationary N β B)
  let μ := wilsonMeasure N L β
  let κ := blockHeatBathKernel N β B
  have hf : Integrable (fun p : GaugeConfig N L × GaugeConfig N L => F p.2) (μ ⊗ₘ κ) :=
    (hF.comp continuous_snd).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  change (∫ X, F X ∂(κ ∘ₘ μ)) = ∫ X, F X ∂μ at he
  rw [← Measure.snd_compProd, Measure.snd,
    integral_map measurable_snd.aemeasurable hF.aestronglyMeasurable,
    Measure.integral_compProd hf] at he
  change (∫ a, ∫ b, F b ∂(blockHeatBathKernel N β B a) ∂μ) = ∫ X, F X ∂μ at he
  simp_rw [integral_blockHeatBathKernel N β B _ hF] at he
  exact he

/-- `L²(wilsonMeasure N L β)` contraction of `blockHeatBath N β B`. -/
theorem integral_wilsonMeasure_sq_blockHeatBath_le (N : ℕ) {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (β : ℝ) (B : Finset (Link4D L)) {F : GaugeConfig N L → ℝ} (hF : Continuous F) :
    ∫ U, (blockHeatBath N β B F U) ^ 2 ∂(wilsonMeasure N L β) ≤
      ∫ U, (F U) ^ 2 ∂(wilsonMeasure N L β) := by
  have hc1 : Continuous (fun U : GaugeConfig N L => (blockHeatBath N β B F U) ^ 2) :=
    (continuous_blockHeatBath N β B hF).pow 2
  have hc2 : Continuous (fun U : GaugeConfig N L =>
      blockHeatBath N β B (fun X => (F X) ^ 2) U) :=
    continuous_blockHeatBath N β B (hF.pow 2)
  have hi1 : Integrable (fun U => (blockHeatBath N β B F U) ^ 2) (wilsonMeasure N L β) :=
    hc1.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hi2 : Integrable (fun U => blockHeatBath N β B (fun X => (F X) ^ 2) U)
      (wilsonMeasure N L β) :=
    hc2.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  calc
    ∫ U, (blockHeatBath N β B F U) ^ 2 ∂(wilsonMeasure N L β)
        ≤ ∫ U, blockHeatBath N β B (fun X => (F X) ^ 2) U ∂(wilsonMeasure N L β) :=
          integral_mono hi1 hi2 (sq_blockHeatBath_le N β B hF)
    _ = ∫ U, (F U) ^ 2 ∂(wilsonMeasure N L β) :=
          integral_wilsonMeasure_blockHeatBath N β B (hF.pow 2)

/-- DLR invariance in the existing measure-valued Gibbs interface. -/
theorem isGibbsMeasure_WilsonBlockHeatBath (N : ℕ) (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)]
    (β : ℝ) :
    TruthMines.Core.Probability.StatMech.IsGibbsMeasure (blockHeatBathMeasure N β)
      (wilsonMeasure N L β) := by
  constructor
  · infer_instance
  · intro B A hA
    have h := congrArg (fun m : Measure (GaugeConfig N L) => m A)
      (blockHeatBathKernel_stationary N β B)
    change (wilsonMeasure N L β).bind (blockHeatBathMeasure N β B) A = wilsonMeasure N L β A at h
    rw [Measure.bind_apply hA (measurable_blockHeatBathMeasure N β B).aemeasurable] at h
    exact h

/-- The probability kernel gives the conditional Wilson probability of every
Borel event, given the exterior links, in the existing DLR interface. -/
theorem wilsonMeasure_condExp_block (N : ℕ) {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (β : ℝ) (B : Finset (Link4D L)) {A : Set (GaugeConfig N L)} (hA : MeasurableSet A) :
    (wilsonMeasure N L β)[A.indicator (fun _ => (1 : ℝ)) | cylinderEvents (B : Set (Link4D L))ᶜ]
      =ᵐ[wilsonMeasure N L β] fun U => (blockHeatBathKernel N β B U).real A :=
  (TruthMines.Core.Probability.StatMech.isGibbsMeasure_iff_condExp
    (isSpecification_WilsonBlockHeatBath N L β)).mp
    (isGibbsMeasure_WilsonBlockHeatBath N L β) B A hA

end TruthMines.Core.MeasureTheory.GaugeTheory
