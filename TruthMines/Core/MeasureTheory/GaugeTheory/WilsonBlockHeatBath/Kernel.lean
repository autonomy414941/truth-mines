module

public import Mathlib.Logic.Function.DependsOn
public import Mathlib.MeasureTheory.Integral.Prod
public import TruthMines.Core.MeasureTheory.GaugeTheory.FiniteVolumeWilsonMeasure
public import TruthMines.Core.MeasureTheory.GaugeTheory.WilsonPlaquetteAction

/-!
# Gauge-covariant Wilson block heat-bath operators

The actual conditional weighted Haar integral on a periodic four-dimensional
SU(N) lattice, with continuity, positivity, idempotence, reversibility for
continuous real observables, locality, gauge equivariance, and independent
block factorization. The finite-volume Gibbs resampling construction is the
one described in Georgii, *Gibbs Measures and Phase Transitions* (2nd ed.),
Definition 1.23 and Section 1.3. No uniform mixing rate is asserted here.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.Core.MeasureTheory.GaugeTheory

open _root_.MeasureTheory Filter Finset Set
open scoped BigOperators ENNReal

/-! ## Section 1: Finite-Block Splice Configurations, Collar Geometry, and Block Heat-Bath -/

local instance instIsInvInvariantConfigHaar (N : ℕ) (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)] :
    Measure.IsInvInvariant (configHaar N L) := by
  unfold configHaar
  infer_instance

/-- Configuration obtained by taking links from `W` on `B` and from `U` on `Bᶜ`. -/
abbrev spliceConfig {N : ℕ} {L : Fin 4 → ℕ}
    (B : Finset (Link4D L)) (W U : GaugeConfig N L) : GaugeConfig N L :=
  B.piecewise W U

theorem spliceConfig_mul_left {N : ℕ} {L : Fin 4 → ℕ}
    (B : Finset (Link4D L)) (U R : GaugeConfig N L) :
    spliceConfig B (U * R) U = U * spliceConfig B R 1 := by
  funext e
  by_cases he : e ∈ B <;> simp [spliceConfig, Finset.piecewise, he]

theorem spliceConfig_inv_one {N : ℕ} {L : Fin 4 → ℕ}
    (B : Finset (Link4D L)) (R : GaugeConfig N L) :
    spliceConfig B R⁻¹ 1 = (spliceConfig B R 1)⁻¹ := by
  funext e
  by_cases he : e ∈ B <;> simp [spliceConfig, Finset.piecewise, he]

theorem spliceConfig_comm_of_disjoint {N : ℕ} {L : Fin 4 → ℕ}
    {B₁ B₂ : Finset (Link4D L)} (hdisj : Disjoint B₁ B₂) (W₁ W₂ U : GaugeConfig N L) :
    spliceConfig B₁ W₁ (spliceConfig B₂ W₂ U) = spliceConfig B₂ W₂ (spliceConfig B₁ W₁ U) := by
  funext e
  by_cases h1 : e ∈ B₁
  · have h2 : e ∉ B₂ := Finset.disjoint_left.mp hdisj h1
    simp [spliceConfig, Finset.piecewise, h1, h2]
  · by_cases h2 : e ∈ B₂ <;> simp [spliceConfig, Finset.piecewise, h1, h2]

theorem spliceConfig_union_of_disjoint {N : ℕ} {L : Fin 4 → ℕ}
    {B₁ B₂ : Finset (Link4D L)} (hdisj : Disjoint B₁ B₂) (W₁ W₂ U : GaugeConfig N L) :
    spliceConfig B₁ (spliceConfig B₂ W₂ W₁) (spliceConfig B₂ W₁ U) =
      spliceConfig (B₁ ∪ B₂) W₁ U := by
  funext e
  by_cases h1 : e ∈ B₁
  · have h2 : e ∉ B₂ := Finset.disjoint_left.mp hdisj h1
    simp [spliceConfig, Finset.piecewise, h1, h2]
  · by_cases h2 : e ∈ B₂ <;> simp [spliceConfig, Finset.piecewise, h1, h2]

theorem continuous_spliceConfig {N : ℕ} {L : Fin 4 → ℕ} (B : Finset (Link4D L)) :
    Continuous (fun p : GaugeConfig N L × GaugeConfig N L => spliceConfig B p.1 p.2) := by
  refine continuous_pi fun e => ?_
  by_cases he : e ∈ B
  · have h : (fun p : GaugeConfig N L × GaugeConfig N L => spliceConfig B p.1 p.2 e) =
        fun p => p.1 e := by
      funext p; simp [spliceConfig, Finset.piecewise, he]
    rw [h]
    exact (continuous_apply e).comp continuous_fst
  · have h : (fun p : GaugeConfig N L × GaugeConfig N L => spliceConfig B p.1 p.2 e) =
        fun p => p.2 e := by
      funext p; simp [spliceConfig, Finset.piecewise, he]
    rw [h]
    exact (continuous_apply e).comp continuous_snd

/-- Unoriented boundary link support, from the canonical four edge occurrences. -/
abbrev plaquetteEdgeSet {L : Fin 4 → ℕ} (p : Plaquette4D L) : Finset (Link4D L) :=
  Finset.univ.image (WilsonGradient.plaquetteEdge p)

private theorem plaquetteHolonomy_congr {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    {U V : GaugeConfig N L} (p : Plaquette4D L)
    (h : ∀ e ∈ plaquetteEdgeSet p, U e = V e) :
    plaquetteHolonomy U p = plaquetteHolonomy V p :=
  WilsonPolymer.plaquetteHolonomy_eq_of_edge_agreement p
    (fun i => h _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩))

private theorem mem_sourceFaces_iff_not_disjoint {L : Fin 4 → ℕ}
    [∀ μ, NeZero (L μ)] (B : Finset (Link4D L)) (p : Plaquette4D L) :
    p ∈ WilsonPolymer.sourceFaces B ↔ ¬Disjoint (plaquetteEdgeSet p) B := by
  rw [WilsonPolymer.mem_sourceFaces, Finset.not_disjoint_iff]
  constructor
  · rintro ⟨i, hi⟩
    exact ⟨_, Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩, hi⟩
  · rintro ⟨e, he, hB⟩
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp he
    exact ⟨i, hB⟩

/-- Exterior collar of a link block `B`: links outside `B` that share an elementary 4D plaquette
with at least one link in `B`. -/
def collarLinks {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] (B : Finset (Link4D L)) : Finset (Link4D L) :=
  WilsonPolymer.occupiedLinks (WilsonPolymer.sourceFaces B) \ B

private theorem collarLinks_eq_filter {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (B : Finset (Link4D L)) : collarLinks B =
      (Finset.univ.filter (fun p : Plaquette4D L => ¬Disjoint (plaquetteEdgeSet p) B)).biUnion
        plaquetteEdgeSet \ B := by
  have he : WilsonPolymer.sourceFaces B =
      Finset.univ.filter (fun p : Plaquette4D L => ¬Disjoint (plaquetteEdgeSet p) B) := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and,
      mem_sourceFaces_iff_not_disjoint]
  simp only [collarLinks, WilsonPolymer.occupiedLinks, he]

theorem disjoint_collarLinks {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] (B : Finset (Link4D L)) :
    Disjoint B (collarLinks B) :=
  Finset.disjoint_left.mpr fun _ heB heC => (Finset.mem_sdiff.mp heC).2 heB

private theorem integrable_boltzmann_mul {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (β : ℝ) (B : Finset (Link4D L)) (U : GaugeConfig N L)
    {F : GaugeConfig N L → ℝ} (hF : Continuous F) :
    Integrable (fun W : GaugeConfig N L =>
      boltzmannWeight β (spliceConfig B W U) * F (spliceConfig B W U)) (configHaar N L) := by
  have hcW : Continuous (fun W : GaugeConfig N L => spliceConfig B W U) :=
    (continuous_spliceConfig B).comp (continuous_id.prodMk continuous_const)
  have hc : Continuous (fun W : GaugeConfig N L =>
      boltzmannWeight β (spliceConfig B W U) * F (spliceConfig B W U)) :=
    ((continuous_boltzmannWeight β).comp hcW).mul (hF.comp hcW)
  exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- Unnormalized conditional Boltzmann partition integral on block `B` given exterior `U`. -/
def blockPartition (N : ℕ) {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (β : ℝ) (B : Finset (Link4D L)) (U : GaugeConfig N L) : ℝ :=
  ∫ W : GaugeConfig N L, boltzmannWeight β (spliceConfig B W U) ∂(configHaar N L)

theorem blockPartition_pos (N : ℕ) {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (β : ℝ) (B : Finset (Link4D L)) (U : GaugeConfig N L) :
    0 < blockPartition N β B U := by
  unfold blockPartition
  have hcont : Continuous (fun W : GaugeConfig N L => boltzmannWeight β (spliceConfig B W U)) :=
    (continuous_boltzmannWeight β).comp
      (continuous_spliceConfig B |>.comp (continuous_id.prodMk continuous_const))
  have hint : Integrable (fun W : GaugeConfig N L => boltzmannWeight β (spliceConfig B W U))
      (configHaar N L) :=
    hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  obtain ⟨W₀, -, hmin⟩ := isCompact_univ.exists_isMinOn univ_nonempty hcont.continuousOn
  have hpos₀ : 0 < boltzmannWeight β (spliceConfig B W₀ U) := boltzmannWeight_pos β _
  have hle := integral_mono (integrable_const (boltzmannWeight β (spliceConfig B W₀ U))) hint
    (fun W => hmin (mem_univ W))
  simp only [integral_const, Measure.real, measure_univ, ENNReal.toReal_one, smul_eq_mul,
    one_mul] at hle
  exact lt_of_lt_of_le hpos₀ hle

theorem continuous_blockPartition (N : ℕ) {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (β : ℝ) (B : Finset (Link4D L)) :
    Continuous (blockPartition N β B) := by
  unfold blockPartition
  have hc : Continuous (fun p : GaugeConfig N L × GaugeConfig N L =>
      boltzmannWeight β (spliceConfig B p.2 p.1)) :=
    (continuous_boltzmannWeight β).comp
      ((continuous_spliceConfig B).comp (continuous_snd.prodMk continuous_fst))
  simpa only [Measure.restrict_univ] using
    (continuous_parametric_integral_of_continuous (μ := configHaar N L) (s := Set.univ)
      hc isCompact_univ)

/-- Finite-volume conditional Wilson expectation (block heat-bath operator) resampling `B`. -/
def blockHeatBath (N : ℕ) {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (β : ℝ) (B : Finset (Link4D L)) (F : GaugeConfig N L → ℝ) (U : GaugeConfig N L) : ℝ :=
  (∫ W : GaugeConfig N L,
      boltzmannWeight β (spliceConfig B W U) * F (spliceConfig B W U) ∂(configHaar N L)) /
    blockPartition N β B U

theorem continuous_blockHeatBath (N : ℕ) {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (β : ℝ) (B : Finset (Link4D L)) {F : GaugeConfig N L → ℝ} (hF : Continuous F) :
    Continuous (blockHeatBath N β B F) := by
  unfold blockHeatBath
  have hc : Continuous (fun p : GaugeConfig N L × GaugeConfig N L =>
      boltzmannWeight β (spliceConfig B p.2 p.1) * F (spliceConfig B p.2 p.1)) :=
    (((continuous_boltzmannWeight β).comp
      ((continuous_spliceConfig B).comp (continuous_snd.prodMk continuous_fst)))).mul
      (hF.comp ((continuous_spliceConfig B).comp (continuous_snd.prodMk continuous_fst)))
  have hnum : Continuous (fun U : GaugeConfig N L =>
      ∫ W : GaugeConfig N L,
        boltzmannWeight β (spliceConfig B W U) * F (spliceConfig B W U) ∂(configHaar N L)) := by
    simpa only [Measure.restrict_univ] using
      (continuous_parametric_integral_of_continuous (μ := configHaar N L) (s := Set.univ)
        hc isCompact_univ)
  exact hnum.div (continuous_blockPartition N β B) fun U => (blockPartition_pos N β B U).ne'

@[simp]
theorem blockHeatBath_const (N : ℕ) {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (β : ℝ) (B : Finset (Link4D L)) (c : ℝ) (U : GaugeConfig N L) :
    blockHeatBath N β B (fun _ => c) U = c := by
  unfold blockHeatBath
  rw [integral_mul_const]
  exact mul_div_cancel_left₀ c (blockPartition_pos N β B U).ne'

theorem blockHeatBath_add (N : ℕ) {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (β : ℝ) (B : Finset (Link4D L)) {F G : GaugeConfig N L → ℝ}
    (hF : Continuous F) (hG : Continuous G) (U : GaugeConfig N L) :
    blockHeatBath N β B (fun X => F X + G X) U =
      blockHeatBath N β B F U + blockHeatBath N β B G U := by
  unfold blockHeatBath
  have hiF := integrable_boltzmann_mul β B U hF
  have hiG := integrable_boltzmann_mul β B U hG
  simp_rw [mul_add]
  rw [integral_add hiF hiG, add_div]

theorem blockHeatBath_sub (N : ℕ) {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (β : ℝ) (B : Finset (Link4D L)) {F G : GaugeConfig N L → ℝ}
    (hF : Continuous F) (hG : Continuous G) (U : GaugeConfig N L) :
    blockHeatBath N β B (fun X => F X - G X) U =
      blockHeatBath N β B F U - blockHeatBath N β B G U := by
  unfold blockHeatBath
  have hiF := integrable_boltzmann_mul β B U hF
  have hiG := integrable_boltzmann_mul β B U hG
  simp_rw [mul_sub]
  rw [integral_sub hiF hiG, sub_div]

theorem blockHeatBath_const_mul (N : ℕ) {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (β : ℝ) (B : Finset (Link4D L)) (c : ℝ) (F : GaugeConfig N L → ℝ) (U : GaugeConfig N L) :
    blockHeatBath N β B (fun X => c * F X) U = c * blockHeatBath N β B F U := by
  unfold blockHeatBath
  have hrew : (fun W : GaugeConfig N L =>
      boltzmannWeight β (spliceConfig B W U) * (c * F (spliceConfig B W U))) =
      fun W => c * (boltzmannWeight β (spliceConfig B W U) * F (spliceConfig B W U)) := by
    funext W
    exact mul_left_comm _ _ _
  rw [hrew, integral_const_mul, mul_div_assoc]

theorem blockHeatBath_spliceConfig_right (N : ℕ) {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (β : ℝ) (B : Finset (Link4D L)) (F : GaugeConfig N L → ℝ) (W₀ U : GaugeConfig N L) :
    blockHeatBath N β B F (spliceConfig B W₀ U) = blockHeatBath N β B F U := by
  simp only [blockHeatBath, blockPartition, Finset.piecewise_idem_right]

theorem blockHeatBath_of_indep (N : ℕ) {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (β : ℝ) (B : Finset (Link4D L)) {G : GaugeConfig N L → ℝ}
    (hG : ∀ W U : GaugeConfig N L, G (spliceConfig B W U) = G U) (U : GaugeConfig N L) :
    blockHeatBath N β B G U = G U := by
  unfold blockHeatBath
  simp_rw [hG _ U]
  rw [integral_mul_const]
  exact mul_div_cancel_left₀ _ (blockPartition_pos N β B U).ne'

theorem blockHeatBath_idem (N : ℕ) {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (β : ℝ) (B : Finset (Link4D L)) (F : GaugeConfig N L → ℝ) (U : GaugeConfig N L) :
    blockHeatBath N β B (blockHeatBath N β B F) U = blockHeatBath N β B F U :=
  blockHeatBath_of_indep N β B (blockHeatBath_spliceConfig_right N β B F) U

theorem blockHeatBath_mul_right_of_indep (N : ℕ) {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (β : ℝ) (B : Finset (Link4D L)) (F : GaugeConfig N L → ℝ) {G : GaugeConfig N L → ℝ}
    (hG : ∀ W U : GaugeConfig N L, G (spliceConfig B W U) = G U) (U : GaugeConfig N L) :
    blockHeatBath N β B (fun X => F X * G X) U = blockHeatBath N β B F U * G U := by
  unfold blockHeatBath
  simp_rw [hG _ U, ← mul_assoc]
  rw [integral_mul_const, mul_div_right_comm]

theorem blockHeatBath_mul_left_of_indep (N : ℕ) {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (β : ℝ) (B : Finset (Link4D L)) {F : GaugeConfig N L → ℝ}
    (hF : ∀ W U : GaugeConfig N L, F (spliceConfig B W U) = F U)
    (G : GaugeConfig N L → ℝ) (U : GaugeConfig N L) :
    blockHeatBath N β B (fun X => F X * G X) U = F U * blockHeatBath N β B G U := by
  simp_rw [mul_comm (F _)]
  rw [blockHeatBath_mul_right_of_indep N β B G hF U, mul_comm]

theorem blockHeatBath_nonneg (N : ℕ) {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (β : ℝ) (B : Finset (Link4D L)) {F : GaugeConfig N L → ℝ}
    (hF : ∀ X, 0 ≤ F X) (U : GaugeConfig N L) :
    0 ≤ blockHeatBath N β B F U := by
  unfold blockHeatBath
  refine div_nonneg (integral_nonneg fun W => ?_) (blockPartition_pos N β B U).le
  exact mul_nonneg (boltzmannWeight_pos β _).le (hF _)

theorem blockHeatBath_mono (N : ℕ) {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (β : ℝ) (B : Finset (Link4D L)) {F G : GaugeConfig N L → ℝ}
    (hF : Continuous F) (hG : Continuous G) (hFG : ∀ X, F X ≤ G X) (U : GaugeConfig N L) :
    blockHeatBath N β B F U ≤ blockHeatBath N β B G U := by
  have h0 : 0 ≤ blockHeatBath N β B (fun X => G X - F X) U :=
    blockHeatBath_nonneg N β B (fun X => sub_nonneg.mpr (hFG X)) U
  rw [blockHeatBath_sub N β B hG hF U] at h0
  linarith

/-- Pointwise conditional Jensen inequality `(Π_B F)^2 ≤ Π_B (F^2)`. -/
theorem sq_blockHeatBath_le (N : ℕ) {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (β : ℝ) (B : Finset (Link4D L)) {F : GaugeConfig N L → ℝ}
    (hF : Continuous F) (U : GaugeConfig N L) :
    (blockHeatBath N β B F U) ^ 2 ≤ blockHeatBath N β B (fun X => (F X) ^ 2) U := by
  set m : ℝ := blockHeatBath N β B F U
  have hnonneg : 0 ≤ blockHeatBath N β B (fun X => (F X - m) ^ 2) U :=
    blockHeatBath_nonneg N β B (fun X => sq_nonneg (F X - m)) U
  have hf2 : Continuous (fun X : GaugeConfig N L => (F X) ^ 2) := hF.pow 2
  have h2mF : Continuous (fun X : GaugeConfig N L => (2 * m) * F X) := continuous_const.mul hF
  have hsub : Continuous (fun X : GaugeConfig N L => (F X) ^ 2 - (2 * m) * F X) := hf2.sub h2mF
  have hexp : (fun X : GaugeConfig N L => (F X - m) ^ 2) =
      fun X => ((F X) ^ 2 - (2 * m) * F X) + m ^ 2 := by
    funext X; ring
  rw [hexp,
    blockHeatBath_add N β B (F := fun X => (F X) ^ 2 - (2 * m) * F X) (G := fun _ => m ^ 2)
      hsub continuous_const U,
    blockHeatBath_sub N β B (F := fun X => (F X) ^ 2) (G := fun X => (2 * m) * F X)
      hf2 h2mF U,
    blockHeatBath_const_mul N β B (2 * m) F U,
    blockHeatBath_const N β B (m ^ 2) U] at hnonneg
  change 0 ≤ blockHeatBath N β B (fun X => (F X) ^ 2) U - 2 * m * m + m ^ 2 at hnonneg
  linarith

theorem wilsonAction_eq_sum_plaquetteDefect {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (β : ℝ) (U : GaugeConfig N L) :
    wilsonAction β U = β * ∑ p : Plaquette4D L, WilsonPolymer.plaquetteActionDefect U p :=
  rfl

theorem plaquetteDefect_congr {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    {U V : GaugeConfig N L} (p : Plaquette4D L)
    (h : ∀ e ∈ plaquetteEdgeSet p, U e = V e) :
    WilsonPolymer.plaquetteActionDefect U p = WilsonPolymer.plaquetteActionDefect V p := by
  unfold WilsonPolymer.plaquetteActionDefect
  rw [plaquetteHolonomy_congr p h]

/-- Local action decomposition separating plaquettes touching `B` from plaquettes disjoint from `B`:
if `U₁` and `U₂` agree on `collarLinks B`, the ratio of Boltzmann weights for `spliceConfig B W U₁`
and `spliceConfig B W U₂` is independent of `W`. -/
theorem boltzmannWeight_spliceConfig_mul_swap {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (β : ℝ) (B : Finset (Link4D L)) {U₁ U₂ : GaugeConfig N L}
    (hcol : ∀ e ∈ collarLinks B, U₁ e = U₂ e) (W₁ W₂ : GaugeConfig N L) :
    boltzmannWeight β (spliceConfig B W₁ U₁) * boltzmannWeight β (spliceConfig B W₂ U₂) =
      boltzmannWeight β (spliceConfig B W₁ U₂) * boltzmannWeight β (spliceConfig B W₂ U₁) := by
  unfold boltzmannWeight
  rw [← Real.exp_add, ← Real.exp_add]
  refine congrArg Real.exp ?_
  simp only [wilsonAction_eq_sum_plaquetteDefect]
  have hsum : ∑ p : Plaquette4D L,
      (WilsonPolymer.plaquetteActionDefect (spliceConfig B W₁ U₁) p + WilsonPolymer.plaquetteActionDefect (spliceConfig B W₂ U₂) p) =
      ∑ p : Plaquette4D L,
      (WilsonPolymer.plaquetteActionDefect (spliceConfig B W₁ U₂) p + WilsonPolymer.plaquetteActionDefect (spliceConfig B W₂ U₁) p) := by
    refine Finset.sum_congr rfl fun p _ => ?_
    by_cases hdisj : Disjoint (plaquetteEdgeSet p) B
    · have hp₁ : WilsonPolymer.plaquetteActionDefect (spliceConfig B W₁ U₁) p =
          WilsonPolymer.plaquetteActionDefect (spliceConfig B W₂ U₁) p :=
        plaquetteDefect_congr p fun e he => by
          simp [spliceConfig, Finset.piecewise, Finset.disjoint_left.mp hdisj he]
      have hp₂ : WilsonPolymer.plaquetteActionDefect (spliceConfig B W₂ U₂) p =
          WilsonPolymer.plaquetteActionDefect (spliceConfig B W₁ U₂) p :=
        plaquetteDefect_congr p fun e he => by
          simp [spliceConfig, Finset.piecewise, Finset.disjoint_left.mp hdisj he]
      rw [hp₁, hp₂, add_comm]
    · have hp₁ : WilsonPolymer.plaquetteActionDefect (spliceConfig B W₁ U₁) p =
          WilsonPolymer.plaquetteActionDefect (spliceConfig B W₁ U₂) p := by
        refine plaquetteDefect_congr p fun e he => ?_
        by_cases heB : e ∈ B
        · simp [spliceConfig, Finset.piecewise, heB]
        · simp only [spliceConfig, Finset.piecewise, heB, ↓reduceIte]
          apply hcol e
          simp only [collarLinks_eq_filter, Finset.mem_sdiff, Finset.mem_biUnion, Finset.mem_filter,
            Finset.mem_univ, true_and]
          exact ⟨⟨p, hdisj, he⟩, heB⟩
      have hp₂ : WilsonPolymer.plaquetteActionDefect (spliceConfig B W₂ U₂) p =
          WilsonPolymer.plaquetteActionDefect (spliceConfig B W₂ U₁) p := by
        refine plaquetteDefect_congr p fun e he => ?_
        by_cases heB : e ∈ B
        · simp [spliceConfig, Finset.piecewise, heB]
        · simp only [spliceConfig, Finset.piecewise, heB, ↓reduceIte]
          exact (hcol e (by
            simp only [collarLinks_eq_filter, Finset.mem_sdiff, Finset.mem_biUnion, Finset.mem_filter,
              Finset.mem_univ, true_and]
            exact ⟨⟨p, hdisj, he⟩, heB⟩)).symm
      rw [hp₁, hp₂]
  have hlin (a b : GaugeConfig N L) :
      -(β * ∑ p : Plaquette4D L, WilsonPolymer.plaquetteActionDefect a p) +
        -(β * ∑ p : Plaquette4D L, WilsonPolymer.plaquetteActionDefect b p) =
      -(β * ∑ p : Plaquette4D L, (WilsonPolymer.plaquetteActionDefect a p + WilsonPolymer.plaquetteActionDefect b p)) := by
    rw [Finset.sum_add_distrib]; ring
  rw [hlin, hlin, hsum]

/-- Support propagation under `blockHeatBath`: if `F` depends only on `S`, then
`blockHeatBath N β B F` depends only on `(S \ B) ∪ collarLinks B`. -/
theorem dependsOn_blockHeatBath (N : ℕ) {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (β : ℝ) (B : Finset (Link4D L)) {F : GaugeConfig N L → ℝ}
    {S : Finset (Link4D L)} (hS : DependsOn F (S : Set (Link4D L))) :
    DependsOn (blockHeatBath N β B F)
      (((S \ B) ∪ collarLinks B : Finset (Link4D L)) : Set (Link4D L)) := by
  intro U₁ U₂ hU
  have hcol : ∀ e ∈ collarLinks B, U₁ e = U₂ e := fun e he =>
    hU e (by simp [he])
  have hF_eq : ∀ W : GaugeConfig N L, F (spliceConfig B W U₁) = F (spliceConfig B W U₂) := by
    intro W
    refine hS fun e he => ?_
    by_cases heB : e ∈ B
    · simp [spliceConfig, Finset.piecewise, heB]
    · simp only [spliceConfig, Finset.piecewise, heB, ↓reduceIte]
      exact hU e (by simp [Finset.mem_coe.mp he, heB])
  unfold blockHeatBath
  rw [div_eq_div_iff (blockPartition_pos N β B U₁).ne' (blockPartition_pos N β B U₂).ne']
  unfold blockPartition
  have hL_prod :
      (∫ W₁ : GaugeConfig N L,
          boltzmannWeight β (spliceConfig B W₁ U₁) * F (spliceConfig B W₁ U₁) ∂(configHaar N L)) *
        (∫ W₂ : GaugeConfig N L,
          boltzmannWeight β (spliceConfig B W₂ U₂) ∂(configHaar N L)) =
      ∫ W₁ : GaugeConfig N L,
        (∫ W₂ : GaugeConfig N L,
          (boltzmannWeight β (spliceConfig B W₁ U₁) * F (spliceConfig B W₁ U₁)) *
            boltzmannWeight β (spliceConfig B W₂ U₂) ∂(configHaar N L)) ∂(configHaar N L) := by
    rw [← integral_mul_const]
    refine integral_congr_ae (Eventually.of_forall fun W₁ => ?_)
    dsimp only
    rw [← integral_const_mul]
  have hR_prod :
      (∫ W₁ : GaugeConfig N L,
          boltzmannWeight β (spliceConfig B W₁ U₂) * F (spliceConfig B W₁ U₂) ∂(configHaar N L)) *
        (∫ W₂ : GaugeConfig N L,
          boltzmannWeight β (spliceConfig B W₂ U₁) ∂(configHaar N L)) =
      ∫ W₁ : GaugeConfig N L,
        (∫ W₂ : GaugeConfig N L,
          (boltzmannWeight β (spliceConfig B W₁ U₂) * F (spliceConfig B W₁ U₂)) *
            boltzmannWeight β (spliceConfig B W₂ U₁) ∂(configHaar N L)) ∂(configHaar N L) := by
    rw [← integral_mul_const]
    refine integral_congr_ae (Eventually.of_forall fun W₁ => ?_)
    dsimp only
    rw [← integral_const_mul]
  rw [hL_prod, hR_prod]
  refine integral_congr_ae (Eventually.of_forall fun W₁ => ?_)
  dsimp only
  refine integral_congr_ae (Eventually.of_forall fun W₂ => ?_)
  dsimp only
  rw [hF_eq W₁]
  have hswap := boltzmannWeight_spliceConfig_mul_swap β B hcol W₁ W₂
  linear_combination F (spliceConfig B W₁ U₂) * hswap

/-! ## Section 2: Global `SU(N)` Gauge Equivariance and Star-Box Interior Gauge Invariance -/

/-- Exact local SU(N) gauge invariance on the periodic lattice, for any
observable codomain. The domain differs from infinite-lattice observables. -/
def IsGaugeInvariant {N : ℕ} {L : Fin 4 → ℕ} {E : Type*} (F : GaugeConfig N L → E) : Prop :=
  ∀ (g : Site4D L → SUN N) (U : GaugeConfig N L), F (gaugeTransform g U) = F U

theorem boltzmannWeight_gaugeTransform {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (β : ℝ) (g : Site4D L → SUN N) (U : GaugeConfig N L) :
    boltzmannWeight β (gaugeTransform g U) = boltzmannWeight β U := by
  simp only [boltzmannWeight, wilsonAction_gaugeTransform]

theorem spliceConfig_gaugeTransform {N : ℕ} {L : Fin 4 → ℕ}
    (B : Finset (Link4D L)) (g : Site4D L → SUN N) (W U : GaugeConfig N L) :
    spliceConfig B (gaugeTransform g W) (gaugeTransform g U) =
      gaugeTransform g (spliceConfig B W U) := by
  funext e
  by_cases he : e ∈ B <;> simp [spliceConfig, Finset.piecewise, gaugeTransform, he]

theorem integral_configHaar_gaugeTransform {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (g : Site4D L → SUN N) (f : GaugeConfig N L → ℝ) :
    ∫ W : GaugeConfig N L, f (gaugeTransform g W) ∂(configHaar N L) =
      ∫ W : GaugeConfig N L, f W ∂(configHaar N L) := by
  let a : GaugeConfig N L := fun e => g e.1
  let d : GaugeConfig N L := fun e => (g (shiftSite e.1 e.2))⁻¹
  let e := (MeasurableEquiv.mulLeft a).trans (MeasurableEquiv.mulRight d)
  have he : MeasurePreserving e (configHaar N L) (configHaar N L) := by
    change MeasurePreserving (gaugeTransform g) (configHaar N L) (configHaar N L)
    simpa only [wilsonMeasure_zero] using (measurePreserving_gaugeTransform_wilsonMeasure 0 g)
  exact he.integral_comp' f

theorem blockPartition_gaugeTransform (N : ℕ) {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (β : ℝ) (B : Finset (Link4D L)) (g : Site4D L → SUN N) (U : GaugeConfig N L) :
    blockPartition N β B (gaugeTransform g U) = blockPartition N β B U := by
  unfold blockPartition
  rw [← integral_configHaar_gaugeTransform g
    (fun W => boltzmannWeight β (spliceConfig B W (gaugeTransform g U)))]
  simp_rw [spliceConfig_gaugeTransform, boltzmannWeight_gaugeTransform]

/-- Global 4D `SU(N)` gauge equivariance of `blockHeatBath`: conditioning on `gaugeTransform g U`
coincides with conditioning `F ∘ gaugeTransform g` on `U`. -/
theorem blockHeatBath_gaugeTransform (N : ℕ) {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (β : ℝ) (B : Finset (Link4D L)) (F : GaugeConfig N L → ℝ)
    (g : Site4D L → SUN N) (U : GaugeConfig N L) :
    blockHeatBath N β B F (gaugeTransform g U) =
      blockHeatBath N β B (fun X => F (gaugeTransform g X)) U := by
  unfold blockHeatBath
  rw [blockPartition_gaugeTransform N β B g U,
    ← integral_configHaar_gaugeTransform g
      (fun W => boltzmannWeight β (spliceConfig B W (gaugeTransform g U)) *
        F (spliceConfig B W (gaugeTransform g U)))]
  simp_rw [spliceConfig_gaugeTransform, boltzmannWeight_gaugeTransform]

/-- `blockHeatBath N β B` preserves exact local `SU(N)` gauge invariance for every link block `B`. -/
theorem IsGaugeInvariant.blockHeatBath {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    {F : GaugeConfig N L → ℝ} (hF : IsGaugeInvariant F)
    (β : ℝ) (B : Finset (Link4D L)) :
    IsGaugeInvariant (TruthMines.Core.MeasureTheory.GaugeTheory.blockHeatBath N β B F) := by
  intro g U
  rw [blockHeatBath_gaugeTransform]
  have hrew : (fun X : GaugeConfig N L => F (gaugeTransform g X)) = F := by
    funext X; exact hF g X
  rw [hrew]

/-- Vertex-star link block `Star(V_B)`: all directed 4D links incident to at least one interior
vertex `x ∈ V_B`. -/
def starLinks {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (V_B : Finset (Site4D L)) : Finset (Link4D L) :=
  Finset.univ.filter (fun e : Link4D L => e.1 ∈ V_B ∨ shiftSite e.1 e.2 ∈ V_B)

theorem spliceConfig_starLinks_interior_gauge {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (V_B : Finset (Site4D L)) {g : Site4D L → SUN N} (hg : ∀ x ∉ V_B, g x = 1)
    (W U : GaugeConfig N L) :
    spliceConfig (starLinks V_B) W (gaugeTransform g U) = spliceConfig (starLinks V_B) W U := by
  funext e
  by_cases he : e ∈ starLinks V_B
  · simp [spliceConfig, Finset.piecewise, he]
  · simp only [spliceConfig, Finset.piecewise, he, ↓reduceIte, gaugeTransform]
    simp only [starLinks, Finset.mem_filter, Finset.mem_univ, true_and, not_or] at he
    rw [hg e.1 he.1, hg (shiftSite e.1 e.2) he.2, one_mul, inv_one, mul_one]

/-- Exact interior `SU(N)^{V_B}` gauge invariance of the star-box heat-bath kernel:
for every observable `F` (even gauge-variant `F`) and every interior gauge field `g` trivial
outside `V_B`, `blockHeatBath N β (starLinks V_B)` absorbs `gaugeTransform g` on both its input
and its resampled interior links. -/
theorem blockHeatBath_starLinks_interior_gauge (N : ℕ) {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (β : ℝ) (V_B : Finset (Site4D L)) {g : Site4D L → SUN N} (hg : ∀ x ∉ V_B, g x = 1)
    (F : GaugeConfig N L → ℝ) (U : GaugeConfig N L) :
    blockHeatBath N β (starLinks V_B) (fun X => F (gaugeTransform g X)) U =
      blockHeatBath N β (starLinks V_B) F U := by
  rw [← blockHeatBath_gaugeTransform]
  simp only [blockHeatBath, blockPartition, spliceConfig_starLinks_interior_gauge V_B hg]

/-! ## Section 3: Exact `wilsonMeasure` DLR Stationarity, `L²` Symmetry, and Plaquette Separation -/

/-- Fundamental product-Haar block resampling symmetry exchanging `U` and `spliceConfig B W U`. -/
theorem integral_configHaar_spliceConfig {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (B : Finset (Link4D L)) {H : GaugeConfig N L → GaugeConfig N L → ℝ}
    (hH : Continuous (Function.uncurry H)) :
    ∫ U : GaugeConfig N L,
        (∫ W : GaugeConfig N L, H (spliceConfig B W U) U ∂(configHaar N L)) ∂(configHaar N L) =
      ∫ U : GaugeConfig N L,
        (∫ W : GaugeConfig N L, H U (spliceConfig B W U) ∂(configHaar N L)) ∂(configHaar N L) := by
  have hlhs1 : ∫ U : GaugeConfig N L,
        (∫ W : GaugeConfig N L, H (spliceConfig B W U) U ∂(configHaar N L)) ∂(configHaar N L) =
      ∫ U : GaugeConfig N L,
        (∫ R : GaugeConfig N L, H (U * spliceConfig B R 1) U ∂(configHaar N L)) ∂(configHaar N L) := by
    refine integral_congr_ae (Eventually.of_forall fun U => ?_)
    dsimp only
    rw [← integral_mul_left_eq_self (fun W => H (spliceConfig B W U) U) U]
    simp_rw [spliceConfig_mul_left]
  have hint_lhs : Integrable
      (Function.uncurry (fun U R : GaugeConfig N L => H (U * spliceConfig B R 1) U))
      ((configHaar N L).prod (configHaar N L)) := by
    have hc : Continuous (fun p : GaugeConfig N L × GaugeConfig N L =>
        H (p.1 * spliceConfig B p.2 1) p.1) :=
      hH.comp ((continuous_fst.mul
        ((continuous_spliceConfig B).comp (continuous_snd.prodMk continuous_const))).prodMk
        continuous_fst)
    exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hrhs1 : ∫ V : GaugeConfig N L,
        (∫ S : GaugeConfig N L, H V (spliceConfig B S V) ∂(configHaar N L)) ∂(configHaar N L) =
      ∫ V : GaugeConfig N L,
        (∫ T : GaugeConfig N L, H V (V * spliceConfig B T 1) ∂(configHaar N L)) ∂(configHaar N L) := by
    refine integral_congr_ae (Eventually.of_forall fun V => ?_)
    dsimp only
    rw [← integral_mul_left_eq_self (fun S => H V (spliceConfig B S V)) V]
    simp_rw [spliceConfig_mul_left]
  have hint_rhs : Integrable
      (Function.uncurry (fun V T : GaugeConfig N L => H V (V * spliceConfig B T 1)))
      ((configHaar N L).prod (configHaar N L)) := by
    have hc : Continuous (fun p : GaugeConfig N L × GaugeConfig N L =>
        H p.1 (p.1 * spliceConfig B p.2 1)) :=
      hH.comp (continuous_fst.prodMk (continuous_fst.mul
        ((continuous_spliceConfig B).comp (continuous_snd.prodMk continuous_const))))
    exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [hlhs1, integral_integral_swap hint_lhs, hrhs1, integral_integral_swap hint_rhs]
  rw [← integral_inv_eq_self
    (fun T => ∫ V : GaugeConfig N L, H V (V * spliceConfig B T 1) ∂(configHaar N L))
    (configHaar N L)]
  refine integral_congr_ae (Eventually.of_forall fun R => ?_)
  dsimp only
  rw [← integral_mul_right_eq_self
    (fun V => H V (V * spliceConfig B R⁻¹ 1)) (spliceConfig B R 1)]
  simp_rw [spliceConfig_inv_one, mul_inv_cancel_right]

/-- `L²(wilsonMeasure N L β)` self-adjointness of `blockHeatBath N β B`. -/
theorem integral_wilsonMeasure_blockHeatBath_mul (N : ℕ) {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (β : ℝ) (B : Finset (Link4D L)) {F G : GaugeConfig N L → ℝ}
    (hF : Continuous F) (hG : Continuous G) :
    ∫ U, blockHeatBath N β B F U * G U ∂(wilsonMeasure N L β) =
      ∫ U, F U * blockHeatBath N β B G U ∂(wilsonMeasure N L β) := by
  rw [integral_wilsonMeasure, integral_wilsonMeasure]
  unfold wilsonExpectation
  congr 1
  let H : GaugeConfig N L → GaugeConfig N L → ℝ := fun X Y =>
    (boltzmannWeight β X * F X) * ((boltzmannWeight β Y * G Y) / blockPartition N β B Y)
  have hH_cont : Continuous (Function.uncurry H) := by
    refine (((continuous_boltzmannWeight β).comp continuous_fst).mul
      (hF.comp continuous_fst)).mul
      ((((continuous_boltzmannWeight β).comp continuous_snd).mul
        (hG.comp continuous_snd)).div
        ((continuous_blockPartition N β B).comp continuous_snd) ?_)
    intro p
    exact (blockPartition_pos N β B p.2).ne'
  have hL : (fun U : GaugeConfig N L =>
        blockHeatBath N β B F U * G U * boltzmannWeight β U) =
      fun U => ∫ W : GaugeConfig N L, H (spliceConfig B W U) U ∂(configHaar N L) := by
    funext U
    dsimp only [H]
    rw [integral_mul_const]
    unfold blockHeatBath
    ring
  have hR : (fun U : GaugeConfig N L =>
        F U * blockHeatBath N β B G U * boltzmannWeight β U) =
      fun U => ∫ W : GaugeConfig N L, H U (spliceConfig B W U) ∂(configHaar N L) := by
    funext U
    have hpart_eq : ∀ W : GaugeConfig N L,
        blockPartition N β B (spliceConfig B W U) = blockPartition N β B U := by
      intro W; simp [blockPartition]
    have hint_eq : (∫ W : GaugeConfig N L, H U (spliceConfig B W U) ∂(configHaar N L)) =
        (boltzmannWeight β U * F U) *
          ((∫ W : GaugeConfig N L,
            boltzmannWeight β (spliceConfig B W U) * G (spliceConfig B W U) ∂(configHaar N L)) /
            blockPartition N β B U) := by
      dsimp only [H]
      simp_rw [hpart_eq]
      rw [integral_const_mul, integral_div]
    rw [hint_eq]
    unfold blockHeatBath
    ring
  rw [hL, hR]
  exact integral_configHaar_spliceConfig B hH_cont

/-- Disjoint double-splicing integral reduction on `configHaar N L`. -/
theorem integral_configHaar_double_splice {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    {B₁ B₂ : Finset (Link4D L)} (hdisj : Disjoint B₁ B₂)
    {H : GaugeConfig N L → ℝ} (hH : Continuous H) (U : GaugeConfig N L) :
    ∫ W₁ : GaugeConfig N L,
        (∫ W₂ : GaugeConfig N L,
          H (spliceConfig B₁ W₁ (spliceConfig B₂ W₂ U)) ∂(configHaar N L)) ∂(configHaar N L) =
      ∫ W : GaugeConfig N L, H (spliceConfig (B₁ ∪ B₂) W U) ∂(configHaar N L) := by
  let K : GaugeConfig N L → GaugeConfig N L → ℝ := fun X Y =>
    H (spliceConfig B₁ Y (spliceConfig B₂ X U))
  have hK : Continuous (Function.uncurry K) :=
    hH.comp ((continuous_spliceConfig B₁).comp (continuous_snd.prodMk
      ((continuous_spliceConfig B₂).comp (continuous_fst.prodMk continuous_const))))
  have h1 : (fun W₁ : GaugeConfig N L =>
        ∫ W₂ : GaugeConfig N L, H (spliceConfig B₁ W₁ (spliceConfig B₂ W₂ U)) ∂(configHaar N L)) =
      fun W₁ => ∫ W₂ : GaugeConfig N L, K (spliceConfig B₂ W₂ W₁) W₁ ∂(configHaar N L) := by
    funext W₁
    refine integral_congr_ae (Eventually.of_forall fun W₂ => ?_)
    simp only [K, Finset.piecewise_idem_left]
  rw [h1, integral_configHaar_spliceConfig B₂ hK]
  refine integral_congr_ae (Eventually.of_forall fun W₁ => ?_)
  dsimp only [K]
  simp_rw [spliceConfig_union_of_disjoint hdisj]
  simp [Measure.real, measure_univ]

/-- Two link blocks are plaquette-separated if they are disjoint and no elementary 4D plaquette
contains links from both `B₁` and `B₂`. -/
def PlaquetteSeparated {L : Fin 4 → ℕ} (B₁ B₂ : Finset (Link4D L)) : Prop :=
  Disjoint B₁ B₂ ∧ ∀ p : Plaquette4D L, Disjoint (plaquetteEdgeSet p) B₁ ∨
    Disjoint (plaquetteEdgeSet p) B₂

theorem PlaquetteSeparated.symm {L : Fin 4 → ℕ} {B₁ B₂ : Finset (Link4D L)}
    (h : PlaquetteSeparated B₁ B₂) : PlaquetteSeparated B₂ B₁ :=
  ⟨h.1.symm, fun p => (h.2 p).symm⟩

theorem PlaquetteSeparated.of_disjoint_collarLinks {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    {B₁ B₂ : Finset (Link4D L)} (hd : Disjoint B₁ B₂) (hcol : Disjoint B₁ (collarLinks B₂)) :
    PlaquetteSeparated B₁ B₂ := by
  refine ⟨hd, fun p => ?_⟩
  by_cases h1 : Disjoint (plaquetteEdgeSet p) B₁
  · exact Or.inl h1
  · by_cases h2 : Disjoint (plaquetteEdgeSet p) B₂
    · exact Or.inr h2
    · exfalso
      obtain ⟨e, hep, he1⟩ := Finset.not_disjoint_iff.mp h1
      have he2_not : e ∉ B₂ := Finset.disjoint_left.mp hd he1
      have he_col : e ∈ collarLinks B₂ := by
        simp only [collarLinks_eq_filter, Finset.mem_sdiff, Finset.mem_biUnion, Finset.mem_filter,
          Finset.mem_univ, true_and]
        exact ⟨⟨p, h2, hep⟩, he2_not⟩
      exact Finset.disjoint_left.mp hcol he1 he_col

/-- Exact two-block Boltzmann factorization for plaquette-separated blocks `B₁, B₂`. -/
theorem boltzmannWeight_double_splice_mul {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (β : ℝ) {B₁ B₂ : Finset (Link4D L)} (hsep : PlaquetteSeparated B₁ B₂)
    (W₁ W₂ U : GaugeConfig N L) :
    boltzmannWeight β (spliceConfig B₁ W₁ (spliceConfig B₂ W₂ U)) * boltzmannWeight β U =
      boltzmannWeight β (spliceConfig B₁ W₁ U) * boltzmannWeight β (spliceConfig B₂ W₂ U) := by
  unfold boltzmannWeight
  rw [← Real.exp_add, ← Real.exp_add]
  refine congrArg Real.exp ?_
  simp only [wilsonAction_eq_sum_plaquetteDefect]
  have hsum : ∑ p : Plaquette4D L,
      (WilsonPolymer.plaquetteActionDefect (spliceConfig B₁ W₁ (spliceConfig B₂ W₂ U)) p + WilsonPolymer.plaquetteActionDefect U p) =
      ∑ p : Plaquette4D L,
      (WilsonPolymer.plaquetteActionDefect (spliceConfig B₁ W₁ U) p + WilsonPolymer.plaquetteActionDefect (spliceConfig B₂ W₂ U) p) := by
    refine Finset.sum_congr rfl fun p _ => ?_
    rcases hsep.2 p with h1 | h2
    · have hpA : WilsonPolymer.plaquetteActionDefect (spliceConfig B₁ W₁ (spliceConfig B₂ W₂ U)) p =
          WilsonPolymer.plaquetteActionDefect (spliceConfig B₂ W₂ U) p :=
        plaquetteDefect_congr p fun e he => by
          simp [spliceConfig, Finset.piecewise, Finset.disjoint_left.mp h1 he]
      have hpB : WilsonPolymer.plaquetteActionDefect (spliceConfig B₁ W₁ U) p = WilsonPolymer.plaquetteActionDefect U p :=
        plaquetteDefect_congr p fun e he => by
          simp [spliceConfig, Finset.piecewise, Finset.disjoint_left.mp h1 he]
      rw [hpA, hpB, add_comm]
    · have hpA : WilsonPolymer.plaquetteActionDefect (spliceConfig B₁ W₁ (spliceConfig B₂ W₂ U)) p =
          WilsonPolymer.plaquetteActionDefect (spliceConfig B₁ W₁ U) p :=
        plaquetteDefect_congr p fun e he => by
          by_cases he1 : e ∈ B₁
          · simp [spliceConfig, Finset.piecewise, he1]
          · simp [spliceConfig, Finset.piecewise, he1, Finset.disjoint_left.mp h2 he]
      have hpB : WilsonPolymer.plaquetteActionDefect (spliceConfig B₂ W₂ U) p = WilsonPolymer.plaquetteActionDefect U p :=
        plaquetteDefect_congr p fun e he => by
          simp [spliceConfig, Finset.piecewise, Finset.disjoint_left.mp h2 he]
      rw [hpA, hpB]
  have hlin (a b : GaugeConfig N L) :
      -(β * ∑ p : Plaquette4D L, WilsonPolymer.plaquetteActionDefect a p) +
        -(β * ∑ p : Plaquette4D L, WilsonPolymer.plaquetteActionDefect b p) =
      -(β * ∑ p : Plaquette4D L, (WilsonPolymer.plaquetteActionDefect a p + WilsonPolymer.plaquetteActionDefect b p)) := by
    rw [Finset.sum_add_distrib]; ring
  rw [hlin, hlin, hsum]

theorem blockHeatBath_comp_spliceConfig_of_plaquetteSeparated
    (N : ℕ) {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (β : ℝ) {B₁ B₂ : Finset (Link4D L)} (hsep : PlaquetteSeparated B₁ B₂)
    (F : GaugeConfig N L → ℝ) (W₁ U : GaugeConfig N L) :
    blockHeatBath N β B₂ F (spliceConfig B₁ W₁ U) =
      (∫ W₂ : GaugeConfig N L,
          boltzmannWeight β (spliceConfig B₂ W₂ U) *
            F (spliceConfig B₁ W₁ (spliceConfig B₂ W₂ U)) ∂(configHaar N L)) /
        blockPartition N β B₂ U := by
  unfold blockHeatBath
  rw [div_eq_div_iff (blockPartition_pos N β B₂ (spliceConfig B₁ W₁ U)).ne'
    (blockPartition_pos N β B₂ U).ne']
  have hbw_pos : (boltzmannWeight β U) ≠ 0 := (boltzmannWeight_pos β U).ne'
  apply mul_right_cancel₀ hbw_pos
  unfold blockPartition
  have hfactor : ∀ W₂ : GaugeConfig N L,
      boltzmannWeight β (spliceConfig B₂ W₂ (spliceConfig B₁ W₁ U)) * boltzmannWeight β U =
        boltzmannWeight β (spliceConfig B₁ W₁ U) * boltzmannWeight β (spliceConfig B₂ W₂ U) := by
    intro W₂
    rw [← spliceConfig_comm_of_disjoint hsep.1]
    exact boltzmannWeight_double_splice_mul β hsep W₁ W₂ U
  have hpart : (∫ W₂ : GaugeConfig N L,
        boltzmannWeight β (spliceConfig B₂ W₂ (spliceConfig B₁ W₁ U)) ∂(configHaar N L)) *
        boltzmannWeight β U =
      boltzmannWeight β (spliceConfig B₁ W₁ U) *
        (∫ W₂ : GaugeConfig N L,
          boltzmannWeight β (spliceConfig B₂ W₂ U) ∂(configHaar N L)) := by
    rw [← integral_mul_const, ← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall hfactor)
  have hnum : (∫ W₂ : GaugeConfig N L,
        boltzmannWeight β (spliceConfig B₂ W₂ (spliceConfig B₁ W₁ U)) *
          F (spliceConfig B₂ W₂ (spliceConfig B₁ W₁ U)) ∂(configHaar N L)) *
        boltzmannWeight β U =
      boltzmannWeight β (spliceConfig B₁ W₁ U) *
        (∫ W₂ : GaugeConfig N L,
          boltzmannWeight β (spliceConfig B₂ W₂ U) *
            F (spliceConfig B₁ W₁ (spliceConfig B₂ W₂ U)) ∂(configHaar N L)) := by
    rw [← integral_mul_const, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun W₂ => ?_)
    dsimp only
    have hcomm := spliceConfig_comm_of_disjoint hsep.1 W₁ W₂ U
    rw [← hcomm]
    have hf0 := boltzmannWeight_double_splice_mul β hsep W₁ W₂ U
    linear_combination F (spliceConfig B₁ W₁ (spliceConfig B₂ W₂ U)) * hf0
  calc
    (∫ W₂ : GaugeConfig N L,
        boltzmannWeight β (spliceConfig B₂ W₂ (spliceConfig B₁ W₁ U)) *
          F (spliceConfig B₂ W₂ (spliceConfig B₁ W₁ U)) ∂(configHaar N L)) *
        (∫ W₂ : GaugeConfig N L,
          boltzmannWeight β (spliceConfig B₂ W₂ U) ∂(configHaar N L)) *
        boltzmannWeight β U
      = ((∫ W₂ : GaugeConfig N L,
          boltzmannWeight β (spliceConfig B₂ W₂ (spliceConfig B₁ W₁ U)) *
            F (spliceConfig B₂ W₂ (spliceConfig B₁ W₁ U)) ∂(configHaar N L)) *
          boltzmannWeight β U) *
          (∫ W₂ : GaugeConfig N L,
            boltzmannWeight β (spliceConfig B₂ W₂ U) ∂(configHaar N L)) := by ring
    _ = (∫ W₂ : GaugeConfig N L,
          boltzmannWeight β (spliceConfig B₂ W₂ U) *
            F (spliceConfig B₁ W₁ (spliceConfig B₂ W₂ U)) ∂(configHaar N L)) *
          (boltzmannWeight β (spliceConfig B₁ W₁ U) *
            (∫ W₂ : GaugeConfig N L,
              boltzmannWeight β (spliceConfig B₂ W₂ U) ∂(configHaar N L))) := by
        rw [hnum]; ring
    _ = (∫ W₂ : GaugeConfig N L,
          boltzmannWeight β (spliceConfig B₂ W₂ U) *
            F (spliceConfig B₁ W₁ (spliceConfig B₂ W₂ U)) ∂(configHaar N L)) *
          (∫ W₂ : GaugeConfig N L,
            boltzmannWeight β (spliceConfig B₂ W₂ (spliceConfig B₁ W₁ U)) ∂(configHaar N L)) *
          boltzmannWeight β U := by
        rw [← hpart]; ring

/-- For plaquette-separated link blocks `B₁` and `B₂`, the joint block heat-bath `Π_{B₁ ∪ B₂}`
coincides identically with the composition `Π_{B₁} ∘ Π_{B₂}`. -/
theorem blockHeatBath_union_eq_comp (N : ℕ) {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (β : ℝ) {B₁ B₂ : Finset (Link4D L)} (hsep : PlaquetteSeparated B₁ B₂)
    {F : GaugeConfig N L → ℝ} (hF : Continuous F) (U : GaugeConfig N L) :
    blockHeatBath N β (B₁ ∪ B₂) F U =
      blockHeatBath N β B₁ (blockHeatBath N β B₂ F) U := by
  have hcomp : blockHeatBath N β B₁ (blockHeatBath N β B₂ F) U =
      (∫ W₁ : GaugeConfig N L,
          (∫ W₂ : GaugeConfig N L,
            boltzmannWeight β (spliceConfig B₁ W₁ U) *
              boltzmannWeight β (spliceConfig B₂ W₂ U) *
              F (spliceConfig B₁ W₁ (spliceConfig B₂ W₂ U)) ∂(configHaar N L))
          ∂(configHaar N L)) /
        (blockPartition N β B₁ U * blockPartition N β B₂ U) := by
    have hinner : ∀ W₁ : GaugeConfig N L,
        boltzmannWeight β (spliceConfig B₁ W₁ U) *
          blockHeatBath N β B₂ F (spliceConfig B₁ W₁ U) =
          (∫ W₂ : GaugeConfig N L,
              boltzmannWeight β (spliceConfig B₁ W₁ U) *
                boltzmannWeight β (spliceConfig B₂ W₂ U) *
                F (spliceConfig B₁ W₁ (spliceConfig B₂ W₂ U)) ∂(configHaar N L)) /
            blockPartition N β B₂ U := by
      intro W₁
      rw [blockHeatBath_comp_spliceConfig_of_plaquetteSeparated N β hsep F W₁ U,
        ← mul_div_assoc, ← integral_const_mul]
      congr 1
      refine integral_congr_ae (Eventually.of_forall fun W₂ => ?_)
      dsimp only; ring
    rw [blockHeatBath]
    rw [integral_congr_ae (Eventually.of_forall hinner), integral_div, div_div,
      mul_comm (blockPartition N β B₂ U)]
  rw [hcomp]
  have hnum_id : ∫ W₁ : GaugeConfig N L,
        (∫ W₂ : GaugeConfig N L,
          boltzmannWeight β (spliceConfig B₁ W₁ U) *
            boltzmannWeight β (spliceConfig B₂ W₂ U) *
            F (spliceConfig B₁ W₁ (spliceConfig B₂ W₂ U)) ∂(configHaar N L))
        ∂(configHaar N L) =
      boltzmannWeight β U *
        (∫ W : GaugeConfig N L,
          boltzmannWeight β (spliceConfig (B₁ ∪ B₂) W U) *
            F (spliceConfig (B₁ ∪ B₂) W U) ∂(configHaar N L)) := by
    have hswap : ∀ W₁ W₂,
        boltzmannWeight β (spliceConfig B₁ W₁ U) *
          boltzmannWeight β (spliceConfig B₂ W₂ U) *
          F (spliceConfig B₁ W₁ (spliceConfig B₂ W₂ U)) =
        boltzmannWeight β U *
          (boltzmannWeight β (spliceConfig B₁ W₁ (spliceConfig B₂ W₂ U)) *
            F (spliceConfig B₁ W₁ (spliceConfig B₂ W₂ U))) := by
      intro W₁ W₂
      linear_combination - F (spliceConfig B₁ W₁ (spliceConfig B₂ W₂ U)) *
        boltzmannWeight_double_splice_mul β hsep W₁ W₂ U
    simp_rw [hswap, integral_const_mul]
    rw [integral_configHaar_double_splice (H := fun X => boltzmannWeight β X * F X)
      hsep.1 ((continuous_boltzmannWeight β).mul hF) U]
  have hden_id : blockPartition N β B₁ U * blockPartition N β B₂ U =
      boltzmannWeight β U * blockPartition N β (B₁ ∪ B₂) U := by
    unfold blockPartition
    rw [← integral_mul_const]
    have h1 : (fun W₁ : GaugeConfig N L =>
          boltzmannWeight β (spliceConfig B₁ W₁ U) *
            (∫ W₂ : GaugeConfig N L,
              boltzmannWeight β (spliceConfig B₂ W₂ U) ∂(configHaar N L))) =
        fun W₁ => ∫ W₂ : GaugeConfig N L,
          boltzmannWeight β U *
            boltzmannWeight β (spliceConfig B₁ W₁ (spliceConfig B₂ W₂ U)) ∂(configHaar N L) := by
      funext W₁
      rw [← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun W₂ => ?_)
      dsimp only
      linarith [boltzmannWeight_double_splice_mul β hsep W₁ W₂ U]
    rw [integral_congr_ae (Eventually.of_forall fun W₁ => congrFun h1 W₁)]
    simp_rw [integral_const_mul]
    rw [integral_configHaar_double_splice hsep.1 (continuous_boltzmannWeight β) U]
  rw [hnum_id, hden_id, mul_div_mul_left _ _ (boltzmannWeight_pos β U).ne']
  rfl

/-- Plaquette-separated block heat-bath operators commute. -/
theorem blockHeatBath_comm (N : ℕ) {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (β : ℝ) {B₁ B₂ : Finset (Link4D L)} (hsep : PlaquetteSeparated B₁ B₂)
    {F : GaugeConfig N L → ℝ} (hF : Continuous F) (U : GaugeConfig N L) :
    blockHeatBath N β B₁ (blockHeatBath N β B₂ F) U =
      blockHeatBath N β B₂ (blockHeatBath N β B₁ F) U := by
  rw [← blockHeatBath_union_eq_comp N β hsep hF U,
    ← blockHeatBath_union_eq_comp N β hsep.symm hF U, Finset.union_comm]

/-- If `Φ` is independent of `B₂` and `PlaquetteSeparated B₁ B₂`, resampling `B₁ ∪ B₂` acts on `Φ`
solely through `Π_{B₁}` (preventing spurious support growth onto `collarLinks B₂`). -/
theorem blockHeatBath_union_of_indep_right (N : ℕ) {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (β : ℝ) {B₁ B₂ : Finset (Link4D L)} (hsep : PlaquetteSeparated B₁ B₂)
    {Φ : GaugeConfig N L → ℝ} (hΦ_cont : Continuous Φ)
    (hΦ : ∀ W X : GaugeConfig N L, Φ (spliceConfig B₂ W X) = Φ X)
    (U : GaugeConfig N L) :
    blockHeatBath N β (B₁ ∪ B₂) Φ U = blockHeatBath N β B₁ Φ U := by
  rw [blockHeatBath_union_eq_comp N β hsep hΦ_cont U]
  have heq : blockHeatBath N β B₂ Φ = Φ := by
    funext X; exact blockHeatBath_of_indep N β B₂ hΦ X
  rw [heq]

theorem blockHeatBath_union_of_indep_left (N : ℕ) {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (β : ℝ) {B₁ B₂ : Finset (Link4D L)} (hsep : PlaquetteSeparated B₁ B₂)
    {Ψ : GaugeConfig N L → ℝ} (hΨ_cont : Continuous Ψ)
    (hΨ : ∀ W X : GaugeConfig N L, Ψ (spliceConfig B₁ W X) = Ψ X)
    (U : GaugeConfig N L) :
    blockHeatBath N β (B₁ ∪ B₂) Ψ U = blockHeatBath N β B₂ Ψ U := by
  rw [Finset.union_comm]
  exact blockHeatBath_union_of_indep_right N β hsep.symm hΨ_cont hΨ U

/-- Exact product factorization of `Π_{B₁ ∪ B₂}(Φ * Ψ) = (Π_{B₁ ∪ B₂} Φ) * (Π_{B₁ ∪ B₂} Ψ)`
for plaquette-separated blocks whenever `Φ` does not depend on `B₂` and `Ψ` does not depend on `B₁`. -/
theorem blockHeatBath_union_mul_of_plaquetteSeparated (N : ℕ) {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (β : ℝ) {B₁ B₂ : Finset (Link4D L)} (hsep : PlaquetteSeparated B₁ B₂)
    {Φ Ψ : GaugeConfig N L → ℝ} (hΦ_cont : Continuous Φ) (hΨ_cont : Continuous Ψ)
    (hΦ : ∀ W X : GaugeConfig N L, Φ (spliceConfig B₂ W X) = Φ X)
    (hΨ : ∀ W X : GaugeConfig N L, Ψ (spliceConfig B₁ W X) = Ψ X)
    (U : GaugeConfig N L) :
    blockHeatBath N β (B₁ ∪ B₂) (fun X => Φ X * Ψ X) U =
      blockHeatBath N β (B₁ ∪ B₂) Φ U * blockHeatBath N β (B₁ ∪ B₂) Ψ U := by
  have hmul_cont : Continuous (fun X : GaugeConfig N L => Φ X * Ψ X) := hΦ_cont.mul hΨ_cont
  rw [blockHeatBath_union_eq_comp N β hsep (F := fun X => Φ X * Ψ X) hmul_cont U,
    blockHeatBath_union_of_indep_right N β hsep hΦ_cont hΦ U,
    blockHeatBath_union_of_indep_left N β hsep hΨ_cont hΨ U]
  have hstep1 : blockHeatBath N β B₂ (fun X => Φ X * Ψ X) =
      fun X => Φ X * blockHeatBath N β B₂ Ψ X := by
    funext X; exact blockHeatBath_mul_left_of_indep N β B₂ hΦ Ψ X
  rw [hstep1]
  have hΨ_indep : ∀ W₁ X : GaugeConfig N L,
      blockHeatBath N β B₂ Ψ (spliceConfig B₁ W₁ X) = blockHeatBath N β B₂ Ψ X := by
    intro W₁ X
    rw [blockHeatBath_comp_spliceConfig_of_plaquetteSeparated N β hsep Ψ W₁ X]
    simp_rw [hΨ W₁ _]
    rfl
  exact blockHeatBath_mul_right_of_indep N β B₁ Φ hΨ_indep U

end TruthMines.Core.MeasureTheory.GaugeTheory
