module

public import Mathlib.Logic.Function.DependsOn
public import Mathlib.MeasureTheory.Integral.Prod
public import TruthMines.Core.MeasureTheory.GaugeTheory.FiniteVolumeWilsonMeasure

/-!
# Gauge-Covariant Finite-Volume Block Heat-Bath Operators and Alternating Block-Mixing Covariance Decay

Formalizes gauge-covariant finite-volume block conditional expectation (heat-bath) operators
`blockHeatBath N β B` for the four-dimensional periodic `SU(N)` Wilson Gibbs probability measure
`wilsonMeasure N L β`, together with the Zegarlinski / Martinelli–Olivieri alternating-block
`L²` contraction bridge to volume-independent exponential decay of gauge-invariant covariances:

1. **Exact Block DLR Stationarity, `L²` Symmetry, and Support Locality**:
   `blockHeatBath N β B` is a positive, idempotent, `L²(wilsonMeasure N L β)`-symmetric projection
   satisfying `∫ (blockHeatBath N β B F) ∂μ = ∫ F ∂μ` and mapping functions supported on `S` to
   functions supported on `(S \ B) ∪ collarLinks B`.
2. **Global `SU(N)` Gauge Equivariance and Star-Box Interior Gauge Invariance**:
   `blockHeatBath N β B` preserves global 4D `gaugeTransform` invariance for every link set `B`,
   and for vertex-star boxes `starLinks V_B` its conditional kernel is invariant under all interior
   gauge transformations supported on `V_B`.
3. **Plaquette-Separated Block Factorization**:
   Whenever two link blocks `B₁` and `B₂` share no common elementary 4D plaquette
   (`PlaquetteSeparated B₁ B₂`), their block heat-bath operators commute, compose to
   `blockHeatBath N β (B₁ ∪ B₂)`, localize support growth exclusively to the active sub-block,
   and factorize products `Φ * Ψ` of cross-independent observables.
4. **Alternating-Block `L²` Contraction Bridge & Equilibrium Good-Collar Decomposition**:
   Under `n`-step support separation across two alternating plaquette-separated block families
   `(B_even, B_odd)` with gauge-invariant `L²` contraction factor `θ`, connected correlations
   satisfy `|Cov_μ(F, G)| ≤ θ ^ (2 * n) * √(Var_μ(F)) * √(Var_μ(G))` with zero volume prefactor,
   together with an explicit fourth-moment Cauchy–Schwarz bound for equilibrium bad-collar events.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.Core.MeasureTheory.GaugeTheory

open _root_.MeasureTheory Filter Finset Set
open scoped BigOperators ENNReal

/-! ## Section 1: Finite-Block Splice Configurations, Collar Geometry, and Block Heat-Bath -/

instance instIsInvInvariantConfigHaar (N : ℕ) (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)] :
    Measure.IsInvInvariant (configHaar N L) := by
  unfold configHaar
  infer_instance

/-- Configuration obtained by taking links from `W` on `B` and from `U` on `Bᶜ`. -/
def spliceConfig {N : ℕ} {L : Fin 4 → ℕ}
    (B : Finset (Link4D L)) (W U : GaugeConfig N L) : GaugeConfig N L :=
  fun e => if e ∈ B then W e else U e

@[simp]
theorem spliceConfig_apply_of_mem {N : ℕ} {L : Fin 4 → ℕ}
    {B : Finset (Link4D L)} {e : Link4D L} (he : e ∈ B) (W U : GaugeConfig N L) :
    spliceConfig B W U e = W e := by
  simp [spliceConfig, he]

@[simp]
theorem spliceConfig_apply_of_notMem {N : ℕ} {L : Fin 4 → ℕ}
    {B : Finset (Link4D L)} {e : Link4D L} (he : e ∉ B) (W U : GaugeConfig N L) :
    spliceConfig B W U e = U e := by
  simp [spliceConfig, he]

@[simp]
theorem spliceConfig_spliceConfig_right {N : ℕ} {L : Fin 4 → ℕ}
    (B : Finset (Link4D L)) (W₁ W₂ U : GaugeConfig N L) :
    spliceConfig B W₁ (spliceConfig B W₂ U) = spliceConfig B W₁ U := by
  funext e
  by_cases he : e ∈ B <;> simp [spliceConfig, he]

@[simp]
theorem spliceConfig_spliceConfig_left {N : ℕ} {L : Fin 4 → ℕ}
    (B : Finset (Link4D L)) (W₁ W₂ U : GaugeConfig N L) :
    spliceConfig B (spliceConfig B W₁ W₂) U = spliceConfig B W₁ U := by
  funext e
  by_cases he : e ∈ B <;> simp [spliceConfig, he]

@[simp]
theorem spliceConfig_self {N : ℕ} {L : Fin 4 → ℕ}
    (B : Finset (Link4D L)) (U : GaugeConfig N L) :
    spliceConfig B U U = U := by
  funext e
  by_cases he : e ∈ B <;> simp [spliceConfig, he]

theorem spliceConfig_mul_left {N : ℕ} {L : Fin 4 → ℕ}
    (B : Finset (Link4D L)) (U R : GaugeConfig N L) :
    spliceConfig B (U * R) U = U * spliceConfig B R 1 := by
  funext e
  by_cases he : e ∈ B <;> simp [spliceConfig, he]

theorem spliceConfig_inv_one {N : ℕ} {L : Fin 4 → ℕ}
    (B : Finset (Link4D L)) (R : GaugeConfig N L) :
    spliceConfig B R⁻¹ 1 = (spliceConfig B R 1)⁻¹ := by
  funext e
  by_cases he : e ∈ B <;> simp [spliceConfig, he]

theorem spliceConfig_comm_of_disjoint {N : ℕ} {L : Fin 4 → ℕ}
    {B₁ B₂ : Finset (Link4D L)} (hdisj : Disjoint B₁ B₂) (W₁ W₂ U : GaugeConfig N L) :
    spliceConfig B₁ W₁ (spliceConfig B₂ W₂ U) = spliceConfig B₂ W₂ (spliceConfig B₁ W₁ U) := by
  funext e
  by_cases h1 : e ∈ B₁
  · have h2 : e ∉ B₂ := Finset.disjoint_left.mp hdisj h1
    simp [spliceConfig, h1, h2]
  · by_cases h2 : e ∈ B₂ <;> simp [spliceConfig, h1, h2]

theorem spliceConfig_union_of_disjoint {N : ℕ} {L : Fin 4 → ℕ}
    {B₁ B₂ : Finset (Link4D L)} (hdisj : Disjoint B₁ B₂) (W₁ W₂ U : GaugeConfig N L) :
    spliceConfig B₁ (spliceConfig B₂ W₂ W₁) (spliceConfig B₂ W₁ U) =
      spliceConfig (B₁ ∪ B₂) W₁ U := by
  funext e
  by_cases h1 : e ∈ B₁
  · have h2 : e ∉ B₂ := Finset.disjoint_left.mp hdisj h1
    simp [spliceConfig, h1, h2]
  · by_cases h2 : e ∈ B₂ <;> simp [spliceConfig, h1, h2]

theorem continuous_spliceConfig {N : ℕ} {L : Fin 4 → ℕ} (B : Finset (Link4D L)) :
    Continuous (fun p : GaugeConfig N L × GaugeConfig N L => spliceConfig B p.1 p.2) := by
  refine continuous_pi fun e => ?_
  by_cases he : e ∈ B
  · have h : (fun p : GaugeConfig N L × GaugeConfig N L => spliceConfig B p.1 p.2 e) =
        fun p => p.1 e := by
      funext p; simp [spliceConfig, he]
    rw [h]
    exact (continuous_apply e).comp continuous_fst
  · have h : (fun p : GaugeConfig N L × GaugeConfig N L => spliceConfig B p.1 p.2 e) =
        fun p => p.2 e := by
      funext p; simp [spliceConfig, he]
    rw [h]
    exact (continuous_apply e).comp continuous_snd

/-- Unoriented boundary link set of an elementary 4D plaquette `p`. -/
def plaquetteEdgeSet {L : Fin 4 → ℕ} (p : Plaquette4D L) : Finset (Link4D L) :=
  {(p.1.1, p.1.2.1), (shiftSite p.1.1 p.1.2.1, p.1.2.2),
   (shiftSite p.1.1 p.1.2.2, p.1.2.1), (p.1.1, p.1.2.2)}

theorem plaquetteHolonomy_congr {N : ℕ} {L : Fin 4 → ℕ}
    {U V : GaugeConfig N L} (p : Plaquette4D L)
    (h : ∀ e ∈ plaquetteEdgeSet p, U e = V e) :
    plaquetteHolonomy U p = plaquetteHolonomy V p := by
  unfold plaquetteHolonomy
  rw [h (p.1.1, p.1.2.1) (by simp [plaquetteEdgeSet]),
    h (shiftSite p.1.1 p.1.2.1, p.1.2.2) (by simp [plaquetteEdgeSet]),
    h (shiftSite p.1.1 p.1.2.2, p.1.2.1) (by simp [plaquetteEdgeSet]),
    h (p.1.1, p.1.2.2) (by simp [plaquetteEdgeSet])]

/-- Exterior collar of a link block `B`: links outside `B` that share an elementary 4D plaquette
with at least one link in `B`. -/
def collarLinks {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] (B : Finset (Link4D L)) : Finset (Link4D L) :=
  (Finset.univ.filter (fun p : Plaquette4D L => ¬Disjoint (plaquetteEdgeSet p) B)).biUnion
    plaquetteEdgeSet \ B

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
  simp only [blockHeatBath, blockPartition, spliceConfig_spliceConfig_right]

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

/-- Single-plaquette real Wilson action defect `1 - (1 / N) Re Tr(U_p)`. -/
def plaquetteDefect {N : ℕ} {L : Fin 4 → ℕ} (U : GaugeConfig N L) (p : Plaquette4D L) : ℝ :=
  1 - ((plaquetteHolonomy U p).1.trace.re) / (N : ℝ)

theorem wilsonAction_eq_sum_plaquetteDefect {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (β : ℝ) (U : GaugeConfig N L) :
    wilsonAction β U = β * ∑ p : Plaquette4D L, plaquetteDefect U p :=
  rfl

theorem plaquetteDefect_congr {N : ℕ} {L : Fin 4 → ℕ}
    {U V : GaugeConfig N L} (p : Plaquette4D L)
    (h : ∀ e ∈ plaquetteEdgeSet p, U e = V e) :
    plaquetteDefect U p = plaquetteDefect V p := by
  unfold plaquetteDefect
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
      (plaquetteDefect (spliceConfig B W₁ U₁) p + plaquetteDefect (spliceConfig B W₂ U₂) p) =
      ∑ p : Plaquette4D L,
      (plaquetteDefect (spliceConfig B W₁ U₂) p + plaquetteDefect (spliceConfig B W₂ U₁) p) := by
    refine Finset.sum_congr rfl fun p _ => ?_
    by_cases hdisj : Disjoint (plaquetteEdgeSet p) B
    · have hp₁ : plaquetteDefect (spliceConfig B W₁ U₁) p =
          plaquetteDefect (spliceConfig B W₂ U₁) p :=
        plaquetteDefect_congr p fun e he => by
          simp [spliceConfig, Finset.disjoint_left.mp hdisj he]
      have hp₂ : plaquetteDefect (spliceConfig B W₂ U₂) p =
          plaquetteDefect (spliceConfig B W₁ U₂) p :=
        plaquetteDefect_congr p fun e he => by
          simp [spliceConfig, Finset.disjoint_left.mp hdisj he]
      rw [hp₁, hp₂, add_comm]
    · have hp₁ : plaquetteDefect (spliceConfig B W₁ U₁) p =
          plaquetteDefect (spliceConfig B W₁ U₂) p := by
        refine plaquetteDefect_congr p fun e he => ?_
        by_cases heB : e ∈ B
        · simp [spliceConfig, heB]
        · simp only [spliceConfig, heB, ↓reduceIte]
          apply hcol e
          simp only [collarLinks, Finset.mem_sdiff, Finset.mem_biUnion, Finset.mem_filter,
            Finset.mem_univ, true_and]
          exact ⟨⟨p, hdisj, he⟩, heB⟩
      have hp₂ : plaquetteDefect (spliceConfig B W₂ U₂) p =
          plaquetteDefect (spliceConfig B W₂ U₁) p := by
        refine plaquetteDefect_congr p fun e he => ?_
        by_cases heB : e ∈ B
        · simp [spliceConfig, heB]
        · simp only [spliceConfig, heB, ↓reduceIte]
          exact (hcol e (by
            simp only [collarLinks, Finset.mem_sdiff, Finset.mem_biUnion, Finset.mem_filter,
              Finset.mem_univ, true_and]
            exact ⟨⟨p, hdisj, he⟩, heB⟩)).symm
      rw [hp₁, hp₂]
  have hlin (a b : GaugeConfig N L) :
      -(β * ∑ p : Plaquette4D L, plaquetteDefect a p) +
        -(β * ∑ p : Plaquette4D L, plaquetteDefect b p) =
      -(β * ∑ p : Plaquette4D L, (plaquetteDefect a p + plaquetteDefect b p)) := by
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
    · simp [spliceConfig, heB]
    · simp only [spliceConfig, heB, ↓reduceIte]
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

/-- Exact 4D `SU(N)` local gauge invariance predicate for real-valued lattice observables. -/
def IsGaugeInvariant {N : ℕ} {L : Fin 4 → ℕ} (F : GaugeConfig N L → ℝ) : Prop :=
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
  by_cases he : e ∈ B <;> simp [spliceConfig, gaugeTransform, he]

theorem integral_configHaar_gaugeTransform {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (g : Site4D L → SUN N) (f : GaugeConfig N L → ℝ) :
    ∫ W : GaugeConfig N L, f (gaugeTransform g W) ∂(configHaar N L) =
      ∫ W : GaugeConfig N L, f W ∂(configHaar N L) := by
  let a : GaugeConfig N L := fun e => g e.1
  let d : GaugeConfig N L := fun e => (g (shiftSite e.1 e.2))⁻¹
  have hrew : (fun W : GaugeConfig N L => f (gaugeTransform g W)) =
      fun W => f ((a * W) * d) := rfl
  rw [hrew]
  calc
    ∫ W : GaugeConfig N L, f ((a * W) * d) ∂(configHaar N L)
        = ∫ W : GaugeConfig N L, f (W * d) ∂(configHaar N L) :=
          integral_mul_left_eq_self (fun X => f (X * d)) a
    _ = ∫ W : GaugeConfig N L, f W ∂(configHaar N L) :=
          integral_mul_right_eq_self f d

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
  · simp [spliceConfig, he]
  · simp only [spliceConfig, he, ↓reduceIte, gaugeTransform]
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

/-- Exact DLR stationarity of `wilsonMeasure N L β` under every finite-block heat-bath operator. -/
theorem integral_wilsonMeasure_blockHeatBath (N : ℕ) {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (β : ℝ) (B : Finset (Link4D L)) {F : GaugeConfig N L → ℝ} (hF : Continuous F) :
    ∫ U, blockHeatBath N β B F U ∂(wilsonMeasure N L β) =
      ∫ U, F U ∂(wilsonMeasure N L β) := by
  have h := integral_wilsonMeasure_blockHeatBath_mul N β B hF
    (continuous_const : Continuous (fun _ : GaugeConfig N L => (1 : ℝ)))
  simpa only [mul_one, blockHeatBath_const] using h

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
    simp only [K, spliceConfig_spliceConfig_left]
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
        simp only [collarLinks, Finset.mem_sdiff, Finset.mem_biUnion, Finset.mem_filter,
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
      (plaquetteDefect (spliceConfig B₁ W₁ (spliceConfig B₂ W₂ U)) p + plaquetteDefect U p) =
      ∑ p : Plaquette4D L,
      (plaquetteDefect (spliceConfig B₁ W₁ U) p + plaquetteDefect (spliceConfig B₂ W₂ U) p) := by
    refine Finset.sum_congr rfl fun p _ => ?_
    rcases hsep.2 p with h1 | h2
    · have hpA : plaquetteDefect (spliceConfig B₁ W₁ (spliceConfig B₂ W₂ U)) p =
          plaquetteDefect (spliceConfig B₂ W₂ U) p :=
        plaquetteDefect_congr p fun e he => by
          simp [spliceConfig, Finset.disjoint_left.mp h1 he]
      have hpB : plaquetteDefect (spliceConfig B₁ W₁ U) p = plaquetteDefect U p :=
        plaquetteDefect_congr p fun e he => by
          simp [spliceConfig, Finset.disjoint_left.mp h1 he]
      rw [hpA, hpB, add_comm]
    · have hpA : plaquetteDefect (spliceConfig B₁ W₁ (spliceConfig B₂ W₂ U)) p =
          plaquetteDefect (spliceConfig B₁ W₁ U) p :=
        plaquetteDefect_congr p fun e he => by
          by_cases he1 : e ∈ B₁
          · simp [spliceConfig, he1]
          · simp [spliceConfig, he1, Finset.disjoint_left.mp h2 he]
      have hpB : plaquetteDefect (spliceConfig B₂ W₂ U) p = plaquetteDefect U p :=
        plaquetteDefect_congr p fun e he => by
          simp [spliceConfig, Finset.disjoint_left.mp h2 he]
      rw [hpA, hpB]
  have hlin (a b : GaugeConfig N L) :
      -(β * ∑ p : Plaquette4D L, plaquetteDefect a p) +
        -(β * ∑ p : Plaquette4D L, plaquetteDefect b p) =
      -(β * ∑ p : Plaquette4D L, (plaquetteDefect a p + plaquetteDefect b p)) := by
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

/-! ## Section 4: Alternating-Block `L²` Contraction Bridge & Equilibrium Good-Collar Bound -/

/-- Elementary `L²(μ)` Cauchy–Schwarz inequality for integrable functions on any measure space. -/
theorem abs_integral_mul_le_sqrt_mul_sqrt {α : Type*} [MeasurableSpace α]
    (μ : Measure α) {f g : α → ℝ}
    (hf2 : Integrable (fun x => (f x) ^ 2) μ)
    (hg2 : Integrable (fun x => (g x) ^ 2) μ)
    (hfg : Integrable (fun x => f x * g x) μ) :
    |∫ x, f x * g x ∂μ| ≤
      Real.sqrt (∫ x, (f x) ^ 2 ∂μ) * Real.sqrt (∫ x, (g x) ^ 2 ∂μ) := by
  set A : ℝ := ∫ x, (f x) ^ 2 ∂μ
  set B : ℝ := ∫ x, f x * g x ∂μ
  set C : ℝ := ∫ x, (g x) ^ 2 ∂μ
  have hA : 0 ≤ A := integral_nonneg fun x => sq_nonneg (f x)
  have hC : 0 ≤ C := integral_nonneg fun x => sq_nonneg (g x)
  have hquad : ∀ t : ℝ, 0 ≤ A - 2 * t * B + t ^ 2 * C := by
    intro t
    have h0 : 0 ≤ ∫ x, (f x - t * g x) ^ 2 ∂μ :=
      integral_nonneg fun x => sq_nonneg (f x - t * g x)
    have hi_2tfg : Integrable (fun x => (2 * t) * (f x * g x)) μ := hfg.const_mul (2 * t)
    have hi_sub : Integrable (fun x => (f x) ^ 2 - (2 * t) * (f x * g x)) μ := hf2.sub hi_2tfg
    have hi_t2g2 : Integrable (fun x => t ^ 2 * (g x) ^ 2) μ := hg2.const_mul (t ^ 2)
    have hexp : (fun x => (f x - t * g x) ^ 2) =
        fun x => ((f x) ^ 2 - (2 * t) * (f x * g x)) + t ^ 2 * (g x) ^ 2 := by
      funext x; ring
    rw [hexp,
      integral_add (f := fun x => (f x) ^ 2 - (2 * t) * (f x * g x))
        (g := fun x => t ^ 2 * (g x) ^ 2) hi_sub hi_t2g2,
      integral_sub (f := fun x => (f x) ^ 2) (g := fun x => (2 * t) * (f x * g x)) hf2 hi_2tfg,
      integral_const_mul, integral_const_mul] at h0
    change 0 ≤ A - 2 * t * B + t ^ 2 * C at h0
    exact h0
  have hB2 : B ^ 2 ≤ A * C := by
    by_cases hC0 : C = 0
    · have hB0 : B = 0 := by
        by_contra hBne
        have hq := hquad ((A + 1) / (2 * B))
        rw [hC0, mul_zero, add_zero] at hq
        have hsimpl : 2 * ((A + 1) / (2 * B)) * B = A + 1 := by
          field_simp [hBne]
        linarith
      rw [hB0, hC0]; norm_num
    · have hCp : 0 < C := lt_of_le_of_ne hC (Ne.symm hC0)
      have hq := hquad (B / C)
      have hmul := mul_le_mul_of_nonneg_right hq hCp.le
      have hsimpl : (A - 2 * (B / C) * B + (B / C) ^ 2 * C) * C = A * C - B ^ 2 := by
        field_simp [hC0]; ring
      linarith
  rw [← Real.sqrt_mul hA, ← Real.sqrt_sq_eq_abs B]
  exact Real.sqrt_le_sqrt hB2

/-- Two-family alternating block heat-bath sweep `P = Π_{B_odd} ∘ Π_{B_even}`. -/
def alternatingBlockSweep (N : ℕ) {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (β : ℝ) (B_even B_odd : Finset (Link4D L))
    (F : GaugeConfig N L → ℝ) : GaugeConfig N L → ℝ :=
  blockHeatBath N β B_odd (blockHeatBath N β B_even F)

/-- Witness that one alternating sweep `(B_even, B_odd)` splits into plaquette-separated active
sub-blocks keeping the supports `(S, T)` separated through both half-steps. -/
structure SeparatedSweepStep {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (B_even B_odd S T S_next T_next : Finset (Link4D L)) where
  evenL : Finset (Link4D L)
  evenR : Finset (Link4D L)
  oddL : Finset (Link4D L)
  oddR : Finset (Link4D L)
  h_even_union : B_even = evenL ∪ evenR
  h_even_sep : PlaquetteSeparated evenL evenR
  h_disj_evenR : Disjoint S evenR
  h_disj_evenL : Disjoint T evenL
  h_odd_union : B_odd = oddL ∪ oddR
  h_odd_sep : PlaquetteSeparated oddL oddR
  h_disj_oddR : Disjoint ((S \ evenL) ∪ collarLinks evenL) oddR
  h_disj_oddL : Disjoint ((T \ evenR) ∪ collarLinks evenR) oddL
  h_S_next : S_next = (((S \ evenL) ∪ collarLinks evenL) \ oddL) ∪ collarLinks oddL
  h_T_next : T_next = (((T \ evenR) ∪ collarLinks evenR) \ oddR) ∪ collarLinks oddR

private theorem indep_of_dependsOn_disjoint {N : ℕ} {L : Fin 4 → ℕ}
    {Φ : GaugeConfig N L → ℝ} {S B : Finset (Link4D L)}
    (hS : DependsOn Φ (S : Set (Link4D L))) (hd : Disjoint S B) :
    ∀ W X : GaugeConfig N L, Φ (spliceConfig B W X) = Φ X := by
  intro W X
  refine hS fun e he => ?_
  have heB : e ∉ B := Finset.disjoint_left.mp hd (Finset.mem_coe.mp he)
  simp [spliceConfig, heB]

/-- Single-step support propagation and product factorization for `alternatingBlockSweep`. -/
theorem alternatingBlockSweep_mul_of_step (N : ℕ) {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (β : ℝ) {B_even B_odd S T S_next T_next : Finset (Link4D L)}
    (hstep : SeparatedSweepStep B_even B_odd S T S_next T_next)
    {Φ Ψ : GaugeConfig N L → ℝ} (hΦ_cont : Continuous Φ) (hΨ_cont : Continuous Ψ)
    (hΦ_dep : DependsOn Φ (S : Set (Link4D L)))
    (hΨ_dep : DependsOn Ψ (T : Set (Link4D L))) :
    alternatingBlockSweep N β B_even B_odd (fun X => Φ X * Ψ X) =
        (fun X => alternatingBlockSweep N β B_even B_odd Φ X *
          alternatingBlockSweep N β B_even B_odd Ψ X) ∧
      DependsOn (alternatingBlockSweep N β B_even B_odd Φ) (S_next : Set (Link4D L)) ∧
      DependsOn (alternatingBlockSweep N β B_even B_odd Ψ) (T_next : Set (Link4D L)) := by
  rcases hstep with
    ⟨evenL, evenR, oddL, oddR, rfl, h_even_sep, h_disj_evenR, h_disj_evenL,
      rfl, h_odd_sep, h_disj_oddR, h_disj_oddL, rfl, rfl⟩
  have heven_mul : blockHeatBath N β (evenL ∪ evenR) (fun X => Φ X * Ψ X) =
      fun X => blockHeatBath N β (evenL ∪ evenR) Φ X *
        blockHeatBath N β (evenL ∪ evenR) Ψ X := by
    funext U
    exact blockHeatBath_union_mul_of_plaquetteSeparated N β h_even_sep hΦ_cont hΨ_cont
      (indep_of_dependsOn_disjoint hΦ_dep h_disj_evenR)
      (indep_of_dependsOn_disjoint hΨ_dep h_disj_evenL) U
  have heven_Φ_eq : blockHeatBath N β (evenL ∪ evenR) Φ = blockHeatBath N β evenL Φ := by
    funext U
    exact blockHeatBath_union_of_indep_right N β h_even_sep hΦ_cont
      (indep_of_dependsOn_disjoint hΦ_dep h_disj_evenR) U
  have heven_Ψ_eq : blockHeatBath N β (evenL ∪ evenR) Ψ = blockHeatBath N β evenR Ψ := by
    funext U
    exact blockHeatBath_union_of_indep_left N β h_even_sep hΨ_cont
      (indep_of_dependsOn_disjoint hΨ_dep h_disj_evenL) U
  have hΦ'_dep : DependsOn (blockHeatBath N β (evenL ∪ evenR) Φ)
      ((((S \ evenL) ∪ collarLinks evenL : Finset (Link4D L)) : Set (Link4D L))) := by
    rw [heven_Φ_eq]; exact dependsOn_blockHeatBath N β evenL hΦ_dep
  have hΨ'_dep : DependsOn (blockHeatBath N β (evenL ∪ evenR) Ψ)
      ((((T \ evenR) ∪ collarLinks evenR : Finset (Link4D L)) : Set (Link4D L))) := by
    rw [heven_Ψ_eq]; exact dependsOn_blockHeatBath N β evenR hΨ_dep
  have hΦ'_cont : Continuous (blockHeatBath N β (evenL ∪ evenR) Φ) :=
    continuous_blockHeatBath N β (evenL ∪ evenR) hΦ_cont
  have hΨ'_cont : Continuous (blockHeatBath N β (evenL ∪ evenR) Ψ) :=
    continuous_blockHeatBath N β (evenL ∪ evenR) hΨ_cont
  refine ⟨?_, ?_, ?_⟩
  · unfold alternatingBlockSweep
    rw [heven_mul]
    funext U
    exact blockHeatBath_union_mul_of_plaquetteSeparated N β h_odd_sep hΦ'_cont hΨ'_cont
      (indep_of_dependsOn_disjoint hΦ'_dep h_disj_oddR)
      (indep_of_dependsOn_disjoint hΨ'_dep h_disj_oddL) U
  · unfold alternatingBlockSweep
    have hodd_Φ_eq : blockHeatBath N β (oddL ∪ oddR) (blockHeatBath N β (evenL ∪ evenR) Φ) =
        blockHeatBath N β oddL (blockHeatBath N β (evenL ∪ evenR) Φ) := by
      funext U
      exact blockHeatBath_union_of_indep_right N β h_odd_sep hΦ'_cont
        (indep_of_dependsOn_disjoint hΦ'_dep h_disj_oddR) U
    rw [hodd_Φ_eq]
    exact dependsOn_blockHeatBath N β oddL hΦ'_dep
  · unfold alternatingBlockSweep
    have hodd_Ψ_eq : blockHeatBath N β (oddL ∪ oddR) (blockHeatBath N β (evenL ∪ evenR) Ψ) =
        blockHeatBath N β oddR (blockHeatBath N β (evenL ∪ evenR) Ψ) := by
      funext U
      exact blockHeatBath_union_of_indep_left N β h_odd_sep hΨ'_cont
        (indep_of_dependsOn_disjoint hΨ'_dep h_disj_oddL) U
    rw [hodd_Ψ_eq]
    exact dependsOn_blockHeatBath N β oddR hΨ'_dep

/-- **Main Finite-Box Alternating Block-Mixing Covariance Decay Theorem (Zegarlinski /
Martinelli–Olivieri Bridge)**:
Suppose the alternating two-family block heat-bath sweep `P = Π_{B_odd} ∘ Π_{B_even}` contracts the
`L²(wilsonMeasure N L β)` norm of every mean-zero `SU(N)`-gauge-invariant continuous observable by
`θ ≥ 0`. Then for any two gauge-invariant continuous observables `F, G` whose supports remain
separated through `n` alternating sweep steps (`∀ k < n, SeparatedSweepStep ...`), their connected
Gibbs covariance satisfies the volume-independent exponential decay bound
`|Cov_μ(F, G)| ≤ θ ^ (2 * n) * √(Var_μ(F)) * √(Var_μ(G))`. -/
theorem abs_covariance_wilsonMeasure_le_of_alternating_block_contraction
    (N : ℕ) {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (β : ℝ) (B_even B_odd : Finset (Link4D L))
    {θ : ℝ} (hθ : 0 ≤ θ)
    (hcontract : ∀ h : GaugeConfig N L → ℝ, Continuous h → IsGaugeInvariant h →
      ∫ U, h U ∂(wilsonMeasure N L β) = 0 →
      ∫ U, (alternatingBlockSweep N β B_even B_odd h U) ^ 2 ∂(wilsonMeasure N L β) ≤
        θ ^ 2 * ∫ U, (h U) ^ 2 ∂(wilsonMeasure N L β))
    {n : ℕ} (S T : ℕ → Finset (Link4D L))
    (hsteps : ∀ k < n, SeparatedSweepStep B_even B_odd (S k) (T k) (S (k + 1)) (T (k + 1)))
    {F G : GaugeConfig N L → ℝ} (hF_cont : Continuous F) (hG_cont : Continuous G)
    (hF_gi : IsGaugeInvariant F) (hG_gi : IsGaugeInvariant G)
    (hF_dep : DependsOn F ((S 0) : Set (Link4D L)))
    (hG_dep : DependsOn G ((T 0) : Set (Link4D L))) :
    let μ := wilsonMeasure N L β
    let mF := ∫ U, F U ∂μ
    let mG := ∫ U, G U ∂μ
    |∫ U, (F U - mF) * (G U - mG) ∂μ| ≤
      θ ^ (2 * n) *
        Real.sqrt (∫ U, (F U - mF) ^ 2 ∂μ) *
        Real.sqrt (∫ U, (G U - mG) ^ 2 ∂μ) := by
  intro μ mF mG
  let P := alternatingBlockSweep N β B_even B_odd
  let f₀ : GaugeConfig N L → ℝ := fun U => F U - mF
  let g₀ : GaugeConfig N L → ℝ := fun U => G U - mG
  have hP_cont : ∀ {h : GaugeConfig N L → ℝ}, Continuous h → Continuous (P h) := fun hh =>
    continuous_blockHeatBath N β B_odd (continuous_blockHeatBath N β B_even hh)
  have hP_gi : ∀ {h : GaugeConfig N L → ℝ}, IsGaugeInvariant h → IsGaugeInvariant (P h) :=
    fun hh => (hh.blockHeatBath β B_even).blockHeatBath β B_odd
  have hP_int : ∀ {h : GaugeConfig N L → ℝ}, Continuous h → ∫ U, P h U ∂μ = ∫ U, h U ∂μ := by
    intro h hh
    unfold P alternatingBlockSweep μ
    rw [integral_wilsonMeasure_blockHeatBath N β B_odd (continuous_blockHeatBath N β B_even hh),
      integral_wilsonMeasure_blockHeatBath N β B_even hh]
  have hf₀_cont : Continuous f₀ := hF_cont.sub continuous_const
  have hg₀_cont : Continuous g₀ := hG_cont.sub continuous_const
  have hf₀_gi : IsGaugeInvariant f₀ := fun g U => by simp [f₀, hF_gi g U]
  have hg₀_gi : IsGaugeInvariant g₀ := fun g U => by simp [g₀, hG_gi g U]
  have hf₀_dep : DependsOn f₀ ((S 0) : Set (Link4D L)) := fun U₁ U₂ hU => by
    simp only [f₀, hF_dep hU]
  have hg₀_dep : DependsOn g₀ ((T 0) : Set (Link4D L)) := fun U₁ U₂ hU => by
    simp only [g₀, hG_dep hU]
  have hf₀_mean : ∫ U, f₀ U ∂μ = 0 := by
    have hiF : Integrable F μ :=
      hF_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    simp only [f₀]
    rw [integral_sub hiF (integrable_const mF)]
    simp [mF, μ, Measure.real, measure_univ]
  have hg₀_mean : ∫ U, g₀ U ∂μ = 0 := by
    have hiG : Integrable G μ :=
      hG_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    simp only [g₀]
    rw [integral_sub hiG (integrable_const mG)]
    simp [mG, μ, Measure.real, measure_univ]
  have hiter_state : ∀ k ≤ n,
      Continuous (P^[k] f₀) ∧ Continuous (P^[k] g₀) ∧
      IsGaugeInvariant (P^[k] f₀) ∧ IsGaugeInvariant (P^[k] g₀) ∧
      (∫ U, (P^[k] f₀) U ∂μ = 0) ∧ (∫ U, (P^[k] g₀) U ∂μ = 0) ∧
      DependsOn (P^[k] f₀) ((S k) : Set (Link4D L)) ∧
      DependsOn (P^[k] g₀) ((T k) : Set (Link4D L)) ∧
      (∫ U, (f₀ U * g₀ U) ∂μ = ∫ U, (P^[k] f₀ U * P^[k] g₀ U) ∂μ) ∧
      (∫ U, (P^[k] f₀ U) ^ 2 ∂μ ≤ (θ ^ 2) ^ k * ∫ U, (f₀ U) ^ 2 ∂μ) ∧
      (∫ U, (P^[k] g₀ U) ^ 2 ∂μ ≤ (θ ^ 2) ^ k * ∫ U, (g₀ U) ^ 2 ∂μ) := by
    intro k hk
    induction k with
    | zero =>
      refine ⟨hf₀_cont, hg₀_cont, hf₀_gi, hg₀_gi, hf₀_mean, hg₀_mean, hf₀_dep, hg₀_dep,
        rfl, ?_, ?_⟩ <;> simp
    | succ k ih =>
      obtain ⟨hfc, hgc, hfgi, hggi, hfm, hgm, hfd, hgd, hprod, hfnorm, hgnorm⟩ :=
        ih (Nat.le_of_succ_le hk)
      have hstep := alternatingBlockSweep_mul_of_step N β (hsteps k (Nat.lt_of_succ_le hk))
        hfc hgc hfd hgd
      simp only [Function.iterate_succ_apply']
      refine ⟨hP_cont hfc, hP_cont hgc, hP_gi hfgi, hP_gi hggi,
        (hP_int hfc).trans hfm, (hP_int hgc).trans hgm,
        hstep.2.1, hstep.2.2, ?_, ?_, ?_⟩
      · have hfg_c : Continuous (fun U : GaugeConfig N L => P^[k] f₀ U * P^[k] g₀ U) :=
          hfc.mul hgc
        rw [hprod, ← hP_int hfg_c]
        exact congrArg (fun h => ∫ U, h U ∂μ) hstep.1
      · calc
          ∫ U, (P (P^[k] f₀) U) ^ 2 ∂μ
              ≤ θ ^ 2 * ∫ U, (P^[k] f₀ U) ^ 2 ∂μ := hcontract _ hfc hfgi hfm
          _ ≤ θ ^ 2 * ((θ ^ 2) ^ k * ∫ U, (f₀ U) ^ 2 ∂μ) :=
              mul_le_mul_of_nonneg_left hfnorm (sq_nonneg θ)
          _ = (θ ^ 2) ^ (k + 1) * ∫ U, (f₀ U) ^ 2 ∂μ := by rw [pow_succ']; ring
      · calc
          ∫ U, (P (P^[k] g₀) U) ^ 2 ∂μ
              ≤ θ ^ 2 * ∫ U, (P^[k] g₀ U) ^ 2 ∂μ := hcontract _ hgc hggi hgm
          _ ≤ θ ^ 2 * ((θ ^ 2) ^ k * ∫ U, (g₀ U) ^ 2 ∂μ) :=
              mul_le_mul_of_nonneg_left hgnorm (sq_nonneg θ)
          _ = (θ ^ 2) ^ (k + 1) * ∫ U, (g₀ U) ^ 2 ∂μ := by rw [pow_succ']; ring
  obtain ⟨hfc, hgc, -, -, -, -, -, -, hprod, hfnorm, hgnorm⟩ := hiter_state n le_rfl
  rw [hprod]
  have hfc2 : Continuous (fun U : GaugeConfig N L => (P^[n] f₀ U) ^ 2) := hfc.pow 2
  have hgc2 : Continuous (fun U : GaugeConfig N L => (P^[n] g₀ U) ^ 2) := hgc.pow 2
  have hfcg : Continuous (fun U : GaugeConfig N L => P^[n] f₀ U * P^[n] g₀ U) := hfc.mul hgc
  have hi_f2 : Integrable (fun U => (P^[n] f₀ U) ^ 2) μ :=
    hfc2.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hi_g2 : Integrable (fun U => (P^[n] g₀ U) ^ 2) μ :=
    hgc2.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hi_fg : Integrable (fun U => P^[n] f₀ U * P^[n] g₀ U) μ :=
    hfcg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hcs := abs_integral_mul_le_sqrt_mul_sqrt μ hi_f2 hi_g2 hi_fg
  have hθn : 0 ≤ θ ^ n := pow_nonneg hθ n
  have hsf : Real.sqrt (∫ U, (P^[n] f₀ U) ^ 2 ∂μ) ≤
      θ ^ n * Real.sqrt (∫ U, (f₀ U) ^ 2 ∂μ) := by
    calc
      Real.sqrt (∫ U, (P^[n] f₀ U) ^ 2 ∂μ)
          ≤ Real.sqrt ((θ ^ 2) ^ n * ∫ U, (f₀ U) ^ 2 ∂μ) := Real.sqrt_le_sqrt hfnorm
      _ = Real.sqrt ((θ ^ n) ^ 2) * Real.sqrt (∫ U, (f₀ U) ^ 2 ∂μ) := by
            rw [Real.sqrt_mul (pow_nonneg (sq_nonneg θ) n), ← pow_mul, mul_comm 2 n, pow_mul]
      _ = θ ^ n * Real.sqrt (∫ U, (f₀ U) ^ 2 ∂μ) := by rw [Real.sqrt_sq hθn]
  have hsg : Real.sqrt (∫ U, (P^[n] g₀ U) ^ 2 ∂μ) ≤
      θ ^ n * Real.sqrt (∫ U, (g₀ U) ^ 2 ∂μ) := by
    calc
      Real.sqrt (∫ U, (P^[n] g₀ U) ^ 2 ∂μ)
          ≤ Real.sqrt ((θ ^ 2) ^ n * ∫ U, (g₀ U) ^ 2 ∂μ) := Real.sqrt_le_sqrt hgnorm
      _ = Real.sqrt ((θ ^ n) ^ 2) * Real.sqrt (∫ U, (g₀ U) ^ 2 ∂μ) := by
            rw [Real.sqrt_mul (pow_nonneg (sq_nonneg θ) n), ← pow_mul, mul_comm 2 n, pow_mul]
      _ = θ ^ n * Real.sqrt (∫ U, (g₀ U) ^ 2 ∂μ) := by rw [Real.sqrt_sq hθn]
  calc
    |∫ U, P^[n] f₀ U * P^[n] g₀ U ∂μ|
        ≤ Real.sqrt (∫ U, (P^[n] f₀ U) ^ 2 ∂μ) *
            Real.sqrt (∫ U, (P^[n] g₀ U) ^ 2 ∂μ) := hcs
    _ ≤ (θ ^ n * Real.sqrt (∫ U, (f₀ U) ^ 2 ∂μ)) *
          (θ ^ n * Real.sqrt (∫ U, (g₀ U) ^ 2 ∂μ)) :=
        mul_le_mul hsf hsg (Real.sqrt_nonneg _) (mul_nonneg hθn (Real.sqrt_nonneg _))
    _ = θ ^ (2 * n) * Real.sqrt (∫ U, (f₀ U) ^ 2 ∂μ) *
          Real.sqrt (∫ U, (g₀ U) ^ 2 ∂μ) := by
        rw [two_mul, pow_add]; ring

/-- **Equilibrium Good-Collar vs Bad-Collar `L²` Contraction Decomposition**:
When worst-case frustrated collar configurations `E_bad` fail to contract (as above the 3D surface
ordering threshold `β_wall^* ≈ 2.45`), decomposing `L²(wilsonMeasure N L β)` into `E_badᶜ`
(contracting at rate `θ_good`) and `E_bad` bounds the total `L²` norm via `√(μ(E_bad))` times the
fourth-moment scale `√(∫ g^4 ∂μ)`. -/
theorem integral_sq_le_of_goodCollar_contraction
    {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (β : ℝ) {E_bad : Set (GaugeConfig N L)} (hE : MeasurableSet E_bad)
    {f g : GaugeConfig N L → ℝ} (hg : Continuous g) {θ_good : ℝ}
    (hgood : ∫ U in E_badᶜ, (g U) ^ 2 ∂(wilsonMeasure N L β) ≤
      θ_good ^ 2 * ∫ U, (f U) ^ 2 ∂(wilsonMeasure N L β)) :
    ∫ U, (g U) ^ 2 ∂(wilsonMeasure N L β) ≤
      θ_good ^ 2 * ∫ U, (f U) ^ 2 ∂(wilsonMeasure N L β) +
        Real.sqrt ((wilsonMeasure N L β).real E_bad) *
          Real.sqrt (∫ U, (g U) ^ 4 ∂(wilsonMeasure N L β)) := by
  set μ := wilsonMeasure N L β
  have hgc2 : Continuous (fun U : GaugeConfig N L => (g U) ^ 2) := hg.pow 2
  have hgc4 : Continuous (fun U : GaugeConfig N L => (g U) ^ 4) := hg.pow 4
  have hg2_int : Integrable (fun U => (g U) ^ 2) μ :=
    hgc2.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hg4_int : Integrable (fun U => (g U) ^ 4) μ :=
    hgc4.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [← integral_add_compl hE hg2_int, add_comm]
  refine add_le_add hgood ?_
  have h1_int : Integrable (fun _ : GaugeConfig N L => ((1 : ℝ)) ^ 2) (μ.restrict E_bad) :=
    integrable_const _
  have h2_int : Integrable (fun U : GaugeConfig N L => ((g U) ^ 2) ^ 2) (μ.restrict E_bad) := by
    have hpow : (fun U : GaugeConfig N L => ((g U) ^ 2) ^ 2) = fun U => (g U) ^ 4 := by
      funext U; ring
    rw [hpow]; exact hg4_int.restrict
  have h12_int : Integrable (fun U : GaugeConfig N L => (1 : ℝ) * (g U) ^ 2) (μ.restrict E_bad) := by
    simpa only [one_mul] using hg2_int.restrict
  have hcs := abs_integral_mul_le_sqrt_mul_sqrt (μ.restrict E_bad) h1_int h2_int h12_int
  simp only [one_mul, one_pow, integral_const, smul_eq_mul, mul_one] at hcs
  have hreal : (μ.restrict E_bad).real Set.univ = μ.real E_bad := by
    simp [Measure.real]
  rw [hreal] at hcs
  have hnonneg : 0 ≤ ∫ U in E_bad, (g U) ^ 2 ∂μ := integral_nonneg fun U => sq_nonneg (g U)
  rw [abs_of_nonneg hnonneg] at hcs
  have hpow4 : (∫ U in E_bad, ((g U) ^ 2) ^ 2 ∂μ) ≤ ∫ U, (g U) ^ 4 ∂μ := by
    have heq : (fun U : GaugeConfig N L => ((g U) ^ 2) ^ 2) = fun U => (g U) ^ 4 := by
      funext U; ring
    rw [heq]
    exact setIntegral_le_integral hg4_int (Eventually.of_forall fun U => by positivity)
  exact hcs.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hpow4) (Real.sqrt_nonneg _))

end TruthMines.Core.MeasureTheory.GaugeTheory
