module

public import TruthMines.YangMills4DMassGap.BlockAxialHaarIntegrationAndEffectiveRGAction

/-!
# Multi-Scale Conditional Wilson–Balaban RG Variance, UV-Chord Glauber Fiber Coercivity, and 4D-Volume-Free Weak-Coupling Correlator Cascade

This module advances the 4D non-Abelian `SU(N)` Wilson–Balaban renormalization-group (RG) and
weak-coupling (`β → ∞`) mass-gap program from the single-step `15 + 4 + 45 = 64` block-axial Haar
elimination and orthogonal `L²(μ_β)` UV–IR decomposition of
`TruthMines.YangMills4DMassGap.BlockAxialHaarIntegrationAndEffectiveRGAction` to **quantitative
two-sided polynomial weak-coupling sandwiches on conditional UV fiber variance** and **arbitrary-depth
(`k`-scale) non-perturbative martingale variance & macroscopic-lag (`2^k · τ`) correlator cascades
with 4D-volume-uniform (`M`-independent) `O_{N, k}(β⁻¹)` UV error control**:

1. **Exact Non-Abelian Backbone Bridge, Pure UV-Chord Fluctuation Field (`pureInterScaleFluctuation`),
   Pythagorean Variational Principle, and Constructive `O_N(β⁻¹)` Conditional RG Variance Decay**
   (`pureInterScaleFluctuation`, `IsLinkFrobQuadLipschitz`,
   `pureInterScaleFluctuation_backbone_bridge_and_condRGVariance_inv_beta_upper`):
   - **Exact Non-Abelian Backbone Bridge & Quadratic `O_N(β⁻¹)` Decimation Matching**:
     for every fine configuration `U : GaugeConfig N (2 • M)` and coarse link `ec : Link4D M`,
     `pureDecimatedGaugeConfig U ec = interScaleFluctuation U (coarseBackboneEmbed ec) * rgDecimatedGaugeConfig U ec`
     and
     `frobNormSq ((pureDecimatedGaugeConfig U ec).1 - (rgDecimatedGaugeConfig U ec).1) = frobNormSq ((interScaleFluctuation U (coarseBackboneEmbed ec)).1 - 1)`,
     upgrading the `O_N(β^{-1/2})` matching of `pureDecimatedGaugeConfig` and Newton–Schulz
     `SU(N)`-projected `rgDecimatedGaugeConfig` to quadratic `L²(μ_β)` rate
     `≤ (62370 * N² * stage1CancelRate N) / β`;
   - **Pure `45`-Chord Support & Inverse Fiber Coordinate to `dressCoarseProlongation`**:
     `pureInterScaleFluctuation U e = blockAxialGaugeFix U e * (prolongCoarseConfig (pureDecimatedGaugeConfig U) e)⁻¹`
     is continuous on `GaugeConfig N (2 • M)`, equals `1 ∈ SU(N)` identically on all
     `15 ∏_α M_α` intra-block tree links **and** all `4 ∏_α M_α` coarse backbone links
     (`isUVChordLink e = false → pureInterScaleFluctuation U e = 1`), satisfies exact fiber
     reconstruction
     `dressCoarseProlongation (pureDecimatedGaugeConfig U) (pureInterScaleFluctuation U) = blockAxialGaugeFix U`,
     transforms adjoint-covariantly under fine gauge transformations, vanishes on flat and
     commuting-toron backgrounds, obeys unconditional all-coupling 4D-volume-free global UV mass
     coercivity
     `∑_e frobNormSq ((pureInterScaleFluctuation U e).1 - 1) ≤ ((12711168 * N²) / β) * wilsonAction β U`,
     and satisfies constructive weak-coupling per-link `O_N(β⁻¹)` decay
     `𝔼_{β, 2M}[frobNormSq ((pureInterScaleFluctuation U e).1 - 1)] ≤ (249480 * N² * stage1CancelRate N) / β`;
   - **Pythagorean Variational Principle & Quadratic `O_N(β⁻¹)` Even-Time Correlator Matching**:
     for every continuous block-axial-invariant observable `F` satisfying
     `IsLinkFrobQuadLipschitz S C_F F`,
     `effectiveRGExpectation β (condRGVariance β F) + effectiveRGExpectation β ((condRGExpectation β F - F ∘ prolongCoarseConfig)²) ≤ (C_F * S.card * 249480 * N² * stage1CancelRate N) / β`,
     bounding both expected conditional UV variance and tree-level prolongation discrepancy—and
     hence `|sliceConnectedCorrelator N (2 • M) β F (2 * τ) - effectiveRGConnectedCorrelator β (condRGExpectation β F) τ|`
     uniformly across all coarse lags `τ : ℕ`—at constructive 4D-volume-free `O_N(β⁻¹)` rate.

2. **Exact Multi-Link UV-Chord Glauber Orthogonal Decomposition and Constructive `∃ β₀`-Free
   Two-Sided Polynomial Weak-Coupling Glueball Variance Sandwiches (`Ω_N(β⁻²) ≤ 𝔼[Var_β(F | V)] ≤ O_N(β⁻¹)`)**
   (`condRGVariance_uvChord_glauber_coercivity_and_twoSided_glueball_sandwich`):
   - Every UV chord link `e` (`isUVChordLink e = true`) leaves `pureDecimatedGaugeConfig` strictly
     pointwise invariant (`pureDecimatedGaugeConfig (Function.update U e g) = pureDecimatedGaugeConfig U`),
     yielding the exact multi-link UV-chord Glauber decomposition
     `effectiveRGExpectation β (condRGVariance β F) = pastLinkGibbsFluctSum N (2 • M) es β F + wilsonExpectation N (2 • M) β ((pastLinkGibbsSweep es β F - condRGExpectation β F ∘ pureDecimatedGaugeConfig)²)`
     for any list `es` of UV chord links;
   - Every `1 × 1` plaquette `p : Plaquette4D (2 • M)` (spatial or temporal) contains a boundary UV
     chord link and satisfies `IsLinkFrobQuadLipschitz (boundaryFinset p) (4 / N)` with
     `(boundaryFinset p).card = 4`, establishing constructive `∃ β₀`-free 4D-volume-uniform
     two-sided polynomial weak-coupling sandwiches (`β ≥ constructiveWeakCouplingThreshold N`) for
     every `1 × 1` plaquette (`(N² - 1) / (1152 N² β²) ≤ ⋯ ≤ (3991680 N · stage1CancelRate N) / β`),
     `zeroSliceSpatialPlaquette x`, `zeroSliceCubicScalarPlaquette x`
     (`(N² - 1) / (10368 N² β²) ≤ ⋯`), and `zeroSliceOctahedralScalarPlaquette x`
     (`(N² - 1) / (165888 N² β²) ≤ ⋯`), together with a **4D-volume-uniform (`M`-independent)
     `Ω_N(β⁻²)` UV conditional variance floor**
     `(N² - 1) / (2592 N² β²) ≤ effectiveRGExpectation β (condRGVariance β (sliceZeroMomentumOctahedralClover 0))`
     via the `M_1 (2 M_2) M_3` pairwise plaquette-disjoint odd-shifted UV-chord subgrid
     `((0, 2 a_1, x_2, 2 a_3 + 1), 2)`.

3. **Arbitrary-Depth (`k`-Scale) Cast-Free Wilson–Balaban Effective-RG Martingale Tower, Law of
   Total Variance, and Macroscopic-Lag (`2^k · τ`) Orthogonal Temporal Correlator Cascade**
   (`rgScaleLattice`, `pureRGDecimate`, `prolongRGScale`, `weightedExpectation`,
   `weightedVariance`, `weightedConnectedCorrelator`, `rgPushWeight`, `rgWeightedCondExpectation`,
   `rgWeightedCondVariance`, `iteratedPushWeight`, `iteratedCondExpectation`,
   `iteratedExpectedUVVarianceSum`,
   `multiscaleEffectiveRG_martingale_variance_and_correlator_cascade`):
   - Iterates exact block-axial Haar integration across arbitrary scale depth `k : ℕ` on the
     left-doubling dyadic lattice `rgScaleLattice k M` (`rgScaleLattice (k + 1) M = 2 • rgScaleLattice k M`),
     proving strict positivity, continuity, partition-function conservation, coarse `SU(N)^M`
     gauge invariance, `2^k`-step time-shift equivariance, exact `k`-scale Tower Law, `L²(μ_w)`
     orthogonality to all coarse pullbacks `O ∘ pureRGDecimate k`, the **exact `k`-scale martingale
     Law of Total Variance**, the **exact `k`-scale Pythagorean variational identity**, and the
     **exact `k`-scale macroscopic-lag (`2^k · τ`) temporal correlator approximation bound**
     `|sliceConnectedCorrelator N (rgScaleLattice k M) β F (2^k * τ) - weightedConnectedCorrelator (iteratedPushWeight k (boltzmannWeight β)) (iteratedCondExpectation k (boltzmannWeight β) F) τ| ≤ iteratedExpectedUVVarianceSum k (boltzmannWeight β) F`.

4. **Multi-Scale Block-Axial Gauge Telescope, `4^k` Pure-Decimation Action Stability, and
   4D-Volume-Uniform (`M`-Independent) Constructive `O_{N, k}(β⁻¹)` Multi-Scale Conditional Variance
   & Macroscopic-Lag Correlator Convergence**
   (`multiscaleBlockAxialGaugeFix`,
   `multiscaleCondRGVariance_volumeFree_inv_beta_decay_and_correlator_approximation`):
   - Proves exact non-Abelian `2 × 2` surface-lasso action stability
     `wilsonAction β (pureDecimatedGaugeConfig U) ≤ 4 * wilsonAction β U` (`4^k` across `k` scales
     with `N`-free base `4`), constructs the `k`-scale gauge transformation
     `multiscaleBlockAxialGaugeFix k U`, and combines `2^k`-block `configTranslate`
     equidistribution with global UV coercivity to cancel `∏_α M_α` identically, proving
     4D-volume-uniform (`M`-independent) constructive `O_{N, k}(β⁻¹)` decay of
     `iteratedExpectedUVVarianceSum k (boltzmannWeight β) F`, `k`-scale tree-level prolongation
     discrepancy, and `|C_F(2^k * τ) - C^{eff, k}_{𝔼_k[F]}(τ)|` across all `k : ℕ` and all `τ : ℕ`.
-/

@[expose] public section

namespace TruthMines.YangMills4DMassGap

open MeasureTheory Matrix BigOperators Complex

/-! ## Section 1: Pure UV-Chord Fluctuation Field (`pureInterScaleFluctuation`), Exact Non-Abelian
Backbone Bridge, Pythagorean Variational Principle, and Constructive `O_N(β⁻¹)` Conditional RG
Variance & Correlator Decay -/

/-- Pure ultraviolet chord fluctuation gauge field on `GaugeConfig N (fun α => 2 * M α)`:
`pureInterScaleFluctuation U e = blockAxialGaugeFix U e * (prolongCoarseConfig (pureDecimatedGaugeConfig U) e)⁻¹`.
Unlike `interScaleFluctuation` (which uses Newton–Schulz `SU(N)`-stapled `rgDecimatedGaugeConfig`),
`pureInterScaleFluctuation` is globally continuous on `GaugeConfig N (2 • M)`, equals `1 ∈ SU(N)`
identically on all `15 ∏_α M_α` intra-block tree links **and** all `4 ∏_α M_α` coarse backbone links
(`isUVChordLink e = false`), and provides the exact inverse fiber coordinate to
`dressCoarseProlongation`. -/
def pureInterScaleFluctuation {N : ℕ} {M : Fin 4 → ℕ}
    (U : GaugeConfig N (fun α => 2 * M α)) : GaugeConfig N (fun α => 2 * M α) :=
  fun e => blockAxialGaugeFix U e * (prolongCoarseConfig (pureDecimatedGaugeConfig U) e)⁻¹

/-- Quadratic Frobenius-norm Lipschitz regularity of a lattice observable `F : GaugeConfig N L → ℝ`
supported on a finite link set `S : Finset (Link4D L)` with constant `C_F : ℝ`:
`(F U₁ - F U₂)² ≤ C_F * ∑ e ∈ S, frobNormSq ((U₁ e).1 - (U₂ e).1)` for all `U₁, U₂`. -/
def IsLinkFrobQuadLipschitz {N : ℕ} {L : Fin 4 → ℕ}
    (S : Finset (Link4D L)) (C_F : ℝ) (F : GaugeConfig N L → ℝ) : Prop :=
  ∀ U₁ U₂ : GaugeConfig N L,
    (F U₁ - F U₂) ^ 2 ≤ C_F * ∑ e ∈ S, frobNormSq ((U₁ e).1 - (U₂ e).1)

private instance instNeZeroTwoMul_m44 {m : ℕ} [NeZero m] : NeZero (2 * m) :=
  ⟨Nat.mul_ne_zero (by decide) (NeZero.ne m)⟩

private theorem sun_mem_unitary_m44 {N : ℕ} (W : SUN N) :
    W.1 ∈ Matrix.unitaryGroup (Fin N) ℂ :=
  (Matrix.mem_specialUnitaryGroup_iff.mp W.2).1

private theorem frobNormSq_sub_eq_mul_inv_sub_one_m44 {N : ℕ} (A B : SUN N) :
    frobNormSq (A.1 - B.1) = frobNormSq ((A * B⁻¹).1 - 1) := by
  have hfact : (A * B⁻¹).1 - 1 = (A.1 - B.1) * (B⁻¹).1 := by
    have hBB : B.1 * (B⁻¹).1 = 1 := congrArg Subtype.val (mul_inv_cancel B)
    change A.1 * (B⁻¹).1 - 1 = (A.1 - B.1) * (B⁻¹).1
    rw [Matrix.sub_mul, hBB]
  rw [hfact, frobNormSq_mul_unitary_right (A.1 - B.1) (sun_mem_unitary_m44 B⁻¹)]

private theorem frobNormSq_conj_sub_m44 {N : ℕ} (g A B : SUN N) :
    frobNormSq ((g * A * g⁻¹).1 - (g * B * g⁻¹).1) = frobNormSq (A.1 - B.1) := by
  have hfact : (g * A * g⁻¹).1 - (g * B * g⁻¹).1 = g.1 * (A.1 - B.1) * (g⁻¹).1 := by
    change g.1 * A.1 * (g⁻¹).1 - g.1 * B.1 * (g⁻¹).1 = g.1 * (A.1 - B.1) * (g⁻¹).1
    rw [Matrix.mul_sub, Matrix.sub_mul]
  rw [hfact, frobNormSq_mul_unitary_right _ (sun_mem_unitary_m44 g⁻¹),
    frobNormSq_unitary_mul_left (sun_mem_unitary_m44 g)]

private theorem frobNormSq_gaugeTransform_sub_m44 {N : ℕ} {L : Fin 4 → ℕ}
    (γ : Site4D L → SUN N) (U₁ U₂ : GaugeConfig N L) (e : Link4D L) :
    frobNormSq ((gaugeTransform γ U₁ e).1 - (gaugeTransform γ U₂ e).1) =
      frobNormSq ((U₁ e).1 - (U₂ e).1) := by
  unfold gaugeTransform
  have hfact :
      (γ e.1 * U₁ e * (γ (shiftSite e.1 e.2))⁻¹).1 -
        (γ e.1 * U₂ e * (γ (shiftSite e.1 e.2))⁻¹).1 =
      (γ e.1).1 * ((U₁ e).1 - (U₂ e).1) * ((γ (shiftSite e.1 e.2))⁻¹).1 := by
    change (γ e.1).1 * (U₁ e).1 * ((γ (shiftSite e.1 e.2))⁻¹).1 -
        (γ e.1).1 * (U₂ e).1 * ((γ (shiftSite e.1 e.2))⁻¹).1 = _
    rw [Matrix.mul_sub, Matrix.sub_mul]
  rw [hfact,
    frobNormSq_mul_unitary_right _ (sun_mem_unitary_m44 (γ (shiftSite e.1 e.2))⁻¹),
    frobNormSq_unitary_mul_left (sun_mem_unitary_m44 (γ e.1))]

private theorem frobNormSq_sub_le_two_m44 {N : ℕ} (A B : Matrix (Fin N) (Fin N) ℂ) :
    frobNormSq (A - B) ≤ 2 * (frobNormSq A + frobNormSq B) := by
  rw [sub_eq_add_neg, ← frobNormSq_neg B]
  exact frobNormSq_add_le A (-B)

private theorem frobNormSq_SUN_one_sub_one_m44 {N : ℕ} :
    frobNormSq (((1 : SUN N).1) - 1) = 0 := by
  change frobNormSq ((1 : Matrix (Fin N) (Fin N) ℂ) - 1) = 0
  rw [sub_self]
  unfold frobNormSq
  simp

private theorem embedEvenSite_val_m44 {M : Fin 4 → ℕ} [∀ α, NeZero (M α)]
    (y : Site4D M) (α : Fin 4) :
    (embedEvenSite y α).val = 2 * (y α).val := by
  have hy : (y α).val < M α := (y α).val_lt
  unfold embedEvenSite
  dsimp only
  exact ZMod.val_natCast_of_lt (by omega)

private theorem blockCoarseSite_val_m44 {M : Fin 4 → ℕ} [∀ α, NeZero (M α)]
    (x : Site4D (fun α => 2 * M α)) (α : Fin 4) :
    (blockCoarseSite x α).val = (x α).val / 2 := by
  have hx : (x α).val < 2 * M α := (x α).val_lt
  unfold blockCoarseSite
  exact ZMod.val_natCast_of_lt (by omega)

private theorem shift_embedEvenSite_val_m44 {M : Fin 4 → ℕ} [∀ α, NeZero (M α)]
    (y : Site4D M) (μ α : Fin 4) :
    (shiftSite (embedEvenSite y) μ α).val =
      if α = μ then 2 * (y μ).val + 1 else 2 * (y α).val := by
  by_cases hα : α = μ
  · subst hα
    simp only [↓reduceIte, shiftSite, Function.update_self]
    have hy : (y α).val < M α := (y α).val_lt
    have hev := embedEvenSite_val_m44 y α
    have h1 : embedEvenSite y α + 1 = ((2 * (y α).val + 1 : ℕ) : ZMod (2 * M α)) := by
      rw [Nat.cast_add, Nat.cast_one, ← hev, ZMod.natCast_zmod_val]
    rw [h1]
    exact ZMod.val_natCast_of_lt (by omega)
  · simp only [hα, ↓reduceIte, shiftSite, Function.update_of_ne hα]
    exact embedEvenSite_val_m44 y α

private theorem blockCoarseSite_shift_embedEvenSite_m44 {M : Fin 4 → ℕ} [∀ α, NeZero (M α)]
    (y : Site4D M) (μ : Fin 4) :
    blockCoarseSite (shiftSite (embedEvenSite y) μ) = y := by
  ext α
  apply ZMod.val_injective
  rw [blockCoarseSite_val_m44, shift_embedEvenSite_val_m44]
  split_ifs with hα
  · subst hα; omega
  · omega

private theorem blockCoarseSite_embedEvenSite_m44 {M : Fin 4 → ℕ} [∀ α, NeZero (M α)]
    (y : Site4D M) :
    blockCoarseSite (embedEvenSite y) = y := by
  ext α
  apply ZMod.val_injective
  rw [blockCoarseSite_val_m44, embedEvenSite_val_m44]
  omega

private theorem isBlockTreeLink_iff_m44 {M : Fin 4 → ℕ}
    (e : Link4D (fun α => 2 * M α)) :
    isBlockTreeLink e = true ↔
      (e.1 e.2).val % 2 = 0 ∧ ∀ α : Fin 4, e.2 < α → (e.1 α).val % 2 = 0 := by
  unfold isBlockTreeLink
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]

private theorem isCoarseBackboneLink_iff_m44 {M : Fin 4 → ℕ}
    (e : Link4D (fun α => 2 * M α)) :
    isCoarseBackboneLink e = true ↔
      (e.1 e.2).val % 2 = 1 ∧ ∀ α : Fin 4, α ≠ e.2 → (e.1 α).val % 2 = 0 := by
  unfold isCoarseBackboneLink
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]

private theorem isBlockTreeLink_embedEvenSite_m44 {M : Fin 4 → ℕ} [∀ α, NeZero (M α)]
    (y : Site4D M) (μ : Fin 4) :
    isBlockTreeLink (embedEvenSite y, μ) = true := by
  rw [isBlockTreeLink_iff_m44]
  refine ⟨?_, fun α _ => ?_⟩ <;> (rw [embedEvenSite_val_m44]; omega)

private theorem isCoarseBackboneLink_embed_m44 {M : Fin 4 → ℕ} [∀ α, NeZero (M α)]
    (ec : Link4D M) :
    isCoarseBackboneLink (coarseBackboneEmbed ec) = true := by
  rw [isCoarseBackboneLink_iff_m44]
  unfold coarseBackboneEmbed
  dsimp only
  refine ⟨?_, fun α hα => ?_⟩
  · rw [shift_embedEvenSite_val_m44]; simp only [↓reduceIte]; omega
  · rw [shift_embedEvenSite_val_m44]; simp only [hα, ↓reduceIte]; omega

private theorem coarseBackboneEmbed_blockCoarseSite_m44 {M : Fin 4 → ℕ} [∀ α, NeZero (M α)]
    {e : Link4D (fun α => 2 * M α)} (hb : isCoarseBackboneLink e = true) :
    coarseBackboneEmbed (blockCoarseSite e.1, e.2) = e := by
  rcases (isCoarseBackboneLink_iff_m44 e).mp hb with ⟨hodd, hev⟩
  rcases e with ⟨x, μ⟩
  dsimp only at hodd hev ⊢
  unfold coarseBackboneEmbed
  ext1
  · ext α
    apply ZMod.val_injective
    rw [shift_embedEvenSite_val_m44]
    by_cases hα : α = μ
    · subst hα
      simp only [↓reduceIte, blockCoarseSite_val_m44]
      omega
    · simp only [hα, ↓reduceIte, blockCoarseSite_val_m44]
      have := hev α hα
      omega
  · rfl

private theorem coarseBackboneEmbed_injective_m44 {M : Fin 4 → ℕ} [∀ α, NeZero (M α)] :
    Function.Injective (coarseBackboneEmbed (M := M)) := by
  intro ec₁ ec₂ (h : coarseBackboneEmbed ec₁ = coarseBackboneEmbed ec₂)
  have hdir : ec₁.2 = ec₂.2 := congrArg (fun e : Link4D (fun α => 2 * M α) => e.2) h
  have hsite : blockCoarseSite (coarseBackboneEmbed ec₁).1 =
      blockCoarseSite (coarseBackboneEmbed ec₂).1 :=
    congrArg (fun e : Link4D (fun α => 2 * M α) => blockCoarseSite e.1) h
  unfold coarseBackboneEmbed at hsite
  rw [blockCoarseSite_shift_embedEvenSite_m44, blockCoarseSite_shift_embedEvenSite_m44] at hsite
  exact Prod.ext hsite hdir

private theorem prolongCoarseConfig_coarseBackboneEmbed_m44 {N : ℕ} {M : Fin 4 → ℕ}
    [∀ α, NeZero (M α)] (V : GaugeConfig N M) (ec : Link4D M) :
    prolongCoarseConfig V (coarseBackboneEmbed ec) = V ec := by
  unfold prolongCoarseConfig coarseBackboneEmbed
  dsimp only
  have hodd : (shiftSite (embedEvenSite ec.1) ec.2 ec.2).val % 2 = 1 := by
    rw [shift_embedEvenSite_val_m44]; simp only [↓reduceIte]; omega
  simp only [hodd, ↓reduceIte, blockCoarseSite_shift_embedEvenSite_m44]

private theorem pureDecimatedGaugeConfig_eq_blockAxialGaugeFix_backbone_m44
    {N : ℕ} {M : Fin 4 → ℕ} [∀ α, NeZero (M α)]
    (U : GaugeConfig N (fun α => 2 * M α)) (ec : Link4D M) :
    pureDecimatedGaugeConfig U ec = blockAxialGaugeFix U (coarseBackboneEmbed ec) := by
  have hpure_ax :=
    (blockTreeProject_and_spliceCoarseBackbone_exact_haar_elimination
      (N := N) (M := M)).2.1 U |>.1
  rw [← hpure_ax]
  unfold pureDecimatedGaugeConfig coarseBackboneEmbed
  have htree1 : blockAxialGaugeFix U (embedEvenSite ec.1, ec.2) = 1 :=
    (blockAxialGaugeFix_and_prolongCoarseConfig_exact_section_and_action_scaling
      (N := N) (M := M)).2.1 U |>.2.2.1 _ (isBlockTreeLink_embedEvenSite_m44 ec.1 ec.2)
  rw [htree1, one_mul]

private theorem pureDecimated_eq_interScaleFluctuation_mul_rgDecimated_m44
    {N : ℕ} {M : Fin 4 → ℕ} [∀ α, NeZero (M α)]
    (U : GaugeConfig N (fun α => 2 * M α)) (ec : Link4D M) :
    pureDecimatedGaugeConfig U ec =
      interScaleFluctuation U (coarseBackboneEmbed ec) * rgDecimatedGaugeConfig U ec := by
  rw [pureDecimatedGaugeConfig_eq_blockAxialGaugeFix_backbone_m44 U ec,
    (interScaleFluctuation_adjointCovariance_volumeFree_coercivity_and_action_sandwich
      (N := N) (M := M)).2.1 U |>.1 (coarseBackboneEmbed ec),
    prolongCoarseConfig_coarseBackboneEmbed_m44]

private theorem frobNormSq_pureDecimated_sub_rgDecimated_m44
    {N : ℕ} {M : Fin 4 → ℕ} [∀ α, NeZero (M α)]
    (U : GaugeConfig N (fun α => 2 * M α)) (ec : Link4D M) :
    frobNormSq ((pureDecimatedGaugeConfig U ec).1 - (rgDecimatedGaugeConfig U ec).1) =
      frobNormSq ((interScaleFluctuation U (coarseBackboneEmbed ec)).1 - 1) := by
  rw [frobNormSq_sub_eq_mul_inv_sub_one_m44,
    pureDecimated_eq_interScaleFluctuation_mul_rgDecimated_m44 U ec,
    mul_inv_cancel_right]

private theorem continuous_blockCornerHolonomy_m44 {N : ℕ} {M : Fin 4 → ℕ}
    (x : Site4D (fun α => 2 * M α)) :
    Continuous (fun U : GaugeConfig N (fun α => 2 * M α) => blockCornerHolonomy U x) := by
  have cf : ∀ (b : Prop) [Decidable b] (e : Link4D (fun α => 2 * M α)),
      Continuous (fun U : GaugeConfig N (fun α => 2 * M α) => if b then U e else 1) := by
    intro b _ e
    by_cases hb : b
    · simp only [hb, ↓reduceIte]; exact continuous_apply e
    · simp only [hb, ↓reduceIte]; exact continuous_const
  unfold blockCornerHolonomy
  exact (((cf _ _).mul (cf _ _)).mul (cf _ _)).mul (cf _ _)

private theorem continuous_blockAxialGaugeFix_m44 {N : ℕ} {M : Fin 4 → ℕ} :
    Continuous (blockAxialGaugeFix (N := N) (M := M)) := by
  refine continuous_pi fun e => ?_
  unfold blockAxialGaugeFix gaugeTransform
  exact ((continuous_blockCornerHolonomy_m44 e.1).mul (continuous_apply e)).mul
    (continuous_blockCornerHolonomy_m44 (shiftSite e.1 e.2)).inv

private theorem continuous_pureDecimatedGaugeConfig_m44 {N : ℕ} {M : Fin 4 → ℕ} :
    Continuous (pureDecimatedGaugeConfig (N := N) (M := M)) := by
  refine continuous_pi fun ec => ?_
  unfold pureDecimatedGaugeConfig
  exact (continuous_apply _).mul (continuous_apply _)

private theorem continuous_prolongCoarseConfig_m44 {N : ℕ} {M : Fin 4 → ℕ} :
    Continuous (prolongCoarseConfig (N := N) (M := M)) := by
  refine continuous_pi fun e => ?_
  unfold prolongCoarseConfig
  by_cases h : (e.1 e.2).val % 2 = 1
  · simp only [h, ↓reduceIte]; exact continuous_apply _
  · simp only [h, ↓reduceIte]; exact continuous_const

private theorem continuous_pureInterScaleFluctuation_m44 {N : ℕ} {M : Fin 4 → ℕ} :
    Continuous (pureInterScaleFluctuation (N := N) (M := M)) := by
  refine continuous_pi fun e => ?_
  unfold pureInterScaleFluctuation
  exact ((continuous_apply e).comp continuous_blockAxialGaugeFix_m44).mul
    (((continuous_apply e).comp
      (continuous_prolongCoarseConfig_m44.comp continuous_pureDecimatedGaugeConfig_m44)).inv)

private theorem pureInterScaleFluctuation_mul_prolong_m44 {N : ℕ} {M : Fin 4 → ℕ}
    (U : GaugeConfig N (fun α => 2 * M α)) (e : Link4D (fun α => 2 * M α)) :
    pureInterScaleFluctuation U e *
        prolongCoarseConfig (pureDecimatedGaugeConfig U) e =
      blockAxialGaugeFix U e := by
  unfold pureInterScaleFluctuation
  group

private theorem pureInterScaleFluctuation_eq_one_of_isBlockTreeLink_m44
    {N : ℕ} {M : Fin 4 → ℕ} [∀ α, NeZero (M α)]
    (U : GaugeConfig N (fun α => 2 * M α)) {e : Link4D (fun α => 2 * M α)}
    (ht : isBlockTreeLink e = true) :
    pureInterScaleFluctuation U e = 1 := by
  have hev : (e.1 e.2).val % 2 = 0 := ((isBlockTreeLink_iff_m44 e).mp ht).1
  have hax1 : blockAxialGaugeFix U e = 1 :=
    (blockAxialGaugeFix_and_prolongCoarseConfig_exact_section_and_action_scaling
      (N := N) (M := M)).2.1 U |>.2.2.1 e ht
  have hpr1 : prolongCoarseConfig (pureDecimatedGaugeConfig U) e = 1 := by
    unfold prolongCoarseConfig
    have hnot1 : ¬ (e.1 e.2).val % 2 = 1 := by omega
    simp only [hnot1, ↓reduceIte]
  unfold pureInterScaleFluctuation
  rw [hax1, hpr1, inv_one, mul_one]

private theorem pureInterScaleFluctuation_eq_one_of_isCoarseBackboneLink_m44
    {N : ℕ} {M : Fin 4 → ℕ} [∀ α, NeZero (M α)]
    (U : GaugeConfig N (fun α => 2 * M α)) {e : Link4D (fun α => 2 * M α)}
    (hb : isCoarseBackboneLink e = true) :
    pureInterScaleFluctuation U e = 1 := by
  have he_eq := coarseBackboneEmbed_blockCoarseSite_m44 hb
  rw [← he_eq]
  unfold pureInterScaleFluctuation
  rw [prolongCoarseConfig_coarseBackboneEmbed_m44,
    pureDecimatedGaugeConfig_eq_blockAxialGaugeFix_backbone_m44,
    mul_inv_cancel]

private theorem pureInterScaleFluctuation_eq_one_of_not_uvChord_m44
    {N : ℕ} {M : Fin 4 → ℕ} [∀ α, NeZero (M α)]
    (U : GaugeConfig N (fun α => 2 * M α)) {e : Link4D (fun α => 2 * M α)}
    (hnot : isUVChordLink e = false) :
    pureInterScaleFluctuation U e = 1 := by
  unfold isUVChordLink at hnot
  cases ht : isBlockTreeLink e
  · cases hb : isCoarseBackboneLink e
    · rw [ht, hb] at hnot; exact Bool.noConfusion hnot
    · exact pureInterScaleFluctuation_eq_one_of_isCoarseBackboneLink_m44 U hb
  · exact pureInterScaleFluctuation_eq_one_of_isBlockTreeLink_m44 U ht

private theorem dressCoarseProlongation_pureDecimated_pureInterScale_m44
    {N : ℕ} {M : Fin 4 → ℕ} [∀ α, NeZero (M α)]
    (U : GaugeConfig N (fun α => 2 * M α)) :
    dressCoarseProlongation (pureDecimatedGaugeConfig U) (pureInterScaleFluctuation U) =
      blockAxialGaugeFix U := by
  funext e
  unfold dressCoarseProlongation
  cases ht : isBlockTreeLink e
  · cases hb : isCoarseBackboneLink e
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact pureInterScaleFluctuation_mul_prolong_m44 U e
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [pureDecimatedGaugeConfig_eq_blockAxialGaugeFix_backbone_m44,
        coarseBackboneEmbed_blockCoarseSite_m44 hb]
  · simp only [↓reduceIte]
    exact ((blockAxialGaugeFix_and_prolongCoarseConfig_exact_section_and_action_scaling
      (N := N) (M := M)).2.1 U |>.2.2.1 e ht).symm

private theorem pureInterScaleFluctuation_dressCoarseProlongation_m44
    {N : ℕ} {M : Fin 4 → ℕ} [∀ α, NeZero (M α)]
    (V : GaugeConfig N M) (W : GaugeConfig N (fun α => 2 * M α))
    (e : Link4D (fun α => 2 * M α)) :
    pureInterScaleFluctuation (dressCoarseProlongation V W) e =
      if isUVChordLink e then W e else 1 := by
  have h1 := (blockTreeProject_and_spliceCoarseBackbone_exact_haar_elimination
    (N := N) (M := M)).2.2.1 V W
  cases huv : isUVChordLink e
  · simp only [Bool.false_eq_true, ↓reduceIte]
    exact pureInterScaleFluctuation_eq_one_of_not_uvChord_m44 _ huv
  · simp only [↓reduceIte]
    have hnot : isBlockTreeLink e = false ∧ isCoarseBackboneLink e = false := by
      unfold isUVChordLink at huv
      cases ht : isBlockTreeLink e <;> cases hb : isCoarseBackboneLink e
      · exact ⟨rfl, rfl⟩
      · rw [ht, hb] at huv; exact Bool.noConfusion huv
      · rw [ht, hb] at huv; exact Bool.noConfusion huv
      · rw [ht, hb] at huv; exact Bool.noConfusion huv
    unfold pureInterScaleFluctuation
    rw [h1.2.2.2.1, h1.2.1]
    unfold dressCoarseProlongation
    simp only [hnot.1, hnot.2, Bool.false_eq_true, ↓reduceIte]
    exact mul_inv_cancel_right (W e) (prolongCoarseConfig V e)

private theorem shift_shift_embedEvenSite_m44 {M : Fin 4 → ℕ} [∀ α, NeZero (M α)]
    (y : Site4D M) (μ : Fin 4) :
    shiftSite (shiftSite (embedEvenSite y) μ) μ = embedEvenSite (shiftSite y μ) := by
  ext α
  by_cases hα : α = μ
  · subst hα
    simp only [shiftSite, embedEvenSite, Function.update_self]
    have hy : (y α).val < M α := (y α).val_lt
    by_cases hlt : (y α).val + 1 < M α
    · have h1 : y α + 1 = (((y α).val + 1 : ℕ) : ZMod (M α)) := by
        rw [Nat.cast_add, Nat.cast_one, ZMod.natCast_zmod_val]
      rw [h1, ZMod.val_natCast_of_lt hlt]
      push_cast; ring
    · have hM_eq : (y α).val + 1 = M α := by omega
      have h1 : y α + 1 = 0 := by
        have hc : (((y α).val + 1 : ℕ) : ZMod (M α)) = ((M α : ℕ) : ZMod (M α)) := by
          rw [hM_eq]
        rw [Nat.cast_add, Nat.cast_one, ZMod.natCast_zmod_val, ZMod.natCast_self] at hc
        exact hc
      rw [h1, ZMod.val_zero, Nat.mul_zero, Nat.cast_zero]
      have h2 : ((2 * (y α).val : ℕ) : ZMod (2 * M α)) + 1 + 1 =
          ((2 * M α : ℕ) : ZMod (2 * M α)) := by
        have hm : 2 * (y α).val + 2 = 2 * M α := by omega
        rw [← hm]; push_cast; ring
      rw [h2, ZMod.natCast_self]
  · simp [shiftSite, embedEvenSite, Function.update_of_ne hα]

private theorem pureDecimatedGaugeConfig_gaugeTransform_m44
    {N : ℕ} {M : Fin 4 → ℕ} [∀ α, NeZero (M α)]
    (γ : Site4D (fun α => 2 * M α) → SUN N) (U : GaugeConfig N (fun α => 2 * M α)) :
    pureDecimatedGaugeConfig (gaugeTransform γ U) =
      gaugeTransform (fun y => γ (embedEvenSite y)) (pureDecimatedGaugeConfig U) := by
  funext ⟨y, μ⟩
  unfold pureDecimatedGaugeConfig gaugeTransform
  dsimp only
  rw [shift_shift_embedEvenSite_m44 y μ]
  group

private theorem pureInterScaleFluctuation_gaugeTransform_m44
    {N : ℕ} {M : Fin 4 → ℕ} [∀ α, NeZero (M α)]
    (γ : Site4D (fun α => 2 * M α) → SUN N) (U : GaugeConfig N (fun α => 2 * M α))
    (e : Link4D (fun α => 2 * M α)) :
    pureInterScaleFluctuation (gaugeTransform γ U) e =
      prolongCoarseGauge (fun y => γ (embedEvenSite y)) e.1 *
        pureInterScaleFluctuation U e *
        (prolongCoarseGauge (fun y => γ (embedEvenSite y)) e.1)⁻¹ ∧
    frobNormSq ((pureInterScaleFluctuation (gaugeTransform γ U) e).1 - 1) =
      frobNormSq ((pureInterScaleFluctuation U e).1 - 1) := by
  let γ_c : Site4D M → SUN N := fun y => γ (embedEvenSite y)
  have hax := (blockAxialGaugeFix_and_prolongCoarseConfig_exact_section_and_action_scaling
    (N := N) (M := M)).2.1 U |>.2.2.2.2.2.2.2 γ
  have hpr := (blockAxialGaugeFix_and_prolongCoarseConfig_exact_section_and_action_scaling
    (N := N) (M := M)).2.2.1 (pureDecimatedGaugeConfig U) |>.1 γ_c
  have hcov :
      pureInterScaleFluctuation (gaugeTransform γ U) e =
        prolongCoarseGauge γ_c e.1 * pureInterScaleFluctuation U e *
          (prolongCoarseGauge γ_c e.1)⁻¹ := by
    unfold pureInterScaleFluctuation
    rw [hax, pureDecimatedGaugeConfig_gaugeTransform_m44, hpr]
    dsimp only [γ_c, gaugeTransform]
    group
  refine ⟨hcov, ?_⟩
  rw [hcov]
  have h1 : (1 : Matrix (Fin N) (Fin N) ℂ) =
      (prolongCoarseGauge γ_c e.1 * 1 * (prolongCoarseGauge γ_c e.1)⁻¹ : SUN N).1 := by
    rw [mul_one, mul_inv_cancel]; rfl
  conv_lhs => rw [h1]
  exact frobNormSq_conj_sub_m44 (prolongCoarseGauge γ_c e.1) (pureInterScaleFluctuation U e) 1

private theorem pureInterScaleFluctuation_eq_interScale_of_parity_m44
    {N : ℕ} {M : Fin 4 → ℕ} [∀ α, NeZero (M α)]
    (U : GaugeConfig N (fun α => 2 * M α)) (e : Link4D (fun α => 2 * M α)) :
    pureInterScaleFluctuation U e =
      if (e.1 e.2).val % 2 = 1 then
        interScaleFluctuation U e *
          (interScaleFluctuation U (coarseBackboneEmbed (blockCoarseSite e.1, e.2)))⁻¹
      else
        interScaleFluctuation U e := by
  by_cases hodd : (e.1 e.2).val % 2 = 1
  · simp only [hodd, ↓reduceIte]
    unfold pureInterScaleFluctuation interScaleFluctuation
    rw [prolongCoarseConfig_coarseBackboneEmbed_m44]
    unfold prolongCoarseConfig
    simp only [hodd, ↓reduceIte]
    rw [pureDecimated_eq_interScaleFluctuation_mul_rgDecimated_m44 U (blockCoarseSite e.1, e.2)]
    unfold interScaleFluctuation
    rw [prolongCoarseConfig_coarseBackboneEmbed_m44]
    group
  · simp only [hodd, ↓reduceIte]
    unfold pureInterScaleFluctuation interScaleFluctuation prolongCoarseConfig
    simp only [hodd, ↓reduceIte]

private theorem pureInterScaleFluctuation_flat_and_toron_m44
    {N : ℕ} {M : Fin 4 → ℕ} [∀ α, NeZero (M α)] :
    (∀ U : GaugeConfig N (fun α => 2 * M α),
      (∀ p : Plaquette4D (fun α => 2 * M α), plaquetteHolonomy U p = 1) →
      (∀ e : Link4D (fun α => 2 * M α), pureInterScaleFluctuation U e = 1) ∧
      blockAxialGaugeFix U = prolongCoarseConfig (pureDecimatedGaugeConfig U)) ∧
    (∀ W : Fin 4 → SUN N,
      (∀ {μ ν : Fin 4}, μ < ν → W μ * W ν = W ν * W μ) →
      ∀ e : Link4D (fun α => 2 * M α),
        pureInterScaleFluctuation (toronFlatConfig (L := fun α => 2 * M α) W) e = 1) := by
  have hint :=
    interScaleFluctuation_adjointCovariance_volumeFree_coercivity_and_action_sandwich
      (N := N) (M := M)
  refine ⟨fun U hflat => ?_, fun W hcomm e => ?_⟩
  · have h1 := (hint.2.1 U |>.2.2.2 hflat).1
    have hp1 : ∀ e : Link4D (fun α => 2 * M α), pureInterScaleFluctuation U e = 1 := by
      intro e
      rw [pureInterScaleFluctuation_eq_interScale_of_parity_m44 U e]
      split_ifs <;> simp [h1]
    refine ⟨hp1, funext fun e => ?_⟩
    have hm := pureInterScaleFluctuation_mul_prolong_m44 U e
    rw [hp1 e, one_mul] at hm
    exact hm.symm
  · rw [pureInterScaleFluctuation_eq_interScale_of_parity_m44]
    have h1 := hint.2.2.1 W hcomm
    split_ifs <;> simp [h1]

private theorem frobNormSq_pureInterScaleFluctuation_pointwise_le_m44
    {N : ℕ} {M : Fin 4 → ℕ} [∀ α, NeZero (M α)]
    (U : GaugeConfig N (fun α => 2 * M α)) (e : Link4D (fun α => 2 * M α)) :
    frobNormSq ((pureInterScaleFluctuation U e).1 - 1) ≤
      if (e.1 e.2).val % 2 = 1 then
        2 * frobNormSq ((interScaleFluctuation U e).1 - 1) +
          2 * frobNormSq
            ((interScaleFluctuation U (coarseBackboneEmbed (blockCoarseSite e.1, e.2))).1 - 1)
      else
        frobNormSq ((interScaleFluctuation U e).1 - 1) := by
  rw [pureInterScaleFluctuation_eq_interScale_of_parity_m44 U e]
  by_cases hodd : (e.1 e.2).val % 2 = 1
  · simp only [hodd, ↓reduceIte]
    rw [← frobNormSq_sub_eq_mul_inv_sub_one_m44]
    have hsplit :
        (interScaleFluctuation U e).1 -
          (interScaleFluctuation U (coarseBackboneEmbed (blockCoarseSite e.1, e.2))).1 =
        ((interScaleFluctuation U e).1 - 1) -
          ((interScaleFluctuation U (coarseBackboneEmbed (blockCoarseSite e.1, e.2))).1 - 1) := by
      abel
    rw [hsplit]
    have hle := frobNormSq_sub_le_two_m44
      ((interScaleFluctuation U e).1 - 1)
      ((interScaleFluctuation U (coarseBackboneEmbed (blockCoarseSite e.1, e.2))).1 - 1)
    linarith
  · simp only [hodd, ↓reduceIte, le_refl]

private def oddBoundaryParity_m44 (μ : Fin 4) (b : Fin 2 × Fin 2 × Fin 2) : Fin 4 → ℕ :=
  match μ with
  | ⟨0, _⟩ => ![1, b.1.val, b.2.1.val, b.2.2.val]
  | ⟨1, _⟩ => ![b.1.val, 1, b.2.1.val, b.2.2.val]
  | ⟨2, _⟩ => ![b.1.val, b.2.1.val, 1, b.2.2.val]
  | ⟨3, _⟩ => ![b.1.val, b.2.1.val, b.2.2.val, 1]

private def mkOddBoundaryLink_m44 {M : Fin 4 → ℕ}
    (ec : Link4D M) (b : Fin 2 × Fin 2 × Fin 2) : Link4D (fun α => 2 * M α) :=
  (fun α => ((2 * (ec.1 α).val + oddBoundaryParity_m44 ec.2 b α : ℕ) : ZMod (2 * M α)), ec.2)

private theorem card_oddBoundaryFiber_le_eight_m44 {M : Fin 4 → ℕ} [∀ α, NeZero (M α)]
    (ec : Link4D M) :
    ((Finset.univ : Finset (Link4D (fun α => 2 * M α))).filter
      (fun e => (e.1 e.2).val % 2 = 1 ∧ (blockCoarseSite e.1, e.2) = ec)).card ≤ 8 := by
  let S := (Finset.univ : Finset (Link4D (fun α => 2 * M α))).filter
    (fun e => (e.1 e.2).val % 2 = 1 ∧ (blockCoarseSite e.1, e.2) = ec)
  let Img := (Finset.univ : Finset (Fin 2 × Fin 2 × Fin 2)).image (mkOddBoundaryLink_m44 ec)
  have hsub : S ⊆ Img := by
    intro e he
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at he
    rcases e with ⟨x, μ⟩
    rcases ec with ⟨y, ν⟩
    have hμ : μ = ν := congrArg Prod.snd he.2
    have hy : blockCoarseSite x = y := congrArg Prod.fst he.2
    subst hμ; subst hy
    dsimp only at he
    let r : Fin 4 → Fin 2 := fun α => ⟨(x α).val % 2, Nat.mod_lt _ (by decide)⟩
    have hval_eq : ∀ α : Fin 4,
        (((2 * (blockCoarseSite x α).val + (r α).val : ℕ) : ZMod (2 * M α))) = x α := by
      intro α
      apply ZMod.val_injective
      have hx_lt : (x α).val < 2 * M α := (x α).val_lt
      rw [blockCoarseSite_val_m44, ZMod.val_natCast_of_lt (by dsimp [r]; omega)]
      dsimp only [r]; omega
    refine Finset.mem_image.mpr ?_
    fin_cases μ
    · refine ⟨(r 1, r 2, r 3), Finset.mem_univ _, ?_⟩
      ext1
      · ext α; fin_cases α
        · dsimp only [mkOddBoundaryLink_m44, oddBoundaryParity_m44]
          have h0 : (r 0).val = 1 := he.1
          simpa [h0] using hval_eq 0
        · simpa [mkOddBoundaryLink_m44, oddBoundaryParity_m44] using hval_eq 1
        · simpa [mkOddBoundaryLink_m44, oddBoundaryParity_m44] using hval_eq 2
        · simpa [mkOddBoundaryLink_m44, oddBoundaryParity_m44] using hval_eq 3
      · rfl
    · refine ⟨(r 0, r 2, r 3), Finset.mem_univ _, ?_⟩
      ext1
      · ext α; fin_cases α
        · simpa [mkOddBoundaryLink_m44, oddBoundaryParity_m44] using hval_eq 0
        · dsimp only [mkOddBoundaryLink_m44, oddBoundaryParity_m44]
          have h1 : (r 1).val = 1 := he.1
          simpa [h1] using hval_eq 1
        · simpa [mkOddBoundaryLink_m44, oddBoundaryParity_m44] using hval_eq 2
        · simpa [mkOddBoundaryLink_m44, oddBoundaryParity_m44] using hval_eq 3
      · rfl
    · refine ⟨(r 0, r 1, r 3), Finset.mem_univ _, ?_⟩
      ext1
      · ext α; fin_cases α
        · simpa [mkOddBoundaryLink_m44, oddBoundaryParity_m44] using hval_eq 0
        · simpa [mkOddBoundaryLink_m44, oddBoundaryParity_m44] using hval_eq 1
        · dsimp only [mkOddBoundaryLink_m44, oddBoundaryParity_m44]
          have h2 : (r 2).val = 1 := he.1
          simpa [h2] using hval_eq 2
        · simpa [mkOddBoundaryLink_m44, oddBoundaryParity_m44] using hval_eq 3
      · rfl
    · refine ⟨(r 0, r 1, r 2), Finset.mem_univ _, ?_⟩
      ext1
      · ext α; fin_cases α
        · simpa [mkOddBoundaryLink_m44, oddBoundaryParity_m44] using hval_eq 0
        · simpa [mkOddBoundaryLink_m44, oddBoundaryParity_m44] using hval_eq 1
        · simpa [mkOddBoundaryLink_m44, oddBoundaryParity_m44] using hval_eq 2
        · dsimp only [mkOddBoundaryLink_m44, oddBoundaryParity_m44]
          have h3 : (r 3).val = 1 := he.1
          simpa [h3] using hval_eq 3
      · rfl
  have hcard_b : (Finset.univ : Finset (Fin 2 × Fin 2 × Fin 2)).card = 8 := by decide
  exact le_trans (Finset.card_le_card hsub) (le_trans Finset.card_image_le (by rw [hcard_b]))

private theorem sum_pureInterScaleFluctuation_le_eighteen_interScale_m44
    {N : ℕ} {M : Fin 4 → ℕ} [∀ α, NeZero (M α)]
    (U : GaugeConfig N (fun α => 2 * M α)) :
    (∑ e : Link4D (fun α => 2 * M α),
        frobNormSq ((pureInterScaleFluctuation U e).1 - 1)) ≤
      18 * ∑ e : Link4D (fun α => 2 * M α),
        frobNormSq ((interScaleFluctuation U e).1 - 1) := by
  let g : Link4D (fun α => 2 * M α) → ℝ := fun e =>
    frobNormSq ((interScaleFluctuation U e).1 - 1)
  have hg_nn : ∀ e, 0 ≤ g e := fun _ => frobNormSq_nonneg _
  have hpt : ∀ e : Link4D (fun α => 2 * M α),
      frobNormSq ((pureInterScaleFluctuation U e).1 - 1) ≤
        2 * g e +
          if (e.1 e.2).val % 2 = 1 then
            2 * g (coarseBackboneEmbed (blockCoarseSite e.1, e.2))
          else 0 := by
    intro e
    have h0 := frobNormSq_pureInterScaleFluctuation_pointwise_le_m44 U e
    by_cases hodd : (e.1 e.2).val % 2 = 1
    · simp only [hodd, ↓reduceIte] at h0 ⊢; exact h0
    · simp only [hodd, ↓reduceIte, add_zero] at h0 ⊢
      linarith [hg_nn e]
  have hsum1 := Finset.sum_le_sum (s := (Finset.univ : Finset (Link4D (fun α => 2 * M α))))
    fun e _ => hpt e
  rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum1
  let OddSet := (Finset.univ : Finset (Link4D (fun α => 2 * M α))).filter
    (fun e => (e.1 e.2).val % 2 = 1)
  have hsum_odd :
      (∑ e : Link4D (fun α => 2 * M α),
        if (e.1 e.2).val % 2 = 1 then
          2 * g (coarseBackboneEmbed (blockCoarseSite e.1, e.2))
        else 0) =
      ∑ e ∈ OddSet, 2 * g (coarseBackboneEmbed (blockCoarseSite e.1, e.2)) := by
    rw [← Finset.sum_filter]
  have hfiber :
      (∑ e ∈ OddSet, 2 * g (coarseBackboneEmbed (blockCoarseSite e.1, e.2))) ≤
        16 * ∑ ec : Link4D M, g (coarseBackboneEmbed ec) := by
    rw [← Finset.sum_fiberwise_of_maps_to
      (g := fun e : Link4D (fun α => 2 * M α) => (blockCoarseSite e.1, e.2))
      (t := (Finset.univ : Finset (Link4D M))) (fun _ _ => Finset.mem_univ _)]
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun ec _ => ?_
    have hcongr_ec :
        (∑ e ∈ OddSet.filter (fun e => (blockCoarseSite e.1, e.2) = ec),
          2 * g (coarseBackboneEmbed (blockCoarseSite e.1, e.2))) =
        ∑ _e ∈ OddSet.filter (fun e => (blockCoarseSite e.1, e.2) = ec),
          2 * g (coarseBackboneEmbed ec) := by
      refine Finset.sum_congr rfl fun e he => ?_
      rw [(Finset.mem_filter.mp he).2]
    rw [hcongr_ec, Finset.sum_const, nsmul_eq_mul]
    have hfilt :
        OddSet.filter (fun e => (blockCoarseSite e.1, e.2) = ec) =
          (Finset.univ : Finset (Link4D (fun α => 2 * M α))).filter
            (fun e => (e.1 e.2).val % 2 = 1 ∧ (blockCoarseSite e.1, e.2) = ec) := by
      dsimp only [OddSet]
      rw [Finset.filter_filter]
    rw [hfilt]
    have hc8 :
        (((Finset.univ : Finset (Link4D (fun α => 2 * M α))).filter
          (fun e => (e.1 e.2).val % 2 = 1 ∧ (blockCoarseSite e.1, e.2) = ec)).card : ℝ) ≤ 8 := by
      exact_mod_cast card_oddBoundaryFiber_le_eight_m44 ec
    have hnn := hg_nn (coarseBackboneEmbed ec)
    nlinarith
  have hinj_le :
      (∑ ec : Link4D M, g (coarseBackboneEmbed ec)) ≤
        ∑ e : Link4D (fun α => 2 * M α), g e := by
    rw [← Finset.sum_image (f := g)
      (fun a _ b _ h => coarseBackboneEmbed_injective_m44 h)]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun e _ _ => hg_nn e)
  have hsum_all_nn : 0 ≤ ∑ e : Link4D (fun α => 2 * M α), g e :=
    Finset.sum_nonneg fun e _ => hg_nn e
  rw [hsum_odd] at hsum1
  linarith

private theorem global_pureInterScaleFluctuation_coercivity_m44
    {N : ℕ} (hN1 : 1 ≤ N) {M : Fin 4 → ℕ} [∀ α, NeZero (M α)]
    {β : ℝ} (hβ : 0 < β) (U : GaugeConfig N (fun α => 2 * M α)) :
    (∑ e : Link4D (fun α => 2 * M α),
        frobNormSq ((pureInterScaleFluctuation U e).1 - 1)) ≤
      ((12711168 * (N : ℝ) ^ 2) / β) * wilsonAction β U := by
  have h18 := sum_pureInterScaleFluctuation_le_eighteen_interScale_m44 U
  have hcoer :=
    (interScaleFluctuation_adjointCovariance_volumeFree_coercivity_and_action_sandwich
      (N := N) (M := M)).2.2.2 hN1 |>.1 hβ U
  calc (∑ e : Link4D (fun α => 2 * M α),
          frobNormSq ((pureInterScaleFluctuation U e).1 - 1))
      ≤ 18 * ∑ e : Link4D (fun α => 2 * M α),
          frobNormSq ((interScaleFluctuation U e).1 - 1) := h18
    _ ≤ 18 * (((706176 * (N : ℝ) ^ 2) / β) * wilsonAction β U) :=
        mul_le_mul_of_nonneg_left hcoer (by norm_num)
    _ = ((12711168 * (N : ℝ) ^ 2) / β) * wilsonAction β U := by ring

private theorem continuous_frobNormSq_sub_one_m44 {N : ℕ} :
    Continuous (fun W : SUN N => frobNormSq (W.1 - 1)) := by
  unfold frobNormSq
  refine continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => ?_
  have hentry : Continuous (fun W : SUN N => (W.1 - 1) i j) := by
    have hmat : Continuous (fun W : SUN N => W.1 - (1 : Matrix (Fin N) (Fin N) ℂ)) :=
      continuous_subtype_val.sub continuous_const
    exact (continuous_apply j).comp ((continuous_apply i).comp hmat)
  exact hentry.norm.pow 2

private theorem singleLink_pureInterScaleFluctuation_moment_m44
    {N : ℕ} {M : Fin 4 → ℕ} [∀ α, NeZero (M α)] {β : ℝ}
    (hN : 2 ≤ N) (hM2 : ∀ α : Fin 4, 2 ≤ M α) (hβ : 1 ≤ β)
    (hlogLs : ∀ i : Fin 3, Real.log β ≤ ((2 * M i.succ : ℕ) : ℝ))
    (e : Link4D (fun α => 2 * M α)) :
    wilsonExpectation N (fun α => 2 * M α) β
        (fun U => frobNormSq ((pureInterScaleFluctuation U e).1 - 1)) ≤
      (249480 * (N : ℝ) ^ 2 * stage1CancelRate N) / β := by
  let L := fun α => 2 * M α
  have hZ_pos : 0 < partitionFunction N L β := partitionFunction_pos N L β
  have hbw_cont : Continuous (boltzmannWeight (N := N) (L := L) β) :=
    continuous_boltzmannWeight β
  have hint_meas :=
    (interScaleFluctuation_adjointCovariance_volumeFree_coercivity_and_action_sandwich
      (N := N) (M := M)).1
  have hint_mom :=
    (interScaleFluctuation_weakCoupling_peierls_and_multiscale_dyadic_tower
      (N := N) (M := M)).1 hN hM2 hβ hlogLs
  have hbounded_int : ∀ e' : Link4D L,
      Integrable (fun U : GaugeConfig N L =>
        frobNormSq ((interScaleFluctuation U e').1 - 1) * boltzmannWeight β U)
        (configHaar N L) := by
    intro e'
    have hm : Measurable (fun U : GaugeConfig N L =>
        frobNormSq ((interScaleFluctuation U e').1 - 1) * boltzmannWeight β U) :=
      ((continuous_frobNormSq_sub_one_m44.measurable.comp
        ((measurable_pi_apply e').comp hint_meas))).mul hbw_cont.measurable
    have hbd : ∀ U : GaugeConfig N L,
        frobNormSq ((interScaleFluctuation U e').1 - 1) ≤ 4 * (N : ℝ) := by
      intro U
      have hU := sun_mem_unitary_m44 (interScaleFluctuation U e')
      rw [frobNormSq_sub_one_of_mem_unitaryGroup hU]
      have hplus : 0 ≤ frobNormSq ((interScaleFluctuation U e').1 + 1) := frobNormSq_nonneg _
      have hneg_u : (-(interScaleFluctuation U e').1) ∈ Matrix.unitaryGroup (Fin N) ℂ := by
        rw [Matrix.mem_unitaryGroup_iff] at hU ⊢
        simp [hU]
      have htr_neg := frobNormSq_sub_one_of_mem_unitaryGroup hneg_u
      have heq_neg : frobNormSq (-(interScaleFluctuation U e').1 - 1) =
          frobNormSq ((interScaleFluctuation U e').1 + 1) := by
        have : -(interScaleFluctuation U e').1 - 1 = -((interScaleFluctuation U e').1 + 1) := by
          abel
        rw [this, frobNormSq_neg]
      rw [heq_neg] at htr_neg
      have htr_re : (-(interScaleFluctuation U e').1).trace.re =
          -((interScaleFluctuation U e').1).trace.re := by
        simp [Matrix.trace]
      rw [htr_re] at htr_neg
      linarith
    have hconst_int :
        Integrable (fun U : GaugeConfig N L => (4 * (N : ℝ)) * boltzmannWeight β U)
          (configHaar N L) :=
      (continuous_const.mul hbw_cont).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    refine hconst_int.mono' hm.aestronglyMeasurable (Filter.Eventually.of_forall fun U => ?_)
    have hbw_nn := le_of_lt (boltzmannWeight_pos β U)
    rw [Real.norm_of_nonneg (mul_nonneg (frobNormSq_nonneg _) hbw_nn)]
    exact mul_le_mul_of_nonneg_right (hbd U) hbw_nn
  have hpure_cont : Continuous (fun U : GaugeConfig N L =>
      frobNormSq ((pureInterScaleFluctuation U e).1 - 1)) :=
    continuous_frobNormSq_sub_one_m44.comp
      ((continuous_apply e).comp continuous_pureInterScaleFluctuation_m44)
  have hpure_int : Integrable (fun U : GaugeConfig N L =>
      frobNormSq ((pureInterScaleFluctuation U e).1 - 1) * boltzmannWeight β U)
      (configHaar N L) :=
    (hpure_cont.mul hbw_cont).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  by_cases hodd : (e.1 e.2).val % 2 = 1
  · let eb := coarseBackboneEmbed (blockCoarseSite e.1, e.2)
    let f₁ : GaugeConfig N L → ℝ := fun U =>
      2 * (frobNormSq ((interScaleFluctuation U e).1 - 1) * boltzmannWeight β U)
    let f₂ : GaugeConfig N L → ℝ := fun U =>
      2 * (frobNormSq ((interScaleFluctuation U eb).1 - 1) * boltzmannWeight β U)
    have hf₁_int : Integrable f₁ (configHaar N L) := (hbounded_int e).const_mul 2
    have hf₂_int : Integrable f₂ (configHaar N L) := (hbounded_int eb).const_mul 2
    have hpt : ∀ U : GaugeConfig N L,
        frobNormSq ((pureInterScaleFluctuation U e).1 - 1) * boltzmannWeight β U ≤
          f₁ U + f₂ U := by
      intro U
      have h0 := frobNormSq_pureInterScaleFluctuation_pointwise_le_m44 U e
      simp only [hodd, ↓reduceIte] at h0
      have hbw_nn := le_of_lt (boltzmannWeight_pos β U)
      have hm := mul_le_mul_of_nonneg_right h0 hbw_nn
      dsimp only [f₁, f₂, eb]
      linarith
    have hmono := integral_mono hpure_int (hf₁_int.add hf₂_int) hpt
    dsimp only [Pi.add_apply] at hmono
    rw [integral_add hf₁_int hf₂_int] at hmono
    dsimp only [f₁, f₂] at hmono
    rw [integral_const_mul, integral_const_mul] at hmono
    have hdiv := div_le_div_of_nonneg_right hmono (le_of_lt hZ_pos)
    have hsplit :
        (2 * (∫ U : GaugeConfig N L,
              frobNormSq ((interScaleFluctuation U e).1 - 1) * boltzmannWeight β U
              ∂(configHaar N L)) +
          2 * (∫ U : GaugeConfig N L,
              frobNormSq ((interScaleFluctuation U eb).1 - 1) * boltzmannWeight β U
              ∂(configHaar N L))) / partitionFunction N L β =
        2 * wilsonExpectation N L β
            (fun U => frobNormSq ((interScaleFluctuation U e).1 - 1)) +
          2 * wilsonExpectation N L β
            (fun U => frobNormSq ((interScaleFluctuation U eb).1 - 1)) := by
      unfold wilsonExpectation
      field_simp [ne_of_gt hZ_pos]
    change wilsonExpectation N L β
      (fun U => frobNormSq ((pureInterScaleFluctuation U e).1 - 1)) ≤ _ at hdiv
    rw [hsplit] at hdiv
    have hm1 := (hint_mom e).2
    have hm2 := (hint_mom eb).2
    calc wilsonExpectation N L β
            (fun U => frobNormSq ((pureInterScaleFluctuation U e).1 - 1))
        ≤ 2 * ((62370 * (N : ℝ) ^ 2 * stage1CancelRate N) / β) +
            2 * ((62370 * (N : ℝ) ^ 2 * stage1CancelRate N) / β) := by linarith
      _ = (249480 * (N : ℝ) ^ 2 * stage1CancelRate N) / β := by ring
  · have hpt : ∀ U : GaugeConfig N L,
        frobNormSq ((pureInterScaleFluctuation U e).1 - 1) * boltzmannWeight β U ≤
          frobNormSq ((interScaleFluctuation U e).1 - 1) * boltzmannWeight β U := by
      intro U
      have h0 := frobNormSq_pureInterScaleFluctuation_pointwise_le_m44 U e
      simp only [hodd, ↓reduceIte] at h0
      exact mul_le_mul_of_nonneg_right h0 (le_of_lt (boltzmannWeight_pos β U))
    have hmono := div_le_div_of_nonneg_right
      (integral_mono hpure_int (hbounded_int e) hpt) (le_of_lt hZ_pos)
    change wilsonExpectation N L β
        (fun U => frobNormSq ((pureInterScaleFluctuation U e).1 - 1)) ≤
      wilsonExpectation N L β
        (fun U => frobNormSq ((interScaleFluctuation U e).1 - 1)) at hmono
    have hm1 := (hint_mom e).2
    have hR_nn : 0 ≤ ((N : ℝ) ^ 2 * stage1CancelRate N) / β := by
      have h0 : 0 ≤ (62370 * (N : ℝ) ^ 2 * stage1CancelRate N) / β :=
        le_trans
          (div_nonneg
            (integral_nonneg fun U =>
              mul_nonneg (frobNormSq_nonneg _) (le_of_lt (boltzmannWeight_pos β U)))
            (le_of_lt hZ_pos))
          hm1
      have : (62370 * (N : ℝ) ^ 2 * stage1CancelRate N) / β =
          62370 * (((N : ℝ) ^ 2 * stage1CancelRate N) / β) := by ring
      linarith
    calc wilsonExpectation N L β
            (fun U => frobNormSq ((pureInterScaleFluctuation U e).1 - 1))
        ≤ (62370 * (N : ℝ) ^ 2 * stage1CancelRate N) / β := le_trans hmono hm1
      _ ≤ (249480 * (N : ℝ) ^ 2 * stage1CancelRate N) / β := by
          have : (249480 * (N : ℝ) ^ 2 * stage1CancelRate N) / β -
              (62370 * (N : ℝ) ^ 2 * stage1CancelRate N) / β =
              187110 * (((N : ℝ) ^ 2 * stage1CancelRate N) / β) := by ring
          linarith

private theorem condRGExpectation_add_m44 {N : ℕ} {M : Fin 4 → ℕ} [∀ α, NeZero (M α)]
    (β : ℝ) {F₁ F₂ : GaugeConfig N (fun α => 2 * M α) → ℝ}
    (hF₁ : Continuous F₁) (hF₂ : Continuous F₂) (V : GaugeConfig N M) :
    condRGExpectation β (fun U => F₁ U + F₂ U) V =
      condRGExpectation β F₁ V + condRGExpectation β F₂ V := by
  have hsp_cont : Continuous (fun W : GaugeConfig N (fun α => 2 * M α) =>
      spliceCoarseBackbone V W) := by
    refine continuous_pi fun e => ?_
    unfold spliceCoarseBackbone
    cases ht : isBlockTreeLink e
    · cases hb : isCoarseBackboneLink e
      · simp only [Bool.false_eq_true, ↓reduceIte]; exact continuous_apply e
      · simp only [Bool.false_eq_true, ↓reduceIte]; exact continuous_const
    · simp only [↓reduceIte]; exact continuous_const
  have hbw_cont := (continuous_boltzmannWeight β).comp hsp_cont
  have hint₁ : Integrable (fun W =>
      F₁ (spliceCoarseBackbone V W) * boltzmannWeight β (spliceCoarseBackbone V W))
      (configHaar N (fun α => 2 * M α)) :=
    ((hF₁.comp hsp_cont).mul hbw_cont).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hint₂ : Integrable (fun W =>
      F₂ (spliceCoarseBackbone V W) * boltzmannWeight β (spliceCoarseBackbone V W))
      (configHaar N (fun α => 2 * M α)) :=
    ((hF₂.comp hsp_cont).mul hbw_cont).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  unfold condRGExpectation
  have hfn : (fun W =>
      (F₁ (spliceCoarseBackbone V W) + F₂ (spliceCoarseBackbone V W)) *
        boltzmannWeight β (spliceCoarseBackbone V W)) =
    fun W =>
      F₁ (spliceCoarseBackbone V W) * boltzmannWeight β (spliceCoarseBackbone V W) +
        F₂ (spliceCoarseBackbone V W) * boltzmannWeight β (spliceCoarseBackbone V W) := by
    funext W; ring
  rw [hfn, integral_add hint₁ hint₂, add_div]

private theorem condRGExpectation_const_mul_m44 {N : ℕ} {M : Fin 4 → ℕ} [∀ α, NeZero (M α)]
    (β : ℝ) (c : ℝ) (F : GaugeConfig N (fun α => 2 * M α) → ℝ) (V : GaugeConfig N M) :
    condRGExpectation β (fun U => c * F U) V = c * condRGExpectation β F V := by
  unfold condRGExpectation
  have hfn : (fun W =>
      (c * F (spliceCoarseBackbone V W)) * boltzmannWeight β (spliceCoarseBackbone V W)) =
    fun W => c * (F (spliceCoarseBackbone V W) * boltzmannWeight β (spliceCoarseBackbone V W)) := by
    funext W; ring
  rw [hfn, integral_const_mul, mul_div_assoc]

private theorem condRGExpectation_const_m44 {N : ℕ} {M : Fin 4 → ℕ} [∀ α, NeZero (M α)]
    (β : ℝ) (c : ℝ) (V : GaugeConfig N M) :
    condRGExpectation β (fun _ => c) V = c := by
  have hp :=
    (condRGExpectation_orthogonal_uvIr_variance_and_correlator_decomposition
      (N := N) (M := M) β).2.1 (fun _ => c) V
  exact hp.1

private theorem condRGVariance_pythagoras_fiber_m44
    {N : ℕ} {M : Fin 4 → ℕ} [∀ α, NeZero (M α)] (β : ℝ)
    {F : GaugeConfig N (fun α => 2 * M α) → ℝ} (hF : Continuous F)
    (V : GaugeConfig N M) (c : ℝ) :
    condRGVariance β F V + (condRGExpectation β F V - c) ^ 2 =
      condRGExpectation β (fun U => (F U - c) ^ 2) V := by
  let μV : ℝ := condRGExpectation β F V
  have hvar_eq : condRGVariance β F V =
      condRGExpectation β (fun U => (F U - μV) ^ 2) V := by
    unfold condRGVariance
    dsimp only [condRGExpectation]
    congr 1
    refine integral_congr_ae (Filter.Eventually.of_forall fun W => ?_)
    have hsp := (blockTreeProject_and_spliceCoarseBackbone_exact_haar_elimination
      (N := N) (M := M)).2.2.1 V W |>.1
    dsimp only [μV, condRGExpectation]
    rw [hsp]
  rw [hvar_eq]
  have hident : (fun U : GaugeConfig N (fun α => 2 * M α) => (F U - c) ^ 2) =
      fun U => ((F U - μV) ^ 2 + (2 * (μV - c)) * F U) + ((μV - c) ^ 2 - 2 * (μV - c) * μV) := by
    funext U; ring
  rw [hident,
    condRGExpectation_add_m44 β
      (F₁ := fun U => (F U - μV) ^ 2 + (2 * (μV - c)) * F U)
      (F₂ := fun _ => (μV - c) ^ 2 - 2 * (μV - c) * μV)
      (((hF.sub continuous_const).pow 2).add (continuous_const.mul hF)) continuous_const V,
    condRGExpectation_add_m44 β
      (F₁ := fun U => (F U - μV) ^ 2)
      (F₂ := fun U => (2 * (μV - c)) * F U)
      ((hF.sub continuous_const).pow 2) (continuous_const.mul hF) V,
    condRGExpectation_const_mul_m44, condRGExpectation_const_m44]
  dsimp only [μV]
  ring

private theorem effectiveRGExpectation_add_m44 {N : ℕ} {M : Fin 4 → ℕ} [∀ α, NeZero (M α)]
    (β : ℝ) {O₁ O₂ : GaugeConfig N M → ℝ} (hO₁ : Continuous O₁) (hO₂ : Continuous O₂) :
    effectiveRGExpectation β (fun V => O₁ V + O₂ V) =
      effectiveRGExpectation β O₁ + effectiveRGExpectation β O₂ := by
  have hweff :=
    (effectiveRGAction_symmetry_pushforward_and_twoSided_lieDim_sandwich
      (N := N) (M := M)).1 β |>.1
  have hint₁ : Integrable (fun V => O₁ V * effectiveRGBoltzmannWeight β V) (configHaar N M) :=
    (hO₁.mul hweff).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hint₂ : Integrable (fun V => O₂ V * effectiveRGBoltzmannWeight β V) (configHaar N M) :=
    (hO₂.mul hweff).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  unfold effectiveRGExpectation
  have hfn : (fun V => (O₁ V + O₂ V) * effectiveRGBoltzmannWeight β V) =
      fun V => O₁ V * effectiveRGBoltzmannWeight β V + O₂ V * effectiveRGBoltzmannWeight β V := by
    funext V; ring
  rw [hfn, integral_add hint₁ hint₂, add_div]

private theorem effectiveRGExpectation_condRGVariance_variational_m44
    {N : ℕ} {M : Fin 4 → ℕ} [∀ α, NeZero (M α)] (β : ℝ)
    {F : GaugeConfig N (fun α => 2 * M α) → ℝ} (hF : Continuous F)
    (hax : ∀ U : GaugeConfig N (fun α => 2 * M α), F (blockAxialGaugeFix U) = F U)
    {G : GaugeConfig N M → ℝ} (hG : Continuous G) :
    effectiveRGExpectation β (condRGVariance β F) +
        effectiveRGExpectation β (fun V => (condRGExpectation β F V - G V) ^ 2) =
      wilsonExpectation N (fun α => 2 * M α) β
        (fun U => (F U - G (pureDecimatedGaugeConfig U)) ^ 2) := by
  have hcond :=
    condRGExpectation_orthogonal_uvIr_variance_and_correlator_decomposition
      (N := N) (M := M) β
  have hvar_cont := (hcond.1 hF).2.1
  have hexp_cont := (hcond.1 hF).1
  rw [← effectiveRGExpectation_add_m44 β
    (O₁ := condRGVariance β F)
    (O₂ := fun V => (condRGExpectation β F V - G V) ^ 2)
    hvar_cont ((hexp_cont.sub hG).pow 2)]
  let H : GaugeConfig N (fun α => 2 * M α) → ℝ :=
    fun U => (F U - G (pureDecimatedGaugeConfig U)) ^ 2
  have hH_cont : Continuous H :=
    ((hF.sub (hG.comp continuous_pureDecimatedGaugeConfig_m44)).pow 2)
  have hH_ax : ∀ U : GaugeConfig N (fun α => 2 * M α), H (blockAxialGaugeFix U) = H U := by
    intro U
    dsimp only [H]
    rw [hax U,
      (blockTreeProject_and_spliceCoarseBackbone_exact_haar_elimination
        (N := N) (M := M)).2.1 U |>.1]
  have htower := (hcond.2.2 hH_cont hH_ax).1
  rw [htower]
  congr 1
  funext V
  rw [condRGVariance_pythagoras_fiber_m44 β hF V (G V)]
  unfold condRGExpectation
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun W => ?_)
  dsimp only [H]
  rw [(blockTreeProject_and_spliceCoarseBackbone_exact_haar_elimination
    (N := N) (M := M)).2.2.1 V W |>.1]

private theorem wilsonExpectation_finset_sum_m44
    {N : ℕ} {L : Fin 4 → ℕ} [∀ α, NeZero (L α)] (β : ℝ)
    {ι : Type*} (S : Finset ι) (f : ι → GaugeConfig N L → ℝ)
    (hf : ∀ i ∈ S, Continuous (f i)) :
    wilsonExpectation N L β (fun U => ∑ i ∈ S, f i U) =
      ∑ i ∈ S, wilsonExpectation N L β (f i) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
      simp only [Finset.sum_empty]
      unfold wilsonExpectation
      simp
  | @insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      rw [wilsonExpectation_add β (hf a (Finset.mem_insert_self a s))
            (continuous_finsetSum s fun i hi => hf i (Finset.mem_insert_of_mem hi)),
        ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))]

private theorem condRGVariance_inv_beta_upper_of_lipschitz_m44
    {N : ℕ} {M : Fin 4 → ℕ} [∀ α, NeZero (M α)] {β : ℝ}
    (hN : 2 ≤ N) (hM2 : ∀ α : Fin 4, 2 ≤ M α) (hβ : 1 ≤ β)
    (hlogLs : ∀ i : Fin 3, Real.log β ≤ ((2 * M i.succ : ℕ) : ℝ))
    {S : Finset (Link4D (fun α => 2 * M α))} {C_F : ℝ} (hCF : 0 ≤ C_F)
    {F : GaugeConfig N (fun α => 2 * M α) → ℝ} (hF : Continuous F)
    (hax : ∀ U : GaugeConfig N (fun α => 2 * M α), F (blockAxialGaugeFix U) = F U)
    (hlip : IsLinkFrobQuadLipschitz S C_F F) :
    effectiveRGExpectation β (condRGVariance β F) +
        effectiveRGExpectation β
          (fun V => (condRGExpectation β F V - F (prolongCoarseConfig V)) ^ 2) ≤
      (C_F * (S.card : ℝ) * 249480 * (N : ℝ) ^ 2 * stage1CancelRate N) / β ∧
    effectiveRGExpectation β (condRGVariance β F) ≤
      (C_F * (S.card : ℝ) * 249480 * (N : ℝ) ^ 2 * stage1CancelRate N) / β ∧
    effectiveRGExpectation β
        (fun V => (condRGExpectation β F V - F (prolongCoarseConfig V)) ^ 2) ≤
      (C_F * (S.card : ℝ) * 249480 * (N : ℝ) ^ 2 * stage1CancelRate N) / β ∧
    (∀ τ : ℕ,
      |sliceConnectedCorrelator N (fun α => 2 * M α) β F (2 * τ) -
          effectiveRGConnectedCorrelator β (condRGExpectation β F) τ| ≤
        (C_F * (S.card : ℝ) * 249480 * (N : ℝ) ^ 2 * stage1CancelRate N) / β) := by
  let L := fun α => 2 * M α
  let G : GaugeConfig N M → ℝ := fun V => F (prolongCoarseConfig V)
  have hG_cont : Continuous G := hF.comp continuous_prolongCoarseConfig_m44
  have hvar_id := effectiveRGExpectation_condRGVariance_variational_m44 β hF hax hG_cont
  have hpt : ∀ U : GaugeConfig N L,
      (F U - G (pureDecimatedGaugeConfig U)) ^ 2 ≤
        C_F * ∑ e ∈ S, frobNormSq ((pureInterScaleFluctuation U e).1 - 1) := by
    intro U
    dsimp only [G]
    rw [← hax U]
    refine le_trans (hlip (blockAxialGaugeFix U)
      (prolongCoarseConfig (pureDecimatedGaugeConfig U))) ?_
    refine mul_le_mul_of_nonneg_left (le_of_eq (Finset.sum_congr rfl fun e _ => ?_)) hCF
    exact frobNormSq_sub_eq_mul_inv_sub_one_m44
      (blockAxialGaugeFix U e) (prolongCoarseConfig (pureDecimatedGaugeConfig U) e)
  have hZ_pos : 0 < partitionFunction N L β := partitionFunction_pos N L β
  have hbw_cont : Continuous (boltzmannWeight (N := N) (L := L) β) :=
    continuous_boltzmannWeight β
  have hlhs_cont : Continuous (fun U : GaugeConfig N L =>
      (F U - G (pureDecimatedGaugeConfig U)) ^ 2) :=
    (hF.sub (hG_cont.comp continuous_pureDecimatedGaugeConfig_m44)).pow 2
  have hrhs_cont : Continuous (fun U : GaugeConfig N L =>
      C_F * ∑ e ∈ S, frobNormSq ((pureInterScaleFluctuation U e).1 - 1)) :=
    continuous_const.mul (continuous_finsetSum S fun e _ =>
      continuous_frobNormSq_sub_one_m44.comp
        ((continuous_apply e).comp continuous_pureInterScaleFluctuation_m44))
  have hmono :
      wilsonExpectation N L β (fun U => (F U - G (pureDecimatedGaugeConfig U)) ^ 2) ≤
        wilsonExpectation N L β
          (fun U => C_F * ∑ e ∈ S, frobNormSq ((pureInterScaleFluctuation U e).1 - 1)) := by
    unfold wilsonExpectation
    refine div_le_div_of_nonneg_right ?_ (le_of_lt hZ_pos)
    exact integral_mono
      ((hlhs_cont.mul hbw_cont).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _))
      ((hrhs_cont.mul hbw_cont).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _))
      fun U => mul_le_mul_of_nonneg_right (hpt U) (le_of_lt (boltzmannWeight_pos β U))
  rw [wilsonExpectation_const_mul,
    wilsonExpectation_finset_sum_m44 β S
      (fun e U => frobNormSq ((pureInterScaleFluctuation U e).1 - 1))
      (fun e _ => continuous_frobNormSq_sub_one_m44.comp
        ((continuous_apply e).comp continuous_pureInterScaleFluctuation_m44))] at hmono
  have hsum_le :
      (∑ e ∈ S, wilsonExpectation N L β
          (fun U => frobNormSq ((pureInterScaleFluctuation U e).1 - 1))) ≤
        (S.card : ℝ) * ((249480 * (N : ℝ) ^ 2 * stage1CancelRate N) / β) := by
    have h1 := Finset.sum_le_sum (s := S) fun e _ =>
      singleLink_pureInterScaleFluctuation_moment_m44 hN hM2 hβ hlogLs e
    rwa [Finset.sum_const, nsmul_eq_mul] at h1
  have hsum_bound :
      effectiveRGExpectation β (condRGVariance β F) +
          effectiveRGExpectation β
            (fun V => (condRGExpectation β F V - F (prolongCoarseConfig V)) ^ 2) ≤
        (C_F * (S.card : ℝ) * 249480 * (N : ℝ) ^ 2 * stage1CancelRate N) / β := by
    rw [hvar_id]
    calc wilsonExpectation N L β (fun U => (F U - G (pureDecimatedGaugeConfig U)) ^ 2)
        ≤ C_F * ((S.card : ℝ) * ((249480 * (N : ℝ) ^ 2 * stage1CancelRate N) / β)) :=
          le_trans hmono (mul_le_mul_of_nonneg_left hsum_le hCF)
      _ = (C_F * (S.card : ℝ) * 249480 * (N : ℝ) ^ 2 * stage1CancelRate N) / β := by ring
  have hweff_pos :=
    (effectiveRGAction_symmetry_pushforward_and_twoSided_lieDim_sandwich
      (N := N) (M := M)).1 β |>.2.2.1
  have hweff_int_pos :
      0 < ∫ V : GaugeConfig N M, effectiveRGBoltzmannWeight β V ∂(configHaar N M) := by
    rw [(effectiveRGAction_symmetry_pushforward_and_twoSided_lieDim_sandwich
      (N := N) (M := M)).1 β |>.2.2.2.1]
    exact partitionFunction_pos N L β
  have hcond :=
    condRGExpectation_orthogonal_uvIr_variance_and_correlator_decomposition
      (N := N) (M := M) β
  have hvar_nn : 0 ≤ effectiveRGExpectation β (condRGVariance β F) := by
    unfold effectiveRGExpectation
    exact div_nonneg
      (integral_nonneg fun V =>
        mul_nonneg ((hcond.1 hF).2.2.1 V) (le_of_lt (hweff_pos V)))
      (le_of_lt hweff_int_pos)
  have hdisc_nn :
      0 ≤ effectiveRGExpectation β
        (fun V => (condRGExpectation β F V - F (prolongCoarseConfig V)) ^ 2) := by
    unfold effectiveRGExpectation
    exact div_nonneg
      (integral_nonneg fun V =>
        mul_nonneg (sq_nonneg _) (le_of_lt (hweff_pos V)))
      (le_of_lt hweff_int_pos)
  have hvar_le : effectiveRGExpectation β (condRGVariance β F) ≤
      (C_F * (S.card : ℝ) * 249480 * (N : ℝ) ^ 2 * stage1CancelRate N) / β := by linarith
  have hdisc_le :
      effectiveRGExpectation β
          (fun V => (condRGExpectation β F V - F (prolongCoarseConfig V)) ^ 2) ≤
        (C_F * (S.card : ℝ) * 249480 * (N : ℝ) ^ 2 * stage1CancelRate N) / β := by linarith
  refine ⟨hsum_bound, hvar_le, hdisc_le, fun τ => ?_⟩
  exact le_trans ((hcond.2.2 hF hax).2.2.2.2.2 τ).2 hvar_le

/-- **Flagship Theorem 1 (Exact Non-Abelian Backbone Bridge, Pure `45`-Chord Fluctuation Field
`pureInterScaleFluctuation`, `L²(μ_β)` Pythagorean Variational Principle, and Constructive
4D-Volume-Free `O_N(β⁻¹)` Conditional RG Variance & Even-Time Correlator Decay)**:
1. **Exact Non-Abelian Backbone Bridge & Quadratic `O_N(β⁻¹)` Decimation Matching**:
   - On every coarse link `ec : Link4D M`, un-stapled `pureDecimatedGaugeConfig U ec` and
     Newton–Schulz `SU(N)`-projected `rgDecimatedGaugeConfig U ec` satisfy the exact non-Abelian
     identity
     `pureDecimatedGaugeConfig U ec = interScaleFluctuation U (coarseBackboneEmbed ec) * rgDecimatedGaugeConfig U ec`
     and exact Frobenius distance equality
     `frobNormSq ((pureDecimatedGaugeConfig U ec).1 - (rgDecimatedGaugeConfig U ec).1) = frobNormSq ((interScaleFluctuation U (coarseBackboneEmbed ec)).1 - 1)`;
   - In the constructive weak-coupling regime (`2 ≤ N`, `∀ α, 2 ≤ M α`, `1 ≤ β`,
     `∀ i : Fin 3, Real.log β ≤ (2 * M i.succ : ℝ)`),
     `wilsonExpectation N (2 • M) β (fun U => frobNormSq ((pureDecimatedGaugeConfig U ec).1 - (rgDecimatedGaugeConfig U ec).1)) ≤ (62370 * N² * stage1CancelRate N) / β`.
2. **Global Continuity, Pure `45`-Chord Support, Inverse Fiber Coordinate to `dressCoarseProlongation`,
   Adjoint Gauge Covariance, and All-Coupling / Weak-Coupling UV Mass Coercivity**:
   - `pureInterScaleFluctuation` is continuous on `GaugeConfig N (2 • M)`, vanishes (`= 1`) on all
     `15 ∏_α M_α` tree links and `4 ∏_α M_α` coarse backbone links (`isUVChordLink e = false`),
     reconstructs `blockAxialGaugeFix U` identically via
     `dressCoarseProlongation (pureDecimatedGaugeConfig U) (pureInterScaleFluctuation U) = blockAxialGaugeFix U`,
     extracts the UV chord coordinate `if isUVChordLink e then W e else 1` from
     `dressCoarseProlongation V W`, transforms adjoint-covariantly under fine gauge transformations,
     and equals `1` on all flat and commuting-toron configurations;
   - For every `1 ≤ N` and `0 < β`,
     `∑_e frobNormSq ((pureInterScaleFluctuation U e).1 - 1) ≤ ((12711168 * N²) / β) * wilsonAction β U`,
     and in the constructive weak-coupling regime (`2 ≤ N`, `∀ α, 2 ≤ M α`, `1 ≤ β`,
     `∀ i : Fin 3, Real.log β ≤ (2 * M i.succ : ℝ)`), every link `e : Link4D (2 • M)` satisfies
     `wilsonExpectation N (2 • M) β (fun U => frobNormSq ((pureInterScaleFluctuation U e).1 - 1)) ≤ (249480 * N² * stage1CancelRate N) / β`.
3. **Fiberwise & Global `L²(μ_β)` Pythagorean Variational Identities and Constructive `O_N(β⁻¹)`
   Conditional RG Variance, Prolongation Discrepancy, and Even-Time Correlator Bounds**:
   - For every continuous `F`, coarse `V`, and scalar `c`,
     `condRGVariance β F V + (condRGExpectation β F V - c)² = condRGExpectation β ((F - c)²) V`,
     and for every continuous block-axial-invariant `F` and continuous coarse `G`,
     `effectiveRGExpectation β (condRGVariance β F) + effectiveRGExpectation β ((condRGExpectation β F - G)²) = wilsonExpectation N (2 • M) β ((F - G ∘ pureDecimatedGaugeConfig)²)`;
   - Whenever `F` satisfies `IsLinkFrobQuadLipschitz S C_F F` (`0 ≤ C_F`) in the constructive
     weak-coupling regime, both `effectiveRGExpectation β (condRGVariance β F)` and
     `effectiveRGExpectation β ((condRGExpectation β F - F ∘ prolongCoarseConfig)²)`—as well as
     their sum and `|sliceConnectedCorrelator N (2 • M) β F (2 * τ) - effectiveRGConnectedCorrelator β (condRGExpectation β F) τ|`
     for every `τ : ℕ`—are bounded above by
     `(C_F * S.card * 249480 * N² * stage1CancelRate N) / β`. -/
theorem pureInterScaleFluctuation_backbone_bridge_and_condRGVariance_inv_beta_upper
    {N : ℕ} {M : Fin 4 → ℕ} [∀ α, NeZero (M α)] :
    ((∀ (U : GaugeConfig N (fun α => 2 * M α)) (ec : Link4D M),
        pureDecimatedGaugeConfig U ec =
          interScaleFluctuation U (coarseBackboneEmbed ec) * rgDecimatedGaugeConfig U ec ∧
        frobNormSq ((pureDecimatedGaugeConfig U ec).1 - (rgDecimatedGaugeConfig U ec).1) =
          frobNormSq ((interScaleFluctuation U (coarseBackboneEmbed ec)).1 - 1)) ∧
      (2 ≤ N → (∀ α : Fin 4, 2 ≤ M α) →
        ∀ {β : ℝ}, 1 ≤ β →
          (∀ i : Fin 3, Real.log β ≤ ((2 * M i.succ : ℕ) : ℝ)) →
          ∀ ec : Link4D M,
            wilsonExpectation N (fun α => 2 * M α) β
                (fun U =>
                  frobNormSq ((pureDecimatedGaugeConfig U ec).1 - (rgDecimatedGaugeConfig U ec).1)) ≤
              (62370 * (N : ℝ) ^ 2 * stage1CancelRate N) / β)) ∧
    (Continuous (pureInterScaleFluctuation (N := N) (M := M)) ∧
      (∀ U : GaugeConfig N (fun α => 2 * M α),
        (∀ e : Link4D (fun α => 2 * M α),
          blockAxialGaugeFix U e =
            pureInterScaleFluctuation U e *
              prolongCoarseConfig (pureDecimatedGaugeConfig U) e) ∧
        (∀ e : Link4D (fun α => 2 * M α),
          isUVChordLink e = false → pureInterScaleFluctuation U e = 1) ∧
        dressCoarseProlongation (pureDecimatedGaugeConfig U) (pureInterScaleFluctuation U) =
          blockAxialGaugeFix U ∧
        (∀ (γ : Site4D (fun α => 2 * M α) → SUN N) (e : Link4D (fun α => 2 * M α)),
          pureInterScaleFluctuation (gaugeTransform γ U) e =
            prolongCoarseGauge (fun y => γ (embedEvenSite y)) e.1 *
              pureInterScaleFluctuation U e *
              (prolongCoarseGauge (fun y => γ (embedEvenSite y)) e.1)⁻¹ ∧
          frobNormSq ((pureInterScaleFluctuation (gaugeTransform γ U) e).1 - 1) =
            frobNormSq ((pureInterScaleFluctuation U e).1 - 1)) ∧
        ((∀ p : Plaquette4D (fun α => 2 * M α), plaquetteHolonomy U p = 1) →
          (∀ e : Link4D (fun α => 2 * M α), pureInterScaleFluctuation U e = 1) ∧
          blockAxialGaugeFix U = prolongCoarseConfig (pureDecimatedGaugeConfig U))) ∧
      (∀ (V : GaugeConfig N M) (W : GaugeConfig N (fun α => 2 * M α))
         (e : Link4D (fun α => 2 * M α)),
        pureInterScaleFluctuation (dressCoarseProlongation V W) e =
          if isUVChordLink e then W e else 1) ∧
      (∀ W : Fin 4 → SUN N,
        (∀ {μ ν : Fin 4}, μ < ν → W μ * W ν = W ν * W μ) →
        ∀ e : Link4D (fun α => 2 * M α),
          pureInterScaleFluctuation (toronFlatConfig (L := fun α => 2 * M α) W) e = 1) ∧
      (1 ≤ N → ∀ {β : ℝ}, 0 < β → ∀ U : GaugeConfig N (fun α => 2 * M α),
        (∑ e : Link4D (fun α => 2 * M α),
            frobNormSq ((pureInterScaleFluctuation U e).1 - 1)) ≤
          ((12711168 * (N : ℝ) ^ 2) / β) * wilsonAction β U) ∧
      (2 ≤ N → (∀ α : Fin 4, 2 ≤ M α) →
        ∀ {β : ℝ}, 1 ≤ β →
          (∀ i : Fin 3, Real.log β ≤ ((2 * M i.succ : ℕ) : ℝ)) →
          ∀ e : Link4D (fun α => 2 * M α),
            wilsonExpectation N (fun α => 2 * M α) β
                (fun U => frobNormSq ((pureInterScaleFluctuation U e).1 - 1)) ≤
              (249480 * (N : ℝ) ^ 2 * stage1CancelRate N) / β)) ∧
    ((∀ (β : ℝ) {F : GaugeConfig N (fun α => 2 * M α) → ℝ}, Continuous F →
        (∀ (V : GaugeConfig N M) (c : ℝ),
          condRGVariance β F V + (condRGExpectation β F V - c) ^ 2 =
            condRGExpectation β (fun U => (F U - c) ^ 2) V) ∧
        ((∀ U : GaugeConfig N (fun α => 2 * M α), F (blockAxialGaugeFix U) = F U) →
          ∀ {G : GaugeConfig N M → ℝ}, Continuous G →
            effectiveRGExpectation β (condRGVariance β F) +
                effectiveRGExpectation β (fun V => (condRGExpectation β F V - G V) ^ 2) =
              wilsonExpectation N (fun α => 2 * M α) β
                (fun U => (F U - G (pureDecimatedGaugeConfig U)) ^ 2))) ∧
      (2 ≤ N → (∀ α : Fin 4, 2 ≤ M α) →
        ∀ {β : ℝ}, 1 ≤ β →
          (∀ i : Fin 3, Real.log β ≤ ((2 * M i.succ : ℕ) : ℝ)) →
          ∀ {S : Finset (Link4D (fun α => 2 * M α))} {C_F : ℝ}, 0 ≤ C_F →
            ∀ {F : GaugeConfig N (fun α => 2 * M α) → ℝ}, Continuous F →
              (∀ U : GaugeConfig N (fun α => 2 * M α), F (blockAxialGaugeFix U) = F U) →
              IsLinkFrobQuadLipschitz S C_F F →
                effectiveRGExpectation β (condRGVariance β F) +
                    effectiveRGExpectation β
                      (fun V =>
                        (condRGExpectation β F V - F (prolongCoarseConfig V)) ^ 2) ≤
                  (C_F * (S.card : ℝ) * 249480 * (N : ℝ) ^ 2 * stage1CancelRate N) / β ∧
                effectiveRGExpectation β (condRGVariance β F) ≤
                  (C_F * (S.card : ℝ) * 249480 * (N : ℝ) ^ 2 * stage1CancelRate N) / β ∧
                effectiveRGExpectation β
                    (fun V =>
                      (condRGExpectation β F V - F (prolongCoarseConfig V)) ^ 2) ≤
                  (C_F * (S.card : ℝ) * 249480 * (N : ℝ) ^ 2 * stage1CancelRate N) / β ∧
                ∀ τ : ℕ,
                  |sliceConnectedCorrelator N (fun α => 2 * M α) β F (2 * τ) -
                      effectiveRGConnectedCorrelator β (condRGExpectation β F) τ| ≤
                    (C_F * (S.card : ℝ) * 249480 * (N : ℝ) ^ 2 * stage1CancelRate N) / β)) := by
  refine ⟨⟨fun U ec => ⟨pureDecimated_eq_interScaleFluctuation_mul_rgDecimated_m44 U ec,
        frobNormSq_pureDecimated_sub_rgDecimated_m44 U ec⟩,
      fun hN hM2 {_β} hβ hlog ec => ?_⟩,
    ⟨continuous_pureInterScaleFluctuation_m44,
      fun U => ⟨fun e => (pureInterScaleFluctuation_mul_prolong_m44 U e).symm,
        fun e hnot => pureInterScaleFluctuation_eq_one_of_not_uvChord_m44 U hnot,
        dressCoarseProlongation_pureDecimated_pureInterScale_m44 U,
        fun γ e => pureInterScaleFluctuation_gaugeTransform_m44 γ U e,
        pureInterScaleFluctuation_flat_and_toron_m44.1 U⟩,
      pureInterScaleFluctuation_dressCoarseProlongation_m44,
      pureInterScaleFluctuation_flat_and_toron_m44.2,
      fun hN1 {_β} hβ U => global_pureInterScaleFluctuation_coercivity_m44 hN1 hβ U,
      fun hN hM2 {_β} hβ hlog e =>
        singleLink_pureInterScaleFluctuation_moment_m44 hN hM2 hβ hlog e⟩,
    ⟨fun β {_F} hF => ⟨fun V c => condRGVariance_pythagoras_fiber_m44 β hF V c,
        fun hax {_G} hG => effectiveRGExpectation_condRGVariance_variational_m44 β hF hax hG⟩,
      fun hN hM2 {_β} hβ hlog {_S} {_CF} hCF {_F} hF hax hlip =>
        condRGVariance_inv_beta_upper_of_lipschitz_m44 hN hM2 hβ hlog hCF hF hax hlip⟩⟩
  have hfn :
      (fun U : GaugeConfig N (fun α => 2 * M α) =>
        frobNormSq ((pureDecimatedGaugeConfig U ec).1 - (rgDecimatedGaugeConfig U ec).1)) =
      fun U => frobNormSq ((interScaleFluctuation U (coarseBackboneEmbed ec)).1 - 1) :=
    funext fun U => frobNormSq_pureDecimated_sub_rgDecimated_m44 U ec
  rw [hfn]
  exact ((interScaleFluctuation_weakCoupling_peierls_and_multiscale_dyadic_tower
    (N := N) (M := M)).1 hN hM2 hβ hlog (coarseBackboneEmbed ec)).2

/-! ## Section 2: Multi-Link UV-Chord Glauber Orthogonal Decomposition and Constructive `∃ β₀`-Free
Two-Sided Polynomial Weak-Coupling Glueball Variance Sandwiches (`Ω_N(β⁻²) ≤ 𝔼[Var_β(F | V)] ≤ O_N(β⁻¹)`) -/

private theorem pureDecimatedGaugeConfig_update_of_uvChord_m44
    {N : ℕ} {M : Fin 4 → ℕ} [∀ α, NeZero (M α)]
    {e : Link4D (fun α => 2 * M α)} (he : isUVChordLink e = true)
    (U : GaugeConfig N (fun α => 2 * M α)) (g : SUN N) :
    pureDecimatedGaugeConfig (Function.update U e g) = pureDecimatedGaugeConfig U := by
  funext ec
  have hne1 : (embedEvenSite ec.1, ec.2) ≠ e := by
    intro h
    have ht := isBlockTreeLink_embedEvenSite_m44 ec.1 ec.2
    rw [h] at ht
    unfold isUVChordLink at he
    rw [ht] at he
    exact Bool.noConfusion he
  have hne2 : (shiftSite (embedEvenSite ec.1) ec.2, ec.2) ≠ e := by
    intro h
    have hb := isCoarseBackboneLink_embed_m44 ec
    unfold coarseBackboneEmbed at hb
    rw [h] at hb
    unfold isUVChordLink at he
    rw [hb, Bool.not_true, Bool.and_false] at he
    exact Bool.noConfusion he
  unfold pureDecimatedGaugeConfig
  rw [Function.update_of_ne hne1, Function.update_of_ne hne2]

private theorem wilsonExpectation_sub_sq_eq_pastLinkGibbsFluctSum_of_indep_m44
    {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (es : List (Link4D L)) (β : ℝ)
    {F T : GaugeConfig N L → ℝ} (hF : Continuous F) (hT : Continuous T)
    (hT_indep : ∀ e ∈ es, ∀ (U : GaugeConfig N L) (g : SUN N),
      T (Function.update U e g) = T U) :
    wilsonExpectation N L β (fun U => (F U - T U) ^ 2) =
      pastLinkGibbsFluctSum N L es β F +
        wilsonExpectation N L β (fun U => (pastLinkGibbsSweep es β F U - T U) ^ 2) := by
  induction es generalizing F with
  | nil =>
      dsimp only [pastLinkGibbsFluctSum, pastLinkGibbsSweep]
      ring
  | cons e es ih =>
      let F' : GaugeConfig N L → ℝ := linkGibbsUpdate e β F
      have hF' : Continuous F' := continuous_linkGibbsUpdate e β hF
      have hTe : ∀ (U : GaugeConfig N L) (g : SUN N), T (Function.update U e g) = T U :=
        hT_indep e List.mem_cons_self
      have hT_rest : ∀ e' ∈ es, ∀ (U : GaugeConfig N L) (g : SUN N),
          T (Function.update U e' g) = T U :=
        fun e' he' => hT_indep e' (List.mem_cons_of_mem e he')
      have hcross :
          wilsonExpectation N L β (fun U => F' U * (F' U - T U)) =
            wilsonExpectation N L β (fun U => F U * (F' U - T U)) :=
        wilsonExpectation_linkGibbsUpdate_mul e β hF (hF'.sub hT) fun U g => by
          dsimp only [F']
          rw [linkGibbsUpdate_update_self, hTe]
      have hstep :
          wilsonExpectation N L β (fun U => (F U - T U) ^ 2) =
            wilsonExpectation N L β (fun U => (F U - F' U) ^ 2) +
              wilsonExpectation N L β (fun U => (F' U - T U) ^ 2) := by
        have hexp : (fun U : GaugeConfig N L => (F U - T U) ^ 2) =
            fun U => ((F U - F' U) ^ 2 + (F' U - T U) ^ 2) +
              (2 * (F U * (F' U - T U)) + (-2 : ℝ) * (F' U * (F' U - T U))) := by
          funext U; ring
        rw [hexp,
          wilsonExpectation_add β
            (f := fun U => (F U - F' U) ^ 2 + (F' U - T U) ^ 2)
            (g := fun U => 2 * (F U * (F' U - T U)) + (-2 : ℝ) * (F' U * (F' U - T U)))
            (((hF.sub hF').pow 2).add ((hF'.sub hT).pow 2))
            ((continuous_const.mul (hF.mul (hF'.sub hT))).add
              (continuous_const.mul (hF'.mul (hF'.sub hT)))),
          wilsonExpectation_add β
            (f := fun U => (F U - F' U) ^ 2)
            (g := fun U => (F' U - T U) ^ 2)
            ((hF.sub hF').pow 2) ((hF'.sub hT).pow 2),
          wilsonExpectation_add β
            (f := fun U => 2 * (F U * (F' U - T U)))
            (g := fun U => (-2 : ℝ) * (F' U * (F' U - T U)))
            (continuous_const.mul (hF.mul (hF'.sub hT)))
            (continuous_const.mul (hF'.mul (hF'.sub hT))),
          wilsonExpectation_const_mul, wilsonExpectation_const_mul, hcross]
        ring
      dsimp only [pastLinkGibbsFluctSum, pastLinkGibbsSweep]
      rw [hstep, ih hF' hT_rest]
      ring

private theorem effectiveRGExpectation_condRGVariance_eq_pastLinkGibbsFluctSum_m44
    {N : ℕ} {M : Fin 4 → ℕ} [∀ α, NeZero (M α)]
    (es : List (Link4D (fun α => 2 * M α)))
    (hes : ∀ e ∈ es, isUVChordLink e = true) (β : ℝ)
    {F : GaugeConfig N (fun α => 2 * M α) → ℝ} (hF : Continuous F)
    (hax : ∀ U : GaugeConfig N (fun α => 2 * M α), F (blockAxialGaugeFix U) = F U) :
    effectiveRGExpectation β (condRGVariance β F) =
      pastLinkGibbsFluctSum N (fun α => 2 * M α) es β F +
        wilsonExpectation N (fun α => 2 * M α) β
          (fun U =>
            (pastLinkGibbsSweep es β F U -
              condRGExpectation β F (pureDecimatedGaugeConfig U)) ^ 2) ∧
    pastLinkGibbsFluctSum N (fun α => 2 * M α) es β F ≤
      effectiveRGExpectation β (condRGVariance β F) := by
  let L := fun α => 2 * M α
  let G := condRGExpectation β F
  have hcond :=
    condRGExpectation_orthogonal_uvIr_variance_and_correlator_decomposition
      (N := N) (M := M) β
  have hG_cont : Continuous G := (hcond.1 hF).1
  have hvar_id := effectiveRGExpectation_condRGVariance_variational_m44 β hF hax hG_cont
  have hzero : effectiveRGExpectation β (fun V => (condRGExpectation β F V - G V) ^ 2) = 0 := by
    dsimp only [G]
    unfold effectiveRGExpectation
    simp
  rw [hzero, add_zero] at hvar_id
  let T : GaugeConfig N L → ℝ := fun U => G (pureDecimatedGaugeConfig U)
  have hT_cont : Continuous T := hG_cont.comp continuous_pureDecimatedGaugeConfig_m44
  have hT_indep : ∀ e ∈ es, ∀ (U : GaugeConfig N L) (g : SUN N),
      T (Function.update U e g) = T U := by
    intro e he U g
    dsimp only [T]
    rw [pureDecimatedGaugeConfig_update_of_uvChord_m44 (hes e he) U g]
  have hdecomp :=
    wilsonExpectation_sub_sq_eq_pastLinkGibbsFluctSum_of_indep_m44 es β hF hT_cont hT_indep
  rw [← hvar_id] at hdecomp
  have hres_nn :
      0 ≤ wilsonExpectation N L β
        (fun U => (pastLinkGibbsSweep es β F U - T U) ^ 2) := by
    unfold wilsonExpectation
    exact div_nonneg
      (integral_nonneg fun U =>
        mul_nonneg (sq_nonneg _) (le_of_lt (boltzmannWeight_pos β U)))
      (le_of_lt (partitionFunction_pos N L β))
  exact ⟨hdecomp, by linarith⟩

private theorem exists_uvChord_mem_boundaryFinset_m44
    {M : Fin 4 → ℕ} [∀ α, NeZero (M α)]
    (p : Plaquette4D (fun α => 2 * M α)) :
    ∃ e ∈ boundaryFinset p, isUVChordLink e = true := by
  rcases p with ⟨⟨x, μ, ν⟩, hμν⟩
  dsimp only at hμν
  have hν_ne_μ : ν ≠ μ := (ne_of_lt hμν).symm
  have hchord_of_odd : ∀ z : Site4D (fun α => 2 * M α),
      (z ν).val % 2 = 1 → isUVChordLink (z, μ) = true := by
    intro z hz
    have hnt : isBlockTreeLink (z, μ) = false := by
      rw [Bool.eq_false_iff]
      intro ht
      have h0 := ((isBlockTreeLink_iff_m44 (z, μ)).mp ht).2 ν hμν
      dsimp only at h0
      omega
    have hnb : isCoarseBackboneLink (z, μ) = false := by
      rw [Bool.eq_false_iff]
      intro hb
      have h0 := ((isCoarseBackboneLink_iff_m44 (z, μ)).mp hb).2 ν hν_ne_μ
      dsimp only at h0
      omega
    unfold isUVChordLink
    rw [hnt, hnb]
    rfl
  by_cases hodd : (x ν).val % 2 = 1
  · refine ⟨plaquetteBoundaryLinks ⟨(x, (μ, ν)), hμν⟩ 0, ?_, ?_⟩
    · exact Finset.mem_image.mpr ⟨0, Finset.mem_univ 0, rfl⟩
    · exact hchord_of_odd x hodd
  · have hev : (x ν).val % 2 = 0 := by omega
    have hlt : (x ν).val < 2 * M ν := (x ν).val_lt
    have hlt1 : (x ν).val + 1 < 2 * M ν := by omega
    have hsh_odd : (shiftSite x ν ν).val % 2 = 1 := by
      simp only [shiftSite, Function.update_self]
      have h1 : x ν + 1 = (((x ν).val + 1 : ℕ) : ZMod (2 * M ν)) := by
        rw [Nat.cast_add, Nat.cast_one, ZMod.natCast_zmod_val]
      rw [h1, ZMod.val_natCast_of_lt hlt1]
      omega
    refine ⟨plaquetteBoundaryLinks ⟨(x, (μ, ν)), hμν⟩ 2, ?_, ?_⟩
    · exact Finset.mem_image.mpr ⟨2, Finset.mem_univ 2, rfl⟩
    · exact hchord_of_odd (shiftSite x ν) hsh_odd

private theorem frobNormSq_inv_sub_inv_m44 {N : ℕ} (A B : SUN N) :
    frobNormSq ((A⁻¹).1 - (B⁻¹).1) = frobNormSq (A.1 - B.1) := by
  have hfact : (A⁻¹).1 - (B⁻¹).1 = (A⁻¹).1 * (B.1 - A.1) * (B⁻¹).1 := by
    have hAA : (A⁻¹).1 * A.1 = 1 := congrArg Subtype.val (inv_mul_cancel A)
    have hBB : B.1 * (B⁻¹).1 = 1 := congrArg Subtype.val (mul_inv_cancel B)
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc (A⁻¹).1 B.1 (B⁻¹).1,
      hBB, Matrix.mul_one, hAA, Matrix.one_mul]
  rw [hfact, frobNormSq_mul_unitary_right _ (sun_mem_unitary_m44 B⁻¹),
    frobNormSq_unitary_mul_left (sun_mem_unitary_m44 A⁻¹)]
  have hneg : B.1 - A.1 = -(A.1 - B.1) := by abel
  rw [hneg, frobNormSq_neg]

private theorem frobNormSq_four_add_le_m44 {N : ℕ}
    (M₁ M₂ M₃ M₄ : Matrix (Fin N) (Fin N) ℂ) :
    frobNormSq (M₁ + M₂ + M₃ + M₄) ≤
      4 * (frobNormSq M₁ + frobNormSq M₂ + frobNormSq M₃ + frobNormSq M₄) := by
  have hsplit : M₁ + M₂ + M₃ + M₄ = (M₁ + M₂) + (M₃ + M₄) := by abel
  rw [hsplit]
  have h1 := frobNormSq_add_le (M₁ + M₂) (M₃ + M₄)
  have h2 := frobNormSq_add_le M₁ M₂
  have h3 := frobNormSq_add_le M₃ M₄
  linarith

private theorem frobNormSq_four_prod_sub_le_m44 {N : ℕ}
    (X₁ X₂ X₃ X₄ Y₁ Y₂ Y₃ Y₄ : SUN N) :
    frobNormSq ((X₁ * X₂ * X₃ * X₄).1 - (Y₁ * Y₂ * Y₃ * Y₄).1) ≤
      4 * (frobNormSq (X₁.1 - Y₁.1) + frobNormSq (X₂.1 - Y₂.1) +
        frobNormSq (X₃.1 - Y₃.1) + frobNormSq (X₄.1 - Y₄.1)) := by
  let D₁ := (X₁.1 - Y₁.1) * (X₂ * X₃ * X₄).1
  let D₂ := Y₁.1 * ((X₂.1 - Y₂.1) * (X₃ * X₄).1)
  let D₃ := (Y₁ * Y₂).1 * ((X₃.1 - Y₃.1) * X₄.1)
  let D₄ := (Y₁ * Y₂ * Y₃).1 * (X₄.1 - Y₄.1)
  have htel : (X₁ * X₂ * X₃ * X₄).1 - (Y₁ * Y₂ * Y₃ * Y₄).1 = D₁ + D₂ + D₃ + D₄ := by
    dsimp only [D₁, D₂, D₃, D₄]
    change X₁.1 * X₂.1 * X₃.1 * X₄.1 - Y₁.1 * Y₂.1 * Y₃.1 * Y₄.1 =
      (X₁.1 - Y₁.1) * (X₂.1 * X₃.1 * X₄.1) +
      Y₁.1 * ((X₂.1 - Y₂.1) * (X₃.1 * X₄.1)) +
      (Y₁.1 * Y₂.1) * ((X₃.1 - Y₃.1) * X₄.1) +
      (Y₁.1 * Y₂.1 * Y₃.1) * (X₄.1 - Y₄.1)
    noncomm_ring
  rw [htel]
  have h4 := frobNormSq_four_add_le_m44 D₁ D₂ D₃ D₄
  have hd1 : frobNormSq D₁ = frobNormSq (X₁.1 - Y₁.1) :=
    frobNormSq_mul_unitary_right _ (sun_mem_unitary_m44 (X₂ * X₃ * X₄))
  have hd2 : frobNormSq D₂ = frobNormSq (X₂.1 - Y₂.1) := by
    dsimp only [D₂]
    rw [frobNormSq_unitary_mul_left (sun_mem_unitary_m44 Y₁),
      frobNormSq_mul_unitary_right _ (sun_mem_unitary_m44 (X₃ * X₄))]
  have hd3 : frobNormSq D₃ = frobNormSq (X₃.1 - Y₃.1) := by
    dsimp only [D₃]
    rw [frobNormSq_unitary_mul_left (sun_mem_unitary_m44 (Y₁ * Y₂)),
      frobNormSq_mul_unitary_right _ (sun_mem_unitary_m44 X₄)]
  have hd4 : frobNormSq D₄ = frobNormSq (X₄.1 - Y₄.1) :=
    frobNormSq_unitary_mul_left (sun_mem_unitary_m44 (Y₁ * Y₂ * Y₃)) _
  rw [hd1, hd2, hd3, hd4] at h4
  exact h4

private theorem trace_re_sq_le_mul_frobNormSq_m44 {N : ℕ}
    (A : Matrix (Fin N) (Fin N) ℂ) :
    (A.trace.re) ^ 2 ≤ (N : ℝ) * frobNormSq A := by
  have hre : |A.trace.re| ≤ ∑ i : Fin N, ‖A i i‖ := by
    calc |A.trace.re| ≤ ‖A.trace‖ := Complex.abs_re_le_norm A.trace
      _ = ‖∑ i : Fin N, A i i‖ := rfl
      _ ≤ ∑ i : Fin N, ‖A i i‖ := norm_sum_le _ _
  have hsq1 : (A.trace.re) ^ 2 ≤ (∑ i : Fin N, ‖A i i‖) ^ 2 := by
    rw [← sq_abs (A.trace.re)]
    exact pow_le_pow_left₀ (abs_nonneg _) hre 2
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin N))
    (fun _ : Fin N => (1 : ℝ)) (fun i : Fin N => ‖A i i‖)
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one] at hcs
  have hdiag : (∑ i : Fin N, ‖A i i‖ ^ 2) ≤ frobNormSq A := by
    unfold frobNormSq
    refine Finset.sum_le_sum fun i _ => ?_
    exact Finset.single_le_sum (fun j _ => sq_nonneg ‖A i j‖) (Finset.mem_univ i)
  exact le_trans hsq1 (le_trans hcs (mul_le_mul_of_nonneg_left hdiag (Nat.cast_nonneg N)))

private theorem singlePlaquette_isLinkFrobQuadLipschitz_m44
    {N : ℕ} (hN1 : 1 ≤ N) {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (hL2 : ∀ μ, 2 ≤ L μ) (p : Plaquette4D L) :
    IsLinkFrobQuadLipschitz (boundaryFinset p) (4 / (N : ℝ))
      (fun U : GaugeConfig N L => (plaquetteHolonomy U p).1.trace.re / (N : ℝ)) := by
  intro U₁ U₂
  have hNr_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsub :
      (plaquetteHolonomy U₁ p).1.trace.re / (N : ℝ) -
        (plaquetteHolonomy U₂ p).1.trace.re / (N : ℝ) =
      ((plaquetteHolonomy U₁ p).1 - (plaquetteHolonomy U₂ p).1).trace.re / (N : ℝ) := by
    have htr : ((plaquetteHolonomy U₁ p).1 - (plaquetteHolonomy U₂ p).1).trace.re =
        (plaquetteHolonomy U₁ p).1.trace.re - (plaquetteHolonomy U₂ p).1.trace.re := by
      simp [Matrix.trace]
    rw [htr, sub_div]
  rw [hsub, div_pow]
  have htr_le := trace_re_sq_le_mul_frobNormSq_m44
    ((plaquetteHolonomy U₁ p).1 - (plaquetteHolonomy U₂ p).1)
  have hdiv_le :
      (((plaquetteHolonomy U₁ p).1 - (plaquetteHolonomy U₂ p).1).trace.re) ^ 2 / (N : ℝ) ^ 2 ≤
        (1 / (N : ℝ)) *
          frobNormSq ((plaquetteHolonomy U₁ p).1 - (plaquetteHolonomy U₂ p).1) := by
    have h1 := div_le_div_of_nonneg_right htr_le (sq_nonneg (N : ℝ))
    refine le_trans h1 (le_of_eq ?_)
    field_simp [ne_of_gt hNr_pos]
  have h4 := frobNormSq_four_prod_sub_le_m44
    (U₁ (p.1.1, p.1.2.1)) (U₁ (shiftSite p.1.1 p.1.2.1, p.1.2.2))
    ((U₁ (shiftSite p.1.1 p.1.2.2, p.1.2.1))⁻¹) ((U₁ (p.1.1, p.1.2.2))⁻¹)
    (U₂ (p.1.1, p.1.2.1)) (U₂ (shiftSite p.1.1 p.1.2.1, p.1.2.2))
    ((U₂ (shiftSite p.1.1 p.1.2.2, p.1.2.1))⁻¹) ((U₂ (p.1.1, p.1.2.2))⁻¹)
  rw [frobNormSq_inv_sub_inv_m44, frobNormSq_inv_sub_inv_m44] at h4
  have hsum_bd :
      (∑ e ∈ boundaryFinset p, frobNormSq ((U₁ e).1 - (U₂ e).1)) =
        frobNormSq ((U₁ (p.1.1, p.1.2.1)).1 - (U₂ (p.1.1, p.1.2.1)).1) +
          frobNormSq ((U₁ (shiftSite p.1.1 p.1.2.1, p.1.2.2)).1 -
            (U₂ (shiftSite p.1.1 p.1.2.1, p.1.2.2)).1) +
          frobNormSq ((U₁ (shiftSite p.1.1 p.1.2.2, p.1.2.1)).1 -
            (U₂ (shiftSite p.1.1 p.1.2.2, p.1.2.1)).1) +
          frobNormSq ((U₁ (p.1.1, p.1.2.2)).1 - (U₂ (p.1.1, p.1.2.2)).1) := by
    unfold boundaryFinset
    rw [Finset.sum_image (fun i _ j _ h => plaquetteBoundaryLinks_injective hL2 p h),
      Fin.sum_univ_four]
    rfl
  change ((plaquetteHolonomy U₁ p).1 - (plaquetteHolonomy U₂ p).1).trace.re ^ 2 / (N : ℝ) ^ 2 ≤ _
  refine le_trans hdiv_le ?_
  unfold plaquetteHolonomy
  have hm := mul_le_mul_of_nonneg_left h4 (by positivity : (0 : ℝ) ≤ 1 / (N : ℝ))
  rw [← hsum_bd] at hm
  refine le_trans hm (le_of_eq ?_)
  ring

private theorem singlePlaquette_condRGVariance_sandwich_m44
    {N : ℕ} {M : Fin 4 → ℕ} [∀ α, NeZero (M α)] {β : ℝ}
    (hN : 2 ≤ N) (hM2 : ∀ α : Fin 4, 2 ≤ M α)
    (hβ : constructiveWeakCouplingThreshold N ≤ β)
    (hlogLs : ∀ i : Fin 3, Real.log β ≤ ((2 * M i.succ : ℕ) : ℝ))
    (p : Plaquette4D (fun α => 2 * M α)) :
    let P_p : GaugeConfig N (fun α => 2 * M α) → ℝ :=
      fun U => (plaquetteHolonomy U p).1.trace.re / (N : ℝ)
    ((N : ℝ) ^ 2 - 1) / (1152 * (N : ℝ) ^ 2 * β ^ 2) ≤
      effectiveRGExpectation β (condRGVariance β P_p) ∧
    effectiveRGExpectation β (condRGVariance β P_p) ≤
      (3991680 * (N : ℝ) * stage1CancelRate N) / β := by
  let L := fun α => 2 * M α
  let P_p : GaugeConfig N L → ℝ := fun U => (plaquetteHolonomy U p).1.trace.re / (N : ℝ)
  have hβ2 : 2 ≤ β := le_trans (le_max_left _ _) hβ
  have hβ_rate : 2 * stage1CancelRate N ≤ β := le_trans (le_max_right _ _) hβ
  have hβ1 : 1 ≤ β := by linarith
  have hβ_pos : 0 < β := by linarith
  have hL2 : ∀ α : Fin 4, 2 ≤ L α := fun α => by
    dsimp only [L]; have := hM2 α; omega
  have hNr_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hN21_pos : (0 : ℝ) < (N : ℝ) ^ 2 - 1 := by
    have : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    nlinarith
  have hP_cont : Continuous P_p :=
    (Complex.continuous_re.comp
      ((continuous_plaquetteHolonomy p).subtype_val.matrix_trace)).div_const _
  have hP_ax : ∀ U : GaugeConfig N L, P_p (blockAxialGaugeFix U) = P_p U := by
    intro U
    dsimp only [P_p]
    unfold blockAxialGaugeFix
    rw [trace_plaquetteHolonomy_gaugeTransform]
  -- Upper bound via `IsLinkFrobQuadLipschitz (boundaryFinset p) (4 / N) P_p`:
  have hlip := singlePlaquette_isLinkFrobQuadLipschitz_m44 (by omega : 1 ≤ N) hL2 p
  have hcard4 : (boundaryFinset p).card = 4 := card_boundaryFinset hL2 p
  have hup0 := (condRGVariance_inv_beta_upper_of_lipschitz_m44 hN hM2 hβ1 hlogLs
    (by positivity : (0 : ℝ) ≤ 4 / (N : ℝ)) hP_cont hP_ax hlip).2.1
  have hup :
      effectiveRGExpectation β (condRGVariance β P_p) ≤
        (3991680 * (N : ℝ) * stage1CancelRate N) / β := by
    rw [hcard4] at hup0
    refine le_trans hup0 (le_of_eq ?_)
    push_cast
    field_simp [ne_of_gt hNr_pos, ne_of_gt hβ_pos]
    ring
  -- Lower bound via UV-chord Glauber single-link coercivity:
  rcases exists_uvChord_mem_boundaryFinset_m44 p with ⟨e₀, he₀_mem, he₀_uv⟩
  have hglauber := (effectiveRGExpectation_condRGVariance_eq_pastLinkGibbsFluctSum_m44
    [e₀] (fun e he => by simp at he; subst he; exact he₀_uv) β hP_cont hP_ax).2
  have hfluct1 :
      pastLinkGibbsFluctSum N L [e₀] β P_p =
        wilsonExpectation N L β (fun U => (P_p U - linkGibbsUpdate e₀ β P_p U) ^ 2) := by
    simp [pastLinkGibbsFluctSum]
  have hds := linkGibbsUpdate_fluct_indexedPlaquette_ge_inv_beta_sq
    hN hL2 hβ_pos e₀ (fun _ : Unit => p) (fun _ : Unit => (1 : ℝ)) 0
  dsimp only at hds
  have hP_eq :
      (fun U : GaugeConfig N L =>
        (∑ _i : Unit, (1 : ℝ) * (((plaquetteHolonomy U p).1.trace.re) / (N : ℝ))) + 0) = P_p := by
    funext U; simp [P_p]
  have hrhs_eq :
      (fun U : GaugeConfig N L =>
        ((∑ _i : Unit, (1 : ℝ) * (((plaquetteHolonomy U p).1.trace.re) / (N : ℝ))) + 0 -
          linkGibbsUpdate e₀ β
            (fun W =>
              (∑ _i : Unit, (1 : ℝ) * (((plaquetteHolonomy W p).1.trace.re) / (N : ℝ))) + 0)
            U) ^ 2) =
      fun U => (P_p U - linkGibbsUpdate e₀ β P_p U) ^ 2 := by
    funext U; have hu := congrFun hP_eq U; rw [hu, hP_eq]
  rw [hrhs_eq] at hds
  have hfilt_univ :
      (Finset.univ : Finset Unit).filter (fun _ => e₀ ∈ boundaryFinset p) = Finset.univ := by
    ext u; simp [he₀_mem]
  rw [hfilt_univ] at hds
  simp only [Finset.univ_unique, PUnit.default_eq_unit, Finset.sum_singleton, one_mul] at hds
  have heven : ∀ α : Fin 4, L α = 2 * M α := fun _ => rfl
  have hdef := individual_plaquetteDefect_le_inv_beta hN heven hM2 hβ1 hlogLs p
  have hhalf : (1 / 2 : ℝ) ≤ wilsonExpectation N L β P_p := by
    have h1 : stage1CancelRate N / β ≤ 1 / 2 := by
      rw [div_le_iff₀ hβ_pos]; linarith
    dsimp only [P_p]; linarith
  have hsq : (1 / 4 : ℝ) ≤ (wilsonExpectation N L β P_p) ^ 2 := by
    have : (1 / 4 : ℝ) = (1 / 2 : ℝ) ^ 2 := by norm_num
    rw [this]
    exact pow_le_pow_left₀ (by norm_num) hhalf 2
  have hlow0 :
      ((N : ℝ) ^ 2 - 1) / (1152 * (N : ℝ) ^ 2 * β ^ 2) ≤
        wilsonExpectation N L β (fun U => (P_p U - linkGibbsUpdate e₀ β P_p U) ^ 2) := by
    refine le_trans ?_ hds
    calc ((N : ℝ) ^ 2 - 1) / (1152 * (N : ℝ) ^ 2 * β ^ 2)
        = (((N : ℝ) ^ 2 - 1) * (1 / 4 : ℝ)) / (288 * (N : ℝ) ^ 2 * β ^ 2) := by ring
      _ ≤ _ := div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left hsq (le_of_lt hN21_pos)) (by positivity)
  rw [← hfluct1] at hlow0
  exact ⟨le_trans hlow0 hglauber, hup⟩

private theorem condRGExpectation_finset_sum_m44
    {N : ℕ} {M : Fin 4 → ℕ} [∀ α, NeZero (M α)] (β : ℝ)
    {ι : Type*} (S : Finset ι) (f : ι → GaugeConfig N (fun α => 2 * M α) → ℝ)
    (hf : ∀ i ∈ S, Continuous (f i)) (V : GaugeConfig N M) :
    condRGExpectation β (fun U => ∑ i ∈ S, f i U) V =
      ∑ i ∈ S, condRGExpectation β (f i) V := by
  classical
  induction S using Finset.induction_on with
  | empty =>
      simp only [Finset.sum_empty]
      exact condRGExpectation_const_m44 β 0 V
  | @insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      rw [condRGExpectation_add_m44 β (hf a (Finset.mem_insert_self a s))
            (continuous_finsetSum s fun i hi => hf i (Finset.mem_insert_of_mem hi)) V,
        ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))]

private theorem effectiveRGExpectation_finset_sum_m44
    {N : ℕ} {M : Fin 4 → ℕ} [∀ α, NeZero (M α)] (β : ℝ)
    {ι : Type*} (S : Finset ι) (g : ι → GaugeConfig N M → ℝ)
    (hg : ∀ i ∈ S, Continuous (g i)) :
    effectiveRGExpectation β (fun V => ∑ i ∈ S, g i V) =
      ∑ i ∈ S, effectiveRGExpectation β (g i) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
      simp only [Finset.sum_empty]
      unfold effectiveRGExpectation
      simp
  | @insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      rw [effectiveRGExpectation_add_m44 β (hg a (Finset.mem_insert_self a s))
            (continuous_finsetSum s fun i hi => hg i (Finset.mem_insert_of_mem hi)),
        ih (fun i hi => hg i (Finset.mem_insert_of_mem hi))]

private theorem effectiveRGExpectation_const_mul_m44
    {N : ℕ} {M : Fin 4 → ℕ} [∀ α, NeZero (M α)] (β : ℝ) (c : ℝ) (O : GaugeConfig N M → ℝ) :
    effectiveRGExpectation β (fun V => c * O V) = c * effectiveRGExpectation β O := by
  unfold effectiveRGExpectation
  have hfn : (fun V => (c * O V) * effectiveRGBoltzmannWeight β V) =
      fun V => c * (O V * effectiveRGBoltzmannWeight β V) := by
    funext V; ring
  rw [hfn, integral_const_mul, mul_div_assoc]

private theorem effectiveRGExpectation_condRGVariance_const_mul_sum_le_m44
    {N : ℕ} {M : Fin 4 → ℕ} [∀ α, NeZero (M α)] (β : ℝ)
    {ι : Type*} [Fintype ι] (c : ℝ)
    (f : ι → GaugeConfig N (fun α => 2 * M α) → ℝ)
    (hf : ∀ i : ι, Continuous (f i)) :
    effectiveRGExpectation β
        (condRGVariance β (fun U => c * ∑ i : ι, f i U)) ≤
      c ^ 2 * (Fintype.card ι : ℝ) *
        ∑ i : ι, effectiveRGExpectation β (condRGVariance β (f i)) := by
  let F : GaugeConfig N (fun α => 2 * M α) → ℝ := fun U => c * ∑ i : ι, f i U
  have hF_cont : Continuous F :=
    continuous_const.mul (continuous_finsetSum _ fun i _ => hf i)
  have hcond :=
    condRGExpectation_orthogonal_uvIr_variance_and_correlator_decomposition
      (N := N) (M := M) β
  have hweff_cont :=
    (effectiveRGAction_symmetry_pushforward_and_twoSided_lieDim_sandwich
      (N := N) (M := M)).1 β |>.1
  have hweff_pos :=
    (effectiveRGAction_symmetry_pushforward_and_twoSided_lieDim_sandwich
      (N := N) (M := M)).1 β |>.2.2.1
  have hweff_int_pos :
      0 < ∫ V : GaugeConfig N M, effectiveRGBoltzmannWeight β V ∂(configHaar N M) := by
    rw [(effectiveRGAction_symmetry_pushforward_and_twoSided_lieDim_sandwich
      (N := N) (M := M)).1 β |>.2.2.2.1]
    exact partitionFunction_pos N (fun α => 2 * M α) β
  have hpt_V : ∀ V : GaugeConfig N M,
      condRGVariance β F V ≤
        c ^ 2 * (Fintype.card ι : ℝ) * ∑ i : ι, condRGVariance β (f i) V := by
    intro V
    have hsp_cont : Continuous (fun W : GaugeConfig N (fun α => 2 * M α) =>
        spliceCoarseBackbone V W) := by
      refine continuous_pi fun e => ?_
      unfold spliceCoarseBackbone
      cases ht : isBlockTreeLink e
      · cases hb : isCoarseBackboneLink e
        · simp only [Bool.false_eq_true, ↓reduceIte]; exact continuous_apply e
        · simp only [Bool.false_eq_true, ↓reduceIte]; exact continuous_const
      · simp only [↓reduceIte]; exact continuous_const
    have hbw_cont := (continuous_boltzmannWeight β).comp hsp_cont
    have hexp_F : ∀ V' : GaugeConfig N M,
        condRGExpectation β F V' = c * ∑ i : ι, condRGExpectation β (f i) V' := by
      intro V'
      dsimp only [F]
      rw [condRGExpectation_const_mul_m44,
        condRGExpectation_finset_sum_m44 β Finset.univ f (fun i _ => hf i) V']
    have hpt_U : ∀ U : GaugeConfig N (fun α => 2 * M α),
        (F U - condRGExpectation β F (pureDecimatedGaugeConfig U)) ^ 2 ≤
          c ^ 2 * (Fintype.card ι : ℝ) *
            ∑ i : ι, (f i U - condRGExpectation β (f i) (pureDecimatedGaugeConfig U)) ^ 2 := by
      intro U
      rw [hexp_F]
      dsimp only [F]
      have hdiff :
          c * (∑ i : ι, f i U) -
              c * (∑ i : ι, condRGExpectation β (f i) (pureDecimatedGaugeConfig U)) =
            c * ∑ i : ι, (f i U - condRGExpectation β (f i) (pureDecimatedGaugeConfig U)) := by
        rw [← mul_sub, Finset.sum_sub_distrib]
      rw [hdiff, mul_pow]
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset ι)
        (fun _ : ι => (1 : ℝ))
        (fun i : ι => f i U - condRGExpectation β (f i) (pureDecimatedGaugeConfig U))
      simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul, mul_one] at hcs
      have hm := mul_le_mul_of_nonneg_left hcs (sq_nonneg c)
      linarith
    let rhs_U : GaugeConfig N (fun α => 2 * M α) → ℝ := fun U =>
      c ^ 2 * (Fintype.card ι : ℝ) *
        ∑ i : ι, (f i U - condRGExpectation β (f i) (pureDecimatedGaugeConfig U)) ^ 2
    have hlhs_cont : Continuous (fun U =>
        (F U - condRGExpectation β F (pureDecimatedGaugeConfig U)) ^ 2) :=
      (hF_cont.sub (((hcond.1 hF_cont).1).comp continuous_pureDecimatedGaugeConfig_m44)).pow 2
    have hrhs_cont : Continuous rhs_U :=
      continuous_const.mul (continuous_finsetSum _ fun i _ =>
        ((hf i).sub (((hcond.1 (hf i)).1).comp continuous_pureDecimatedGaugeConfig_m44)).pow 2)
    have hmono :
        condRGVariance β F V ≤ condRGExpectation β rhs_U V := by
      unfold condRGVariance condRGExpectation
      refine div_le_div_of_nonneg_right ?_ (le_of_lt (hweff_pos V))
      exact integral_mono
        (((hlhs_cont.comp hsp_cont).mul hbw_cont).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _))
        (((hrhs_cont.comp hsp_cont).mul hbw_cont).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _))
        fun W => mul_le_mul_of_nonneg_right (hpt_U _) (le_of_lt (boltzmannWeight_pos β _))
    have hrhs_eval :
        condRGExpectation β rhs_U V =
          c ^ 2 * (Fintype.card ι : ℝ) * ∑ i : ι, condRGVariance β (f i) V := by
      dsimp only [rhs_U]
      rw [condRGExpectation_const_mul_m44,
        condRGExpectation_finset_sum_m44 β Finset.univ
          (fun i U => (f i U - condRGExpectation β (f i) (pureDecimatedGaugeConfig U)) ^ 2)
          (fun i _ =>
            ((hf i).sub
              (((hcond.1 (hf i)).1).comp continuous_pureDecimatedGaugeConfig_m44)).pow 2) V]
      rfl
    rwa [hrhs_eval] at hmono
  have hlhs_V_cont := (hcond.1 hF_cont).2.1
  have hrhs_V_cont : Continuous (fun V : GaugeConfig N M =>
      c ^ 2 * (Fintype.card ι : ℝ) * ∑ i : ι, condRGVariance β (f i) V) :=
    continuous_const.mul (continuous_finsetSum _ fun i _ => (hcond.1 (hf i)).2.1)
  have hmono_V :
      effectiveRGExpectation β (condRGVariance β F) ≤
        effectiveRGExpectation β
          (fun V => c ^ 2 * (Fintype.card ι : ℝ) * ∑ i : ι, condRGVariance β (f i) V) := by
    unfold effectiveRGExpectation
    refine div_le_div_of_nonneg_right ?_ (le_of_lt hweff_int_pos)
    exact integral_mono
      ((hlhs_V_cont.mul hweff_cont).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _))
      ((hrhs_V_cont.mul hweff_cont).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _))
      fun V => mul_le_mul_of_nonneg_right (hpt_V V) (le_of_lt (hweff_pos V))
  rw [effectiveRGExpectation_const_mul_m44,
    effectiveRGExpectation_finset_sum_m44 β Finset.univ
      (fun i => condRGVariance β (f i))
      (fun i _ => (hcond.1 (hf i)).2.1)] at hmono_V
  exact hmono_V

private theorem cubic_and_octahedral_condRGVariance_sandwiches_m44
    {N : ℕ} {M : Fin 4 → ℕ} [∀ α, NeZero (M α)] {β : ℝ}
    (hN : 2 ≤ N) (hM2 : ∀ α : Fin 4, 2 ≤ M α)
    (hβ : constructiveWeakCouplingThreshold N ≤ β)
    (hlogLs : ∀ i : Fin 3, Real.log β ≤ ((2 * M i.succ : ℕ) : ℝ))
    (x : Site4D (fun α => 2 * M α)) :
    (((N : ℝ) ^ 2 - 1) / (10368 * (N : ℝ) ^ 2 * β ^ 2) ≤
        effectiveRGExpectation (N := N) β
          (condRGVariance β (zeroSliceCubicScalarPlaquette x)) ∧
      effectiveRGExpectation (N := N) β
          (condRGVariance β (zeroSliceCubicScalarPlaquette x)) ≤
        (3991680 * (N : ℝ) * stage1CancelRate N) / β) ∧
    (((N : ℝ) ^ 2 - 1) / (165888 * (N : ℝ) ^ 2 * β ^ 2) ≤
        effectiveRGExpectation (N := N) β
          (condRGVariance β (zeroSliceOctahedralScalarPlaquette x)) ∧
      effectiveRGExpectation (N := N) β
          (condRGVariance β (zeroSliceOctahedralScalarPlaquette x)) ≤
        (3991680 * (N : ℝ) * stage1CancelRate N) / β) := by
  let L := fun α => 2 * M α
  have hβ2 : 2 ≤ β := le_trans (le_max_left _ _) hβ
  have hβ_rate : 2 * stage1CancelRate N ≤ β := le_trans (le_max_right _ _) hβ
  have hβ1 : 1 ≤ β := by linarith
  have hβ_pos : 0 < β := by linarith
  have hL2 : ∀ α : Fin 4, 2 ≤ L α := fun α => by
    dsimp only [L]; have := hM2 α; omega
  have heven : ∀ α : Fin 4, L α = 2 * M α := fun _ => rfl
  have hN21_pos : (0 : ℝ) < (N : ℝ) ^ 2 - 1 := by
    have : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    nlinarith
  have hhalf : ∀ p : Plaquette4D L,
      (1 / 2 : ℝ) ≤ wilsonExpectation N L β
        (fun U => (plaquetteHolonomy U p).1.trace.re / (N : ℝ)) := by
    intro p
    have hdef := individual_plaquetteDefect_le_inv_beta hN heven hM2 hβ1 hlogLs p
    have h1 : stage1CancelRate N / β ≤ 1 / 2 := by
      rw [div_le_iff₀ hβ_pos]; linarith
    linarith
  refine ⟨?_, ?_⟩
  · -- `zeroSliceCubicScalarPlaquette x`:
    let ι3 := { q : Fin 3 × Fin 3 // q.1 < q.2 }
    let f3 : ι3 → GaugeConfig N L → ℝ := fun q U =>
      (plaquetteHolonomy U (zeroSliceSpatialPlanePlaquette x q)).1.trace.re / (N : ℝ)
    have hf3_cont : ∀ q : ι3, Continuous (f3 q) := fun q =>
      (Complex.continuous_re.comp
        ((continuous_plaquetteHolonomy _).subtype_val.matrix_trace)).div_const _
    have hcard3 : Fintype.card ι3 = 3 := by decide
    have hcub_eq : zeroSliceCubicScalarPlaquette (N := N) x =
        fun U => (1 / 3 : ℝ) * ∑ q : ι3, f3 q U := by
      funext U
      unfold zeroSliceCubicScalarPlaquette
      dsimp only [f3, ι3]
      rw [← Finset.sum_div]
      ring
    have hcub_ax : ∀ U : GaugeConfig N L,
        zeroSliceCubicScalarPlaquette x (blockAxialGaugeFix U) =
          zeroSliceCubicScalarPlaquette x U :=
      fun U => zeroSliceCubicScalarPlaquette_gaugeTransform x (blockCornerHolonomy U) U
    -- Upper bound:
    have hup_sum := effectiveRGExpectation_condRGVariance_const_mul_sum_le_m44
      β (1 / 3 : ℝ) f3 hf3_cont
    rw [← hcub_eq, hcard3] at hup_sum
    have hsum_le :
        (∑ q : ι3, effectiveRGExpectation β (condRGVariance β (f3 q))) ≤
          3 * ((3991680 * (N : ℝ) * stage1CancelRate N) / β) := by
      have h1 := Finset.sum_le_sum (s := (Finset.univ : Finset ι3)) fun q _ =>
        (singlePlaquette_condRGVariance_sandwich_m44 hN hM2 hβ hlogLs
          (zeroSliceSpatialPlanePlaquette x q)).2
      rw [Finset.sum_const, Finset.card_univ, hcard3, nsmul_eq_mul] at h1
      simpa using h1
    have hup :
        effectiveRGExpectation (N := N) β
            (condRGVariance β (zeroSliceCubicScalarPlaquette x)) ≤
          (3991680 * (N : ℝ) * stage1CancelRate N) / β := by
      push_cast at hup_sum
      linarith
    -- Lower bound:
    let q₀ : ι3 := ⟨(0, 1), by decide⟩
    rcases exists_uvChord_mem_boundaryFinset_m44 (zeroSliceSpatialPlanePlaquette x q₀) with
      ⟨e₀, he₀_mem, he₀_uv⟩
    have hglauber := (effectiveRGExpectation_condRGVariance_eq_pastLinkGibbsFluctSum_m44
      [e₀] (fun e he => by simp at he; subst he; exact he₀_uv)
      β (continuous_zeroSliceCubicScalarPlaquette x) hcub_ax).2
    have hfluct1 :
        pastLinkGibbsFluctSum N L [e₀] β (zeroSliceCubicScalarPlaquette x) =
          wilsonExpectation N L β
            (fun U =>
              (zeroSliceCubicScalarPlaquette x U -
                linkGibbsUpdate e₀ β (zeroSliceCubicScalarPlaquette x) U) ^ 2) := by
      simp [pastLinkGibbsFluctSum]
    have hds := linkGibbsUpdate_fluct_indexedPlaquette_ge_inv_beta_sq
      hN hL2 hβ_pos e₀ (fun q : ι3 => zeroSliceSpatialPlanePlaquette x q)
      (fun _ : ι3 => (1 / 3 : ℝ)) 0
    dsimp only at hds
    have hds_fn :
        (fun U : GaugeConfig N L =>
          (∑ q : ι3, (1 / 3 : ℝ) *
            (((plaquetteHolonomy U (zeroSliceSpatialPlanePlaquette x q)).1.trace.re) /
              (N : ℝ))) + 0) =
        zeroSliceCubicScalarPlaquette x := by
      funext U
      rw [add_zero, ← Finset.mul_sum, hcub_eq]
    have hrhs_eq :
        (fun U : GaugeConfig N L =>
          ((∑ q : ι3, (1 / 3 : ℝ) *
              (((plaquetteHolonomy U (zeroSliceSpatialPlanePlaquette x q)).1.trace.re) /
                (N : ℝ))) + 0 -
            linkGibbsUpdate e₀ β
              (fun W =>
                (∑ q : ι3, (1 / 3 : ℝ) *
                  (((plaquetteHolonomy W (zeroSliceSpatialPlanePlaquette x q)).1.trace.re) /
                    (N : ℝ))) + 0) U) ^ 2) =
        fun U =>
          (zeroSliceCubicScalarPlaquette x U -
            linkGibbsUpdate e₀ β (zeroSliceCubicScalarPlaquette x) U) ^ 2 := by
      funext U; have hu := congrFun hds_fn U; rw [hu, hds_fn]
    rw [hrhs_eq] at hds
    have hfilt_ge :
        (1 / 6 : ℝ) ≤
          ∑ q ∈ (Finset.univ : Finset ι3).filter
              (fun q => e₀ ∈ boundaryFinset (zeroSliceSpatialPlanePlaquette x q)),
            (1 / 3 : ℝ) * wilsonExpectation N L β
              (fun U =>
                ((plaquetteHolonomy U (zeroSliceSpatialPlanePlaquette x q)).1.trace.re) /
                  (N : ℝ)) := by
      have hq₀_in :
          q₀ ∈ (Finset.univ : Finset ι3).filter
            (fun q => e₀ ∈ boundaryFinset (zeroSliceSpatialPlanePlaquette x q)) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ q₀, he₀_mem⟩
      have hsingle := Finset.single_le_sum
        (f := fun q : ι3 => (1 / 3 : ℝ) * wilsonExpectation N L β
          (fun U =>
            ((plaquetteHolonomy U (zeroSliceSpatialPlanePlaquette x q)).1.trace.re) / (N : ℝ)))
        (fun q _ => mul_nonneg (by norm_num)
          (le_trans (by norm_num) (hhalf (zeroSliceSpatialPlanePlaquette x q))))
        hq₀_in
      have hq₀_ge : (1 / 6 : ℝ) ≤ (1 / 3 : ℝ) * wilsonExpectation N L β
          (fun U =>
            ((plaquetteHolonomy U (zeroSliceSpatialPlanePlaquette x q₀)).1.trace.re) / (N : ℝ)) := by
        linarith [hhalf (zeroSliceSpatialPlanePlaquette x q₀)]
      exact le_trans hq₀_ge hsingle
    have hsq :
        (1 / 36 : ℝ) ≤
          (∑ q ∈ (Finset.univ : Finset ι3).filter
              (fun q => e₀ ∈ boundaryFinset (zeroSliceSpatialPlanePlaquette x q)),
            (1 / 3 : ℝ) * wilsonExpectation N L β
              (fun U =>
                ((plaquetteHolonomy U (zeroSliceSpatialPlanePlaquette x q)).1.trace.re) /
                  (N : ℝ))) ^ 2 := by
      have : (1 / 36 : ℝ) = (1 / 6 : ℝ) ^ 2 := by norm_num
      rw [this]
      exact pow_le_pow_left₀ (by norm_num) hfilt_ge 2
    have hlow0 :
        ((N : ℝ) ^ 2 - 1) / (10368 * (N : ℝ) ^ 2 * β ^ 2) ≤
          wilsonExpectation N L β
            (fun U =>
              (zeroSliceCubicScalarPlaquette x U -
                linkGibbsUpdate e₀ β (zeroSliceCubicScalarPlaquette x) U) ^ 2) := by
      refine le_trans ?_ hds
      calc ((N : ℝ) ^ 2 - 1) / (10368 * (N : ℝ) ^ 2 * β ^ 2)
          = (((N : ℝ) ^ 2 - 1) * (1 / 36 : ℝ)) / (288 * (N : ℝ) ^ 2 * β ^ 2) := by ring
        _ ≤ _ := div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left hsq (le_of_lt hN21_pos)) (by positivity)
    rw [← hfluct1] at hlow0
    exact ⟨le_trans hlow0 hglauber, hup⟩
  · -- `zeroSliceOctahedralScalarPlaquette x`:
    let f12 : CloverIdx → GaugeConfig N L → ℝ := fun c U =>
      (plaquetteHolonomy U (zeroSliceCloverPlaquette x c)).1.trace.re / (N : ℝ)
    have hf12_cont : ∀ c : CloverIdx, Continuous (f12 c) := fun c =>
      (Complex.continuous_re.comp
        ((continuous_plaquetteHolonomy _).subtype_val.matrix_trace)).div_const _
    have hcard12 : Fintype.card CloverIdx = 12 := by decide
    have hoct_eq : zeroSliceOctahedralScalarPlaquette (N := N) x =
        fun U => (1 / 12 : ℝ) * ∑ c : CloverIdx, f12 c U := by
      funext U
      unfold zeroSliceOctahedralScalarPlaquette
      dsimp only [f12]
      rw [← Finset.sum_div]
      ring
    have hoct_ax : ∀ U : GaugeConfig N L,
        zeroSliceOctahedralScalarPlaquette x (blockAxialGaugeFix U) =
          zeroSliceOctahedralScalarPlaquette x U :=
      fun U => zeroSliceOctahedralScalarPlaquette_gaugeTransform x (blockCornerHolonomy U) U
    -- Upper bound:
    have hup_sum := effectiveRGExpectation_condRGVariance_const_mul_sum_le_m44
      β (1 / 12 : ℝ) f12 hf12_cont
    rw [← hoct_eq, hcard12] at hup_sum
    have hsum_le :
        (∑ c : CloverIdx, effectiveRGExpectation β (condRGVariance β (f12 c))) ≤
          12 * ((3991680 * (N : ℝ) * stage1CancelRate N) / β) := by
      have h1 := Finset.sum_le_sum (s := (Finset.univ : Finset CloverIdx)) fun c _ =>
        (singlePlaquette_condRGVariance_sandwich_m44 hN hM2 hβ hlogLs
          (zeroSliceCloverPlaquette x c)).2
      rw [Finset.sum_const, Finset.card_univ, hcard12, nsmul_eq_mul] at h1
      simpa using h1
    have hup :
        effectiveRGExpectation (N := N) β
            (condRGVariance β (zeroSliceOctahedralScalarPlaquette x)) ≤
          (3991680 * (N : ℝ) * stage1CancelRate N) / β := by
      push_cast at hup_sum
      linarith
    -- Lower bound:
    let c₀ : CloverIdx := (⟨(0, 1), by decide⟩, (false, false))
    rcases exists_uvChord_mem_boundaryFinset_m44 (zeroSliceCloverPlaquette x c₀) with
      ⟨e₀, he₀_mem, he₀_uv⟩
    have hglauber := (effectiveRGExpectation_condRGVariance_eq_pastLinkGibbsFluctSum_m44
      [e₀] (fun e he => by simp at he; subst he; exact he₀_uv)
      β (continuous_zeroSliceOctahedralScalarPlaquette x) hoct_ax).2
    have hfluct1 :
        pastLinkGibbsFluctSum N L [e₀] β (zeroSliceOctahedralScalarPlaquette x) =
          wilsonExpectation N L β
            (fun U =>
              (zeroSliceOctahedralScalarPlaquette x U -
                linkGibbsUpdate e₀ β (zeroSliceOctahedralScalarPlaquette x) U) ^ 2) := by
      simp [pastLinkGibbsFluctSum]
    have hds := linkGibbsUpdate_fluct_indexedPlaquette_ge_inv_beta_sq
      hN hL2 hβ_pos e₀ (fun c : CloverIdx => zeroSliceCloverPlaquette x c)
      (fun _ : CloverIdx => (1 / 12 : ℝ)) 0
    dsimp only at hds
    have hds_fn :
        (fun U : GaugeConfig N L =>
          (∑ c : CloverIdx, (1 / 12 : ℝ) *
            (((plaquetteHolonomy U (zeroSliceCloverPlaquette x c)).1.trace.re) /
              (N : ℝ))) + 0) =
        zeroSliceOctahedralScalarPlaquette x := by
      funext U
      rw [add_zero, ← Finset.mul_sum, hoct_eq]
    have hrhs_eq :
        (fun U : GaugeConfig N L =>
          ((∑ c : CloverIdx, (1 / 12 : ℝ) *
              (((plaquetteHolonomy U (zeroSliceCloverPlaquette x c)).1.trace.re) /
                (N : ℝ))) + 0 -
            linkGibbsUpdate e₀ β
              (fun W =>
                (∑ c : CloverIdx, (1 / 12 : ℝ) *
                  (((plaquetteHolonomy W (zeroSliceCloverPlaquette x c)).1.trace.re) /
                    (N : ℝ))) + 0) U) ^ 2) =
        fun U =>
          (zeroSliceOctahedralScalarPlaquette x U -
            linkGibbsUpdate e₀ β (zeroSliceOctahedralScalarPlaquette x) U) ^ 2 := by
      funext U; have hu := congrFun hds_fn U; rw [hu, hds_fn]
    rw [hrhs_eq] at hds
    have hfilt_ge :
        (1 / 24 : ℝ) ≤
          ∑ c ∈ (Finset.univ : Finset CloverIdx).filter
              (fun c => e₀ ∈ boundaryFinset (zeroSliceCloverPlaquette x c)),
            (1 / 12 : ℝ) * wilsonExpectation N L β
              (fun U =>
                ((plaquetteHolonomy U (zeroSliceCloverPlaquette x c)).1.trace.re) /
                  (N : ℝ)) := by
      have hc₀_in :
          c₀ ∈ (Finset.univ : Finset CloverIdx).filter
            (fun c => e₀ ∈ boundaryFinset (zeroSliceCloverPlaquette x c)) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ c₀, he₀_mem⟩
      have hsingle := Finset.single_le_sum
        (f := fun c : CloverIdx => (1 / 12 : ℝ) * wilsonExpectation N L β
          (fun U =>
            ((plaquetteHolonomy U (zeroSliceCloverPlaquette x c)).1.trace.re) / (N : ℝ)))
        (fun c _ => mul_nonneg (by norm_num)
          (le_trans (by norm_num) (hhalf (zeroSliceCloverPlaquette x c))))
        hc₀_in
      have hc₀_ge : (1 / 24 : ℝ) ≤ (1 / 12 : ℝ) * wilsonExpectation N L β
          (fun U =>
            ((plaquetteHolonomy U (zeroSliceCloverPlaquette x c₀)).1.trace.re) / (N : ℝ)) := by
        linarith [hhalf (zeroSliceCloverPlaquette x c₀)]
      exact le_trans hc₀_ge hsingle
    have hsq :
        (1 / 576 : ℝ) ≤
          (∑ c ∈ (Finset.univ : Finset CloverIdx).filter
              (fun c => e₀ ∈ boundaryFinset (zeroSliceCloverPlaquette x c)),
            (1 / 12 : ℝ) * wilsonExpectation N L β
              (fun U =>
                ((plaquetteHolonomy U (zeroSliceCloverPlaquette x c)).1.trace.re) /
                  (N : ℝ))) ^ 2 := by
      have : (1 / 576 : ℝ) = (1 / 24 : ℝ) ^ 2 := by norm_num
      rw [this]
      exact pow_le_pow_left₀ (by norm_num) hfilt_ge 2
    have hlow0 :
        ((N : ℝ) ^ 2 - 1) / (165888 * (N : ℝ) ^ 2 * β ^ 2) ≤
          wilsonExpectation N L β
            (fun U =>
              (zeroSliceOctahedralScalarPlaquette x U -
                linkGibbsUpdate e₀ β (zeroSliceOctahedralScalarPlaquette x) U) ^ 2) := by
      refine le_trans ?_ hds
      calc ((N : ℝ) ^ 2 - 1) / (165888 * (N : ℝ) ^ 2 * β ^ 2)
          = (((N : ℝ) ^ 2 - 1) * (1 / 576 : ℝ)) / (288 * (N : ℝ) ^ 2 * β ^ 2) := by ring
        _ ≤ _ := div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left hsq (le_of_lt hN21_pos)) (by positivity)
    rw [← hfluct1] at hlow0
    exact ⟨le_trans hlow0 hglauber, hup⟩

private abbrev SpatialPlaneIdx_m44 (L : Fin 4 → ℕ) : Type :=
  (ZMod (L 1) × ZMod (L 2) × ZMod (L 3)) × { q : Fin 3 × Fin 3 // q.1 < q.2 }

private def zmSpatialPlaq_m44 {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (yq : SpatialPlaneIdx_m44 L) : Plaquette4D L :=
  zeroSliceSpatialPlanePlaquette (embedZeroSliceSite yq.1) yq.2

private abbrev ZMUVAnchorIdx_m44 (M : Fin 4 → ℕ) : Type :=
  Fin (M 1) × ZMod (2 * M 2) × Fin (M 3)

private def zmUVAnchorLink_m44 {M : Fin 4 → ℕ} [∀ α, NeZero (M α)]
    (a : ZMUVAnchorIdx_m44 M) : Link4D (fun α => 2 * M α) :=
  (embedZeroSliceSite (L := fun α => 2 * M α)
    (((2 * a.1.1 : ℕ) : ZMod (2 * M 1)), a.2.1,
      ((2 * a.2.2.1 + 1 : ℕ) : ZMod (2 * M 3))), (2 : Fin 4))

private theorem isUVChordLink_zmUVAnchorLink_m44
    {M : Fin 4 → ℕ} [∀ α, NeZero (M α)] (a : ZMUVAnchorIdx_m44 M) :
    isUVChordLink (zmUVAnchorLink_m44 a) = true := by
  have ha3_lt : 2 * a.2.2.1 + 1 < 2 * M 3 := by
    have := a.2.2.isLt; omega
  have hval3 : ((zmUVAnchorLink_m44 a).1 3).val % 2 = 1 := by
    have h3 : (zmUVAnchorLink_m44 a).1 3 = ((2 * a.2.2.1 + 1 : ℕ) : ZMod (2 * M 3)) := rfl
    rw [h3, ZMod.val_natCast_of_lt ha3_lt]
    omega
  have hnt : isBlockTreeLink (zmUVAnchorLink_m44 a) = false := by
    rw [Bool.eq_false_iff]
    intro ht
    have h0 := ((isBlockTreeLink_iff_m44 _).mp ht).2 3 (by decide : (2 : Fin 4) < 3)
    omega
  have hnb : isCoarseBackboneLink (zmUVAnchorLink_m44 a) = false := by
    rw [Bool.eq_false_iff]
    intro hb
    have h0 := ((isCoarseBackboneLink_iff_m44 _).mp hb).2 3 (by decide : (3 : Fin 4) ≠ 2)
    omega
  unfold isUVChordLink
  rw [hnt, hnb]
  rfl

private theorem update_zero_embedZeroSliceSite_m44 {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (y : ZMod (L 1) × ZMod (L 2) × ZMod (L 3)) :
    Function.update (embedZeroSliceSite y) 0 0 = embedZeroSliceSite y := by
  ext α; fin_cases α <;> simp [embedZeroSliceSite]

private theorem zmUVAnchorLink_plaquetteDisjoint_m44
    {M : Fin 4 → ℕ} [∀ α, NeZero (M α)]
    {a b : ZMUVAnchorIdx_m44 M} (hab : a ≠ b) :
    zmUVAnchorLink_m44 a ≠ zmUVAnchorLink_m44 b ∧
      sharedIncidentPlaquettes (zmUVAnchorLink_m44 a) (zmUVAnchorLink_m44 b) = ∅ := by
  let L := fun α => 2 * M α
  have heven_inj : ∀ {m : ℕ} [NeZero m] {i j : ℕ} (hi : i < m) (hj : j < m),
      ((2 * i : ℕ) : ZMod (2 * m)) = ((2 * j : ℕ) : ZMod (2 * m)) → i = j := by
    intro m _ i j hi hj heq
    have hv := congrArg ZMod.val heq
    rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at hv
    omega
  have heven_ne_add_one : ∀ {m : ℕ} [NeZero m] {i j : ℕ} (hi : i < m) (hj : j < m),
      ((2 * i : ℕ) : ZMod (2 * m)) ≠ ((2 * j : ℕ) : ZMod (2 * m)) + 1 := by
    intro m _ i j hi hj heq
    have hrw : (((2 * j : ℕ) : ZMod (2 * m)) + 1) = ((2 * j + 1 : ℕ) : ZMod (2 * m)) := by
      push_cast; rfl
    rw [hrw] at heq
    have hv := congrArg ZMod.val heq
    rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at hv
    omega
  have hodd_inj : ∀ {m : ℕ} [NeZero m] {i j : ℕ} (hi : i < m) (hj : j < m),
      ((2 * i + 1 : ℕ) : ZMod (2 * m)) = ((2 * j + 1 : ℕ) : ZMod (2 * m)) → i = j := by
    intro m _ i j hi hj heq
    have hv := congrArg ZMod.val heq
    rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at hv
    omega
  have hodd_ne_add_one : ∀ {m : ℕ} [NeZero m] {i j : ℕ} (hi : i < m) (hj : j < m),
      ((2 * i + 1 : ℕ) : ZMod (2 * m)) ≠ ((2 * j + 1 : ℕ) : ZMod (2 * m)) + 1 := by
    intro m _ i j hi hj heq
    have hv := congrArg (fun z : ZMod (2 * m) => z.val % 2) heq
    change (((2 * i + 1 : ℕ) : ZMod (2 * m)).val % 2) =
      ((((2 * j + 1 : ℕ) : ZMod (2 * m)) + 1).val % 2) at hv
    rw [ZMod.val_natCast_of_lt (by omega : 2 * i + 1 < 2 * m)] at hv
    have hrhs_ev : ((((2 * j + 1 : ℕ) : ZMod (2 * m)) + 1).val) % 2 = 0 := by
      by_cases hlt : 2 * j + 2 < 2 * m
      · have hrw : (((2 * j + 1 : ℕ) : ZMod (2 * m)) + 1) = ((2 * j + 2 : ℕ) : ZMod (2 * m)) := by
          push_cast; ring
        rw [hrw, ZMod.val_natCast_of_lt hlt]; omega
      · have hmeq : 2 * j + 2 = 2 * m := by omega
        have hrw : (((2 * j + 1 : ℕ) : ZMod (2 * m)) + 1) = ((2 * m : ℕ) : ZMod (2 * m)) := by
          rw [← hmeq]; push_cast; ring
        rw [hrw, ZMod.natCast_self, ZMod.val_zero]
    omega
  have hcoord : ∀ {p : Plaquette4D L} {c : ZMUVAnchorIdx_m44 M},
      zmUVAnchorLink_m44 c ∈ boundaryFinset p →
      c.2.1 = p.1.1 2 ∧
        ((p.1.2.1 = 2 ∧ p.1.2.2 = 3 ∧
            ((2 * c.1.1 : ℕ) : ZMod (2 * M 1)) = p.1.1 1 ∧
            (((2 * c.2.2.1 + 1 : ℕ) : ZMod (2 * M 3)) = p.1.1 3 ∨
              ((2 * c.2.2.1 + 1 : ℕ) : ZMod (2 * M 3)) = p.1.1 3 + 1)) ∨
         (p.1.2.1 = 0 ∧ p.1.2.2 = 2 ∧
            ((2 * c.1.1 : ℕ) : ZMod (2 * M 1)) = p.1.1 1 ∧
            ((2 * c.2.2.1 + 1 : ℕ) : ZMod (2 * M 3)) = p.1.1 3) ∨
         (p.1.2.1 = 1 ∧ p.1.2.2 = 2 ∧
            ((2 * c.2.2.1 + 1 : ℕ) : ZMod (2 * M 3)) = p.1.1 3 ∧
            (((2 * c.1.1 : ℕ) : ZMod (2 * M 1)) = p.1.1 1 ∨
              ((2 * c.1.1 : ℕ) : ZMod (2 * M 1)) = p.1.1 1 + 1))) := by
    intro ⟨⟨x, μ, ν⟩, hlt⟩ c hmem
    have hlt_val : μ.val < ν.val := hlt
    rcases Finset.mem_image.mp hmem with ⟨idx, _, hidx⟩
    have hdir := congrArg Prod.snd hidx
    have hsite := congrArg Prod.fst hidx
    fin_cases idx
    · dsimp only [plaquetteBoundaryLinks, zmUVAnchorLink_m44] at hdir hsite
      subst hdir
      have hν3 : ν = 3 := Fin.ext (by have := ν.isLt; change 2 < ν.val at hlt_val; omega)
      subst hν3
      have h1 := congrFun hsite 1; have h2 := congrFun hsite 2; have h3 := congrFun hsite 3
      simp only [embedZeroSliceSite] at h1 h2 h3
      exact ⟨h2.symm, Or.inl ⟨rfl, rfl, h1.symm, Or.inl h3.symm⟩⟩
    · dsimp only [plaquetteBoundaryLinks, zmUVAnchorLink_m44] at hdir hsite
      subst hdir
      have h1 := congrFun hsite 1; have h2 := congrFun hsite 2; have h3 := congrFun hsite 3
      change μ.val < 2 at hlt_val
      have hμ01 : μ = 0 ∨ μ = 1 := by
        by_cases h0 : μ.val = 0
        · left; exact Fin.ext h0
        · right; exact Fin.ext (by omega)
      rcases hμ01 with rfl | rfl
      · simp only [shiftSite, embedZeroSliceSite,
          Function.update_of_ne (by decide : (1 : Fin 4) ≠ 0),
          Function.update_of_ne (by decide : (2 : Fin 4) ≠ 0),
          Function.update_of_ne (by decide : (3 : Fin 4) ≠ 0)] at h1 h2 h3
        exact ⟨h2.symm, Or.inr (Or.inl ⟨rfl, rfl, h1.symm, h3.symm⟩)⟩
      · simp only [shiftSite, embedZeroSliceSite, Function.update_self,
          Function.update_of_ne (by decide : (2 : Fin 4) ≠ 1),
          Function.update_of_ne (by decide : (3 : Fin 4) ≠ 1)] at h1 h2 h3
        exact ⟨h2.symm, Or.inr (Or.inr ⟨rfl, rfl, h3.symm, Or.inr h1.symm⟩)⟩
    · dsimp only [plaquetteBoundaryLinks, zmUVAnchorLink_m44] at hdir hsite
      subst hdir
      have hν3 : ν = 3 := Fin.ext (by have := ν.isLt; change 2 < ν.val at hlt_val; omega)
      subst hν3
      have h1 := congrFun hsite 1; have h2 := congrFun hsite 2; have h3 := congrFun hsite 3
      simp only [shiftSite, embedZeroSliceSite, Function.update_self,
        Function.update_of_ne (by decide : (1 : Fin 4) ≠ 3),
        Function.update_of_ne (by decide : (2 : Fin 4) ≠ 3)] at h1 h2 h3
      exact ⟨h2.symm, Or.inl ⟨rfl, rfl, h1.symm, Or.inr h3.symm⟩⟩
    · dsimp only [plaquetteBoundaryLinks, zmUVAnchorLink_m44] at hdir hsite
      subst hdir
      have h1 := congrFun hsite 1; have h2 := congrFun hsite 2; have h3 := congrFun hsite 3
      change μ.val < 2 at hlt_val
      have hμ01 : μ = 0 ∨ μ = 1 := by
        by_cases h0 : μ.val = 0
        · left; exact Fin.ext h0
        · right; exact Fin.ext (by omega)
      rcases hμ01 with rfl | rfl
      · simp only [embedZeroSliceSite] at h1 h2 h3
        exact ⟨h2.symm, Or.inr (Or.inl ⟨rfl, rfl, h1.symm, h3.symm⟩)⟩
      · simp only [embedZeroSliceSite] at h1 h2 h3
        exact ⟨h2.symm, Or.inr (Or.inr ⟨rfl, rfl, h3.symm, Or.inl h1.symm⟩)⟩
  refine ⟨?_, ?_⟩
  · intro heq
    apply hab
    have hs := congrArg Prod.fst heq
    have h1 := congrFun hs 1; have h2 := congrFun hs 2; have h3 := congrFun hs 3
    simp only [zmUVAnchorLink_m44, embedZeroSliceSite] at h1 h2 h3
    ext
    · exact heven_inj a.1.isLt b.1.isLt h1
    · exact h2
    · exact hodd_inj a.2.2.isLt b.2.2.isLt h3
  · rw [Finset.eq_empty_iff_forall_notMem]
    intro p hp
    unfold sharedIncidentPlaquettes incidentPlaquettes at hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
    rcases hcoord hp.1 with ⟨ha2, ha_cases⟩
    rcases hcoord hp.2 with ⟨hb2, hb_cases⟩
    apply hab
    have h2_eq : a.2.1 = b.2.1 := ha2.trans hb2.symm
    rcases ha_cases with ⟨hp1, _, ha1, ha3⟩ | ⟨hp1, _, ha1, ha3⟩ | ⟨hp1, _, ha3, ha1⟩
    · rcases hb_cases with ⟨_, _, hb1, hb3⟩ | ⟨hq1, _, _, _⟩ | ⟨hq1, _, _, _⟩
      · have h1_eq : a.1 = b.1 := Fin.ext (heven_inj a.1.isLt b.1.isLt (ha1.trans hb1.symm))
        have h3_eq : a.2.2 = b.2.2 := by
          rcases ha3 with ha3 | ha3 <;> rcases hb3 with hb3 | hb3
          · exact Fin.ext (hodd_inj a.2.2.isLt b.2.2.isLt (ha3.trans hb3.symm))
          · exact False.elim (hodd_ne_add_one b.2.2.isLt a.2.2.isLt (hb3.trans (by rw [ha3])))
          · exact False.elim (hodd_ne_add_one a.2.2.isLt b.2.2.isLt (ha3.trans (by rw [hb3])))
          · exact Fin.ext (hodd_inj a.2.2.isLt b.2.2.isLt (ha3.trans hb3.symm))
        ext <;> [exact congrArg Fin.val h1_eq; exact h2_eq; exact congrArg Fin.val h3_eq]
      · exact False.elim (by rw [hp1] at hq1; exact absurd hq1 (by decide))
      · exact False.elim (by rw [hp1] at hq1; exact absurd hq1 (by decide))
    · rcases hb_cases with ⟨hq1, _, _, _⟩ | ⟨_, _, hb1, hb3⟩ | ⟨hq1, _, _, _⟩
      · exact False.elim (by rw [hp1] at hq1; exact absurd hq1 (by decide))
      · have h1_eq := heven_inj a.1.isLt b.1.isLt (ha1.trans hb1.symm)
        have h3_eq := hodd_inj a.2.2.isLt b.2.2.isLt (ha3.trans hb3.symm)
        ext <;> [exact h1_eq; exact h2_eq; exact h3_eq]
      · exact False.elim (by rw [hp1] at hq1; exact absurd hq1 (by decide))
    · rcases hb_cases with ⟨hq1, _, _, _⟩ | ⟨hq1, _, _, _⟩ | ⟨_, _, hb3, hb1⟩
      · exact False.elim (by rw [hp1] at hq1; exact absurd hq1 (by decide))
      · exact False.elim (by rw [hp1] at hq1; exact absurd hq1 (by decide))
      · have h3_eq : a.2.2 = b.2.2 :=
          Fin.ext (hodd_inj a.2.2.isLt b.2.2.isLt (ha3.trans hb3.symm))
        have h1_eq : a.1 = b.1 := by
          rcases ha1 with ha1 | ha1 <;> rcases hb1 with hb1 | hb1
          · exact Fin.ext (heven_inj a.1.isLt b.1.isLt (ha1.trans hb1.symm))
          · exact False.elim (heven_ne_add_one b.1.isLt a.1.isLt (hb1.trans (by rw [ha1])))
          · exact False.elim (heven_ne_add_one a.1.isLt b.1.isLt (ha1.trans (by rw [hb1])))
          · exact Fin.ext (heven_inj a.1.isLt b.1.isLt (ha1.trans hb1.symm))
        ext <;> [exact congrArg Fin.val h1_eq; exact h2_eq; exact congrArg Fin.val h3_eq]

private theorem zeroMomentumOctahedralClover_condRGVariance_sandwich_m44
    {N : ℕ} {M : Fin 4 → ℕ} [∀ α, NeZero (M α)] {β : ℝ}
    (hN : 2 ≤ N) (hM2 : ∀ α : Fin 4, 2 ≤ M α)
    (hβ : constructiveWeakCouplingThreshold N ≤ β)
    (hlogLs : ∀ i : Fin 3, Real.log β ≤ ((2 * M i.succ : ℕ) : ℝ)) :
    let O_zm := sliceZeroMomentumOctahedralClover (N := N) (0 : ZMod ((fun α => 2 * M α) 0))
    ((N : ℝ) ^ 2 - 1) / (2592 * (N : ℝ) ^ 2 * β ^ 2) ≤
      effectiveRGExpectation β (condRGVariance β O_zm) ∧
    effectiveRGExpectation β (condRGVariance β O_zm) ≤
      (((2 * M 1 * (2 * M 2) * (2 * M 3) : ℕ) : ℝ) *
        3991680 * (N : ℝ) * stage1CancelRate N) / β := by
  let L := fun α => 2 * M α
  let O_zm := sliceZeroMomentumOctahedralClover (N := N) (0 : ZMod (L 0))
  have hβ2 : 2 ≤ β := le_trans (le_max_left _ _) hβ
  have hβ_rate : 2 * stage1CancelRate N ≤ β := le_trans (le_max_right _ _) hβ
  have hβ1 : 1 ≤ β := by linarith
  have hβ_pos : 0 < β := by linarith
  have hL2 : ∀ α : Fin 4, 2 ≤ L α := fun α => by
    dsimp only [L]; have := hM2 α; omega
  have heven : ∀ α : Fin 4, L α = 2 * M α := fun _ => rfl
  have hNr_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hN21_pos : (0 : ℝ) < (N : ℝ) ^ 2 - 1 := by
    have : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    nlinarith
  let V3_nat : ℕ := L 1 * L 2 * L 3
  have hV3_pos : (0 : ℝ) < (V3_nat : ℝ) := by
    dsimp only [V3_nat]
    exact Nat.cast_pos.mpr
      (Nat.mul_pos (Nat.mul_pos (NeZero.pos (L 1)) (NeZero.pos (L 2))) (NeZero.pos (L 3)))
  have hsqrt_pos : 0 < Real.sqrt (V3_nat : ℝ) := Real.sqrt_pos.mpr hV3_pos
  have hzm_cubic_id :=
    dyadicEffectiveRGTower_degreeOfFreedom_cascade_and_zeroMomentum_glueball_positivity.2.2.1
      (N := N) (L := L)
  have hO_zm_eq :
      O_zm = fun U : GaugeConfig N L =>
        (1 / Real.sqrt (V3_nat : ℝ)) *
          ∑ y : ZMod (L 1) × ZMod (L 2) × ZMod (L 3),
            zeroSliceCubicScalarPlaquette (embedZeroSliceSite y) U := by
    funext U; exact hzm_cubic_id U
  have hO_zm_cont : Continuous O_zm := by
    rw [hO_zm_eq]
    exact continuous_const.mul
      (continuous_finsetSum _ fun y _ =>
        continuous_zeroSliceCubicScalarPlaquette (embedZeroSliceSite y))
  have hO_zm_ax : ∀ U : GaugeConfig N L, O_zm (blockAxialGaugeFix U) = O_zm U := by
    intro U
    rw [hO_zm_eq]
    dsimp only
    apply congrArg ((1 / Real.sqrt (V3_nat : ℝ)) * ·)
    refine Finset.sum_congr rfl fun y _ => ?_
    exact zeroSliceCubicScalarPlaquette_gaugeTransform
      (embedZeroSliceSite y) (blockCornerHolonomy U) U
  -- Upper bound via convexity across `V3_nat` spatial sites:
  have hup_sum := effectiveRGExpectation_condRGVariance_const_mul_sum_le_m44
    (N := N) (M := M) β (1 / Real.sqrt (V3_nat : ℝ))
    (fun y : ZMod (L 1) × ZMod (L 2) × ZMod (L 3) =>
      zeroSliceCubicScalarPlaquette (N := N) (embedZeroSliceSite y))
    (fun y => continuous_zeroSliceCubicScalarPlaquette (N := N) (embedZeroSliceSite y))
  rw [← hO_zm_eq] at hup_sum
  have hcard_V3 : Fintype.card (ZMod (L 1) × ZMod (L 2) × ZMod (L 3)) = V3_nat := by
    dsimp only [V3_nat]
    rw [Fintype.card_prod, Fintype.card_prod, ZMod.card, ZMod.card, ZMod.card]
    ring
  rw [hcard_V3] at hup_sum
  have hc_sq : (1 / Real.sqrt (V3_nat : ℝ)) ^ 2 * (V3_nat : ℝ) = 1 := by
    rw [div_pow, one_pow, Real.sq_sqrt (le_of_lt hV3_pos), div_mul_cancel₀ _ (ne_of_gt hV3_pos)]
  rw [hc_sq, one_mul] at hup_sum
  have hsum_cub_le :
      (∑ y : ZMod (L 1) × ZMod (L 2) × ZMod (L 3),
        effectiveRGExpectation (N := N) β
          (condRGVariance β (zeroSliceCubicScalarPlaquette (embedZeroSliceSite y)))) ≤
      (V3_nat : ℝ) * ((3991680 * (N : ℝ) * stage1CancelRate N) / β) := by
    have h1 := Finset.sum_le_sum
      (s := (Finset.univ : Finset (ZMod (L 1) × ZMod (L 2) × ZMod (L 3))))
      fun y _ =>
        (cubic_and_octahedral_condRGVariance_sandwiches_m44 hN hM2 hβ hlogLs
          (embedZeroSliceSite y)).1.2
    rwa [Finset.sum_const, Finset.card_univ, hcard_V3, nsmul_eq_mul] at h1
  have hup :
      effectiveRGExpectation β (condRGVariance β O_zm) ≤
        (((2 * M 1 * (2 * M 2) * (2 * M 3) : ℕ) : ℝ) *
          3991680 * (N : ℝ) * stage1CancelRate N) / β := by
    have h1 := le_trans hup_sum hsum_cub_le
    dsimp only [V3_nat, L] at h1
    refine le_trans h1 (le_of_eq ?_)
    ring
  -- 4D-Volume-Uniform (`M`-independent!) `Ω_N(β⁻²)` lower bound via `r = M_1 (2 M_2) M_3`
  -- pairwise plaquette-disjoint UV chord links:
  let w₀ : ℝ := 1 / (3 * Real.sqrt (V3_nat : ℝ))
  have hw₀_pos : 0 < w₀ := by dsimp only [w₀]; positivity
  let eqA : ZMUVAnchorIdx_m44 M ≃ Fin (Fintype.card (ZMUVAnchorIdx_m44 M)) :=
    Fintype.equivFin (ZMUVAnchorIdx_m44 M)
  let r : ℕ := Fintype.card (ZMUVAnchorIdx_m44 M)
  have hr_card : r = M 1 * (2 * M 2) * M 3 := by
    dsimp only [r, ZMUVAnchorIdx_m44]
    rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, ZMod.card, Fintype.card_fin]
    ring
  have hV3_eq : V3_nat = 4 * r := by
    dsimp only [V3_nat, L]
    rw [hr_card]
    ring
  let links : Fin r → Link4D L := fun i => zmUVAnchorLink_m44 (eqA.symm i)
  have hlinks_uv : ∀ e ∈ List.ofFn links, isUVChordLink e = true := by
    intro e he
    rcases List.mem_ofFn.mp he with ⟨i, rfl⟩
    exact isUVChordLink_zmUVAnchorLink_m44 (eqA.symm i)
  have hlinks_disj : ∀ i j : Fin r, i ≠ j →
      links i ≠ links j ∧ sharedIncidentPlaquettes (links i) (links j) = ∅ := by
    intro i j hij
    exact zmUVAnchorLink_plaquetteDisjoint_m44 (fun h => hij (eqA.symm.injective h))
  let S : Fin r → Finset (SpatialPlaneIdx_m44 L) := fun i =>
    Finset.univ.filter (fun yq => links i ∈ boundaryFinset (zmSpatialPlaq_m44 yq))
  have hS_disj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin r))) S := by
    intro i _ j _ hij
    change Disjoint (S i) (S j)
    rw [Finset.disjoint_left]
    intro yq hi hj
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hi hj
    have hmem : zmSpatialPlaq_m44 yq ∈ sharedIncidentPlaquettes (links i) (links j) := by
      unfold sharedIncidentPlaquettes incidentPlaquettes
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨hi, hj⟩
    rw [(hlinks_disj i j hij).2] at hmem
    exact Finset.notMem_empty _ hmem
  let fs : Fin r → GaugeConfig N L → ℝ := fun i U =>
    ∑ yq ∈ S i, w₀ * (((plaquetteHolonomy U (zmSpatialPlaq_m44 yq)).1.trace.re) / (N : ℝ))
  let S_rest : Finset (SpatialPlaneIdx_m44 L) := Finset.univ \ (Finset.univ.biUnion S)
  let f₀ : GaugeConfig N L → ℝ := fun U =>
    ∑ yq ∈ S_rest, w₀ * (((plaquetteHolonomy U (zmSpatialPlaq_m44 yq)).1.trace.re) / (N : ℝ))
  have hO_decomp : (fun U : GaugeConfig N L => (∑ i : Fin r, fs i U) + f₀ U) = O_zm := by
    funext U
    dsimp only [fs, f₀, S_rest]
    rw [← Finset.sum_biUnion hS_disj, add_comm,
      Finset.sum_sdiff (Finset.subset_univ (Finset.univ.biUnion S)),
      hO_zm_eq]
    dsimp only
    unfold zeroSliceCubicScalarPlaquette
    dsimp only [w₀, zmSpatialPlaq_m44]
    rw [Fintype.sum_prod_type
      (α₁ := ZMod (L 1) × ZMod (L 2) × ZMod (L 3))
      (α₂ := { q : Fin 3 × Fin 3 // q.1 < q.2 })]
    simp_rw [← Finset.mul_sum, ← Finset.sum_div]
    field_simp [ne_of_gt hNr_pos, ne_of_gt hsqrt_pos]
  have hfs_cont : ∀ i : Fin r, Continuous (fs i) := fun i =>
    continuous_finsetSum _ fun yq _ =>
      continuous_const.mul
        ((Complex.continuous_re.comp
          (((continuous_plaquetteHolonomy (zmSpatialPlaq_m44 yq)).subtype_val).matrix_trace)
          ).div_const _)
  have hf₀_cont : Continuous f₀ :=
    continuous_finsetSum _ fun yq _ =>
      continuous_const.mul
        ((Complex.continuous_re.comp
          (((continuous_plaquetteHolonomy (zmSpatialPlaq_m44 yq)).subtype_val).matrix_trace)
          ).div_const _)
  have hfs_indep : ∀ i j : Fin r, i ≠ j →
      ∀ (U : GaugeConfig N L) (V : SUN N), fs i (Function.update U (links j) V) = fs i U := by
    intro i j hij U V
    dsimp only [fs]
    refine Finset.sum_congr rfl fun yq hyq => ?_
    have hnot : links j ∉ boundaryFinset (zmSpatialPlaq_m44 yq) := by
      intro hj_mem
      have hdis := hS_disj (Finset.mem_univ i) (Finset.mem_univ j) hij
      exact Finset.disjoint_left.mp hdis hyq
        (Finset.mem_filter.mpr ⟨Finset.mem_univ yq, hj_mem⟩)
    rw [plaquetteHolonomy_update_of_not_mem_boundaryFinset hnot]
  have hf₀_indep : ∀ i : Fin r,
      ∀ (U : GaugeConfig N L) (V : SUN N), f₀ (Function.update U (links i) V) = f₀ U := by
    intro i U V
    dsimp only [f₀]
    refine Finset.sum_congr rfl fun yq hyq => ?_
    have hnot : links i ∉ boundaryFinset (zmSpatialPlaq_m44 yq) := by
      intro hi_mem
      have hmem_bi : yq ∈ Finset.univ.biUnion S :=
        Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i,
          Finset.mem_filter.mpr ⟨Finset.mem_univ yq, hi_mem⟩⟩
      exact (Finset.mem_sdiff.mp hyq).2 hmem_bi
    rw [plaquetteHolonomy_update_of_not_mem_boundaryFinset hnot]
  have hfluct_sum := pastLinkGibbsFluctSum_eq_sum_of_plaquetteDisjoint
    links fs f₀ β hfs_cont hf₀_cont hlinks_disj hfs_indep hf₀_indep
  rw [hO_decomp] at hfluct_sum
  have hμ_ge_half : ∀ yq : SpatialPlaneIdx_m44 L,
      (1 / 2 : ℝ) ≤ wilsonExpectation N L β
        (fun U => (plaquetteHolonomy U (zmSpatialPlaq_m44 yq)).1.trace.re / (N : ℝ)) := by
    intro yq
    have hdef := individual_plaquetteDefect_le_inv_beta hN heven hM2 hβ1 hlogLs
      (zmSpatialPlaq_m44 yq)
    have h1 : stage1CancelRate N / β ≤ 1 / 2 := by
      rw [div_le_iff₀ hβ_pos]; linarith
    linarith
  have hS_card_ge4 : ∀ i : Fin r, 4 ≤ (S i).card := by
    intro i
    let a := eqA.symm i
    let x1 : ZMod (L 1) := ((2 * a.1.1 : ℕ) : ZMod (L 1))
    let x2 : ZMod (L 2) := a.2.1
    let x3 : ZMod (L 3) := ((2 * a.2.2.1 + 1 : ℕ) : ZMod (L 3))
    let q12 : { q : Fin 3 × Fin 3 // q.1 < q.2 } := ⟨(0, 1), by decide⟩
    let q23 : { q : Fin 3 × Fin 3 // q.1 < q.2 } := ⟨(1, 2), by decide⟩
    let u1 : SpatialPlaneIdx_m44 L := ((x1, x2, x3), q12)
    let u2 : SpatialPlaneIdx_m44 L := ((x1 - 1, x2, x3), q12)
    let u3 : SpatialPlaneIdx_m44 L := ((x1, x2, x3), q23)
    let u4 : SpatialPlaneIdx_m44 L := ((x1, x2, x3 - 1), q23)
    have hone_ne0 : ∀ {m : ℕ} [NeZero m], 2 ≤ m → (1 : ZMod m) ≠ 0 := by
      intro m _ hm h10
      have hv := congrArg ZMod.val h10
      rw [ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt hm, ZMod.val_zero] at hv
      omega
    have hu1_mem : u1 ∈ S i := by
      refine Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, Finset.mem_image.mpr ⟨3, Finset.mem_univ _, ?_⟩⟩
      dsimp only [plaquetteBoundaryLinks, zmSpatialPlaq_m44, zeroSliceSpatialPlanePlaquette,
        links, zmUVAnchorLink_m44, u1, q12, a, x1, x2, x3]
      ext1
      · exact update_zero_embedZeroSliceSite_m44 _
      · rfl
    have hu2_mem : u2 ∈ S i := by
      refine Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, Finset.mem_image.mpr ⟨1, Finset.mem_univ _, ?_⟩⟩
      dsimp only [plaquetteBoundaryLinks, zmSpatialPlaq_m44, zeroSliceSpatialPlanePlaquette,
        links, zmUVAnchorLink_m44, u2, q12, a, x1, x2, x3]
      ext1
      · rw [update_zero_embedZeroSliceSite_m44]
        ext α; fin_cases α <;> simp [shiftSite, embedZeroSliceSite]
      · rfl
    have hu3_mem : u3 ∈ S i := by
      refine Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, Finset.mem_image.mpr ⟨0, Finset.mem_univ _, ?_⟩⟩
      dsimp only [plaquetteBoundaryLinks, zmSpatialPlaq_m44, zeroSliceSpatialPlanePlaquette,
        links, zmUVAnchorLink_m44, u3, q23, a, x1, x2, x3]
      ext1
      · exact update_zero_embedZeroSliceSite_m44 _
      · rfl
    have hu4_mem : u4 ∈ S i := by
      refine Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, Finset.mem_image.mpr ⟨2, Finset.mem_univ _, ?_⟩⟩
      dsimp only [plaquetteBoundaryLinks, zmSpatialPlaq_m44, zeroSliceSpatialPlanePlaquette,
        links, zmUVAnchorLink_m44, u4, q23, a, x1, x2, x3]
      ext1
      · rw [update_zero_embedZeroSliceSite_m44]
        ext α; fin_cases α <;> simp [shiftSite, embedZeroSliceSite]
      · rfl
    have hq_ne : q12 ≠ q23 := by decide
    have hu12 : u1 ≠ u2 := fun h => by
      have hx : x1 = x1 - 1 := congrArg (fun z => z.1.1) h
      exact hone_ne0 (hL2 1) (sub_eq_self.mp hx.symm)
    have hu34 : u3 ≠ u4 := fun h => by
      have hx : x3 = x3 - 1 := congrArg (fun z => z.1.2.2) h
      exact hone_ne0 (hL2 3) (sub_eq_self.mp hx.symm)
    let Q4 : Finset (SpatialPlaneIdx_m44 L) := {u1, u2, u3, u4}
    have hQ4_sub : Q4 ⊆ S i := by
      intro u hu
      simp only [Q4, Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl | rfl | rfl
      · exact hu1_mem
      · exact hu2_mem
      · exact hu3_mem
      · exact hu4_mem
    have hQ4_card : Q4.card = 4 := by
      have hu1_not : u1 ∉ ({u2, u3, u4} : Finset (SpatialPlaneIdx_m44 L)) := by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨hu12, fun h => hq_ne (congrArg Prod.snd h),
          fun h => hq_ne (congrArg Prod.snd h)⟩
      have hu2_not : u2 ∉ ({u3, u4} : Finset (SpatialPlaneIdx_m44 L)) := by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨fun h => hq_ne (congrArg Prod.snd h),
          fun h => hq_ne (congrArg Prod.snd h)⟩
      have hu3_not : u3 ∉ ({u4} : Finset (SpatialPlaneIdx_m44 L)) := by
        simp only [Finset.mem_singleton]
        exact hu34
      dsimp only [Q4]
      rw [Finset.card_insert_of_notMem hu1_not,
        Finset.card_insert_of_notMem hu2_not,
        Finset.card_insert_of_notMem hu3_not, Finset.card_singleton]
    rw [← hQ4_card]
    exact Finset.card_le_card hQ4_sub
  have hsingle_link : ∀ i : Fin r,
      (((N : ℝ) ^ 2 - 1) / (648 * (V3_nat : ℝ) * (N : ℝ) ^ 2 * β ^ 2)) ≤
        wilsonExpectation N L β (fun U => (fs i U - linkGibbsUpdate (links i) β (fs i) U) ^ 2) := by
    intro i
    let w_i : SpatialPlaneIdx_m44 L → ℝ := fun yq => if yq ∈ S i then w₀ else 0
    have hfs_eq : (fun U : GaugeConfig N L =>
        (∑ yq : SpatialPlaneIdx_m44 L,
          w_i yq * (((plaquetteHolonomy U (zmSpatialPlaq_m44 yq)).1.trace.re) / (N : ℝ))) + 0) =
        fs i := by
      funext U
      dsimp only [w_i, fs]
      rw [add_zero]
      simp_rw [ite_mul, zero_mul]
      rw [Finset.sum_ite_mem, Finset.univ_inter]
    have hds := linkGibbsUpdate_fluct_indexedPlaquette_ge_inv_beta_sq hN hL2 hβ_pos
      (links i) zmSpatialPlaq_m44 w_i 0
    dsimp only at hds
    have hrhs_eq :
        (fun U : GaugeConfig N L =>
          ((∑ yq : SpatialPlaneIdx_m44 L,
              w_i yq * (((plaquetteHolonomy U (zmSpatialPlaq_m44 yq)).1.trace.re) / (N : ℝ))) + 0 -
            linkGibbsUpdate (links i) β
              (fun W => (∑ yq : SpatialPlaneIdx_m44 L,
                w_i yq * (((plaquetteHolonomy W (zmSpatialPlaq_m44 yq)).1.trace.re) / (N : ℝ))) + 0)
              U) ^ 2) =
        fun U => (fs i U - linkGibbsUpdate (links i) β (fs i) U) ^ 2 := by
      funext U; have hu := congrFun hfs_eq U; rw [hu, hfs_eq]
    rw [hrhs_eq] at hds
    have hsum_w :
        2 * w₀ ≤
          ∑ yq ∈ Finset.univ.filter (fun yq => links i ∈ boundaryFinset (zmSpatialPlaq_m44 yq)),
            w_i yq * wilsonExpectation N L β
              (fun U => ((plaquetteHolonomy U (zmSpatialPlaq_m44 yq)).1.trace.re) / (N : ℝ)) := by
      change 2 * w₀ ≤ ∑ yq ∈ S i, w_i yq * wilsonExpectation N L β
        (fun U => ((plaquetteHolonomy U (zmSpatialPlaq_m44 yq)).1.trace.re) / (N : ℝ))
      have hterm_ge : ∀ yq ∈ S i,
          w₀ * (1 / 2 : ℝ) ≤
            w_i yq * wilsonExpectation N L β
              (fun U => ((plaquetteHolonomy U (zmSpatialPlaq_m44 yq)).1.trace.re) / (N : ℝ)) := by
        intro yq hyq
        have hw : w_i yq = w₀ := by simp only [w_i, hyq, ↓reduceIte]
        rw [hw]
        exact mul_le_mul_of_nonneg_left (hμ_ge_half yq) (le_of_lt hw₀_pos)
      have h1 := Finset.sum_le_sum hterm_ge
      rw [Finset.sum_const, nsmul_eq_mul] at h1
      have hc4 : (4 : ℝ) ≤ ((S i).card : ℝ) := by exact_mod_cast hS_card_ge4 i
      calc 2 * w₀ = 4 * (w₀ * (1 / 2 : ℝ)) := by ring
        _ ≤ ((S i).card : ℝ) * (w₀ * (1 / 2 : ℝ)) :=
            mul_le_mul_of_nonneg_right hc4 (by positivity)
        _ ≤ _ := h1
    have hsq_w :
        4 / (9 * (V3_nat : ℝ)) ≤
          (∑ yq ∈ Finset.univ.filter (fun yq => links i ∈ boundaryFinset (zmSpatialPlaq_m44 yq)),
            w_i yq * wilsonExpectation N L β
              (fun U => ((plaquetteHolonomy U (zmSpatialPlaq_m44 yq)).1.trace.re) / (N : ℝ))) ^ 2 := by
      have hw2 : (2 * w₀) ^ 2 = 4 / (9 * (V3_nat : ℝ)) := by
        dsimp only [w₀]
        field_simp [ne_of_gt hsqrt_pos]
        rw [Real.sq_sqrt (le_of_lt hV3_pos)]
        ring
      rw [← hw2]
      exact pow_le_pow_left₀ (by positivity) hsum_w 2
    refine le_trans ?_ hds
    calc ((N : ℝ) ^ 2 - 1) / (648 * (V3_nat : ℝ) * (N : ℝ) ^ 2 * β ^ 2)
        = (((N : ℝ) ^ 2 - 1) * (4 / (9 * (V3_nat : ℝ)))) / (288 * (N : ℝ) ^ 2 * β ^ 2) := by
            field_simp [ne_of_gt hV3_pos, ne_of_gt hNr_pos, ne_of_gt hβ_pos]
            ring
      _ ≤ _ := div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left hsq_w (le_of_lt hN21_pos)) (by positivity)
  have hpast_ge :
      ((N : ℝ) ^ 2 - 1) / (2592 * (N : ℝ) ^ 2 * β ^ 2) ≤
        pastLinkGibbsFluctSum N L (List.ofFn links) β O_zm := by
    rw [hfluct_sum]
    have hsum_ge := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin r)))
      (fun i _ => hsingle_link i)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum_ge
    refine le_trans ?_ hsum_ge
    have hr_pos : (0 : ℝ) < (r : ℝ) := by
      have : (0 : ℝ) < (4 * r : ℕ) := by rw [← hV3_eq]; exact hV3_pos
      push_cast at this; linarith
    have hV3_cast : (V3_nat : ℝ) = 4 * (r : ℝ) := by exact_mod_cast hV3_eq
    rw [hV3_cast]
    exact le_of_eq (by
      field_simp [ne_of_gt hr_pos, ne_of_gt hNr_pos, ne_of_gt hβ_pos]
      ring)
  have hglauber := (effectiveRGExpectation_condRGVariance_eq_pastLinkGibbsFluctSum_m44
    (List.ofFn links) hlinks_uv β hO_zm_cont hO_zm_ax).2
  exact ⟨le_trans hpast_ge hglauber, hup⟩

/-- **Flagship Theorem 2 (Exact Multi-Link UV-Chord Glauber Orthogonal Decomposition and
Constructive `∃ β₀`-Free Two-Sided Polynomial Weak-Coupling Glueball Conditional Variance
Sandwiches `Ω_N(β⁻²) ≤ 𝔼[Var_β(F | V)] ≤ O_N(β⁻¹)`)**:
1. **Pointwise UV-Chord Invariance of `pureDecimatedGaugeConfig` & Multi-Link Glauber Orthogonal
   Decomposition of `effectiveRGExpectation β (condRGVariance β F)`**:
   - Every UV chord link `e` (`isUVChordLink e = true`) leaves `pureDecimatedGaugeConfig` strictly
     invariant under single-link `SU(N)` updates:
     `pureDecimatedGaugeConfig (Function.update U e g) = pureDecimatedGaugeConfig U`;
   - For every list `es : List (Link4D (2 • M))` of UV chord links (`∀ e ∈ es, isUVChordLink e = true`)
     and every continuous block-axial-invariant observable `F`,
     `effectiveRGExpectation β (condRGVariance β F) = pastLinkGibbsFluctSum N (2 • M) es β F + wilsonExpectation N (2 • M) β ((pastLinkGibbsSweep es β F - condRGExpectation β F ∘ pureDecimatedGaugeConfig)²)`,
     and in particular
     `pastLinkGibbsFluctSum N (2 • M) es β F ≤ effectiveRGExpectation β (condRGVariance β F)`.
2. **Universal UV-Chord Boundary Coverage & Sharp `(4 / N)` Quadratic Frobenius-Lipschitz Bound for
   `1 × 1` Plaquettes**:
   - Every `1 × 1` plaquette `p : Plaquette4D (2 • M)` (spatial or temporal) contains at least one
     boundary link `e ∈ boundaryFinset p` with `isUVChordLink e = true`;
   - For every `1 ≤ N`, `(boundaryFinset p).card = 4` and `U ↦ (plaquetteHolonomy U p).1.trace.re / N`
     satisfies `IsLinkFrobQuadLipschitz (boundaryFinset p) (4 / N)`.
3. **Constructive (`∃ β₀`-Free) Two-Sided Weak-Coupling Polynomial Conditional Variance Sandwiches
   for Local and Extensive 3D Zero-Momentum ($\mathbf{p} = \mathbf{0}$) $A_1^{++}$ Glueballs**:
   For every `2 ≤ N`, `∀ α, 2 ≤ M α`, `constructiveWeakCouplingThreshold N ≤ β`, and
   `∀ i : Fin 3, Real.log β ≤ (2 * M i.succ : ℝ)`:
   - Every `1 × 1` plaquette `p : Plaquette4D (2 • M)` satisfies
     `(N² - 1) / (1152 N² β²) ≤ effectiveRGExpectation β (condRGVariance β (fun U => (plaquetteHolonomy U p).1.trace.re / N)) ≤ (3991680 N · stage1CancelRate N) / β`;
   - Every site `x : Site4D (2 • M)` satisfies
     `(N² - 1) / (1152 N² β²) ≤ effectiveRGExpectation β (condRGVariance β (zeroSliceSpatialPlaquette x)) ≤ (3991680 N · stage1CancelRate N) / β`,
     `(N² - 1) / (10368 N² β²) ≤ effectiveRGExpectation β (condRGVariance β (zeroSliceCubicScalarPlaquette x)) ≤ (3991680 N · stage1CancelRate N) / β`,
     and
     `(N² - 1) / (165888 N² β²) ≤ effectiveRGExpectation β (condRGVariance β (zeroSliceOctahedralScalarPlaquette x)) ≤ (3991680 N · stage1CancelRate N) / β`;
   - The extensive `(L_1 L_2 L_3)^{-1/2}`-normalized 3D zero-momentum $A_1^{++}$ clover
     `O_zm := sliceZeroMomentumOctahedralClover 0` on `2 • M` obeys a **4D-volume-uniform
     (`M`-independent) `Ω_N(β⁻²)` UV conditional variance floor** alongside its finite-volume
     `O_{N, M}(β⁻¹)` ceiling:
     `(N² - 1) / (2592 N² β²) ≤ effectiveRGExpectation β (condRGVariance β O_zm) ≤ ((2 M_1 (2 M_2) (2 M_3)) * 3991680 N · stage1CancelRate N) / β`. -/
theorem condRGVariance_uvChord_glauber_coercivity_and_twoSided_glueball_sandwich
    {N : ℕ} {M : Fin 4 → ℕ} [∀ α, NeZero (M α)] :
    ((∀ {e : Link4D (fun α => 2 * M α)}, isUVChordLink e = true →
        ∀ (U : GaugeConfig N (fun α => 2 * M α)) (g : SUN N),
          pureDecimatedGaugeConfig (Function.update U e g) = pureDecimatedGaugeConfig U) ∧
      (∀ (es : List (Link4D (fun α => 2 * M α))),
        (∀ e ∈ es, isUVChordLink e = true) →
        ∀ (β : ℝ) {F : GaugeConfig N (fun α => 2 * M α) → ℝ}, Continuous F →
          (∀ U : GaugeConfig N (fun α => 2 * M α), F (blockAxialGaugeFix U) = F U) →
            effectiveRGExpectation β (condRGVariance β F) =
              pastLinkGibbsFluctSum N (fun α => 2 * M α) es β F +
                wilsonExpectation N (fun α => 2 * M α) β
                  (fun U =>
                    (pastLinkGibbsSweep es β F U -
                      condRGExpectation β F (pureDecimatedGaugeConfig U)) ^ 2) ∧
            pastLinkGibbsFluctSum N (fun α => 2 * M α) es β F ≤
              effectiveRGExpectation β (condRGVariance β F))) ∧
    ((∀ p : Plaquette4D (fun α => 2 * M α),
        (∃ e ∈ boundaryFinset p, isUVChordLink e = true) ∧
        (boundaryFinset p).card = 4) ∧
      (1 ≤ N → ∀ p : Plaquette4D (fun α => 2 * M α),
        IsLinkFrobQuadLipschitz (boundaryFinset p) (4 / (N : ℝ))
          (fun U : GaugeConfig N (fun α => 2 * M α) =>
            (plaquetteHolonomy U p).1.trace.re / (N : ℝ)))) ∧
    (2 ≤ N → (∀ α : Fin 4, 2 ≤ M α) →
      ∀ {β : ℝ}, constructiveWeakCouplingThreshold N ≤ β →
        (∀ i : Fin 3, Real.log β ≤ ((2 * M i.succ : ℕ) : ℝ)) →
          (∀ p : Plaquette4D (fun α => 2 * M α),
            ((N : ℝ) ^ 2 - 1) / (1152 * (N : ℝ) ^ 2 * β ^ 2) ≤
              effectiveRGExpectation (N := N) β
                (condRGVariance β
                  (fun U : GaugeConfig N (fun α => 2 * M α) =>
                    (plaquetteHolonomy U p).1.trace.re / (N : ℝ))) ∧
            effectiveRGExpectation (N := N) β
                (condRGVariance β
                  (fun U : GaugeConfig N (fun α => 2 * M α) =>
                    (plaquetteHolonomy U p).1.trace.re / (N : ℝ))) ≤
              (3991680 * (N : ℝ) * stage1CancelRate N) / β) ∧
          (∀ x : Site4D (fun α => 2 * M α),
            (((N : ℝ) ^ 2 - 1) / (1152 * (N : ℝ) ^ 2 * β ^ 2) ≤
                effectiveRGExpectation (N := N) β
                  (condRGVariance β (zeroSliceSpatialPlaquette x)) ∧
              effectiveRGExpectation (N := N) β
                  (condRGVariance β (zeroSliceSpatialPlaquette x)) ≤
                (3991680 * (N : ℝ) * stage1CancelRate N) / β) ∧
            (((N : ℝ) ^ 2 - 1) / (10368 * (N : ℝ) ^ 2 * β ^ 2) ≤
                effectiveRGExpectation (N := N) β
                  (condRGVariance β (zeroSliceCubicScalarPlaquette x)) ∧
              effectiveRGExpectation (N := N) β
                  (condRGVariance β (zeroSliceCubicScalarPlaquette x)) ≤
                (3991680 * (N : ℝ) * stage1CancelRate N) / β) ∧
            (((N : ℝ) ^ 2 - 1) / (165888 * (N : ℝ) ^ 2 * β ^ 2) ≤
                effectiveRGExpectation (N := N) β
                  (condRGVariance β (zeroSliceOctahedralScalarPlaquette x)) ∧
              effectiveRGExpectation (N := N) β
                  (condRGVariance β (zeroSliceOctahedralScalarPlaquette x)) ≤
                (3991680 * (N : ℝ) * stage1CancelRate N) / β)) ∧
          (((N : ℝ) ^ 2 - 1) / (2592 * (N : ℝ) ^ 2 * β ^ 2) ≤
              effectiveRGExpectation (N := N) β
                (condRGVariance β
                  (sliceZeroMomentumOctahedralClover (0 : ZMod ((fun α => 2 * M α) 0)))) ∧
            effectiveRGExpectation (N := N) β
                (condRGVariance β
                  (sliceZeroMomentumOctahedralClover (0 : ZMod ((fun α => 2 * M α) 0)))) ≤
              (((2 * M 1 * (2 * M 2) * (2 * M 3) : ℕ) : ℝ) *
                3991680 * (N : ℝ) * stage1CancelRate N) / β)) := by
  have hL2_one : ∀ α : Fin 4, 2 ≤ 2 * M α := fun α => by
    have := NeZero.pos (M α); omega
  refine ⟨⟨fun he U g => pureDecimatedGaugeConfig_update_of_uvChord_m44 he U g,
      fun es hes β {_F} hF hax =>
        effectiveRGExpectation_condRGVariance_eq_pastLinkGibbsFluctSum_m44 es hes β hF hax⟩,
    ⟨fun p => ⟨exists_uvChord_mem_boundaryFinset_m44 p, card_boundaryFinset hL2_one p⟩,
      fun hN1 p => singlePlaquette_isLinkFrobQuadLipschitz_m44 hN1 hL2_one p⟩,
    fun hN hM2 {_β} hβ hlog =>
      ⟨fun p => singlePlaquette_condRGVariance_sandwich_m44 hN hM2 hβ hlog p,
       fun x => ⟨singlePlaquette_condRGVariance_sandwich_m44 hN hM2 hβ hlog
           (zeroSlicePlaquette12 x),
         (cubic_and_octahedral_condRGVariance_sandwiches_m44 hN hM2 hβ hlog x).1,
         (cubic_and_octahedral_condRGVariance_sandwiches_m44 hN hM2 hβ hlog x).2⟩,
       zeroMomentumOctahedralClover_condRGVariance_sandwich_m44 hN hM2 hβ hlog⟩⟩

/-! ## Section 3: Arbitrary-Depth (`k`-Scale) Cast-Free Wilson–Balaban Effective-RG Martingale
Tower, Law of Total Variance, and Macroscopic-Lag (`2^k · τ`) Orthogonal Correlator Cascade -/

/-- Cast-free left-doubling `k`-scale dyadic lattice hierarchy (`rgScaleLattice 0 M = M`,
`rgScaleLattice (k + 1) M = fun α => 2 * rgScaleLattice k M α`), whose inductive step `k + 1 → k`
is definitionally (`rfl`) `2 • M' → M'` and satisfies `rgScaleLattice k M α = dyadicLattice k M α`
for every `k : ℕ` and `α : Fin 4`. -/
def rgScaleLattice : ℕ → (Fin 4 → ℕ) → (Fin 4 → ℕ)
  | 0, M => M
  | k + 1, M => fun α => 2 * rgScaleLattice k M α

/-- `NeZero (rgScaleLattice k M α)` synthesis across all dyadic scales `k : ℕ`. -/
instance (priority := 2000) instNeZeroRGScaleLattice
    (k : ℕ) (M : Fin 4 → ℕ) [hM : ∀ α, NeZero (M α)] (α : Fin 4) :
    NeZero (rgScaleLattice k M α) :=
  match k with
  | 0 => hM α
  | k + 1 => @instNeZeroTwoMul (rgScaleLattice k M α) (instNeZeroRGScaleLattice k M α)

/-- Cast-free `k`-scale un-stapled sublattice decimation
`GaugeConfig N (rgScaleLattice k M) → GaugeConfig N M` iterating `pureDecimatedGaugeConfig` across
`k` successive `2×` lattice-halving scales. -/
def pureRGDecimate {N : ℕ} :
    ∀ (k : ℕ) {M : Fin 4 → ℕ}, GaugeConfig N (rgScaleLattice k M) → GaugeConfig N M
  | 0, _, U => U
  | k + 1, _, U => pureRGDecimate k (pureDecimatedGaugeConfig U)

/-- Cast-free `k`-scale coarse-to-fine prolongation
`GaugeConfig N M → GaugeConfig N (rgScaleLattice k M)` iterating `prolongCoarseConfig` across `k`
successive `2×` lattice refinements (`pureRGDecimate k (prolongRGScale k V) = V` for every `V`). -/
def prolongRGScale {N : ℕ} :
    ∀ (k : ℕ) {M : Fin 4 → ℕ}, GaugeConfig N M → GaugeConfig N (rgScaleLattice k M)
  | 0, _, V => V
  | k + 1, _, V => prolongCoarseConfig (prolongRGScale k V)

/-- Normalized expectation `<F>_w` of an observable `F : GaugeConfig N L → ℝ` with respect to a
strictly positive density `w : GaugeConfig N L → ℝ` over product Haar measure `configHaar N L`. -/
noncomputable def weightedExpectation {N : ℕ} {L : Fin 4 → ℕ} [∀ α, NeZero (L α)]
    (w : GaugeConfig N L → ℝ) (F : GaugeConfig N L → ℝ) : ℝ :=
  (∫ U : GaugeConfig N L, F U * w U ∂(configHaar N L)) /
    (∫ U : GaugeConfig N L, w U ∂(configHaar N L))

/-- Variance `Var_w(F) = <(F - <F>_w)²>_w` under a strictly positive density `w` over
`configHaar N L`. -/
noncomputable def weightedVariance {N : ℕ} {L : Fin 4 → ℕ} [∀ α, NeZero (L α)]
    (w : GaugeConfig N L → ℝ) (F : GaugeConfig N L → ℝ) : ℝ :=
  weightedExpectation w (fun U => (F U - weightedExpectation w F) ^ 2)

/-- Connected two-point Euclidean temporal correlator
`C^w_F(τ) = <F · (F ∘ timeShiftConfig τ)>_w - <F>_w²` at integer time lag `τ : ℕ` under a strictly
positive density `w` over `configHaar N L`. -/
noncomputable def weightedConnectedCorrelator {N : ℕ} {L : Fin 4 → ℕ} [∀ α, NeZero (L α)]
    (w : GaugeConfig N L → ℝ) (F : GaugeConfig N L → ℝ) (τ : ℕ) : ℝ :=
  weightedExpectation w (fun U => F U * F (timeShiftConfig ((τ : ℕ) : ZMod (L 0)) U)) -
    (weightedExpectation w F) ^ 2

/-- Single-step Wilson–Balaban block-axial effective density pushforward
`(GaugeConfig N (2 • M) → ℝ) → (GaugeConfig N M → ℝ)` integrating out all `45 ∏_α M_α` ultraviolet
chord links at fixed coarse configuration `V : GaugeConfig N M`. -/
noncomputable def rgPushWeight {N : ℕ} {M : Fin 4 → ℕ} [∀ α, NeZero (M α)]
    (w : GaugeConfig N (fun α => 2 * M α) → ℝ) (V : GaugeConfig N M) : ℝ :=
  ∫ W : GaugeConfig N (fun α => 2 * M α),
    w (spliceCoarseBackbone V W) ∂(configHaar N (fun α => 2 * M α))

/-- Single-step weighted conditional Wilson–Balaban RG fiber expectation `𝔼_w[F | V]` on
`GaugeConfig N M`. -/
noncomputable def rgWeightedCondExpectation {N : ℕ} {M : Fin 4 → ℕ} [∀ α, NeZero (M α)]
    (w : GaugeConfig N (fun α => 2 * M α) → ℝ)
    (F : GaugeConfig N (fun α => 2 * M α) → ℝ) (V : GaugeConfig N M) : ℝ :=
  (∫ W : GaugeConfig N (fun α => 2 * M α),
    F (spliceCoarseBackbone V W) * w (spliceCoarseBackbone V W)
      ∂(configHaar N (fun α => 2 * M α))) /
    rgPushWeight w V

/-- Single-step weighted conditional Wilson–Balaban RG fiber variance `Var_w(F | V)` on
`GaugeConfig N M`. -/
noncomputable def rgWeightedCondVariance {N : ℕ} {M : Fin 4 → ℕ} [∀ α, NeZero (M α)]
    (w : GaugeConfig N (fun α => 2 * M α) → ℝ)
    (F : GaugeConfig N (fun α => 2 * M α) → ℝ) (V : GaugeConfig N M) : ℝ :=
  rgWeightedCondExpectation w
    (fun U => (F U - rgWeightedCondExpectation w F (pureDecimatedGaugeConfig U)) ^ 2) V

/-- `k`-scale iterated Wilson–Balaban effective density on `GaugeConfig N M` pushed forward from a
density `w` on `GaugeConfig N (rgScaleLattice k M)`. -/
noncomputable def iteratedPushWeight {N : ℕ} :
    ∀ (k : ℕ) {M : Fin 4 → ℕ} [∀ α, NeZero (M α)],
      (GaugeConfig N (rgScaleLattice k M) → ℝ) → (GaugeConfig N M → ℝ)
  | 0, _, _, w => w
  | k + 1, M, _, w =>
      iteratedPushWeight k (M := M) (rgPushWeight (M := rgScaleLattice k M) w)

/-- `k`-scale iterated conditional Wilson–Balaban RG expectation `𝔼^{(k)}_w[F | V]` on
`GaugeConfig N M` integrating out all `3 (16^k - 1) ∏_α M_α` ultraviolet chord links across `k`
successive `2×` dyadic scales. -/
noncomputable def iteratedCondExpectation {N : ℕ} :
    ∀ (k : ℕ) {M : Fin 4 → ℕ} [∀ α, NeZero (M α)],
      (GaugeConfig N (rgScaleLattice k M) → ℝ) →
      (GaugeConfig N (rgScaleLattice k M) → ℝ) →
      (GaugeConfig N M → ℝ)
  | 0, _, _, _, F => F
  | k + 1, M, _, w, F =>
      iteratedCondExpectation k (M := M)
        (rgPushWeight (M := rgScaleLattice k M) w)
        (rgWeightedCondExpectation (M := rgScaleLattice k M) w F)

/-- Cumulative `k`-scale expected ultraviolet conditional RG variance sum
`∑_{j=0}^{k-1} 𝔼^{eff, j}_w[Var_{w_j}(F_j | V_{j+1})]` appearing in the `k`-scale martingale Law of
Total Variance `Var_w(F) = Var_{w^{(k)}}(𝔼^{(k)}_w[F]) + iteratedExpectedUVVarianceSum k w F`. -/
noncomputable def iteratedExpectedUVVarianceSum {N : ℕ} :
    ∀ (k : ℕ) {M : Fin 4 → ℕ} [∀ α, NeZero (M α)],
      (GaugeConfig N (rgScaleLattice k M) → ℝ) →
      (GaugeConfig N (rgScaleLattice k M) → ℝ) → ℝ
  | 0, _, _, _, _ => 0
  | k + 1, M, _, w, F =>
      weightedExpectation (rgPushWeight (M := rgScaleLattice k M) w)
        (rgWeightedCondVariance (M := rgScaleLattice k M) w F) +
      iteratedExpectedUVVarianceSum k (M := M)
        (rgPushWeight (M := rgScaleLattice k M) w)
        (rgWeightedCondExpectation (M := rgScaleLattice k M) w F)

private theorem rgScaleLattice_eq_dyadicLattice_m44 (k : ℕ) (M : Fin 4 → ℕ) (α : Fin 4) :
    rgScaleLattice k M α = dyadicLattice k M α := by
  induction k with
  | zero => simp [rgScaleLattice, dyadicLattice]
  | succ k ih =>
      simp only [rgScaleLattice, dyadicLattice] at ih ⊢
      rw [ih, pow_succ']
      ring

private theorem continuous_pureRGDecimate_m44 {N : ℕ} (k : ℕ) {M : Fin 4 → ℕ} :
    Continuous (pureRGDecimate (N := N) (M := M) k) := by
  induction k with
  | zero => exact continuous_id
  | succ k ih => exact ih.comp continuous_pureDecimatedGaugeConfig_m44

private theorem continuous_prolongRGScale_m44 {N : ℕ} (k : ℕ) {M : Fin 4 → ℕ} :
    Continuous (prolongRGScale (N := N) (M := M) k) := by
  induction k with
  | zero => exact continuous_id
  | succ k ih => exact continuous_prolongCoarseConfig_m44.comp ih

private theorem pureDecimatedGaugeConfig_prolongCoarseConfig_m44
    {N : ℕ} {M : Fin 4 → ℕ} [∀ α, NeZero (M α)] (V : GaugeConfig N M) :
    pureDecimatedGaugeConfig (prolongCoarseConfig V) = V := by
  funext ⟨y, μ⟩
  unfold pureDecimatedGaugeConfig
  have hev : prolongCoarseConfig V (embedEvenSite y, μ) = 1 := by
    unfold prolongCoarseConfig
    have hnot1 : ¬ (embedEvenSite y μ).val % 2 = 1 := by
      rw [embedEvenSite_val_m44]; omega
    simp only [hnot1, ↓reduceIte]
  rw [hev, one_mul]
  exact prolongCoarseConfig_coarseBackboneEmbed_m44 V (y, μ)

private theorem pureRGDecimate_prolongRGScale_m44
    {N : ℕ} (k : ℕ) {M : Fin 4 → ℕ} [∀ α, NeZero (M α)] (V : GaugeConfig N M) :
    pureRGDecimate k (prolongRGScale k V) = V := by
  induction k with
  | zero => rfl
  | succ k ih =>
      dsimp only [pureRGDecimate, prolongRGScale]
      rw [pureDecimatedGaugeConfig_prolongCoarseConfig_m44]
      exact ih

private theorem pureRGDecimate_gaugeTransform_m44
    {N : ℕ} (k : ℕ) {M : Fin 4 → ℕ} [∀ α, NeZero (M α)] :
    ∀ (Γ : Site4D (rgScaleLattice k M) → SUN N)
      (U : GaugeConfig N (rgScaleLattice k M)),
      ∃ γ_c : Site4D M → SUN N,
        pureRGDecimate k (gaugeTransform Γ U) = gaugeTransform γ_c (pureRGDecimate k U) := by
  induction k with
  | zero =>
      intro Γ U
      exact ⟨Γ, rfl⟩
  | succ k ih =>
      dsimp only [rgScaleLattice, pureRGDecimate]
      intro Γ U
      rw [pureDecimatedGaugeConfig_gaugeTransform_m44]
      exact ih (fun y => Γ (embedEvenSite y)) (pureDecimatedGaugeConfig U)

private theorem embedEvenSite_timeShiftSite_m44 {M : Fin 4 → ℕ} [∀ α, NeZero (M α)]
    (τ : ℕ) (y : Site4D M) :
    embedEvenSite (timeShiftSite ((τ : ZMod (M 0))) y) =
      timeShiftSite (((2 * τ : ℕ) : ZMod (2 * M 0))) (embedEvenSite y) := by
  ext α
  by_cases hα : α = 0
  · subst hα
    simp only [embedEvenSite, timeShiftSite, Function.update_self]
    have hadd : y 0 + (τ : ZMod (M 0)) = (((y 0).val + τ : ℕ) : ZMod (M 0)) := by
      rw [Nat.cast_add, ZMod.natCast_zmod_val]
    rw [hadd, ZMod.val_natCast (M 0) ((y 0).val + τ)]
    have hmod2 : 2 * (((y 0).val + τ) % (M 0)) =
        (2 * (y 0).val + 2 * τ) % (2 * M 0) := by
      have hdiv := Nat.div_add_mod ((y 0).val + τ) (M 0)
      have hlt : ((y 0).val + τ) % (M 0) < M 0 := Nat.mod_lt _ (NeZero.pos (M 0))
      have hlt2 : 2 * (((y 0).val + τ) % (M 0)) < 2 * M 0 := by omega
      have heq : 2 * (y 0).val + 2 * τ =
          (2 * M 0) * (((y 0).val + τ) / (M 0)) + 2 * (((y 0).val + τ) % (M 0)) := by
        linarith
      rw [heq, Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt hlt2]
    rw [hmod2, ZMod.natCast_mod (2 * (y 0).val + 2 * τ) (2 * M 0), Nat.cast_add]
  · simp [embedEvenSite, timeShiftSite, Function.update_of_ne hα]

private theorem timeShiftSite_shiftSite_m44 {L : Fin 4 → ℕ}
    (τ : ZMod (L 0)) (x : Site4D L) (μ : Fin 4) :
    timeShiftSite τ (shiftSite x μ) = shiftSite (timeShiftSite τ x) μ := by
  ext α
  by_cases hα0 : α = 0
  · subst hα0
    by_cases hμ0 : μ = 0
    · subst hμ0; simp only [timeShiftSite, shiftSite, Function.update_self]; ring
    · simp [timeShiftSite, shiftSite, Function.update_of_ne (Ne.symm hμ0)]
  · by_cases hαμ : α = μ
    · subst hαμ; simp [timeShiftSite, shiftSite, Function.update_of_ne hα0]
    · simp [timeShiftSite, shiftSite, Function.update_of_ne hα0, Function.update_of_ne hαμ]

private theorem pureDecimated_timeShiftConfig_m44
    {N : ℕ} {M : Fin 4 → ℕ} [∀ α, NeZero (M α)]
    (τ : ℕ) (U : GaugeConfig N (fun α => 2 * M α)) :
    pureDecimatedGaugeConfig
        (timeShiftConfig (((2 * τ : ℕ) : ZMod (2 * M 0))) U) =
      timeShiftConfig ((τ : ZMod (M 0))) (pureDecimatedGaugeConfig U) := by
  funext ⟨y, μ⟩
  simp only [pureDecimatedGaugeConfig, timeShiftConfig_apply]
  rw [embedEvenSite_timeShiftSite_m44 τ y, timeShiftSite_shiftSite_m44]

private theorem pureRGDecimate_timeShiftConfig_m44
    {N : ℕ} (k : ℕ) {M : Fin 4 → ℕ} [∀ α, NeZero (M α)] :
    ∀ (τ : ℕ) (U : GaugeConfig N (rgScaleLattice k M)),
      pureRGDecimate k
          (timeShiftConfig (((2 ^ k * τ : ℕ) : ZMod (rgScaleLattice k M 0))) U) =
        timeShiftConfig ((τ : ZMod (M 0))) (pureRGDecimate k U) := by
  induction k with
  | zero =>
      intro τ U
      change timeShiftConfig (((2 ^ 0 * τ : ℕ) : ZMod (M 0))) U =
        timeShiftConfig ((τ : ZMod (M 0))) U
      simp only [Nat.pow_zero, one_mul]
  | succ k ih =>
      intro τ U
      have hmul : 2 ^ (k + 1) * τ = 2 * (2 ^ k * τ) := by rw [pow_succ']; ring
      have hdec :
          pureDecimatedGaugeConfig (M := rgScaleLattice k M)
              (timeShiftConfig (((2 ^ (k + 1) * τ : ℕ) : ZMod (2 * rgScaleLattice k M 0))) U) =
            timeShiftConfig (((2 ^ k * τ : ℕ) : ZMod (rgScaleLattice k M 0)))
              (pureDecimatedGaugeConfig U) := by
        rw [hmul]
        exact pureDecimated_timeShiftConfig_m44 (2 ^ k * τ) U
      exact (congrArg (pureRGDecimate k) hdec).trans (ih τ (pureDecimatedGaugeConfig U))

private theorem pureRGDecimate_timeShiftConfig_neg_m44
    {N : ℕ} (k : ℕ) {M : Fin 4 → ℕ} [∀ α, NeZero (M α)]
    (τ : ℕ) (U : GaugeConfig N (rgScaleLattice k M)) :
    pureRGDecimate k
        (timeShiftConfig (-(((2 ^ k * τ : ℕ) : ZMod (rgScaleLattice k M 0)))) U) =
      timeShiftConfig (-((τ : ZMod (M 0)))) (pureRGDecimate k U) := by
  let t_inv := -((τ : ZMod (M 0)))
  let U' := timeShiftConfig (-(((2 ^ k * τ : ℕ) : ZMod (rgScaleLattice k M 0)))) U
  have h1 := pureRGDecimate_timeShiftConfig_m44 k τ U'
  have hcancel_fine :
      timeShiftConfig (((2 ^ k * τ : ℕ) : ZMod (rgScaleLattice k M 0))) U' = U := by
    dsimp only [U']
    rw [timeShiftConfig_add, neg_add_cancel, timeShiftConfig_zero]
  rw [hcancel_fine] at h1
  have h2 := congrArg (timeShiftConfig (-((τ : ZMod (M 0))))) h1
  rw [timeShiftConfig_add, add_neg_cancel, timeShiftConfig_zero] at h2
  exact h2.symm

private theorem continuous_spliceCoarseBackbone_pair_m44 {N : ℕ} {M : Fin 4 → ℕ} :
    Continuous (fun p : GaugeConfig N M × GaugeConfig N (fun α => 2 * M α) =>
      spliceCoarseBackbone p.1 p.2) := by
  refine continuous_pi fun e => ?_
  unfold spliceCoarseBackbone
  cases ht : isBlockTreeLink e
  · cases hb : isCoarseBackboneLink e
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact (continuous_apply e).comp continuous_snd
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact (continuous_apply (blockCoarseSite e.1, e.2)).comp continuous_fst
  · simp only [↓reduceIte]; exact continuous_const

private theorem weighted_integral_pos_m44 {N : ℕ} {L : Fin 4 → ℕ} [∀ α, NeZero (L α)]
    {w : GaugeConfig N L → ℝ} (hw_cont : Continuous w) (hw_pos : ∀ U, 0 < w U) :
    0 < ∫ U : GaugeConfig N L, w U ∂(configHaar N L) :=
  hw_cont.integral_pos_of_hasCompactSupport_nonneg_nonzero
    (HasCompactSupport.of_compactSpace _)
    (fun U => le_of_lt (hw_pos U))
    (ne_of_gt (hw_pos 1))

private theorem weightedExpectation_add_m44 {N : ℕ} {L : Fin 4 → ℕ} [∀ α, NeZero (L α)]
    {w : GaugeConfig N L → ℝ} (hw_cont : Continuous w)
    {F₁ F₂ : GaugeConfig N L → ℝ} (hF₁ : Continuous F₁) (hF₂ : Continuous F₂) :
    weightedExpectation w (fun U => F₁ U + F₂ U) =
      weightedExpectation w F₁ + weightedExpectation w F₂ := by
  have hint₁ : Integrable (fun U => F₁ U * w U) (configHaar N L) :=
    (hF₁.mul hw_cont).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hint₂ : Integrable (fun U => F₂ U * w U) (configHaar N L) :=
    (hF₂.mul hw_cont).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  unfold weightedExpectation
  have hfn : (fun U => (F₁ U + F₂ U) * w U) = fun U => F₁ U * w U + F₂ U * w U := by
    funext U; ring
  rw [hfn, integral_add hint₁ hint₂, add_div]

private theorem weightedExpectation_const_mul_m44 {N : ℕ} {L : Fin 4 → ℕ} [∀ α, NeZero (L α)]
    (w : GaugeConfig N L → ℝ) (c : ℝ) (F : GaugeConfig N L → ℝ) :
    weightedExpectation w (fun U => c * F U) = c * weightedExpectation w F := by
  unfold weightedExpectation
  have hfn : (fun U => (c * F U) * w U) = fun U => c * (F U * w U) := by
    funext U; ring
  rw [hfn, integral_const_mul, mul_div_assoc]

private theorem weightedExpectation_const_m44 {N : ℕ} {L : Fin 4 → ℕ} [∀ α, NeZero (L α)]
    {w : GaugeConfig N L → ℝ} (hw_cont : Continuous w) (hw_pos : ∀ U, 0 < w U) (c : ℝ) :
    weightedExpectation w (fun _ => c) = c := by
  have hZ : (∫ U : GaugeConfig N L, w U ∂(configHaar N L)) ≠ 0 :=
    ne_of_gt (weighted_integral_pos_m44 hw_cont hw_pos)
  unfold weightedExpectation
  rw [integral_const_mul, mul_div_cancel_right₀ c hZ]

private theorem weightedVariance_nonneg_m44 {N : ℕ} {L : Fin 4 → ℕ} [∀ α, NeZero (L α)]
    {w : GaugeConfig N L → ℝ} (hw_cont : Continuous w) (hw_pos : ∀ U, 0 < w U)
    (F : GaugeConfig N L → ℝ) :
    0 ≤ weightedVariance w F := by
  unfold weightedVariance weightedExpectation
  exact div_nonneg
    (integral_nonneg fun U => mul_nonneg (sq_nonneg _) (le_of_lt (hw_pos U)))
    (le_of_lt (weighted_integral_pos_m44 hw_cont hw_pos))

private theorem continuous_rgPushWeight_m44 {N : ℕ} {M : Fin 4 → ℕ} [∀ α, NeZero (M α)]
    {w : GaugeConfig N (fun α => 2 * M α) → ℝ} (hw_cont : Continuous w) :
    Continuous (rgPushWeight (N := N) (M := M) w) := by
  have hc := continuous_parametric_integral_of_continuous
    (μ := configHaar N (fun α => 2 * M α))
    (f := fun (V : GaugeConfig N M) (W : GaugeConfig N (fun α => 2 * M α)) =>
      w (spliceCoarseBackbone V W))
    (hw_cont.comp continuous_spliceCoarseBackbone_pair_m44)
    (s := Set.univ) isCompact_univ
  unfold rgPushWeight
  simpa only [Measure.restrict_univ] using hc

private theorem rgPushWeight_pos_m44 {N : ℕ} {M : Fin 4 → ℕ} [∀ α, NeZero (M α)]
    {w : GaugeConfig N (fun α => 2 * M α) → ℝ} (hw_cont : Continuous w)
    (hw_pos : ∀ U, 0 < w U) (V : GaugeConfig N M) :
    0 < rgPushWeight w V := by
  unfold rgPushWeight
  have hcont : Continuous (fun W : GaugeConfig N (fun α => 2 * M α) =>
      w (spliceCoarseBackbone V W)) :=
    hw_cont.comp
      (continuous_spliceCoarseBackbone_pair_m44.comp
        (Continuous.prodMk (continuous_const (y := V)) continuous_id))
  exact hcont.integral_pos_of_hasCompactSupport_nonneg_nonzero
    (HasCompactSupport.of_compactSpace _)
    (fun _ => le_of_lt (hw_pos _))
    (ne_of_gt (hw_pos (spliceCoarseBackbone V 1)))

private theorem continuous_rgWeightedCondExpectation_m44
    {N : ℕ} {M : Fin 4 → ℕ} [∀ α, NeZero (M α)]
    {w : GaugeConfig N (fun α => 2 * M α) → ℝ} (hw_cont : Continuous w)
    (hw_pos : ∀ U, 0 < w U)
    {F : GaugeConfig N (fun α => 2 * M α) → ℝ} (hF_cont : Continuous F) :
    Continuous (rgWeightedCondExpectation w F) := by
  have hnum0 := continuous_parametric_integral_of_continuous
    (μ := configHaar N (fun α => 2 * M α))
    (f := fun (V : GaugeConfig N M) (W : GaugeConfig N (fun α => 2 * M α)) =>
      F (spliceCoarseBackbone V W) * w (spliceCoarseBackbone V W))
    ((hF_cont.mul hw_cont).comp continuous_spliceCoarseBackbone_pair_m44)
    (s := Set.univ) isCompact_univ
  have hnum : Continuous (fun V : GaugeConfig N M =>
      ∫ W : GaugeConfig N (fun α => 2 * M α),
        F (spliceCoarseBackbone V W) * w (spliceCoarseBackbone V W)
          ∂(configHaar N (fun α => 2 * M α))) := by
    simpa only [Measure.restrict_univ] using hnum0
  unfold rgWeightedCondExpectation
  exact hnum.div (continuous_rgPushWeight_m44 hw_cont) fun V =>
    ne_of_gt (rgPushWeight_pos_m44 hw_cont hw_pos V)

private theorem continuous_rgWeightedCondVariance_m44
    {N : ℕ} {M : Fin 4 → ℕ} [∀ α, NeZero (M α)]
    {w : GaugeConfig N (fun α => 2 * M α) → ℝ} (hw_cont : Continuous w)
    (hw_pos : ∀ U, 0 < w U)
    {F : GaugeConfig N (fun α => 2 * M α) → ℝ} (hF_cont : Continuous F) :
    Continuous (rgWeightedCondVariance w F) := by
  unfold rgWeightedCondVariance
  exact continuous_rgWeightedCondExpectation_m44 hw_cont hw_pos
    ((hF_cont.sub
      ((continuous_rgWeightedCondExpectation_m44 hw_cont hw_pos hF_cont).comp
        continuous_pureDecimatedGaugeConfig_m44)).pow 2)

private theorem rgWeightedCondVariance_nonneg_m44
    {N : ℕ} {M : Fin 4 → ℕ} [∀ α, NeZero (M α)]
    {w : GaugeConfig N (fun α => 2 * M α) → ℝ} (hw_cont : Continuous w)
    (hw_pos : ∀ U, 0 < w U)
    (F : GaugeConfig N (fun α => 2 * M α) → ℝ) (V : GaugeConfig N M) :
    0 ≤ rgWeightedCondVariance w F V := by
  unfold rgWeightedCondVariance rgWeightedCondExpectation
  exact div_nonneg
    (integral_nonneg fun W => mul_nonneg (sq_nonneg _) (le_of_lt (hw_pos _)))
    (le_of_lt (rgPushWeight_pos_m44 hw_cont hw_pos V))

private theorem blockCoarseSite_shift_of_even_m44 {M : Fin 4 → ℕ} [∀ α, NeZero (M α)]
    {x : Site4D (fun α => 2 * M α)} {μ : Fin 4} (hev : (x μ).val % 2 = 0) :
    blockCoarseSite (shiftSite x μ) = blockCoarseSite x := by
  ext α
  by_cases hα : α = μ
  · subst hα
    apply ZMod.val_injective
    rw [blockCoarseSite_val_m44, blockCoarseSite_val_m44]
    simp only [shiftSite, Function.update_self]
    have hlt : (x α).val < 2 * M α := (x α).val_lt
    have hlt1 : (x α).val + 1 < 2 * M α := by omega
    have h1 : x α + 1 = (((x α).val + 1 : ℕ) : ZMod (2 * M α)) := by
      rw [Nat.cast_add, Nat.cast_one, ZMod.natCast_zmod_val]
    rw [h1, ZMod.val_natCast_of_lt hlt1]
    omega
  · simp [blockCoarseSite, shiftSite, Function.update_of_ne hα]

private theorem gaugeTransform_prolongCoarseGauge_spliceCoarseBackbone_m44
    {N : ℕ} {M : Fin 4 → ℕ} [∀ α, NeZero (M α)]
    (γ_c : Site4D M → SUN N) (V : GaugeConfig N M)
    (W : GaugeConfig N (fun α => 2 * M α)) :
    gaugeTransform (prolongCoarseGauge γ_c) (spliceCoarseBackbone V W) =
      spliceCoarseBackbone (gaugeTransform γ_c V)
        (gaugeTransform (prolongCoarseGauge γ_c) W) := by
  funext e
  unfold gaugeTransform spliceCoarseBackbone prolongCoarseGauge
  cases ht : isBlockTreeLink e
  · cases hb : isCoarseBackboneLink e
    · simp only [Bool.false_eq_true, ↓reduceIte]
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have he_eq := coarseBackboneEmbed_blockCoarseSite_m44 hb
      conv_lhs => rw [← he_eq]
      dsimp only [coarseBackboneEmbed]
      rw [blockCoarseSite_shift_embedEvenSite_m44, shift_shift_embedEvenSite_m44,
        blockCoarseSite_embedEvenSite_m44]
  · simp only [↓reduceIte]
    have hev : (e.1 e.2).val % 2 = 0 := ((isBlockTreeLink_iff_m44 e).mp ht).1
    rw [blockCoarseSite_shift_of_even_m44 hev, mul_one, mul_inv_cancel]

private theorem rgPushWeight_and_condExpectation_gaugeTransform_m44
    {N : ℕ} {M : Fin 4 → ℕ} [∀ α, NeZero (M α)]
    {w : GaugeConfig N (fun α => 2 * M α) → ℝ}
    (hw_gauge : ∀ (Γ : Site4D (fun α => 2 * M α) → SUN N) U, w (gaugeTransform Γ U) = w U)
    (γ_c : Site4D M → SUN N) (V : GaugeConfig N M) :
    rgPushWeight w (gaugeTransform γ_c V) = rgPushWeight w V ∧
    ∀ {F : GaugeConfig N (fun α => 2 * M α) → ℝ},
      (∀ (Γ : Site4D (fun α => 2 * M α) → SUN N) U, F (gaugeTransform Γ U) = F U) →
      rgWeightedCondExpectation w F (gaugeTransform γ_c V) =
        rgWeightedCondExpectation w F V := by
  have hw_eq :
      rgPushWeight w (gaugeTransform γ_c V) = rgPushWeight w V := by
    unfold rgPushWeight
    rw [← integral_gaugeTransform_eq_self (prolongCoarseGauge γ_c)
      (fun W => w (spliceCoarseBackbone (gaugeTransform γ_c V) W))]
    refine integral_congr_ae (Filter.Eventually.of_forall fun W => ?_)
    dsimp only
    rw [← gaugeTransform_prolongCoarseGauge_spliceCoarseBackbone_m44, hw_gauge]
  refine ⟨hw_eq, fun {_F} hF_gauge => ?_⟩
  unfold rgWeightedCondExpectation
  rw [hw_eq,
    ← integral_gaugeTransform_eq_self (prolongCoarseGauge γ_c)
      (fun W =>
        _F (spliceCoarseBackbone (gaugeTransform γ_c V) W) *
          w (spliceCoarseBackbone (gaugeTransform γ_c V) W))]
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun W => ?_)
  dsimp only
  rw [← gaugeTransform_prolongCoarseGauge_spliceCoarseBackbone_m44, hF_gauge, hw_gauge]

private theorem integral_haar_splice_factor_m44
    {N : ℕ} {M : Fin 4 → ℕ} [∀ α, NeZero (M α)]
    {H : GaugeConfig N (fun α => 2 * M α) → ℝ} (hH_cont : Continuous H)
    (hH_ax : ∀ U : GaugeConfig N (fun α => 2 * M α), H (blockAxialGaugeFix U) = H U) :
    (∫ U : GaugeConfig N (fun α => 2 * M α), H U ∂(configHaar N (fun α => 2 * M α))) =
      ∫ V : GaugeConfig N M,
        (∫ W : GaugeConfig N (fun α => 2 * M α),
          H (spliceCoarseBackbone V W) ∂(configHaar N (fun α => 2 * M α)))
        ∂(configHaar N M) := by
  have helim := (blockTreeProject_and_spliceCoarseBackbone_exact_haar_elimination
    (N := N) (M := M)).2.2.2 hH_cont
  have h1 :
      (∫ U : GaugeConfig N (fun α => 2 * M α), H U ∂(configHaar N (fun α => 2 * M α))) =
      ∫ U : GaugeConfig N (fun α => 2 * M α),
        H (blockAxialGaugeFix U) ∂(configHaar N (fun α => 2 * M α)) :=
    integral_congr_ae (Filter.Eventually.of_forall fun U => (hH_ax U).symm)
  rw [h1, helim.1, helim.2.1]

private theorem rgPushWeight_integral_eq_m44
    {N : ℕ} {M : Fin 4 → ℕ} [∀ α, NeZero (M α)]
    {w : GaugeConfig N (fun α => 2 * M α) → ℝ} (hw_cont : Continuous w)
    (hw_ax : ∀ U, w (blockAxialGaugeFix U) = w U) :
    (∫ V : GaugeConfig N M, rgPushWeight w V ∂(configHaar N M)) =
      ∫ U : GaugeConfig N (fun α => 2 * M α), w U ∂(configHaar N (fun α => 2 * M α)) :=
  (integral_haar_splice_factor_m44 hw_cont hw_ax).symm

private theorem rgWeightedCondExpectation_tower_m44
    {N : ℕ} {M : Fin 4 → ℕ} [∀ α, NeZero (M α)]
    {w : GaugeConfig N (fun α => 2 * M α) → ℝ} (hw_cont : Continuous w)
    (hw_pos : ∀ U, 0 < w U) (hw_ax : ∀ U, w (blockAxialGaugeFix U) = w U)
    {F : GaugeConfig N (fun α => 2 * M α) → ℝ} (hF_cont : Continuous F)
    (hF_ax : ∀ U, F (blockAxialGaugeFix U) = F U) :
    weightedExpectation w F =
      weightedExpectation (rgPushWeight w) (rgWeightedCondExpectation w F) := by
  unfold weightedExpectation
  rw [rgPushWeight_integral_eq_m44 hw_cont hw_ax]
  congr 1
  rw [integral_haar_splice_factor_m44 (H := fun U => F U * w U) (hF_cont.mul hw_cont)
    (fun U => by simp only [hF_ax U, hw_ax U])]
  refine integral_congr_ae (Filter.Eventually.of_forall fun V => ?_)
  dsimp only
  unfold rgWeightedCondExpectation
  rw [div_mul_cancel₀ _ (ne_of_gt (rgPushWeight_pos_m44 hw_cont hw_pos V))]

private theorem rgWeightedCondExpectation_pullback_mul_m44
    {N : ℕ} {M : Fin 4 → ℕ} [∀ α, NeZero (M α)]
    {w : GaugeConfig N (fun α => 2 * M α) → ℝ} (hw_cont : Continuous w)
    (hw_pos : ∀ U, 0 < w U)
    (F : GaugeConfig N (fun α => 2 * M α) → ℝ) (O : GaugeConfig N M → ℝ)
    (V : GaugeConfig N M) :
    rgWeightedCondExpectation w (fun U => F U * O (pureDecimatedGaugeConfig U)) V =
      rgWeightedCondExpectation w F V * O V := by
  unfold rgWeightedCondExpectation
  have hfn :
      (fun W : GaugeConfig N (fun α => 2 * M α) =>
        (F (spliceCoarseBackbone V W) *
          O (pureDecimatedGaugeConfig (spliceCoarseBackbone V W))) *
          w (spliceCoarseBackbone V W)) =
      fun W =>
        O V * (F (spliceCoarseBackbone V W) * w (spliceCoarseBackbone V W)) := by
    funext W
    rw [(blockTreeProject_and_spliceCoarseBackbone_exact_haar_elimination
      (N := N) (M := M)).2.2.1 V W |>.1]
    ring
  rw [hfn, integral_const_mul]
  have hZ := ne_of_gt (rgPushWeight_pos_m44 hw_cont hw_pos V)
  field_simp [hZ]

private theorem rgWeightedCondExpectation_pullback_m44
    {N : ℕ} {M : Fin 4 → ℕ} [∀ α, NeZero (M α)]
    {w : GaugeConfig N (fun α => 2 * M α) → ℝ} (hw_cont : Continuous w)
    (hw_pos : ∀ U, 0 < w U)
    (O : GaugeConfig N M → ℝ) (V : GaugeConfig N M) :
    rgWeightedCondExpectation w (O ∘ pureDecimatedGaugeConfig) V = O V ∧
      rgWeightedCondVariance w (O ∘ pureDecimatedGaugeConfig) V = 0 := by
  have h1 : rgWeightedCondExpectation w (O ∘ pureDecimatedGaugeConfig) V = O V := by
    have hm := rgWeightedCondExpectation_pullback_mul_m44 hw_cont hw_pos (fun _ => 1) O V
    have hone : rgWeightedCondExpectation w (fun _ => 1) V = 1 := by
      unfold rgWeightedCondExpectation rgPushWeight
      simp only [one_mul]
      exact div_self (ne_of_gt (rgPushWeight_pos_m44 hw_cont hw_pos V))
    rw [hone, one_mul] at hm
    have hcomp : (fun U => (1 : ℝ) * O (pureDecimatedGaugeConfig U)) =
        O ∘ pureDecimatedGaugeConfig := by funext U; simp
    rwa [hcomp] at hm
  refine ⟨h1, ?_⟩
  unfold rgWeightedCondVariance
  have hfn :
      (fun U : GaugeConfig N (fun α => 2 * M α) =>
        ((O ∘ pureDecimatedGaugeConfig) U -
          rgWeightedCondExpectation w (O ∘ pureDecimatedGaugeConfig)
            (pureDecimatedGaugeConfig U)) ^ 2) = fun _ => 0 := by
    funext U
    dsimp only [Function.comp_apply]
    have hU := rgWeightedCondExpectation_pullback_mul_m44 hw_cont hw_pos
      (fun _ => 1) O (pureDecimatedGaugeConfig U)
    have hone : rgWeightedCondExpectation w (fun _ => 1) (pureDecimatedGaugeConfig U) = 1 := by
      unfold rgWeightedCondExpectation rgPushWeight
      simp only [one_mul]
      exact div_self (ne_of_gt (rgPushWeight_pos_m44 hw_cont hw_pos _))
    rw [hone, one_mul] at hU
    have hcomp : (fun W => (1 : ℝ) * O (pureDecimatedGaugeConfig W)) =
        O ∘ pureDecimatedGaugeConfig := by funext W; simp
    rw [hcomp] at hU
    rw [hU, sub_self, zero_pow (by decide)]
  rw [hfn]
  unfold rgWeightedCondExpectation
  simp

private theorem rgWeighted_pythagoras_and_totalVariance_m44
    {N : ℕ} {M : Fin 4 → ℕ} [∀ α, NeZero (M α)]
    {w : GaugeConfig N (fun α => 2 * M α) → ℝ} (hw_cont : Continuous w)
    (hw_pos : ∀ U, 0 < w U) (hw_ax : ∀ U, w (blockAxialGaugeFix U) = w U)
    {F : GaugeConfig N (fun α => 2 * M α) → ℝ} (hF_cont : Continuous F)
    (hF_ax : ∀ U, F (blockAxialGaugeFix U) = F U) :
    (∀ {G : GaugeConfig N M → ℝ}, Continuous G →
      weightedExpectation (rgPushWeight w) (rgWeightedCondVariance w F) +
          weightedExpectation (rgPushWeight w)
            (fun V => (rgWeightedCondExpectation w F V - G V) ^ 2) =
        weightedExpectation w
          (fun U => (F U - G (pureDecimatedGaugeConfig U)) ^ 2)) ∧
    weightedVariance w F =
      weightedVariance (rgPushWeight w) (rgWeightedCondExpectation w F) +
        weightedExpectation (rgPushWeight w) (rgWeightedCondVariance w F) := by
  have hw'_cont := continuous_rgPushWeight_m44 hw_cont
  have hw'_pos := rgPushWeight_pos_m44 hw_cont hw_pos
  have hEF_cont := continuous_rgWeightedCondExpectation_m44 hw_cont hw_pos hF_cont
  have hVF_cont := continuous_rgWeightedCondVariance_m44 hw_cont hw_pos hF_cont
  have hvar_id : ∀ {G : GaugeConfig N M → ℝ}, Continuous G →
      weightedExpectation (rgPushWeight w) (rgWeightedCondVariance w F) +
          weightedExpectation (rgPushWeight w)
            (fun V => (rgWeightedCondExpectation w F V - G V) ^ 2) =
        weightedExpectation w
          (fun U => (F U - G (pureDecimatedGaugeConfig U)) ^ 2) := by
    intro G hG_cont
    let F_IR : GaugeConfig N (fun α => 2 * M α) → ℝ :=
      (rgWeightedCondExpectation w F) ∘ pureDecimatedGaugeConfig
    let F_UV : GaugeConfig N (fun α => 2 * M α) → ℝ := fun U => F U - F_IR U
    let D : GaugeConfig N (fun α => 2 * M α) → ℝ :=
      fun U => rgWeightedCondExpectation w F (pureDecimatedGaugeConfig U) -
        G (pureDecimatedGaugeConfig U)
    have hFIR_cont : Continuous F_IR := hEF_cont.comp continuous_pureDecimatedGaugeConfig_m44
    have hFUV_cont : Continuous F_UV := hF_cont.sub hFIR_cont
    have hD_cont : Continuous D :=
      hFIR_cont.sub (hG_cont.comp continuous_pureDecimatedGaugeConfig_m44)
    have hpure_ax : ∀ U : GaugeConfig N (fun α => 2 * M α),
        pureDecimatedGaugeConfig (blockAxialGaugeFix U) = pureDecimatedGaugeConfig U :=
      fun U => (blockTreeProject_and_spliceCoarseBackbone_exact_haar_elimination
        (N := N) (M := M)).2.1 U |>.1
    have horth :
        weightedExpectation w (fun U => F_UV U * D U) = 0 := by
      let O : GaugeConfig N M → ℝ := fun V => rgWeightedCondExpectation w F V - G V
      have hO_cont : Continuous O := hEF_cont.sub hG_cont
      have hfn : (fun U => F_UV U * D U) =
          fun U => F U * O (pureDecimatedGaugeConfig U) +
            (-1 : ℝ) * (F_IR U * O (pureDecimatedGaugeConfig U)) := by
        funext U; dsimp only [F_UV, F_IR, D, O, Function.comp_apply]; ring
      rw [hfn,
        weightedExpectation_add_m44 hw_cont
          (F₁ := fun U => F U * O (pureDecimatedGaugeConfig U))
          (F₂ := fun U => (-1 : ℝ) * (F_IR U * O (pureDecimatedGaugeConfig U)))
          (hF_cont.mul (hO_cont.comp continuous_pureDecimatedGaugeConfig_m44))
          (continuous_const.mul
            (hFIR_cont.mul (hO_cont.comp continuous_pureDecimatedGaugeConfig_m44))),
        weightedExpectation_const_mul_m44]
      have ht1 := rgWeightedCondExpectation_tower_m44 hw_cont hw_pos hw_ax
        (F := fun U => F U * O (pureDecimatedGaugeConfig U))
        (hF_cont.mul (hO_cont.comp continuous_pureDecimatedGaugeConfig_m44))
        (fun U => by simp only [hF_ax U, hpure_ax U])
      have ht2 := rgWeightedCondExpectation_tower_m44 hw_cont hw_pos hw_ax
        (F := fun U => F_IR U * O (pureDecimatedGaugeConfig U))
        (hFIR_cont.mul (hO_cont.comp continuous_pureDecimatedGaugeConfig_m44))
        (fun U => by dsimp only [F_IR, Function.comp_apply]; rw [hpure_ax U])
      rw [ht1, ht2]
      have hce_eq :
          rgWeightedCondExpectation w (fun U => F U * O (pureDecimatedGaugeConfig U)) =
          rgWeightedCondExpectation w (fun U => F_IR U * O (pureDecimatedGaugeConfig U)) := by
        funext V
        rw [rgWeightedCondExpectation_pullback_mul_m44 hw_cont hw_pos F O V,
          rgWeightedCondExpectation_pullback_mul_m44 hw_cont hw_pos F_IR O V,
          (rgWeightedCondExpectation_pullback_m44 hw_cont hw_pos
            (rgWeightedCondExpectation w F) V).1]
      rw [hce_eq]
      ring
    have hexp_sq :
        (fun U : GaugeConfig N (fun α => 2 * M α) =>
          (F U - G (pureDecimatedGaugeConfig U)) ^ 2) =
        fun U => (F_UV U ^ 2 + D U ^ 2) + 2 * (F_UV U * D U) := by
      funext U; dsimp only [F_UV, F_IR, D, Function.comp_apply]; ring
    rw [hexp_sq,
      weightedExpectation_add_m44 hw_cont
        (F₁ := fun U => F_UV U ^ 2 + D U ^ 2)
        (F₂ := fun U => 2 * (F_UV U * D U))
        ((hFUV_cont.pow 2).add (hD_cont.pow 2))
        (continuous_const.mul (hFUV_cont.mul hD_cont)),
      weightedExpectation_add_m44 hw_cont
        (F₁ := fun U => F_UV U ^ 2)
        (F₂ := fun U => D U ^ 2)
        (hFUV_cont.pow 2) (hD_cont.pow 2),
      weightedExpectation_const_mul_m44, horth, mul_zero, add_zero]
    have ht_uv := rgWeightedCondExpectation_tower_m44 hw_cont hw_pos hw_ax
      (F := fun U => F_UV U ^ 2) (hFUV_cont.pow 2)
      (fun U => by dsimp only [F_UV, F_IR, Function.comp_apply]; rw [hF_ax U, hpure_ax U])
    have ht_d := rgWeightedCondExpectation_tower_m44 hw_cont hw_pos hw_ax
      (F := fun U => D U ^ 2) (hD_cont.pow 2)
      (fun U => by dsimp only [D]; rw [hpure_ax U])
    rw [ht_uv, ht_d]
    have h1 : rgWeightedCondExpectation w (fun U => F_UV U ^ 2) = rgWeightedCondVariance w F := rfl
    have h2 : rgWeightedCondExpectation w (fun U => D U ^ 2) =
        fun V => (rgWeightedCondExpectation w F V - G V) ^ 2 :=
      funext fun V =>
        (rgWeightedCondExpectation_pullback_m44 hw_cont hw_pos
          (fun V' => (rgWeightedCondExpectation w F V' - G V') ^ 2) V).1
    rw [h1, h2]
  refine ⟨hvar_id, ?_⟩
  let c₀ : ℝ := weightedExpectation w F
  have hc₀_eq : c₀ = weightedExpectation (rgPushWeight w) (rgWeightedCondExpectation w F) :=
    rgWeightedCondExpectation_tower_m44 hw_cont hw_pos hw_ax hF_cont hF_ax
  have hv := hvar_id (G := fun _ => c₀) continuous_const
  unfold weightedVariance
  dsimp only [c₀] at hv hc₀_eq
  rw [← hv, hc₀_eq]
  ring

private theorem multiscale_weighted_rg_core_m44
    {N : ℕ} (k : ℕ) {M : Fin 4 → ℕ} [∀ α, NeZero (M α)] :
    ∀ {w : GaugeConfig N (rgScaleLattice k M) → ℝ}
      (_hw_cont : Continuous w) (_hw_pos : ∀ U, 0 < w U)
      (_hw_gauge : ∀ (Γ : Site4D (rgScaleLattice k M) → SUN N) U, w (gaugeTransform Γ U) = w U),
    Continuous (iteratedPushWeight k w) ∧
    (∀ V : GaugeConfig N M, 0 < iteratedPushWeight k w V) ∧
    (∫ V : GaugeConfig N M, iteratedPushWeight k w V ∂(configHaar N M)) =
      (∫ U : GaugeConfig N (rgScaleLattice k M), w U ∂(configHaar N (rgScaleLattice k M))) ∧
    (∀ (γ_c : Site4D M → SUN N) (V : GaugeConfig N M),
      iteratedPushWeight k w (gaugeTransform γ_c V) = iteratedPushWeight k w V) ∧
    (∀ {O : GaugeConfig N M → ℝ}, Continuous O →
      weightedExpectation w (O ∘ pureRGDecimate k) =
        weightedExpectation (iteratedPushWeight k w) O ∧
      ∀ V : GaugeConfig N M,
        iteratedCondExpectation k w (O ∘ pureRGDecimate k) V = O V) ∧
    (∀ {F : GaugeConfig N (rgScaleLattice k M) → ℝ},
      Continuous F →
      (∀ (Γ : Site4D (rgScaleLattice k M) → SUN N) U, F (gaugeTransform Γ U) = F U) →
      Continuous (iteratedCondExpectation k w F) ∧
      (∀ (γ_c : Site4D M → SUN N) (V : GaugeConfig N M),
        iteratedCondExpectation k w F (gaugeTransform γ_c V) =
          iteratedCondExpectation k w F V) ∧
      0 ≤ iteratedExpectedUVVarianceSum k w F ∧
      weightedExpectation w F =
        weightedExpectation (iteratedPushWeight k w) (iteratedCondExpectation k w F) ∧
      (∀ {O : GaugeConfig N M → ℝ}, Continuous O →
        weightedExpectation w
          (fun U =>
            (F U - iteratedCondExpectation k w F (pureRGDecimate k U)) *
              O (pureRGDecimate k U)) = 0) ∧
      weightedVariance w F =
        weightedVariance (iteratedPushWeight k w) (iteratedCondExpectation k w F) +
          iteratedExpectedUVVarianceSum k w F ∧
      (∀ {G : GaugeConfig N M → ℝ}, Continuous G →
        iteratedExpectedUVVarianceSum k w F +
            weightedExpectation (iteratedPushWeight k w)
              (fun V => (iteratedCondExpectation k w F V - G V) ^ 2) =
          weightedExpectation w
            (fun U => (F U - G (pureRGDecimate k U)) ^ 2))) := by
  induction k with
  | zero =>
      dsimp only [rgScaleLattice, pureRGDecimate, iteratedPushWeight, iteratedCondExpectation,
        iteratedExpectedUVVarianceSum]
      intro w hw_cont hw_pos hw_gauge
      refine ⟨hw_cont, hw_pos, rfl, hw_gauge,
        fun {_O} _ => ⟨rfl, fun _ => rfl⟩,
        fun {_F} hF_cont hF_gauge =>
          ⟨hF_cont, hF_gauge, le_refl 0, rfl, ?_, by rw [add_zero], ?_⟩⟩
      · intro O _
        have hfn : (fun U : GaugeConfig N M => (_F U - _F U) * O U) = fun _ => 0 := by
          funext U; ring
        rw [hfn]
        exact weightedExpectation_const_m44 hw_cont hw_pos 0
      · intro G _
        exact zero_add _
  | succ k ih =>
      dsimp only [rgScaleLattice, pureRGDecimate, iteratedPushWeight, iteratedCondExpectation,
        iteratedExpectedUVVarianceSum]
      intro w hw_cont hw_pos hw_gauge
      let M' := rgScaleLattice k M
      let w' : GaugeConfig N M' → ℝ := rgPushWeight (M := M') w
      have hw_ax : ∀ U : GaugeConfig N (fun α => 2 * M' α),
          w (blockAxialGaugeFix U) = w U :=
        fun U => hw_gauge (blockCornerHolonomy U) U
      have hw'_cont : Continuous w' := continuous_rgPushWeight_m44 hw_cont
      have hw'_pos : ∀ V : GaugeConfig N M', 0 < w' V := rgPushWeight_pos_m44 hw_cont hw_pos
      have hw'_gauge : ∀ (γ : Site4D M' → SUN N) (V : GaugeConfig N M'),
          w' (gaugeTransform γ V) = w' V :=
        fun γ V => (rgPushWeight_and_condExpectation_gaugeTransform_m44 hw_gauge γ V).1
      rcases ih hw'_cont hw'_pos hw'_gauge with
        ⟨hkw_cont, hkw_pos, hkw_int, hkw_gauge, hk_pull, hk_F⟩
      refine ⟨hkw_cont, hkw_pos,
        hkw_int.trans (rgPushWeight_integral_eq_m44 hw_cont hw_ax),
        hkw_gauge, ?_, ?_⟩
      · intro O hO_cont
        have hOk_cont : Continuous (O ∘ pureRGDecimate (N := N) (M := M) k) :=
          hO_cont.comp (continuous_pureRGDecimate_m44 k)
        have hpure_ax : ∀ U : GaugeConfig N (fun α => 2 * M' α),
            pureDecimatedGaugeConfig (blockAxialGaugeFix U) = pureDecimatedGaugeConfig U :=
          fun U => (blockTreeProject_and_spliceCoarseBackbone_exact_haar_elimination
            (N := N) (M := M')).2.1 U |>.1
        have hexp_push :
            weightedExpectation w
                (O ∘ fun U => pureRGDecimate k (pureDecimatedGaugeConfig U)) =
              weightedExpectation (iteratedPushWeight k (rgPushWeight w)) O := by
          have hcomp_eq :
              (O ∘ fun U : GaugeConfig N (fun α => 2 * M' α) =>
                pureRGDecimate k (pureDecimatedGaugeConfig U)) =
              (O ∘ pureRGDecimate k) ∘ pureDecimatedGaugeConfig := rfl
          rw [hcomp_eq,
            rgWeightedCondExpectation_tower_m44 hw_cont hw_pos hw_ax
              (hOk_cont.comp continuous_pureDecimatedGaugeConfig_m44)
              (fun U => by dsimp only [Function.comp_apply]; rw [hpure_ax U])]
          have hpb1 :
              rgWeightedCondExpectation w ((O ∘ pureRGDecimate k) ∘ pureDecimatedGaugeConfig) =
                O ∘ pureRGDecimate k :=
            funext fun V' =>
              (rgWeightedCondExpectation_pullback_m44 hw_cont hw_pos (O ∘ pureRGDecimate k) V').1
          rw [hpb1]
          exact (hk_pull hO_cont).1
        refine ⟨hexp_push, fun V => ?_⟩
        have hpb1 :
            rgWeightedCondExpectation w
                (O ∘ fun U => pureRGDecimate k (pureDecimatedGaugeConfig U)) =
              O ∘ pureRGDecimate k :=
          funext fun V' =>
            (rgWeightedCondExpectation_pullback_m44 hw_cont hw_pos (O ∘ pureRGDecimate k) V').1
        rw [hpb1]
        exact (hk_pull hO_cont).2 V
      · intro F hF_cont hF_gauge
        have hF_ax : ∀ U : GaugeConfig N (fun α => 2 * M' α),
            F (blockAxialGaugeFix U) = F U :=
          fun U => hF_gauge (blockCornerHolonomy U) U
        let F' : GaugeConfig N M' → ℝ := rgWeightedCondExpectation (M := M') w F
        have hF'_cont : Continuous F' :=
          continuous_rgWeightedCondExpectation_m44 hw_cont hw_pos hF_cont
        have hF'_gauge : ∀ (γ : Site4D M' → SUN N) (V : GaugeConfig N M'),
            F' (gaugeTransform γ V) = F' V :=
          fun γ V =>
            (rgPushWeight_and_condExpectation_gaugeTransform_m44 hw_gauge γ V).2 hF_gauge
        rcases hk_F hF'_cont hF'_gauge with
          ⟨hkF_cont, hkF_gauge, hk_uv_nn, hk_tower, hk_orth, hk_totvar, hk_pyth⟩
        have huv1_nn :
            0 ≤ weightedExpectation w' (rgWeightedCondVariance (M := M') w F) := by
          unfold weightedExpectation
          exact div_nonneg
            (integral_nonneg fun V' =>
              mul_nonneg (rgWeightedCondVariance_nonneg_m44 hw_cont hw_pos F V')
                (le_of_lt (hw'_pos V')))
            (le_of_lt (weighted_integral_pos_m44 hw'_cont hw'_pos))
        have hsum_nn :
            0 ≤ weightedExpectation w' (rgWeightedCondVariance w F) +
              iteratedExpectedUVVarianceSum k w' F' :=
          add_nonneg huv1_nn hk_uv_nn
        have htower_succ :
            weightedExpectation w F =
              weightedExpectation (iteratedPushWeight k w')
                (iteratedCondExpectation k w' F') :=
          (rgWeightedCondExpectation_tower_m44 hw_cont hw_pos hw_ax hF_cont hF_ax).trans hk_tower
        have h1step := rgWeighted_pythagoras_and_totalVariance_m44
          hw_cont hw_pos hw_ax hF_cont hF_ax
        have htotvar_succ :
            weightedVariance w F =
              weightedVariance (iteratedPushWeight k w')
                  (iteratedCondExpectation k w' F') +
                (weightedExpectation w' (rgWeightedCondVariance w F) +
                  iteratedExpectedUVVarianceSum k w' F') := by
          rw [h1step.2]
          change weightedVariance w' F' +
              weightedExpectation w' (rgWeightedCondVariance w F) = _
          rw [hk_totvar]
          ring
        have horth_succ : ∀ {O : GaugeConfig N M → ℝ}, Continuous O →
            weightedExpectation w
              (fun U =>
                (F U -
                  iteratedCondExpectation k w' F'
                    (pureRGDecimate k (pureDecimatedGaugeConfig U))) *
                  O (pureRGDecimate k (pureDecimatedGaugeConfig U))) = 0 := by
          intro O hO_cont
          let Ok : GaugeConfig N M' → ℝ := O ∘ pureRGDecimate k
          let Ek : GaugeConfig N M' → ℝ :=
            (iteratedCondExpectation k w' F') ∘ pureRGDecimate k
          have hOk_cont : Continuous Ok := hO_cont.comp (continuous_pureRGDecimate_m44 k)
          have hEk_cont : Continuous Ek := hkF_cont.comp (continuous_pureRGDecimate_m44 k)
          have hpure_ax : ∀ U : GaugeConfig N (fun α => 2 * M' α),
              pureDecimatedGaugeConfig (blockAxialGaugeFix U) = pureDecimatedGaugeConfig U :=
            fun U => (blockTreeProject_and_spliceCoarseBackbone_exact_haar_elimination
              (N := N) (M := M')).2.1 U |>.1
          let H : GaugeConfig N (fun α => 2 * M' α) → ℝ := fun U =>
            (F U - Ek (pureDecimatedGaugeConfig U)) * Ok (pureDecimatedGaugeConfig U)
          have hH_cont : Continuous H :=
            (hF_cont.sub (hEk_cont.comp continuous_pureDecimatedGaugeConfig_m44)).mul
              (hOk_cont.comp continuous_pureDecimatedGaugeConfig_m44)
          have hH_ax : ∀ U, H (blockAxialGaugeFix U) = H U := by
            intro U; dsimp only [H]; rw [hF_ax U, hpure_ax U]
          change weightedExpectation w H = 0
          rw [rgWeightedCondExpectation_tower_m44 hw_cont hw_pos hw_ax hH_cont hH_ax]
          have hce_H :
              rgWeightedCondExpectation w H =
                fun V' =>
                  (F' V' - iteratedCondExpectation k w' F' (pureRGDecimate k V')) *
                    O (pureRGDecimate k V') := by
            funext V'
            dsimp only [H]
            have hfn :
                (fun U : GaugeConfig N (fun α => 2 * M' α) =>
                  (F U - Ek (pureDecimatedGaugeConfig U)) * Ok (pureDecimatedGaugeConfig U)) =
                fun U =>
                  F U * Ok (pureDecimatedGaugeConfig U) +
                    ((-1 : ℝ) *
                      ((Ek * Ok) (pureDecimatedGaugeConfig U))) := by
              funext U; dsimp only [Pi.mul_apply]; ring
            rw [hfn]
            unfold rgWeightedCondExpectation
            have hsp_cont : Continuous (fun W : GaugeConfig N (fun α => 2 * M' α) =>
                spliceCoarseBackbone V' W) :=
              continuous_spliceCoarseBackbone_pair_m44.comp
                (Continuous.prodMk (continuous_const (y := V')) continuous_id)
            have hint1 : Integrable (fun W =>
                (F (spliceCoarseBackbone V' W) *
                  Ok (pureDecimatedGaugeConfig (spliceCoarseBackbone V' W))) *
                  w (spliceCoarseBackbone V' W)) (configHaar N (fun α => 2 * M' α)) :=
              (((hF_cont.mul (hOk_cont.comp continuous_pureDecimatedGaugeConfig_m44)).comp
                hsp_cont).mul (hw_cont.comp hsp_cont)).integrable_of_hasCompactSupport
                (HasCompactSupport.of_compactSpace _)
            have hint2 : Integrable (fun W =>
                ((-1 : ℝ) * ((Ek * Ok)
                  (pureDecimatedGaugeConfig (spliceCoarseBackbone V' W)))) *
                  w (spliceCoarseBackbone V' W)) (configHaar N (fun α => 2 * M' α)) :=
              (((continuous_const.mul
                ((hEk_cont.mul hOk_cont).comp continuous_pureDecimatedGaugeConfig_m44)).comp
                hsp_cont).mul (hw_cont.comp hsp_cont)).integrable_of_hasCompactSupport
                (HasCompactSupport.of_compactSpace _)
            have hsplit_int :
                (fun W =>
                  (F (spliceCoarseBackbone V' W) *
                      Ok (pureDecimatedGaugeConfig (spliceCoarseBackbone V' W)) +
                    (-1 : ℝ) * ((Ek * Ok)
                      (pureDecimatedGaugeConfig (spliceCoarseBackbone V' W)))) *
                    w (spliceCoarseBackbone V' W)) =
                fun W =>
                  (F (spliceCoarseBackbone V' W) *
                    Ok (pureDecimatedGaugeConfig (spliceCoarseBackbone V' W))) *
                    w (spliceCoarseBackbone V' W) +
                  ((-1 : ℝ) * ((Ek * Ok)
                    (pureDecimatedGaugeConfig (spliceCoarseBackbone V' W)))) *
                    w (spliceCoarseBackbone V' W) := by
              funext W; ring
            rw [hsplit_int, integral_add hint1 hint2, add_div]
            change rgWeightedCondExpectation w (fun U => F U * Ok (pureDecimatedGaugeConfig U)) V' +
                rgWeightedCondExpectation w
                  ((fun z => (-1 : ℝ) * ((Ek * Ok) z)) ∘ pureDecimatedGaugeConfig) V' = _
            rw [rgWeightedCondExpectation_pullback_mul_m44 hw_cont hw_pos F Ok V',
              (rgWeightedCondExpectation_pullback_m44 hw_cont hw_pos
                (fun z => (-1 : ℝ) * ((Ek * Ok) z)) V').1]
            dsimp only [F', Ok, Ek, Pi.mul_apply, Function.comp_apply]
            ring
          rw [hce_H]
          exact hk_orth hO_cont
        have hpyth_succ : ∀ {G : GaugeConfig N M → ℝ}, Continuous G →
            (weightedExpectation w' (rgWeightedCondVariance w F) +
                iteratedExpectedUVVarianceSum k w' F') +
              weightedExpectation (iteratedPushWeight k w')
                (fun V => (iteratedCondExpectation k w' F' V - G V) ^ 2) =
            weightedExpectation w
              (fun U =>
                (F U - G (pureRGDecimate k (pureDecimatedGaugeConfig U))) ^ 2) := by
          intro G hG_cont
          have h1 := h1step.1 (G := G ∘ pureRGDecimate k)
            (hG_cont.comp (continuous_pureRGDecimate_m44 k))
          have h2 := hk_pyth hG_cont
          rw [add_assoc, h2]
          exact h1
        exact ⟨hkF_cont, hkF_gauge, hsum_nn, htower_succ, horth_succ, htotvar_succ, hpyth_succ⟩

private theorem sliceConnectedCorrelator_abs_le_wilsonVariance_m44
    {N : ℕ} {L : Fin 4 → ℕ} [∀ α, NeZero (L α)] (β : ℝ)
    {A : GaugeConfig N L → ℝ} (hA : Continuous A) (t : ℕ) :
    |sliceConnectedCorrelator N L β A t| ≤ wilsonVariance N L β A := by
  let τz : ZMod (L 0) := (t : ZMod (L 0))
  let μA : ℝ := wilsonExpectation N L β A
  let X : GaugeConfig N L → ℝ := fun U => A U - μA
  let Y : GaugeConfig N L → ℝ := fun U => A (timeShiftConfig τz U) - μA
  have hX_cont : Continuous X := hA.sub continuous_const
  have hY_cont : Continuous Y := (hA.comp (continuous_timeShiftConfig τz)).sub continuous_const
  have hZ_pos : 0 < partitionFunction N L β := partitionFunction_pos N L β
  have hbw_cont : Continuous (boltzmannWeight (N := N) (L := L) β) :=
    continuous_boltzmannWeight β
  have hY_var : wilsonExpectation N L β (fun U => Y U ^ 2) = wilsonVariance N L β A := by
    dsimp only [Y, μA]
    have htr := wilsonExpectation_timeShiftConfig β τz (fun U => (A U - μA) ^ 2)
    exact htr
  -- `2 |X Y| ≤ X² + Y²` pointwise!
  have hpt_pos : ∀ U : GaugeConfig N L,
      2 * (X U * Y U) ≤ X U ^ 2 + Y U ^ 2 := fun U => by
    nlinarith [sq_nonneg (X U - Y U)]
  have hpt_neg : ∀ U : GaugeConfig N L,
      2 * (-(X U * Y U)) ≤ X U ^ 2 + Y U ^ 2 := fun U => by
    nlinarith [sq_nonneg (X U + Y U)]
  have hmono_pos :
      2 * sliceConnectedCorrelator N L β A t ≤ 2 * wilsonVariance N L β A := by
    have hm :
        wilsonExpectation N L β (fun U => 2 * (X U * Y U)) ≤
          wilsonExpectation N L β (fun U => X U ^ 2 + Y U ^ 2) := by
      unfold wilsonExpectation
      refine div_le_div_of_nonneg_right ?_ (le_of_lt hZ_pos)
      exact integral_mono
        (((continuous_const.mul (hX_cont.mul hY_cont)).mul hbw_cont).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _))
        ((((hX_cont.pow 2).add (hY_cont.pow 2)).mul hbw_cont).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _))
        fun U => mul_le_mul_of_nonneg_right (hpt_pos U) (le_of_lt (boltzmannWeight_pos β U))
    rw [wilsonExpectation_const_mul,
      wilsonExpectation_add β
        (f := fun U => X U ^ 2) (g := fun U => Y U ^ 2)
        (hX_cont.pow 2) (hY_cont.pow 2), hY_var] at hm
    change 2 * sliceConnectedCorrelator N L β A t ≤
      wilsonVariance N L β A + wilsonVariance N L β A at hm
    linarith
  have hmono_neg :
      -2 * sliceConnectedCorrelator N L β A t ≤ 2 * wilsonVariance N L β A := by
    have hm :
        wilsonExpectation N L β (fun U => (-2 : ℝ) * (X U * Y U)) ≤
          wilsonExpectation N L β (fun U => X U ^ 2 + Y U ^ 2) := by
      unfold wilsonExpectation
      refine div_le_div_of_nonneg_right ?_ (le_of_lt hZ_pos)
      exact integral_mono
        (((continuous_const.mul (hX_cont.mul hY_cont)).mul hbw_cont).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _))
        ((((hX_cont.pow 2).add (hY_cont.pow 2)).mul hbw_cont).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _))
        fun U => mul_le_mul_of_nonneg_right
          (by linarith [hpt_neg U]) (le_of_lt (boltzmannWeight_pos β U))
    rw [wilsonExpectation_const_mul,
      wilsonExpectation_add β
        (f := fun U => X U ^ 2) (g := fun U => Y U ^ 2)
        (hX_cont.pow 2) (hY_cont.pow 2), hY_var] at hm
    change (-2 : ℝ) * sliceConnectedCorrelator N L β A t ≤
      wilsonVariance N L β A + wilsonVariance N L β A at hm
    linarith
  rw [abs_le]
  exact ⟨by linarith, by linarith⟩

private theorem multiscale_boltzmann_correlator_cascade_m44
    {N : ℕ} (k : ℕ) {M : Fin 4 → ℕ} [∀ α, NeZero (M α)] (β : ℝ)
    {F : GaugeConfig N (rgScaleLattice k M) → ℝ} (hF_cont : Continuous F)
    (hF_gauge : ∀ (Γ : Site4D (rgScaleLattice k M) → SUN N) U, F (gaugeTransform Γ U) = F U) :
    let Lk := rgScaleLattice k M
    let wk := iteratedPushWeight k (boltzmannWeight (N := N) (L := Lk) β)
    let Ek := iteratedCondExpectation k (boltzmannWeight (N := N) (L := Lk) β) F
    let F_IR : GaugeConfig N Lk → ℝ := Ek ∘ pureRGDecimate k
    let F_UV : GaugeConfig N Lk → ℝ := fun U => F U - F_IR U
    wilsonExpectation N Lk β F_UV = 0 ∧
    wilsonVariance N Lk β F_UV =
      iteratedExpectedUVVarianceSum k (boltzmannWeight (N := N) (L := Lk) β) F ∧
    ∀ τ : ℕ,
      sliceConnectedCorrelator N Lk β F (2 ^ k * τ) =
        weightedConnectedCorrelator wk Ek τ +
          sliceConnectedCorrelator N Lk β F_UV (2 ^ k * τ) ∧
      |sliceConnectedCorrelator N Lk β F (2 ^ k * τ) -
          weightedConnectedCorrelator wk Ek τ| ≤
        iteratedExpectedUVVarianceSum k (boltzmannWeight (N := N) (L := Lk) β) F := by
  let Lk := rgScaleLattice k M
  let w0 : GaugeConfig N Lk → ℝ := boltzmannWeight (N := N) (L := Lk) β
  have hw0_cont : Continuous w0 := continuous_boltzmannWeight β
  have hw0_pos : ∀ U : GaugeConfig N Lk, 0 < w0 U := boltzmannWeight_pos β
  have hw0_gauge : ∀ (Γ : Site4D Lk → SUN N) (U : GaugeConfig N Lk),
      w0 (gaugeTransform Γ U) = w0 U := by
    intro Γ U; dsimp only [w0]; unfold boltzmannWeight; rw [wilsonAction_gaugeTransform]
  rcases multiscale_weighted_rg_core_m44 k hw0_cont hw0_pos hw0_gauge with
    ⟨hkw_cont, hkw_pos, _, _, hk_pull, hk_F⟩
  rcases hk_F hF_cont hF_gauge with
    ⟨hEk_cont, _, _, htower, horth, htotvar, hpyth⟩
  let wk := iteratedPushWeight k w0
  let Ek := iteratedCondExpectation k w0 F
  let F_IR : GaugeConfig N Lk → ℝ := Ek ∘ pureRGDecimate k
  let F_UV : GaugeConfig N Lk → ℝ := fun U => F U - F_IR U
  have hFIR_cont : Continuous F_IR := hEk_cont.comp (continuous_pureRGDecimate_m44 k)
  have hFUV_cont : Continuous F_UV := hF_cont.sub hFIR_cont
  have hFUV_mean0 : wilsonExpectation N Lk β F_UV = 0 := by
    have ho := horth (O := fun _ : GaugeConfig N M => (1 : ℝ)) continuous_const
    have hfn : (fun U : GaugeConfig N Lk => (F U - Ek (pureRGDecimate k U)) * 1) = F_UV := by
      funext U; dsimp only [F_UV, F_IR, Function.comp_apply]; ring
    rw [hfn] at ho
    exact ho
  have hFUV_var :
      wilsonVariance N Lk β F_UV = iteratedExpectedUVVarianceSum k w0 F := by
    have hp := hpyth (G := Ek) hEk_cont
    have h0 : weightedExpectation wk (fun V => (Ek V - Ek V) ^ 2) = 0 := by
      have hfn : (fun V : GaugeConfig N M => (Ek V - Ek V) ^ 2) = fun _ => 0 := by
        funext V; ring
      rw [hfn]
      exact weightedExpectation_const_m44 hkw_cont hkw_pos 0
    rw [h0, add_zero] at hp
    unfold wilsonVariance
    rw [hFUV_mean0]
    have hfn : (fun U : GaugeConfig N Lk => (F_UV U - 0) ^ 2) =
        fun U => (F U - Ek (pureRGDecimate k U)) ^ 2 := by
      funext U; dsimp only [F_UV, F_IR, Function.comp_apply]; ring
    rw [hfn]
    exact hp.symm
  refine ⟨hFUV_mean0, hFUV_var, fun τ => ?_⟩
  let t : ℕ := 2 ^ k * τ
  let tz : ZMod (Lk 0) := ((t : ℕ) : ZMod (Lk 0))
  let τz : ZMod (M 0) := ((τ : ℕ) : ZMod (M 0))
  have hFIR_mean : wilsonExpectation N Lk β F_IR = wilsonExpectation N Lk β F := by
    have hpush := (hk_pull hEk_cont).1
    change weightedExpectation w0 F_IR = weightedExpectation wk Ek at hpush
    exact hpush.trans htower.symm
  have hFIR_corr :
      sliceConnectedCorrelator N Lk β F_IR t = weightedConnectedCorrelator wk Ek τ := by
    unfold sliceConnectedCorrelator weightedConnectedCorrelator
    let μ := wilsonExpectation N Lk β F_IR
    have hμ_eq : μ = weightedExpectation wk Ek := (hk_pull hEk_cont).1
    have hFIR_t : ∀ U : GaugeConfig N Lk,
        F_IR (timeShiftConfig tz U) = Ek (timeShiftConfig τz (pureRGDecimate k U)) := by
      intro U
      dsimp only [F_IR, Function.comp_apply, tz, t, τz]
      rw [pureRGDecimate_timeShiftConfig_m44 k τ U]
    have hFIR_t_mean :
        wilsonExpectation N Lk β (fun U => F_IR (timeShiftConfig tz U)) = μ :=
      wilsonExpectation_timeShiftConfig β tz F_IR
    let Prod_c : GaugeConfig N M → ℝ := fun V => Ek V * Ek (timeShiftConfig τz V)
    have hProd_c_cont : Continuous Prod_c :=
      hEk_cont.mul (hEk_cont.comp (continuous_timeShiftConfig τz))
    have hprod_push :
        wilsonExpectation N Lk β (fun U => F_IR U * F_IR (timeShiftConfig tz U)) =
          weightedExpectation wk Prod_c := by
      have hfn : (fun U : GaugeConfig N Lk => F_IR U * F_IR (timeShiftConfig tz U)) =
          Prod_c ∘ pureRGDecimate k := by
        funext U
        change F_IR U * F_IR (timeShiftConfig tz U) =
          Ek (pureRGDecimate k U) * Ek (timeShiftConfig τz (pureRGDecimate k U))
        rw [hFIR_t U]
        rfl
      rw [hfn]
      exact (hk_pull hProd_c_cont).1
    have hexp_split :
        (fun U : GaugeConfig N Lk => (F_IR U - μ) * (F_IR (timeShiftConfig tz U) - μ)) =
        fun U =>
          ((F_IR U * F_IR (timeShiftConfig tz U) + (-μ) * F_IR U) +
            (-μ) * F_IR (timeShiftConfig tz U)) + (μ ^ 2 : ℝ) * (1 : ℝ) := by
      funext U; ring
    change wilsonExpectation N Lk β
      (fun U => (F_IR U - μ) * (F_IR (timeShiftConfig tz U) - μ)) = _
    rw [hexp_split,
      wilsonExpectation_add β
        (f := fun U =>
          (F_IR U * F_IR (timeShiftConfig tz U) + (-μ) * F_IR U) +
            (-μ) * F_IR (timeShiftConfig tz U))
        (g := fun _ => (μ ^ 2 : ℝ) * (1 : ℝ))
        (((hFIR_cont.mul (hFIR_cont.comp (continuous_timeShiftConfig tz))).add
          (continuous_const.mul hFIR_cont)).add
          (continuous_const.mul (hFIR_cont.comp (continuous_timeShiftConfig tz))))
        continuous_const,
      wilsonExpectation_add β
        (f := fun U => F_IR U * F_IR (timeShiftConfig tz U) + (-μ) * F_IR U)
        (g := fun U => (-μ) * F_IR (timeShiftConfig tz U))
        ((hFIR_cont.mul (hFIR_cont.comp (continuous_timeShiftConfig tz))).add
          (continuous_const.mul hFIR_cont))
        (continuous_const.mul (hFIR_cont.comp (continuous_timeShiftConfig tz))),
      wilsonExpectation_add β
        (f := fun U => F_IR U * F_IR (timeShiftConfig tz U))
        (g := fun U => (-μ) * F_IR U)
        (hFIR_cont.mul (hFIR_cont.comp (continuous_timeShiftConfig tz)))
        (continuous_const.mul hFIR_cont),
      wilsonExpectation_const_mul, wilsonExpectation_const_mul, wilsonExpectation_const_mul,
      hprod_push, hFIR_t_mean]
    have hone : wilsonExpectation N Lk β (fun _ => (1 : ℝ)) = 1 :=
      weightedExpectation_const_m44 hw0_cont hw0_pos 1
    rw [hone]
    change (weightedExpectation wk Prod_c + -μ * μ + -μ * μ) + μ ^ 2 * 1 =
      weightedExpectation wk Prod_c - (weightedExpectation wk Ek) ^ 2
    rw [← hμ_eq]
    ring
  -- Cross-terms `(F_UV) * (F_IR_t - μ)` and `(F_IR - μ) * (F_UV_t)` both vanish!
  let μ := wilsonExpectation N Lk β F
  have hcross1 :
      wilsonExpectation N Lk β
        (fun U => F_UV U * (F_IR (timeShiftConfig tz U) - μ)) = 0 := by
    let O₁ : GaugeConfig N M → ℝ := fun V => Ek (timeShiftConfig τz V) - μ
    have hO₁_cont : Continuous O₁ :=
      (hEk_cont.comp (continuous_timeShiftConfig τz)).sub continuous_const
    have hfn :
        (fun U : GaugeConfig N Lk => F_UV U * (F_IR (timeShiftConfig tz U) - μ)) =
        fun U => F_UV U * O₁ (pureRGDecimate k U) := by
      funext U
      dsimp only [O₁, F_IR, Function.comp_apply, tz, t, τz]
      rw [pureRGDecimate_timeShiftConfig_m44 k τ U]
    rw [hfn]
    exact horth hO₁_cont
  have hcross2 :
      wilsonExpectation N Lk β
        (fun U => (F_IR U - μ) * F_UV (timeShiftConfig tz U)) = 0 := by
    rw [← wilsonExpectation_timeShiftConfig β (-tz)
      (fun U => (F_IR U - μ) * F_UV (timeShiftConfig tz U))]
    let O₂ : GaugeConfig N M → ℝ := fun V => Ek (timeShiftConfig (-τz) V) - μ
    have hO₂_cont : Continuous O₂ :=
      (hEk_cont.comp (continuous_timeShiftConfig (-τz))).sub continuous_const
    have hfn :
        (fun U : GaugeConfig N Lk =>
          (F_IR (timeShiftConfig (-tz) U) - μ) *
            F_UV (timeShiftConfig tz (timeShiftConfig (-tz) U))) =
        fun U => F_UV U * O₂ (pureRGDecimate k U) := by
      funext U
      rw [timeShiftConfig_add, neg_add_cancel, timeShiftConfig_zero]
      dsimp only [O₂, F_IR, Function.comp_apply, tz, t, τz]
      rw [pureRGDecimate_timeShiftConfig_neg_m44 k τ U]
      ring
    rw [hfn]
    exact horth hO₂_cont
  have hcorr_split :
      sliceConnectedCorrelator N Lk β F t =
        weightedConnectedCorrelator wk Ek τ +
          sliceConnectedCorrelator N Lk β F_UV t := by
    rw [← hFIR_corr]
    unfold sliceConnectedCorrelator
    rw [hFIR_mean, hFUV_mean0]
    change wilsonExpectation N Lk β
        (fun U => (F U - μ) * (F (timeShiftConfig tz U) - μ)) =
      wilsonExpectation N Lk β
        (fun U => (F_IR U - μ) * (F_IR (timeShiftConfig tz U) - μ)) +
      wilsonExpectation N Lk β
        (fun U => (F_UV U - 0) * (F_UV (timeShiftConfig tz U) - 0))
    let f_ir : GaugeConfig N Lk → ℝ :=
      fun U => (F_IR U - μ) * (F_IR (timeShiftConfig tz U) - μ)
    let f_uv : GaugeConfig N Lk → ℝ :=
      fun U => (F_UV U - 0) * (F_UV (timeShiftConfig tz U) - 0)
    let f_1 : GaugeConfig N Lk → ℝ :=
      fun U => F_UV U * (F_IR (timeShiftConfig tz U) - μ)
    let f_2 : GaugeConfig N Lk → ℝ :=
      fun U => (F_IR U - μ) * F_UV (timeShiftConfig tz U)
    have hpt :
        (fun U : GaugeConfig N Lk => (F U - μ) * (F (timeShiftConfig tz U) - μ)) =
        fun U => ((f_ir U + f_uv U) + f_1 U) + f_2 U := by
      funext U
      dsimp only [f_ir, f_uv, f_1, f_2, F_UV]
      ring
    have c_ir : Continuous f_ir :=
      (hFIR_cont.sub continuous_const).mul
        ((hFIR_cont.comp (continuous_timeShiftConfig tz)).sub continuous_const)
    have c_uv : Continuous f_uv :=
      (hFUV_cont.sub continuous_const).mul
        ((hFUV_cont.comp (continuous_timeShiftConfig tz)).sub continuous_const)
    have c_1 : Continuous f_1 :=
      hFUV_cont.mul ((hFIR_cont.comp (continuous_timeShiftConfig tz)).sub continuous_const)
    have c_2 : Continuous f_2 :=
      (hFIR_cont.sub continuous_const).mul (hFUV_cont.comp (continuous_timeShiftConfig tz))
    rw [hpt,
      wilsonExpectation_add β
        (f := fun U => (f_ir U + f_uv U) + f_1 U) (g := f_2)
        ((c_ir.add c_uv).add c_1) c_2,
      wilsonExpectation_add β
        (f := fun U => f_ir U + f_uv U) (g := f_1)
        (c_ir.add c_uv) c_1,
      wilsonExpectation_add β (f := f_ir) (g := f_uv) c_ir c_uv,
      hcross1, hcross2]
    ring
  refine ⟨hcorr_split, ?_⟩
  have hdiff :
      sliceConnectedCorrelator N Lk β F t - weightedConnectedCorrelator wk Ek τ =
        sliceConnectedCorrelator N Lk β F_UV t := by linarith
  rw [hdiff, ← hFUV_var]
  exact sliceConnectedCorrelator_abs_le_wilsonVariance_m44 β hFUV_cont t

/-- **Flagship Theorem 3 (Arbitrary-Depth `k`-Scale Cast-Free Wilson–Balaban Effective-RG
Martingale Tower, Law of Total Variance, Pythagorean Variational Principle, and Macroscopic-Lag
`2^k · τ` Orthogonal Temporal Correlator Cascade)**:
1. **Exact `k`-Scale Cast-Free Geometric & Equivariance Identities**:
   - `rgScaleLattice k M α = dyadicLattice k M α` for every `k : ℕ` and `α : Fin 4`;
   - `pureRGDecimate k` and `prolongRGScale k` are continuous, `prolongRGScale k` is an exact
     global right inverse (`pureRGDecimate k (prolongRGScale k V) = V` for every `V`),
     `pureRGDecimate k` intertwines fine gauge transformations onto coarse gauge transformations,
     and `pureRGDecimate k` maps `2^k · τ` fine Euclidean time shifts directly to `τ` coarse time
     shifts (`pureRGDecimate k (timeShiftConfig (2^k * τ) U) = timeShiftConfig τ (pureRGDecimate k U)`).
2. **All-Scale (`k : ℕ`) Effective Density Conservation, Martingale Tower Law, `L²(μ_w)`
   Orthogonality, Law of Total Variance, and Pythagorean Variational Identity**:
   For every scale depth `k : ℕ` and every continuous, strictly positive, gauge-invariant density
   `w : GaugeConfig N (rgScaleLattice k M) → ℝ`:
   - `iteratedPushWeight k w` is continuous, strictly positive, `SU(N)^M` gauge-invariant, and
     conserves the partition function
     `∫ V, iteratedPushWeight k w V ∂(configHaar N M) = ∫ U, w U ∂(configHaar N (rgScaleLattice k M))`;
   - For every continuous coarse observable `O : GaugeConfig N M → ℝ`,
     `weightedExpectation w (O ∘ pureRGDecimate k) = weightedExpectation (iteratedPushWeight k w) O`
     and `iteratedCondExpectation k w (O ∘ pureRGDecimate k) V = O V`;
   - For every continuous gauge-invariant observable `F : GaugeConfig N (rgScaleLattice k M) → ℝ`,
     `iteratedCondExpectation k w F` is continuous and `SU(N)^M` gauge-invariant,
     `0 ≤ iteratedExpectedUVVarianceSum k w F`,
     `weightedExpectation w F = weightedExpectation (iteratedPushWeight k w) (iteratedCondExpectation k w F)`
     (**`k`-scale Tower Law**),
     `weightedExpectation w ((F - iteratedCondExpectation k w F ∘ pureRGDecimate k) * (O ∘ pureRGDecimate k)) = 0`
     (**`k`-scale `L²(μ_w)` Orthogonality**),
     `weightedVariance w F = weightedVariance (iteratedPushWeight k w) (iteratedCondExpectation k w F) + iteratedExpectedUVVarianceSum k w F`
     (**`k`-scale Martingale Law of Total Variance**), and for every continuous coarse `G`,
     `iteratedExpectedUVVarianceSum k w F + weightedExpectation (iteratedPushWeight k w) ((iteratedCondExpectation k w F - G)²) = weightedExpectation w ((F - G ∘ pureRGDecimate k)²)`
     (**`k`-scale Pythagorean Variational Identity**).
3. **Exact `k`-Scale Macroscopic-Lag (`2^k · τ`) Orthogonal Wilson Temporal Correlator Cascade**:
   Specializing `w = boltzmannWeight β` on `rgScaleLattice k M`, for every continuous
   gauge-invariant `F` and every coarse integer lag `τ : ℕ`:
   - `sliceConnectedCorrelator N (rgScaleLattice k M) β F (2^k * τ) = weightedConnectedCorrelator (iteratedPushWeight k (boltzmannWeight β)) (iteratedCondExpectation k (boltzmannWeight β) F) τ + sliceConnectedCorrelator N (rgScaleLattice k M) β (F - iteratedCondExpectation k (boltzmannWeight β) F ∘ pureRGDecimate k) (2^k * τ)`,
   - `|sliceConnectedCorrelator N (rgScaleLattice k M) β F (2^k * τ) - weightedConnectedCorrelator (iteratedPushWeight k (boltzmannWeight β)) (iteratedCondExpectation k (boltzmannWeight β) F) τ| ≤ iteratedExpectedUVVarianceSum k (boltzmannWeight β) F`. -/
theorem multiscaleEffectiveRG_martingale_variance_and_correlator_cascade
    {N : ℕ} (k : ℕ) {M : Fin 4 → ℕ} [∀ α, NeZero (M α)] :
    ((∀ α : Fin 4, rgScaleLattice k M α = dyadicLattice k M α) ∧
      Continuous (pureRGDecimate (N := N) (M := M) k) ∧
      Continuous (prolongRGScale (N := N) (M := M) k) ∧
      (∀ V : GaugeConfig N M, pureRGDecimate k (prolongRGScale k V) = V) ∧
      (∀ (Γ : Site4D (rgScaleLattice k M) → SUN N)
         (U : GaugeConfig N (rgScaleLattice k M)),
        ∃ γ_c : Site4D M → SUN N,
          pureRGDecimate k (gaugeTransform Γ U) = gaugeTransform γ_c (pureRGDecimate k U)) ∧
      (∀ (τ : ℕ) (U : GaugeConfig N (rgScaleLattice k M)),
        pureRGDecimate k
            (timeShiftConfig (((2 ^ k * τ : ℕ) : ZMod (rgScaleLattice k M 0))) U) =
          timeShiftConfig ((τ : ZMod (M 0))) (pureRGDecimate k U))) ∧
    (∀ {w : GaugeConfig N (rgScaleLattice k M) → ℝ},
      Continuous w → (∀ U, 0 < w U) →
      (∀ (Γ : Site4D (rgScaleLattice k M) → SUN N) U, w (gaugeTransform Γ U) = w U) →
        Continuous (iteratedPushWeight k w) ∧
        (∀ V : GaugeConfig N M, 0 < iteratedPushWeight k w V) ∧
        (∫ V : GaugeConfig N M, iteratedPushWeight k w V ∂(configHaar N M)) =
          (∫ U : GaugeConfig N (rgScaleLattice k M),
            w U ∂(configHaar N (rgScaleLattice k M))) ∧
        (∀ (γ_c : Site4D M → SUN N) (V : GaugeConfig N M),
          iteratedPushWeight k w (gaugeTransform γ_c V) = iteratedPushWeight k w V) ∧
        (∀ {O : GaugeConfig N M → ℝ}, Continuous O →
          weightedExpectation w (O ∘ pureRGDecimate k) =
            weightedExpectation (iteratedPushWeight k w) O ∧
          ∀ V : GaugeConfig N M,
            iteratedCondExpectation k w (O ∘ pureRGDecimate k) V = O V) ∧
        (∀ {F : GaugeConfig N (rgScaleLattice k M) → ℝ},
          Continuous F →
          (∀ (Γ : Site4D (rgScaleLattice k M) → SUN N) U, F (gaugeTransform Γ U) = F U) →
          Continuous (iteratedCondExpectation k w F) ∧
          (∀ (γ_c : Site4D M → SUN N) (V : GaugeConfig N M),
            iteratedCondExpectation k w F (gaugeTransform γ_c V) =
              iteratedCondExpectation k w F V) ∧
          0 ≤ iteratedExpectedUVVarianceSum k w F ∧
          weightedExpectation w F =
            weightedExpectation (iteratedPushWeight k w) (iteratedCondExpectation k w F) ∧
          (∀ {O : GaugeConfig N M → ℝ}, Continuous O →
            weightedExpectation w
              (fun U =>
                (F U - iteratedCondExpectation k w F (pureRGDecimate k U)) *
                  O (pureRGDecimate k U)) = 0) ∧
          weightedVariance w F =
            weightedVariance (iteratedPushWeight k w) (iteratedCondExpectation k w F) +
              iteratedExpectedUVVarianceSum k w F ∧
          (∀ {G : GaugeConfig N M → ℝ}, Continuous G →
            iteratedExpectedUVVarianceSum k w F +
                weightedExpectation (iteratedPushWeight k w)
                  (fun V => (iteratedCondExpectation k w F V - G V) ^ 2) =
              weightedExpectation w
                (fun U => (F U - G (pureRGDecimate k U)) ^ 2)))) ∧
    (∀ (β : ℝ) {F : GaugeConfig N (rgScaleLattice k M) → ℝ},
      Continuous F →
      (∀ (Γ : Site4D (rgScaleLattice k M) → SUN N) U, F (gaugeTransform Γ U) = F U) →
        let Lk := rgScaleLattice k M
        let wk := iteratedPushWeight k (boltzmannWeight (N := N) (L := Lk) β)
        let Ek := iteratedCondExpectation k (boltzmannWeight (N := N) (L := Lk) β) F
        let F_UV : GaugeConfig N Lk → ℝ := fun U => F U - Ek (pureRGDecimate k U)
        wilsonExpectation N Lk β F_UV = 0 ∧
        wilsonVariance N Lk β F_UV =
          iteratedExpectedUVVarianceSum k (boltzmannWeight (N := N) (L := Lk) β) F ∧
        ∀ τ : ℕ,
          sliceConnectedCorrelator N Lk β F (2 ^ k * τ) =
            weightedConnectedCorrelator wk Ek τ +
              sliceConnectedCorrelator N Lk β F_UV (2 ^ k * τ) ∧
          |sliceConnectedCorrelator N Lk β F (2 ^ k * τ) -
              weightedConnectedCorrelator wk Ek τ| ≤
            iteratedExpectedUVVarianceSum k (boltzmannWeight (N := N) (L := Lk) β) F) :=
  ⟨⟨fun α => rgScaleLattice_eq_dyadicLattice_m44 k M α,
      continuous_pureRGDecimate_m44 k,
      continuous_prolongRGScale_m44 k,
      pureRGDecimate_prolongRGScale_m44 k,
      pureRGDecimate_gaugeTransform_m44 k,
      pureRGDecimate_timeShiftConfig_m44 k⟩,
    fun hw_cont hw_pos hw_gauge =>
      multiscale_weighted_rg_core_m44 k hw_cont hw_pos hw_gauge,
    fun β {_F} hF_cont hF_gauge =>
      multiscale_boltzmann_correlator_cascade_m44 k β hF_cont hF_gauge⟩

/-! ## Section 4: Multi-Scale Block-Axial Gauge Telescope (`multiscaleBlockAxialGaugeFix`), `4^k`
Pure-Decimation Action Stability, and 4D-Volume-Uniform (`M`-Independent) Constructive
`O_{N, k}(β⁻¹)` Multi-Scale Conditional Variance & Macroscopic-Lag Correlator Convergence -/

/-- `2^k`-sublattice coarse-site embedding `Site4D M → Site4D (rgScaleLattice k M)` iterating
`embedEvenSite` across `k` dyadic scales. -/
def embedRGScaleSite :
    ∀ (k : ℕ) {M : Fin 4 → ℕ}, Site4D M → Site4D (rgScaleLattice k M)
  | 0, _, y => y
  | k + 1, _, y => embedEvenSite (embedRGScaleSite k y)

/-- `k`-scale recursively composed Balaban block-axial corner gauge frame
`Site4D (rgScaleLattice k M) → SUN N` trivializing intra-block tree fluctuations across `k`
successive `2×` dyadic scales. -/
def multiscaleCornerHolonomy {N : ℕ} :
    ∀ (k : ℕ) {M : Fin 4 → ℕ},
      GaugeConfig N (rgScaleLattice k M) → (Site4D (rgScaleLattice k M) → SUN N)
  | 0, _, _ => fun _ => 1
  | k + 1, _, U =>
      fun x =>
        prolongCoarseGauge
          (multiscaleCornerHolonomy k (pureDecimatedGaugeConfig U)) x *
          blockCornerHolonomy U x

/-- `k`-scale Balaban block-axial gauge-fixed configuration
`gaugeTransform (multiscaleCornerHolonomy k U) U` on `GaugeConfig N (rgScaleLattice k M)`. -/
def multiscaleBlockAxialGaugeFix {N : ℕ} (k : ℕ) {M : Fin 4 → ℕ}
    (U : GaugeConfig N (rgScaleLattice k M)) : GaugeConfig N (rgScaleLattice k M) :=
  gaugeTransform (multiscaleCornerHolonomy k U) U

private theorem shiftSite_comm_m44 {L : Fin 4 → ℕ}
    (x : Site4D L) (μ ν : Fin 4) :
    shiftSite (shiftSite x μ) ν = shiftSite (shiftSite x ν) μ := by
  by_cases hμν : μ = ν
  · subst hμν; rfl
  · unfold shiftSite
    have h1 : Function.update x μ (x μ + 1) ν = x ν := Function.update_of_ne (Ne.symm hμν) _ _
    have h2 : Function.update x ν (x ν + 1) μ = x μ := Function.update_of_ne hμν _ _
    rw [h1, h2]
    exact Function.update_comm hμν (x μ + 1) (x ν + 1) x

private def tileFineSite_m44 {M : Fin 4 → ℕ}
    (y : Site4D M) (μ ν : Fin 4) (b : Fin 2 × Fin 2) :
    Site4D (fun α => 2 * M α) :=
  let s1 := if b.1.val = 1 then shiftSite (embedEvenSite y) μ else embedEvenSite y
  if b.2.val = 1 then shiftSite s1 ν else s1

private def tileFinePlaq_m44 {M : Fin 4 → ℕ}
    (pb : Plaquette4D M × (Fin 2 × Fin 2)) :
    Plaquette4D (fun α => 2 * M α) :=
  ⟨(tileFineSite_m44 pb.1.1.1 pb.1.1.2.1 pb.1.1.2.2 pb.2, pb.1.1.2), pb.1.2⟩

private theorem tileFineSite_coarse_and_parity_m44
    {M : Fin 4 → ℕ} [∀ α, NeZero (M α)]
    (y : Site4D M) {μ ν : Fin 4} (hμν : μ ≠ ν) (b : Fin 2 × Fin 2) :
    blockCoarseSite (tileFineSite_m44 y μ ν b) = y ∧
    (tileFineSite_m44 y μ ν b μ).val % 2 = b.1.val ∧
    (tileFineSite_m44 y μ ν b ν).val % 2 = b.2.val := by
  have hb1 : b.1.val = 0 ∨ b.1.val = 1 := by have := b.1.isLt; omega
  have hb2 : b.2.val = 0 ∨ b.2.val = 1 := by have := b.2.isLt; omega
  unfold tileFineSite_m44
  rcases hb1 with h1 | h1 <;> rcases hb2 with h2 | h2
  · simp only [h1, h2, Nat.reduceEqDiff, ↓reduceIte]
    refine ⟨blockCoarseSite_embedEvenSite_m44 y, ?_, ?_⟩ <;>
      (rw [embedEvenSite_val_m44]; omega)
  · simp only [h1, h2, Nat.reduceEqDiff, ↓reduceIte]
    have hevν : (embedEvenSite y ν).val % 2 = 0 := by rw [embedEvenSite_val_m44]; omega
    refine ⟨(blockCoarseSite_shift_of_even_m44 hevν).trans
        (blockCoarseSite_embedEvenSite_m44 y), ?_, ?_⟩
    · rw [shift_embedEvenSite_val_m44]; simp only [hμν, ↓reduceIte]; omega
    · rw [shift_embedEvenSite_val_m44]; simp only [↓reduceIte]; omega
  · simp only [h1, h2, Nat.reduceEqDiff, ↓reduceIte]
    have hevμ : (embedEvenSite y μ).val % 2 = 0 := by rw [embedEvenSite_val_m44]; omega
    refine ⟨(blockCoarseSite_shift_of_even_m44 hevμ).trans
        (blockCoarseSite_embedEvenSite_m44 y), ?_, ?_⟩
    · rw [shift_embedEvenSite_val_m44]; simp only [↓reduceIte]; omega
    · rw [shift_embedEvenSite_val_m44]; simp only [hμν.symm, ↓reduceIte]; omega
  · simp only [h1, h2, ↓reduceIte]
    have hevμ : (embedEvenSite y μ).val % 2 = 0 := by rw [embedEvenSite_val_m44]; omega
    have hev1ν : (shiftSite (embedEvenSite y) μ ν).val % 2 = 0 := by
      rw [shift_embedEvenSite_val_m44]; simp only [hμν.symm, ↓reduceIte]; omega
    refine ⟨(blockCoarseSite_shift_of_even_m44 hev1ν).trans
        ((blockCoarseSite_shift_of_even_m44 hevμ).trans
          (blockCoarseSite_embedEvenSite_m44 y)), ?_, ?_⟩
    · have hs : shiftSite (shiftSite (embedEvenSite y) μ) ν μ =
          shiftSite (embedEvenSite y) μ μ := by
        simp [shiftSite, Function.update_of_ne hμν]
      rw [hs, shift_embedEvenSite_val_m44]; simp only [↓reduceIte]; omega
    · have hs : shiftSite (shiftSite (embedEvenSite y) μ) ν ν =
          shiftSite (embedEvenSite y) ν ν := by
        rw [shiftSite_comm_m44]
        simp [shiftSite, Function.update_of_ne hμν.symm]
      rw [hs, shift_embedEvenSite_val_m44]; simp only [↓reduceIte]; omega

private theorem tileFinePlaq_injective_m44 {M : Fin 4 → ℕ} [∀ α, NeZero (M α)] :
    Function.Injective (tileFinePlaq_m44 (M := M)) := by
  rintro ⟨⟨⟨y₁, μ₁, ν₁⟩, h₁⟩, b₁, c₁⟩ ⟨⟨⟨y₂, μ₂, ν₂⟩, h₂⟩, b₂, c₂⟩ heq
  have hval := congrArg Subtype.val heq
  have hsite := congrArg Prod.fst hval
  have hplane := congrArg Prod.snd hval
  have hμ : μ₁ = μ₂ := congrArg Prod.fst hplane
  have hν : ν₁ = ν₂ := congrArg Prod.snd hplane
  subst hμ; subst hν
  dsimp only [tileFinePlaq_m44] at hsite
  have hne : μ₁ ≠ ν₁ := ne_of_lt h₁
  rcases tileFineSite_coarse_and_parity_m44 y₁ hne (b₁, c₁) with ⟨hy₁, hb₁, hc₁⟩
  rcases tileFineSite_coarse_and_parity_m44 y₂ hne (b₂, c₂) with ⟨hy₂, hb₂, hc₂⟩
  have hy : y₁ = y₂ := by rw [← hy₁, hsite, hy₂]
  subst hy
  have hb : b₁ = b₂ := Fin.ext (by rw [← hb₁, hsite, hb₂])
  have hc : c₁ = c₂ := Fin.ext (by rw [← hc₁, hsite, hc₂])
  subst hb; subst hc
  rfl

private theorem wilsonAction_eq_sum_frobNormSq_m44
    {N : ℕ} (hN1 : 1 ≤ N) {L : Fin 4 → ℕ} [∀ α, NeZero (L α)]
    (β : ℝ) (U : GaugeConfig N L) :
    wilsonAction β U =
      (β / (2 * (N : ℝ))) *
        ∑ p : Plaquette4D L, frobNormSq ((plaquetteHolonomy U p).1 - 1) := by
  unfold wilsonAction
  have hpt : ∀ p : Plaquette4D L,
      1 - (plaquetteHolonomy U p).1.trace.re / (N : ℝ) =
        (1 / (2 * (N : ℝ))) * frobNormSq ((plaquetteHolonomy U p).1 - 1) := by
    intro p
    rw [plaquetteDefect_eq_frobNormSq_div hN1 (plaquetteHolonomy U p)]
    ring
  simp_rw [hpt, ← Finset.mul_sum]
  ring

private theorem wilsonAction_pureDecimatedGaugeConfig_le_four_mul_m44
    {N : ℕ} (hN1 : 1 ≤ N) {M : Fin 4 → ℕ} [∀ α, NeZero (M α)]
    {β : ℝ} (hβ : 0 ≤ β) (U : GaugeConfig N (fun α => 2 * M α)) :
    wilsonAction β (pureDecimatedGaugeConfig U) ≤ 4 * wilsonAction β U := by
  rw [wilsonAction_eq_sum_frobNormSq_m44 hN1 β (pureDecimatedGaugeConfig U),
    wilsonAction_eq_sum_frobNormSq_m44 hN1 β U]
  have hcoeff_nn : 0 ≤ β / (2 * (N : ℝ)) :=
    div_nonneg hβ (by positivity)
  have hpc_le : ∀ pc : Plaquette4D M,
      frobNormSq ((plaquetteHolonomy (pureDecimatedGaugeConfig U) pc).1 - 1) ≤
        4 * ∑ b : Fin 2 × Fin 2,
          frobNormSq ((plaquetteHolonomy U (tileFinePlaq_m44 (pc, b))).1 - 1) := by
    intro ⟨⟨y, μ, ν⟩, hμν⟩
    let x00 := embedEvenSite y
    let x10 := shiftSite x00 μ
    let x01 := shiftSite x00 ν
    let x11 := shiftSite x10 ν
    let p00 : Plaquette4D (fun α => 2 * M α) := ⟨(x00, (μ, ν)), hμν⟩
    let p10 : Plaquette4D (fun α => 2 * M α) := ⟨(x10, (μ, ν)), hμν⟩
    let p01 : Plaquette4D (fun α => 2 * M α) := ⟨(x01, (μ, ν)), hμν⟩
    let p11 : Plaquette4D (fun α => 2 * M α) := ⟨(x11, (μ, ν)), hμν⟩
    let a0 := U (x00, μ)
    let v0 := U (x10, ν)
    let d0 := U (x00, ν)
    let Q1 := a0 * plaquetteHolonomy U p10 * a0⁻¹
    let Q2 := (a0 * v0) * plaquetteHolonomy U p11 * (a0 * v0)⁻¹
    let Q3 := plaquetteHolonomy U p00
    let Q4 := d0 * plaquetteHolonomy U p01 * d0⁻¹
    have hlasso :
        plaquetteHolonomy (pureDecimatedGaugeConfig U) ⟨(y, (μ, ν)), hμν⟩ =
          Q1 * Q2 * Q3 * Q4 := by
      have hs_top :
          shiftSite (shiftSite (shiftSite (embedEvenSite y) ν) ν) μ =
            shiftSite (shiftSite (shiftSite (embedEvenSite y) μ) ν) ν := by
        rw [shiftSite_comm_m44 (shiftSite (embedEvenSite y) ν) ν μ,
          shiftSite_comm_m44 (embedEvenSite y) ν μ]
      have hs_right :
          shiftSite (shiftSite (shiftSite (embedEvenSite y) μ) μ) ν =
            shiftSite (shiftSite (shiftSite (embedEvenSite y) μ) ν) μ :=
        shiftSite_comm_m44 (shiftSite (embedEvenSite y) μ) μ ν
      have hs_mid :
          shiftSite (shiftSite (embedEvenSite y) ν) μ =
            shiftSite (shiftSite (embedEvenSite y) μ) ν :=
        shiftSite_comm_m44 (embedEvenSite y) ν μ
      dsimp only [Q1, Q2, Q3, Q4, a0, v0, d0, p00, p10, p01, p11]
      unfold plaquetteHolonomy pureDecimatedGaugeConfig
      dsimp only [x00, x10, x01, x11]
      rw [← shift_shift_embedEvenSite_m44 y μ,
        ← shift_shift_embedEvenSite_m44 y ν,
        hs_right, hs_top, hs_mid]
      group
    rw [hlasso]
    have h1_prod : (1 : Matrix (Fin N) (Fin N) ℂ) = ((1 * 1 * 1 * 1 : SUN N)).1 := by
      simp
    conv_lhs => rw [h1_prod]
    have h4 := frobNormSq_four_prod_sub_le_m44 Q1 Q2 Q3 Q4 1 1 1 1
    have hq1 : frobNormSq (Q1.1 - (1 : SUN N).1) = frobNormSq ((plaquetteHolonomy U p10).1 - 1) := by
      have h1 : (1 : SUN N).1 = (a0 * 1 * a0⁻¹).1 := by simp
      rw [h1]; exact frobNormSq_conj_sub_m44 a0 (plaquetteHolonomy U p10) 1
    have hq2 : frobNormSq (Q2.1 - (1 : SUN N).1) = frobNormSq ((plaquetteHolonomy U p11).1 - 1) := by
      have h1 : (1 : SUN N).1 = ((a0 * v0) * 1 * (a0 * v0)⁻¹).1 := by simp
      rw [h1]; exact frobNormSq_conj_sub_m44 (a0 * v0) (plaquetteHolonomy U p11) 1
    have hq3 : frobNormSq (Q3.1 - (1 : SUN N).1) = frobNormSq ((plaquetteHolonomy U p00).1 - 1) := rfl
    have hq4 : frobNormSq (Q4.1 - (1 : SUN N).1) = frobNormSq ((plaquetteHolonomy U p01).1 - 1) := by
      have h1 : (1 : SUN N).1 = (d0 * 1 * d0⁻¹).1 := by simp
      rw [h1]; exact frobNormSq_conj_sub_m44 d0 (plaquetteHolonomy U p01) 1
    rw [hq1, hq2, hq3, hq4] at h4
    have hsum4 :
        (∑ b : Fin 2 × Fin 2,
          frobNormSq ((plaquetteHolonomy U
            (tileFinePlaq_m44 (⟨(y, (μ, ν)), hμν⟩, b))).1 - 1)) =
        frobNormSq ((plaquetteHolonomy U p00).1 - 1) +
          frobNormSq ((plaquetteHolonomy U p01).1 - 1) +
          (frobNormSq ((plaquetteHolonomy U p10).1 - 1) +
            frobNormSq ((plaquetteHolonomy U p11).1 - 1)) := by
      rw [Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
      rfl
    rw [hsum4]
    linarith
  have hsum_pc := Finset.sum_le_sum (s := (Finset.univ : Finset (Plaquette4D M)))
    fun pc _ => hpc_le pc
  rw [← Finset.mul_sum] at hsum_pc
  have hprod_tile :
      (∑ pc : Plaquette4D M, ∑ b : Fin 2 × Fin 2,
        frobNormSq ((plaquetteHolonomy U (tileFinePlaq_m44 (pc, b))).1 - 1)) =
      ∑ pb : Plaquette4D M × (Fin 2 × Fin 2),
        frobNormSq ((plaquetteHolonomy U (tileFinePlaq_m44 pb)).1 - 1) :=
    (Fintype.sum_prod_type (α₁ := Plaquette4D M) (α₂ := Fin 2 × Fin 2)
      (f := fun pb : Plaquette4D M × (Fin 2 × Fin 2) =>
        frobNormSq ((plaquetteHolonomy U (tileFinePlaq_m44 pb)).1 - 1))).symm
  rw [hprod_tile] at hsum_pc
  have hinj_sum :
      (∑ pb : Plaquette4D M × (Fin 2 × Fin 2),
          frobNormSq ((plaquetteHolonomy U (tileFinePlaq_m44 pb)).1 - 1)) ≤
        ∑ p : Plaquette4D (fun α => 2 * M α),
          frobNormSq ((plaquetteHolonomy U p).1 - 1) := by
    rw [← Finset.sum_image
      (f := fun p : Plaquette4D (fun α => 2 * M α) =>
        frobNormSq ((plaquetteHolonomy U p).1 - 1))
      (fun a _ b _ h => tileFinePlaq_injective_m44 h)]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun _ _ _ => frobNormSq_nonneg _)
  have htotal :
      (∑ pc : Plaquette4D M,
          frobNormSq ((plaquetteHolonomy (pureDecimatedGaugeConfig U) pc).1 - 1)) ≤
        4 * ∑ p : Plaquette4D (fun α => 2 * M α),
          frobNormSq ((plaquetteHolonomy U p).1 - 1) :=
    le_trans hsum_pc (mul_le_mul_of_nonneg_left hinj_sum (by norm_num))
  have hm := mul_le_mul_of_nonneg_left htotal hcoeff_nn
  linarith

private theorem wilsonAction_pureRGDecimate_le_four_pow_m44
    {N : ℕ} (hN1 : 1 ≤ N) (k : ℕ) {M : Fin 4 → ℕ} [∀ α, NeZero (M α)]
    {β : ℝ} (hβ : 0 ≤ β) :
    ∀ U : GaugeConfig N (rgScaleLattice k M),
      wilsonAction β (pureRGDecimate k U) ≤ ((4 : ℝ) ^ k) * wilsonAction β U := by
  induction k with
  | zero =>
      dsimp only [rgScaleLattice, pureRGDecimate]
      intro U
      simp
  | succ k ih =>
      dsimp only [rgScaleLattice, pureRGDecimate]
      intro U
      have h1 := ih (pureDecimatedGaugeConfig U)
      have h2 := wilsonAction_pureDecimatedGaugeConfig_le_four_mul_m44 hN1 hβ U
      calc wilsonAction β (pureRGDecimate k (pureDecimatedGaugeConfig U))
          ≤ ((4 : ℝ) ^ k) * wilsonAction β (pureDecimatedGaugeConfig U) := h1
        _ ≤ ((4 : ℝ) ^ k) * (4 * wilsonAction β U) :=
            mul_le_mul_of_nonneg_left h2 (by positivity)
        _ = ((4 : ℝ) ^ (k + 1)) * wilsonAction β U := by rw [pow_succ]; ring

private theorem continuous_multiscaleCornerHolonomy_m44
    {N : ℕ} (k : ℕ) {M : Fin 4 → ℕ} :
    ∀ x : Site4D (rgScaleLattice k M),
      Continuous (fun U : GaugeConfig N (rgScaleLattice k M) =>
        multiscaleCornerHolonomy k U x) := by
  induction k with
  | zero =>
      intro _
      exact continuous_const
  | succ k ih =>
      dsimp only [rgScaleLattice, multiscaleCornerHolonomy, prolongCoarseGauge]
      intro x
      exact ((ih (blockCoarseSite x)).comp continuous_pureDecimatedGaugeConfig_m44).mul
        (continuous_blockCornerHolonomy_m44 x)

private theorem continuous_multiscaleBlockAxialGaugeFix_m44
    {N : ℕ} (k : ℕ) {M : Fin 4 → ℕ} :
    Continuous (multiscaleBlockAxialGaugeFix (N := N) (M := M) k) := by
  refine continuous_pi fun e => ?_
  unfold multiscaleBlockAxialGaugeFix gaugeTransform
  exact ((continuous_multiscaleCornerHolonomy_m44 k e.1).mul (continuous_apply e)).mul
    (continuous_multiscaleCornerHolonomy_m44 k (shiftSite e.1 e.2)).inv

private theorem multiscaleBlockAxialGaugeFix_succ_eq_m44
    {N : ℕ} (k : ℕ) {M : Fin 4 → ℕ} :
    ∀ U : GaugeConfig N (rgScaleLattice (k + 1) M),
      multiscaleBlockAxialGaugeFix (k + 1) U =
        gaugeTransform
          (prolongCoarseGauge (multiscaleCornerHolonomy k (pureDecimatedGaugeConfig U)))
          (blockAxialGaugeFix U) := by
  dsimp only [rgScaleLattice, multiscaleBlockAxialGaugeFix, multiscaleCornerHolonomy]
  intro U
  funext e
  unfold blockAxialGaugeFix gaugeTransform
  group

private theorem multiscale_step_frobNormSq_le_m44
    {N : ℕ} (k : ℕ) {M : Fin 4 → ℕ} [∀ α, NeZero (M α)] :
    ∀ (U : GaugeConfig N (rgScaleLattice (k + 1) M))
      (e : Link4D (rgScaleLattice (k + 1) M)),
      frobNormSq
          ((multiscaleBlockAxialGaugeFix (k + 1) U e).1 -
            (prolongRGScale (k + 1) (pureRGDecimate (k + 1) U) e).1) ≤
        2 * frobNormSq ((pureInterScaleFluctuation U e).1 - 1) +
          if (e.1 e.2).val % 2 = 1 then
            2 * frobNormSq
              ((multiscaleBlockAxialGaugeFix k (pureDecimatedGaugeConfig U)
                  (blockCoarseSite e.1, e.2)).1 -
                (prolongRGScale k (pureRGDecimate k (pureDecimatedGaugeConfig U))
                  (blockCoarseSite e.1, e.2)).1)
          else 0 := by
  intro U e
  have hax_succ := multiscaleBlockAxialGaugeFix_succ_eq_m44 k U
  dsimp only [rgScaleLattice, prolongRGScale, pureRGDecimate] at U e hax_succ ⊢
  let M' := rgScaleLattice k M
  let Uc : GaugeConfig N M' := pureDecimatedGaugeConfig U
  let γ_c : Site4D M' → SUN N := multiscaleCornerHolonomy k Uc
  let mid : GaugeConfig N (fun α => 2 * M' α) :=
    prolongCoarseConfig (multiscaleBlockAxialGaugeFix k Uc)
  have hmid_eq :
      mid = gaugeTransform (prolongCoarseGauge γ_c) (prolongCoarseConfig Uc) := by
    dsimp only [mid, multiscaleBlockAxialGaugeFix, γ_c]
    exact (blockAxialGaugeFix_and_prolongCoarseConfig_exact_section_and_action_scaling
      (N := N) (M := M')).2.2.1 Uc |>.1 γ_c
  have hsplit :
      (multiscaleBlockAxialGaugeFix (k + 1) U e).1 -
        (prolongCoarseConfig (prolongRGScale k (pureRGDecimate k Uc)) e).1 =
      ((multiscaleBlockAxialGaugeFix (k + 1) U e).1 - (mid e).1) +
        ((mid e).1 - (prolongCoarseConfig (prolongRGScale k (pureRGDecimate k Uc)) e).1) := by
    abel
  have h2 := frobNormSq_add_le
    ((multiscaleBlockAxialGaugeFix (k + 1) U e).1 - (mid e).1)
    ((mid e).1 - (prolongCoarseConfig (prolongRGScale k (pureRGDecimate k Uc)) e).1)
  rw [← hsplit] at h2
  have hterm1 :
      frobNormSq ((multiscaleBlockAxialGaugeFix (k + 1) U e).1 - (mid e).1) =
        frobNormSq ((pureInterScaleFluctuation U e).1 - 1) := by
    rw [hax_succ, hmid_eq,
      frobNormSq_gaugeTransform_sub_m44 (prolongCoarseGauge γ_c),
      frobNormSq_sub_eq_mul_inv_sub_one_m44]
    rfl
  have hterm2 :
      frobNormSq ((mid e).1 -
          (prolongCoarseConfig (prolongRGScale k (pureRGDecimate k Uc)) e).1) =
        if (e.1 e.2).val % 2 = 1 then
          frobNormSq
            ((multiscaleBlockAxialGaugeFix k Uc (blockCoarseSite e.1, e.2)).1 -
              (prolongRGScale k (pureRGDecimate k Uc) (blockCoarseSite e.1, e.2)).1)
        else 0 := by
    dsimp only [mid]
    unfold prolongCoarseConfig
    by_cases hodd : (e.1 e.2).val % 2 = 1
    · simp only [hodd, ↓reduceIte]
    · simp only [hodd, ↓reduceIte]
      exact frobNormSq_SUN_one_sub_one_m44
  dsimp only [Uc] at h2 hterm2
  rw [hterm1, hterm2] at h2
  by_cases hodd : (e.1 e.2).val % 2 = 1
  · simp only [hodd, ↓reduceIte] at h2 ⊢; linarith
  · simp only [hodd, ↓reduceIte] at h2 ⊢; linarith

private theorem global_multiscale_prolongation_coercivity_m44
    {N : ℕ} (hN1 : 1 ≤ N) (k : ℕ) {M : Fin 4 → ℕ} [∀ α, NeZero (M α)]
    {β : ℝ} (hβ : 0 < β) :
    ∀ U : GaugeConfig N (rgScaleLattice k M),
      (∑ e : Link4D (rgScaleLattice k M),
        frobNormSq
          ((multiscaleBlockAxialGaugeFix k U e).1 -
            (prolongRGScale k (pureRGDecimate k U) e).1)) ≤
      ((25422336 * (((64 : ℝ) ^ k - 1) / 63) * (N : ℝ) ^ 2) / β) * wilsonAction β U := by
  induction k with
  | zero =>
      dsimp only [rgScaleLattice, multiscaleBlockAxialGaugeFix, multiscaleCornerHolonomy,
        prolongRGScale, pureRGDecimate]
      intro U
      have h0 : ∀ e : Link4D M,
          frobNormSq ((gaugeTransform (fun _ => (1 : SUN N)) U e).1 - (U e).1) = 0 := by
        intro e
        have hgt : gaugeTransform (fun _ => (1 : SUN N)) U e = U e := by
          unfold gaugeTransform; simp
        rw [hgt, sub_self]
        unfold frobNormSq; simp
      simp_rw [h0, Finset.sum_const_zero]
      have h64_0 : (64 : ℝ) ^ 0 - 1 = 0 := by norm_num
      exact le_of_eq (by rw [h64_0]; ring)
  | succ k ih =>
      let M' := rgScaleLattice k M
      change ∀ U : GaugeConfig N (fun α => 2 * M' α),
        (∑ e : Link4D (fun α => 2 * M' α),
          frobNormSq
            ((multiscaleBlockAxialGaugeFix (k + 1) U e).1 -
              (prolongRGScale (k + 1) (pureRGDecimate (k + 1) U) e).1)) ≤
          ((25422336 * (((64 : ℝ) ^ (k + 1) - 1) / 63) * (N : ℝ) ^ 2) / β) * wilsonAction β U
      intro U
      have hsum1 := Finset.sum_le_sum
        (s := (Finset.univ : Finset (Link4D (fun α => 2 * M' α))))
        fun e _ => multiscale_step_frobNormSq_le_m44 k U e
      let Uc : GaugeConfig N M' := pureDecimatedGaugeConfig U
      let g_k : Link4D M' → ℝ := fun ec =>
        frobNormSq
          ((multiscaleBlockAxialGaugeFix k Uc ec).1 -
            (prolongRGScale k (pureRGDecimate k Uc) ec).1)
      have hgk_nn : ∀ ec, 0 ≤ g_k ec := fun _ => frobNormSq_nonneg _
      rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum1
      let OddSet := (Finset.univ : Finset (Link4D (fun α => 2 * M' α))).filter
        (fun e => (e.1 e.2).val % 2 = 1)
      have hsum_odd :
          (∑ e : Link4D (fun α => 2 * M' α),
            if (e.1 e.2).val % 2 = 1 then
              2 * g_k (blockCoarseSite e.1, e.2)
            else 0) =
          ∑ e ∈ OddSet, 2 * g_k (blockCoarseSite e.1, e.2) := by
        rw [← Finset.sum_filter]
      have hfiber :
          (∑ e ∈ OddSet, 2 * g_k (blockCoarseSite e.1, e.2)) ≤
            16 * ∑ ec : Link4D M', g_k ec := by
        rw [← Finset.sum_fiberwise_of_maps_to
          (g := fun e : Link4D (fun α => 2 * M' α) => (blockCoarseSite e.1, e.2))
          (t := (Finset.univ : Finset (Link4D M'))) (fun _ _ => Finset.mem_univ _)]
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun ec _ => ?_
        have hcongr_ec :
            (∑ e ∈ OddSet.filter (fun e => (blockCoarseSite e.1, e.2) = ec),
              2 * g_k (blockCoarseSite e.1, e.2)) =
            ∑ _e ∈ OddSet.filter (fun e => (blockCoarseSite e.1, e.2) = ec),
              2 * g_k ec := by
          refine Finset.sum_congr rfl fun e he => ?_
          rw [(Finset.mem_filter.mp he).2]
        rw [hcongr_ec, Finset.sum_const, nsmul_eq_mul]
        have hfilt :
            OddSet.filter (fun e => (blockCoarseSite e.1, e.2) = ec) =
              (Finset.univ : Finset (Link4D (fun α => 2 * M' α))).filter
                (fun e => (e.1 e.2).val % 2 = 1 ∧ (blockCoarseSite e.1, e.2) = ec) := by
          dsimp only [OddSet]
          rw [Finset.filter_filter]
        rw [hfilt]
        have hc8 :
            (((Finset.univ : Finset (Link4D (fun α => 2 * M' α))).filter
              (fun e => (e.1 e.2).val % 2 = 1 ∧ (blockCoarseSite e.1, e.2) = ec)).card : ℝ) ≤ 8 := by
          exact_mod_cast card_oddBoundaryFiber_le_eight_m44 ec
        have hnn := hgk_nn ec
        nlinarith
      have hpure_coer := global_pureInterScaleFluctuation_coercivity_m44 hN1 hβ U
      have hih_Uc := ih Uc
      have hact4 := wilsonAction_pureDecimatedGaugeConfig_le_four_mul_m44 hN1 (le_of_lt hβ) U
      have hck_nn : 0 ≤ ((25422336 * (((64 : ℝ) ^ k - 1) / 63) * (N : ℝ) ^ 2) / β) := by
        have h64 : (1 : ℝ) ≤ (64 : ℝ) ^ k := one_le_pow₀ (by norm_num)
        exact div_nonneg (by nlinarith [sq_nonneg (N : ℝ)]) (le_of_lt hβ)
      have hih_4 :
          (∑ ec : Link4D M', g_k ec) ≤
            ((25422336 * (((64 : ℝ) ^ k - 1) / 63) * (N : ℝ) ^ 2) / β) *
              (4 * wilsonAction β U) :=
        le_trans hih_Uc (mul_le_mul_of_nonneg_left hact4 hck_nn)
      dsimp only [g_k, Uc] at hsum_odd hfiber hih_4
      have hcomb :
          2 * (((12711168 * (N : ℝ) ^ 2) / β) * wilsonAction β U) +
            16 * (((25422336 * (((64 : ℝ) ^ k - 1) / 63) * (N : ℝ) ^ 2) / β) *
              (4 * wilsonAction β U)) =
          ((25422336 * (((64 : ℝ) ^ (k + 1) - 1) / 63) * (N : ℝ) ^ 2) / β) *
            wilsonAction β U := by
        rw [pow_succ]
        ring
      refine le_trans hsum1 (le_trans (add_le_add
        (mul_le_mul_of_nonneg_left hpure_coer (by norm_num))
        (le_trans (le_of_eq hsum_odd) (le_trans hfiber
          (mul_le_mul_of_nonneg_left hih_4 (by norm_num))))) (le_of_eq hcomb))

private theorem siteTranslate_embedEvenSite_mod_two_m44
    {M : Fin 4 → ℕ} [∀ α, NeZero (M α)]
    (z : Site4D M) (x : Site4D (fun α => 2 * M α)) (α : Fin 4) :
    ((siteTranslate (embedEvenSite z) x) α).val % 2 = (x α).val % 2 := by
  unfold siteTranslate
  have hadd : x α + embedEvenSite z α =
      (((x α).val + 2 * (z α).val : ℕ) : ZMod (2 * M α)) := by
    rw [Nat.cast_add, ZMod.natCast_zmod_val, ← embedEvenSite_val_m44 z α, ZMod.natCast_zmod_val]
  rw [hadd, ZMod.val_natCast,
    Nat.mod_mod_of_dvd _ (dvd_mul_right 2 (M α))]
  omega

private theorem blockCoarseSite_siteTranslate_embedEvenSite_m44
    {M : Fin 4 → ℕ} [∀ α, NeZero (M α)]
    (z : Site4D M) (x : Site4D (fun α => 2 * M α)) :
    blockCoarseSite (siteTranslate (embedEvenSite z) x) =
      siteTranslate z (blockCoarseSite x) := by
  ext α
  apply ZMod.val_injective
  rw [blockCoarseSite_val_m44]
  unfold siteTranslate
  have h1 : x α + embedEvenSite z α =
      (((x α).val + 2 * (z α).val : ℕ) : ZMod (2 * M α)) := by
    rw [Nat.cast_add, ZMod.natCast_zmod_val, ← embedEvenSite_val_m44 z α, ZMod.natCast_zmod_val]
  have h2 : blockCoarseSite x α + z α =
      ((((x α).val / 2 + (z α).val : ℕ) : ZMod (M α))) := by
    rw [Nat.cast_add, ← blockCoarseSite_val_m44 x α, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
  rw [h1, h2, ZMod.val_natCast, ZMod.val_natCast]
  let q := (x α).val / 2
  let r := (x α).val % 2
  have hr : r < 2 := Nat.mod_lt _ (by decide)
  have hx_eq : (x α).val = 2 * q + r := (Nat.div_add_mod (x α).val 2).symm
  let S := q + (z α).val
  have hdiv_M := Nat.div_add_mod S (M α)
  have hrem_lt : S % (M α) < M α := Nat.mod_lt _ (NeZero.pos (M α))
  have hlt2 : 2 * (S % (M α)) + r < 2 * M α := by omega
  have hnum : (x α).val + 2 * (z α).val =
      (2 * M α) * (S / (M α)) + (2 * (S % (M α)) + r) := by
    dsimp only [S] at hdiv_M ⊢
    linarith
  rw [hnum, Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt hlt2]
  dsimp only [S, q]
  omega

private theorem embedEvenSite_siteTranslate_m44
    {M : Fin 4 → ℕ} [∀ α, NeZero (M α)]
    (z y : Site4D M) :
    embedEvenSite (siteTranslate z y) =
      siteTranslate (embedEvenSite z) (embedEvenSite y) := by
  ext α
  apply ZMod.val_injective
  rw [embedEvenSite_val_m44]
  unfold siteTranslate
  have h1 : y α + z α = (((y α).val + (z α).val : ℕ) : ZMod (M α)) := by
    rw [Nat.cast_add, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
  have h2 : embedEvenSite y α + embedEvenSite z α =
      (((2 * (y α).val + 2 * (z α).val : ℕ) : ZMod (2 * M α))) := by
    rw [Nat.cast_add, ← embedEvenSite_val_m44 y α, ← embedEvenSite_val_m44 z α,
      ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
  rw [h1, h2, ZMod.val_natCast, ZMod.val_natCast]
  let S := (y α).val + (z α).val
  have hdiv_M := Nat.div_add_mod S (M α)
  have hrem_lt : S % (M α) < M α := Nat.mod_lt _ (NeZero.pos (M α))
  have hlt2 : 2 * (S % (M α)) < 2 * M α := by omega
  have hnum : 2 * (y α).val + 2 * (z α).val =
      (2 * M α) * (S / (M α)) + 2 * (S % (M α)) := by
    dsimp only [S] at hdiv_M ⊢
    linarith
  rw [hnum, Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt hlt2]

private theorem shiftSite_siteTranslate_m44 {L : Fin 4 → ℕ}
    (z x : Site4D L) (μ : Fin 4) :
    shiftSite (siteTranslate z x) μ = siteTranslate z (shiftSite x μ) := by
  ext α
  by_cases hα : α = μ
  · subst hα
    simp only [shiftSite, siteTranslate, Function.update_self]
    ring
  · simp [shiftSite, siteTranslate, Function.update_of_ne hα]

private theorem update_siteTranslate_m44 {L : Fin 4 → ℕ}
    (z w x : Site4D L) (μ : Fin 4) :
    Function.update (siteTranslate z w) μ ((siteTranslate z x) μ) =
      siteTranslate z (Function.update w μ (x μ)) := by
  ext α
  by_cases hα : α = μ
  · subst hα; simp [siteTranslate]
  · simp [siteTranslate, Function.update_of_ne hα]

private theorem blockCornerHolonomy_configTranslate_embedEvenSite_m44
    {N : ℕ} {M : Fin 4 → ℕ} [∀ α, NeZero (M α)]
    (z : Site4D M) (U : GaugeConfig N (fun α => 2 * M α))
    (x : Site4D (fun α => 2 * M α)) :
    blockCornerHolonomy (configTranslate (embedEvenSite z) U) x =
      blockCornerHolonomy U (siteTranslate (embedEvenSite z) x) := by
  unfold blockCornerHolonomy
  dsimp only
  have hz0 :
      embedEvenSite (blockCoarseSite (siteTranslate (embedEvenSite z) x)) =
        siteTranslate (embedEvenSite z) (embedEvenSite (blockCoarseSite x)) := by
    rw [blockCoarseSite_siteTranslate_embedEvenSite_m44, embedEvenSite_siteTranslate_m44]
  let z₀ := embedEvenSite (blockCoarseSite x)
  let z₁ := Function.update z₀ 0 (x 0)
  let z₂ := Function.update z₁ 1 (x 1)
  let z₃ := Function.update z₂ 2 (x 2)
  have hz1 :
      Function.update (siteTranslate (embedEvenSite z) z₀) 0
          ((siteTranslate (embedEvenSite z) x) 0) =
        siteTranslate (embedEvenSite z) z₁ :=
    update_siteTranslate_m44 (embedEvenSite z) z₀ x 0
  have hz2 :
      Function.update (siteTranslate (embedEvenSite z) z₁) 1
          ((siteTranslate (embedEvenSite z) x) 1) =
        siteTranslate (embedEvenSite z) z₂ :=
    update_siteTranslate_m44 (embedEvenSite z) z₁ x 1
  have hz3 :
      Function.update (siteTranslate (embedEvenSite z) z₂) 2
          ((siteTranslate (embedEvenSite z) x) 2) =
        siteTranslate (embedEvenSite z) z₃ :=
    update_siteTranslate_m44 (embedEvenSite z) z₂ x 2
  rw [hz0, hz1, hz2, hz3]
  simp only [siteTranslate_embedEvenSite_mod_two_m44, configTranslate_apply]
  rfl

private theorem pureDecimated_configTranslate_embedEvenSite_m44
    {N : ℕ} {M : Fin 4 → ℕ} [∀ α, NeZero (M α)]
    (z : Site4D M) (U : GaugeConfig N (fun α => 2 * M α)) :
    pureDecimatedGaugeConfig (configTranslate (embedEvenSite z) U) =
      configTranslate z (pureDecimatedGaugeConfig U) := by
  funext ⟨y, μ⟩
  unfold pureDecimatedGaugeConfig
  rw [configTranslate_apply, configTranslate_apply, configTranslate_apply,
    embedEvenSite_siteTranslate_m44, shiftSite_siteTranslate_m44]

private theorem prolongCoarseConfig_configTranslate_m44
    {N : ℕ} {M : Fin 4 → ℕ} [∀ α, NeZero (M α)]
    (z : Site4D M) (V : GaugeConfig N M) :
    prolongCoarseConfig (configTranslate z V) =
      configTranslate (embedEvenSite z) (prolongCoarseConfig V) := by
  funext ⟨x, μ⟩
  rw [configTranslate_apply]
  unfold prolongCoarseConfig
  dsimp only
  rw [siteTranslate_embedEvenSite_mod_two_m44,
    blockCoarseSite_siteTranslate_embedEvenSite_m44]
  by_cases hodd : (x μ).val % 2 = 1
  · simp only [hodd, ↓reduceIte, configTranslate_apply]
  · simp only [hodd, ↓reduceIte]

private theorem multiscale_configTranslate_equivariance_m44
    {N : ℕ} (k : ℕ) {M : Fin 4 → ℕ} [∀ α, NeZero (M α)] (z : Site4D M) :
    (∀ (U : GaugeConfig N (rgScaleLattice k M)) (x : Site4D (rgScaleLattice k M)),
      multiscaleCornerHolonomy k (configTranslate (embedRGScaleSite k z) U) x =
        multiscaleCornerHolonomy k U (siteTranslate (embedRGScaleSite k z) x)) ∧
    (∀ U : GaugeConfig N (rgScaleLattice k M),
      multiscaleBlockAxialGaugeFix k (configTranslate (embedRGScaleSite k z) U) =
        configTranslate (embedRGScaleSite k z) (multiscaleBlockAxialGaugeFix k U)) ∧
    (∀ U : GaugeConfig N (rgScaleLattice k M),
      pureRGDecimate k (configTranslate (embedRGScaleSite k z) U) =
        configTranslate z (pureRGDecimate k U)) ∧
    (∀ V : GaugeConfig N M,
      prolongRGScale k (configTranslate z V) =
        configTranslate (embedRGScaleSite k z) (prolongRGScale k V)) := by
  induction k with
  | zero =>
      dsimp only [rgScaleLattice, embedRGScaleSite, multiscaleCornerHolonomy,
        pureRGDecimate, prolongRGScale]
      refine ⟨fun _ _ => rfl, fun U => ?_, fun _ => rfl, fun _ => rfl⟩
      funext ⟨x, μ⟩
      unfold multiscaleBlockAxialGaugeFix gaugeTransform
      dsimp only [multiscaleCornerHolonomy]
      simp only [one_mul, inv_one, mul_one]
  | succ k ih =>
      rcases ih with ⟨hcorner, _, hdec, hprol⟩
      have hcorner_succ :
          ∀ (U : GaugeConfig N (rgScaleLattice (k + 1) M))
            (x : Site4D (rgScaleLattice (k + 1) M)),
            multiscaleCornerHolonomy (k + 1)
                (configTranslate (embedRGScaleSite (k + 1) z) U) x =
              multiscaleCornerHolonomy (k + 1) U
                (siteTranslate (embedRGScaleSite (k + 1) z) x) := by
        intro U x
        have hdec1 :
            pureDecimatedGaugeConfig (M := rgScaleLattice k M)
                (configTranslate (embedEvenSite (embedRGScaleSite k z)) U) =
              configTranslate (embedRGScaleSite k z) (pureDecimatedGaugeConfig U) :=
          pureDecimated_configTranslate_embedEvenSite_m44 (embedRGScaleSite k z) U
        have hbc :
            blockCoarseSite (M := rgScaleLattice k M)
                (siteTranslate (embedEvenSite (embedRGScaleSite k z)) x) =
              siteTranslate (embedRGScaleSite k z) (blockCoarseSite x) :=
          blockCoarseSite_siteTranslate_embedEvenSite_m44 (embedRGScaleSite k z) x
        have hc1 :
            multiscaleCornerHolonomy k
                (pureDecimatedGaugeConfig
                  (configTranslate (embedEvenSite (embedRGScaleSite k z)) U))
                (blockCoarseSite x) =
              multiscaleCornerHolonomy k (pureDecimatedGaugeConfig U)
                (blockCoarseSite (siteTranslate (embedEvenSite (embedRGScaleSite k z)) x)) := by
          rw [hdec1, hcorner (pureDecimatedGaugeConfig U) (blockCoarseSite x), hbc]
        have hb1 :
            blockCornerHolonomy
                (configTranslate (embedEvenSite (embedRGScaleSite k z)) U) x =
              blockCornerHolonomy U
                (siteTranslate (embedEvenSite (embedRGScaleSite k z)) x) :=
          blockCornerHolonomy_configTranslate_embedEvenSite_m44 (embedRGScaleSite k z) U x
        change multiscaleCornerHolonomy k
              (pureDecimatedGaugeConfig
                (configTranslate (embedEvenSite (embedRGScaleSite k z)) U))
              (blockCoarseSite x) *
            blockCornerHolonomy
              (configTranslate (embedEvenSite (embedRGScaleSite k z)) U) x =
          multiscaleCornerHolonomy k (pureDecimatedGaugeConfig U)
              (blockCoarseSite (siteTranslate (embedEvenSite (embedRGScaleSite k z)) x)) *
            blockCornerHolonomy U
              (siteTranslate (embedEvenSite (embedRGScaleSite k z)) x)
        rw [hc1, hb1]
      have hax_succ :
          ∀ U : GaugeConfig N (rgScaleLattice (k + 1) M),
            multiscaleBlockAxialGaugeFix (k + 1)
                (configTranslate (embedRGScaleSite (k + 1) z) U) =
              configTranslate (embedRGScaleSite (k + 1) z)
                (multiscaleBlockAxialGaugeFix (k + 1) U) := by
        intro U
        funext ⟨x, μ⟩
        unfold multiscaleBlockAxialGaugeFix gaugeTransform
        rw [configTranslate_apply, configTranslate_apply,
          hcorner_succ U x, hcorner_succ U (shiftSite x μ),
          shiftSite_siteTranslate_m44]
      have hdec_succ :
          ∀ U : GaugeConfig N (rgScaleLattice (k + 1) M),
            pureRGDecimate (k + 1)
                (configTranslate (embedRGScaleSite (k + 1) z) U) =
              configTranslate z (pureRGDecimate (k + 1) U) := by
        intro U
        have hdec1 :
            pureDecimatedGaugeConfig (M := rgScaleLattice k M)
                (configTranslate (embedEvenSite (embedRGScaleSite k z)) U) =
              configTranslate (embedRGScaleSite k z) (pureDecimatedGaugeConfig U) :=
          pureDecimated_configTranslate_embedEvenSite_m44 (embedRGScaleSite k z) U
        exact (congrArg (pureRGDecimate k) hdec1).trans (hdec (pureDecimatedGaugeConfig U))
      have hprol_succ :
          ∀ V : GaugeConfig N M,
            prolongRGScale (k + 1) (configTranslate z V) =
              configTranslate (embedRGScaleSite (k + 1) z)
                (prolongRGScale (k + 1) V) := by
        intro V
        change prolongCoarseConfig (prolongRGScale k (configTranslate z V)) =
          configTranslate (embedEvenSite (embedRGScaleSite k z))
            (prolongCoarseConfig (prolongRGScale k V))
        rw [hprol V, prolongCoarseConfig_configTranslate_m44]
      exact ⟨hcorner_succ, hax_succ, hdec_succ, hprol_succ⟩

private theorem embedEvenSite_injective_m44 {M : Fin 4 → ℕ} [∀ α, NeZero (M α)] :
    Function.Injective (embedEvenSite (M := M)) := by
  intro y₁ y₂ h
  ext α
  apply ZMod.val_injective
  have hv := congrArg (fun x : Site4D (fun β => 2 * M β) => (x α).val) h
  dsimp only at hv
  rw [embedEvenSite_val_m44, embedEvenSite_val_m44] at hv
  omega

private theorem embedRGScaleSite_injective_m44
    (k : ℕ) {M : Fin 4 → ℕ} [∀ α, NeZero (M α)] :
    Function.Injective (embedRGScaleSite (M := M) k) := by
  induction k with
  | zero => exact Function.injective_id
  | succ k ih =>
      dsimp only [embedRGScaleSite]
      exact embedEvenSite_injective_m44.comp ih

private theorem sublattice_sum_multiscale_prolongation_coercivity_m44
    {N : ℕ} (hN1 : 1 ≤ N) (k : ℕ) {M : Fin 4 → ℕ} [∀ α, NeZero (M α)]
    {β : ℝ} (hβ : 0 < β) :
    ∀ (U : GaugeConfig N (rgScaleLattice k M))
      (e : Link4D (rgScaleLattice k M)),
      (∑ z : Site4D M,
        frobNormSq
          ((multiscaleBlockAxialGaugeFix k U
              (siteTranslate (embedRGScaleSite k z) e.1, e.2)).1 -
            (prolongRGScale k (pureRGDecimate k U)
              (siteTranslate (embedRGScaleSite k z) e.1, e.2)).1)) ≤
      ((25422336 * (((8 : ℝ) ^ k - 1) / 7) * (N : ℝ) ^ 2) / β) * wilsonAction β U := by
  induction k with
  | zero =>
      dsimp only [rgScaleLattice, multiscaleBlockAxialGaugeFix, multiscaleCornerHolonomy,
        prolongRGScale, pureRGDecimate]
      intro U e
      have h0 : ∀ z : Site4D M,
          frobNormSq
            ((gaugeTransform (fun _ => (1 : SUN N)) U
                (siteTranslate (embedRGScaleSite 0 z) e.1, e.2)).1 -
              (U (siteTranslate (embedRGScaleSite 0 z) e.1, e.2)).1) = 0 := by
        intro z
        have hgt :
            gaugeTransform (fun _ => (1 : SUN N)) U
              (siteTranslate (embedRGScaleSite 0 z) e.1, e.2) =
            U (siteTranslate (embedRGScaleSite 0 z) e.1, e.2) := by
          unfold gaugeTransform; simp
        rw [hgt, sub_self]
        unfold frobNormSq; simp
      simp_rw [h0, Finset.sum_const_zero]
      have h8_0 : (8 : ℝ) ^ 0 - 1 = 0 := by norm_num
      exact le_of_eq (by rw [h8_0]; ring)
  | succ k ih =>
      let M' := rgScaleLattice k M
      change ∀ (U : GaugeConfig N (fun α => 2 * M' α)) (e : Link4D (fun α => 2 * M' α)),
        (∑ z : Site4D M,
          frobNormSq
            ((multiscaleBlockAxialGaugeFix (k + 1) U
                (siteTranslate (embedEvenSite (embedRGScaleSite k z)) e.1, e.2)).1 -
              (prolongRGScale (k + 1) (pureRGDecimate (k + 1) U)
                (siteTranslate (embedEvenSite (embedRGScaleSite k z)) e.1, e.2)).1)) ≤
        ((25422336 * (((8 : ℝ) ^ (k + 1) - 1) / 7) * (N : ℝ) ^ 2) / β) * wilsonAction β U
      intro U e
      let Uc : GaugeConfig N M' := pureDecimatedGaugeConfig U
      have hstep_raw : ∀ z : Site4D M,
          frobNormSq
              ((multiscaleBlockAxialGaugeFix (k + 1) U
                  (siteTranslate (embedEvenSite (embedRGScaleSite k z)) e.1, e.2)).1 -
                (prolongRGScale (k + 1) (pureRGDecimate (k + 1) U)
                  (siteTranslate (embedEvenSite (embedRGScaleSite k z)) e.1, e.2)).1) ≤
            2 * frobNormSq
                ((pureInterScaleFluctuation U
                  (siteTranslate (embedEvenSite (embedRGScaleSite k z)) e.1, e.2)).1 - 1) +
              2 * frobNormSq
                ((multiscaleBlockAxialGaugeFix k (pureDecimatedGaugeConfig U)
                    (siteTranslate (embedRGScaleSite k z) (blockCoarseSite e.1), e.2)).1 -
                  (prolongRGScale k (pureRGDecimate k (pureDecimatedGaugeConfig U))
                    (siteTranslate (embedRGScaleSite k z) (blockCoarseSite e.1), e.2)).1) := by
        intro z
        refine le_trans
          (multiscale_step_frobNormSq_le_m44 k U
            (siteTranslate (embedEvenSite (embedRGScaleSite k z)) e.1, e.2))
          (add_le_add (le_refl _) ?_)
        dsimp only
        have hbc :
            blockCoarseSite (M := M')
                (siteTranslate (embedEvenSite (embedRGScaleSite k z)) e.1) =
              siteTranslate (embedRGScaleSite k z) (blockCoarseSite e.1) :=
          blockCoarseSite_siteTranslate_embedEvenSite_m44 (embedRGScaleSite k z) e.1
        split_ifs
        · have heq :
              (blockCoarseSite (siteTranslate (embedEvenSite (embedRGScaleSite k z)) e.1), e.2) =
                (siteTranslate (embedRGScaleSite k z) (blockCoarseSite e.1), e.2) :=
            Prod.ext hbc rfl
          exact le_of_eq (congrArg
            (fun ec : Link4D M' =>
              (2 : ℝ) * frobNormSq
                ((multiscaleBlockAxialGaugeFix k (pureDecimatedGaugeConfig U) ec).1 -
                  (prolongRGScale k (pureRGDecimate k (pureDecimatedGaugeConfig U)) ec).1))
            heq)
        · exact mul_nonneg (by norm_num) (frobNormSq_nonneg _)
      have hsum1 := Finset.sum_le_sum (s := (Finset.univ : Finset (Site4D M)))
        fun z _ => hstep_raw z
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hsum1
      -- Injectivity of `z ↦ (siteTranslate (embedEvenSite (embedRGScaleSite k z)) e.1, e.2)`:
      let trLink : Site4D M → Link4D (fun α => 2 * M' α) :=
        fun z => (siteTranslate (embedEvenSite (embedRGScaleSite k z)) e.1, e.2)
      have htr_inj : Function.Injective trLink := by
        intro z₁ z₂ h
        have hs := congrArg Prod.fst h
        have hsub : embedEvenSite (embedRGScaleSite k z₁) =
            embedEvenSite (embedRGScaleSite k z₂) := by
          ext α
          have hα := congrFun hs α
          dsimp only [trLink, siteTranslate] at hα
          calc embedEvenSite (embedRGScaleSite k z₁) α
              = (e.1 α + embedEvenSite (embedRGScaleSite k z₁) α) - e.1 α := by ring
            _ = (e.1 α + embedEvenSite (embedRGScaleSite k z₂) α) - e.1 α := by rw [hα]
            _ = embedEvenSite (embedRGScaleSite k z₂) α := by ring
        exact embedRGScaleSite_injective_m44 k (embedEvenSite_injective_m44 hsub)
      have hterm1_le :
          (∑ z : Site4D M,
              frobNormSq ((pureInterScaleFluctuation U (trLink z)).1 - 1)) ≤
            ∑ e' : Link4D (fun α => 2 * M' α),
              frobNormSq ((pureInterScaleFluctuation U e').1 - 1) := by
        rw [← Finset.sum_image
          (f := fun e' : Link4D (fun α => 2 * M' α) =>
            frobNormSq ((pureInterScaleFluctuation U e').1 - 1))
          (fun a _ b _ h => htr_inj h)]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          (fun _ _ _ => frobNormSq_nonneg _)
      have hpure_coer := global_pureInterScaleFluctuation_coercivity_m44 hN1 hβ U
      have hih_Uc := ih Uc (blockCoarseSite e.1, e.2)
      have hact4 := wilsonAction_pureDecimatedGaugeConfig_le_four_mul_m44 hN1 (le_of_lt hβ) U
      have hck_nn : 0 ≤ ((25422336 * (((8 : ℝ) ^ k - 1) / 7) * (N : ℝ) ^ 2) / β) := by
        have h8 : (1 : ℝ) ≤ (8 : ℝ) ^ k := one_le_pow₀ (by norm_num)
        exact div_nonneg (by nlinarith [sq_nonneg (N : ℝ)]) (le_of_lt hβ)
      have hih_4 :
          (∑ z : Site4D M,
            frobNormSq
              ((multiscaleBlockAxialGaugeFix k (pureDecimatedGaugeConfig U)
                  (siteTranslate (embedRGScaleSite k z) (blockCoarseSite e.1), e.2)).1 -
                (prolongRGScale k (pureRGDecimate k (pureDecimatedGaugeConfig U))
                  (siteTranslate (embedRGScaleSite k z) (blockCoarseSite e.1), e.2)).1)) ≤
          ((25422336 * (((8 : ℝ) ^ k - 1) / 7) * (N : ℝ) ^ 2) / β) *
            (4 * wilsonAction β U) := by
        dsimp only [Uc] at hih_Uc
        exact le_trans hih_Uc (mul_le_mul_of_nonneg_left hact4 hck_nn)
      have hcomb :
          2 * (((12711168 * (N : ℝ) ^ 2) / β) * wilsonAction β U) +
            2 * (((25422336 * (((8 : ℝ) ^ k - 1) / 7) * (N : ℝ) ^ 2) / β) *
              (4 * wilsonAction β U)) =
          ((25422336 * (((8 : ℝ) ^ (k + 1) - 1) / 7) * (N : ℝ) ^ 2) / β) *
            wilsonAction β U := by
        rw [pow_succ]
        ring
      dsimp only [trLink] at hterm1_le
      refine le_trans hsum1 (le_trans (add_le_add
        (mul_le_mul_of_nonneg_left (le_trans hterm1_le hpure_coer) (by norm_num))
        (mul_le_mul_of_nonneg_left hih_4 (by norm_num))) (le_of_eq hcomb))

private theorem continuous_frobNormSq_sub_of_continuous_m44
    {X : Type*} [TopologicalSpace X] {N : ℕ}
    {f g : X → SUN N} (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun x : X => frobNormSq ((f x).1 - (g x).1)) := by
  have hfn : (fun x : X => frobNormSq ((f x).1 - (g x).1)) =
      fun x : X => frobNormSq ((f x * (g x)⁻¹).1 - 1) :=
    funext fun x => frobNormSq_sub_eq_mul_inv_sub_one_m44 (f x) (g x)
  rw [hfn]
  exact continuous_frobNormSq_sub_one_m44.comp (hf.mul hg.inv)

private theorem continuous_evalLink_comp_m44
    {X : Type*} [TopologicalSpace X] {N : ℕ} {L : Fin 4 → ℕ}
    (e : Link4D L) {F : X → GaugeConfig N L} (hF : Continuous F) :
    Continuous (fun x : X => F x e) :=
  (continuous_apply e).comp hF

private theorem continuous_multiscaleProlongationDiff_m44
    {N : ℕ} (k : ℕ) {M : Fin 4 → ℕ} (e : Link4D (rgScaleLattice k M)) :
    Continuous (fun U : GaugeConfig N (rgScaleLattice k M) =>
      frobNormSq
        ((multiscaleBlockAxialGaugeFix k U e).1 -
          (prolongRGScale k (pureRGDecimate k U) e).1)) :=
  continuous_frobNormSq_sub_of_continuous_m44
    (continuous_evalLink_comp_m44 e (continuous_multiscaleBlockAxialGaugeFix_m44 k))
    (continuous_evalLink_comp_m44 e (F := fun U => prolongRGScale k (pureRGDecimate k U))
      ((continuous_prolongRGScale_m44 k).comp (continuous_pureRGDecimate_m44 k)))

private theorem prod_rgScaleLattice_cast_m44 (k : ℕ) (M : Fin 4 → ℕ) :
    (∏ α : Fin 4, (rgScaleLattice k M α : ℝ)) =
      ((16 : ℝ) ^ k) * ((∏ α : Fin 4, M α : ℕ) : ℝ) := by
  induction k with
  | zero =>
      dsimp only [rgScaleLattice]
      rw [pow_zero, one_mul, Nat.cast_prod]
  | succ k ih =>
      dsimp only [rgScaleLattice]
      have h2 : (∏ α : Fin 4, ((2 * rgScaleLattice k M α : ℕ) : ℝ)) =
          16 * ∏ α : Fin 4, (rgScaleLattice k M α : ℝ) := by
        simp only [Fin.prod_univ_four, Nat.cast_mul, Nat.cast_ofNat]
        ring
      rw [h2, ih, pow_succ']
      ring

private theorem singleLink_multiscale_prolongation_moment_volumeFree_m44
    {N : ℕ} (hN : 2 ≤ N) (k : ℕ) {M : Fin 4 → ℕ} [∀ α, NeZero (M α)]
    (hM2 : ∀ α : Fin 4, 2 ≤ M α) {β : ℝ} (hβ : 1 ≤ β)
    (hlogLs : ∀ i : Fin 3, Real.log β ≤ ((rgScaleLattice k M i.succ : ℕ) : ℝ))
    (e : Link4D (rgScaleLattice k M)) :
    wilsonExpectation N (rgScaleLattice k M) β
      (fun U =>
        frobNormSq
          ((multiscaleBlockAxialGaugeFix k U e).1 -
            (prolongRGScale k (pureRGDecimate k U) e).1)) ≤
      (152534016 * ((16 : ℝ) ^ k) * (((8 : ℝ) ^ k - 1) / 7) *
        (N : ℝ) ^ 2 * stage1CancelRate N) / β := by
  have hN1 : 1 ≤ N := by omega
  have hβ_pos : 0 < β := by linarith
  by_cases hk0 : k = 0
  · subst hk0
    dsimp only [rgScaleLattice, multiscaleBlockAxialGaugeFix, multiscaleCornerHolonomy,
      prolongRGScale, pureRGDecimate]
    have hfn : (fun U : GaugeConfig N M =>
        frobNormSq ((gaugeTransform (fun _ => (1 : SUN N)) U e).1 - (U e).1)) =
      fun _ => 0 := by
      funext U
      have hgt : gaugeTransform (fun _ => (1 : SUN N)) U e = U e := by
        unfold gaugeTransform; simp
      rw [hgt, sub_self]; unfold frobNormSq; simp
    rw [hfn]
    have hexp0 : wilsonExpectation N M β (fun _ => (0 : ℝ)) = 0 := by
      unfold wilsonExpectation; simp only [zero_mul, MeasureTheory.integral_zero, zero_div]
    rw [hexp0]
    have h80 : (8 : ℝ) ^ 0 - 1 = 0 := by norm_num
    exact le_of_eq (by rw [h80]; ring)
  · let δ : Link4D (rgScaleLattice k M) → GaugeConfig N (rgScaleLattice k M) → ℝ := fun e' U =>
      frobNormSq
        ((multiscaleBlockAxialGaugeFix k U e').1 -
          (prolongRGScale k (pureRGDecimate k U) e').1)
    have hδ_cont : ∀ e' : Link4D (rgScaleLattice k M), Continuous (δ e') :=
      fun e' => continuous_multiscaleProlongationDiff_m44 k e'
    -- Equidistribution across `z : Site4D M` via `wilsonExpectation_configTranslate`:
    have hδ_tr : ∀ z : Site4D M,
        wilsonExpectation N (rgScaleLattice k M) β
            (δ (siteTranslate (embedRGScaleSite k z) e.1, e.2)) =
          wilsonExpectation N (rgScaleLattice k M) β (δ e) := by
      intro z
      rcases multiscale_configTranslate_equivariance_m44 (N := N) k z with
        ⟨_, hax_z, hdec_z, hprol_z⟩
      have hfn : δ (siteTranslate (embedRGScaleSite k z) e.1, e.2) =
          fun U => δ e (configTranslate (embedRGScaleSite k z) U) := by
        funext U
        dsimp only [δ]
        rw [hax_z U, hdec_z U, hprol_z (pureRGDecimate k U),
          configTranslate_apply, configTranslate_apply]
      rw [hfn]
      exact wilsonExpectation_configTranslate (embedRGScaleSite k z) β (δ e)
    have hcard_M : (Fintype.card (Site4D M) : ℝ) = ((∏ α : Fin 4, M α : ℕ) : ℝ) := by
      unfold Site4D
      rw [Fintype.card_pi]
      simp [ZMod.card]
    have hvol_pos : (0 : ℝ) < ((∏ α : Fin 4, M α : ℕ) : ℝ) :=
      Nat.cast_pos.mpr (Finset.prod_pos fun α _ => NeZero.pos (M α))
    have hsum_eq :
        wilsonExpectation N (rgScaleLattice k M) β
          (fun U => ∑ z : Site4D M, δ (siteTranslate (embedRGScaleSite k z) e.1, e.2) U) =
        ((∏ α : Fin 4, M α : ℕ) : ℝ) * wilsonExpectation N (rgScaleLattice k M) β (δ e) := by
      rw [wilsonExpectation_finset_sum_m44 β Finset.univ
        (fun z => δ (siteTranslate (embedRGScaleSite k z) e.1, e.2))
        (fun z _ => hδ_cont _)]
      simp_rw [hδ_tr]
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard_M]
    let Ck : ℝ := (25422336 * (((8 : ℝ) ^ k - 1) / 7) * (N : ℝ) ^ 2) / β
    have hCk_nn : 0 ≤ Ck := by
      dsimp only [Ck]
      have h8 : (1 : ℝ) ≤ (8 : ℝ) ^ k := one_le_pow₀ (by norm_num)
      exact div_nonneg (by nlinarith [sq_nonneg (N : ℝ)]) (le_of_lt hβ_pos)
    have hZ_pos : 0 < partitionFunction N (rgScaleLattice k M) β :=
      partitionFunction_pos N (rgScaleLattice k M) β
    have hbw_cont : Continuous (boltzmannWeight (N := N) (L := rgScaleLattice k M) β) :=
      continuous_boltzmannWeight β
    have hlhs_cont : Continuous
        (fun U : GaugeConfig N (rgScaleLattice k M) =>
          ∑ z : Site4D M, δ (siteTranslate (embedRGScaleSite k z) e.1, e.2) U) :=
      continuous_finsetSum _ fun z _ => hδ_cont _
    have hrhs_cont :
        Continuous (fun U : GaugeConfig N (rgScaleLattice k M) => Ck * wilsonAction β U) :=
      continuous_const.mul (continuous_wilsonAction β)
    have hmono :
        wilsonExpectation N (rgScaleLattice k M) β
          (fun U => ∑ z : Site4D M, δ (siteTranslate (embedRGScaleSite k z) e.1, e.2) U) ≤
        Ck * wilsonExpectation N (rgScaleLattice k M) β (wilsonAction β) := by
      have hm0 :
          wilsonExpectation N (rgScaleLattice k M) β
            (fun U => ∑ z : Site4D M, δ (siteTranslate (embedRGScaleSite k z) e.1, e.2) U) ≤
          wilsonExpectation N (rgScaleLattice k M) β (fun U => Ck * wilsonAction β U) := by
        unfold wilsonExpectation
        refine div_le_div_of_nonneg_right ?_ (le_of_lt hZ_pos)
        exact integral_mono
          ((hlhs_cont.mul hbw_cont).integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _))
          ((hrhs_cont.mul hbw_cont).integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _))
          fun U => mul_le_mul_of_nonneg_right
            (sublattice_sum_multiscale_prolongation_coercivity_m44 hN1 k hβ_pos U e)
            (le_of_lt (boltzmannWeight_pos β U))
      rwa [wilsonExpectation_const_mul] at hm0
    -- Bound `wilsonExpectation N (rgScaleLattice k M) β (wilsonAction β)` via `k = (k - 1) + 1`:
    let Mprev := rgScaleLattice (k - 1) M
    have hk_succ : k = (k - 1) + 1 := by omega
    have heven_k : ∀ α : Fin 4, rgScaleLattice k M α = 2 * Mprev α := by
      intro α; dsimp only [Mprev]
      conv_lhs => rw [hk_succ]
      rfl
    have hMprev2 : ∀ α : Fin 4, 2 ≤ Mprev α := by
      intro α
      dsimp only [Mprev]
      rw [rgScaleLattice_eq_dyadicLattice_m44 (k - 1) M α]
      unfold dyadicLattice
      have hp1 : 1 ≤ 2 ^ (k - 1) := Nat.one_le_pow _ 2 (by decide)
      exact le_trans (hM2 α) (by simpa only [one_mul] using Nat.mul_le_mul_right (M α) hp1)
    have hact_exp :
        wilsonExpectation N (rgScaleLattice k M) β (wilsonAction β) ≤
          6 * (((16 : ℝ) ^ k) * ((∏ α : Fin 4, M α : ℕ) : ℝ)) * stage1CancelRate N := by
      have hl := (weakCoupling_global_toronQuotient_and_rgIterated_action_localization
        (N := N) (L := rgScaleLattice k M) hN heven_k hMprev2 hβ hlogLs).2.2.2.2 0
      have hl' : wilsonExpectation N (rgScaleLattice k M) β (wilsonAction β) ≤
          6 * (∏ α : Fin 4, (rgScaleLattice k M α : ℝ)) * stage1CancelRate N := by
        simpa [rgIteratedGaugeConfig] using hl.2
      rwa [prod_rgScaleLattice_cast_m44 k M] at hl'
    have hprod_ineq :
        ((∏ α : Fin 4, M α : ℕ) : ℝ) * wilsonExpectation N (rgScaleLattice k M) β (δ e) ≤
          ((∏ α : Fin 4, M α : ℕ) : ℝ) *
            ((152534016 * ((16 : ℝ) ^ k) * (((8 : ℝ) ^ k - 1) / 7) *
              (N : ℝ) ^ 2 * stage1CancelRate N) / β) := by
      rw [← hsum_eq]
      calc wilsonExpectation N (rgScaleLattice k M) β
              (fun U => ∑ z : Site4D M, δ (siteTranslate (embedRGScaleSite k z) e.1, e.2) U)
          ≤ Ck * (6 * (((16 : ℝ) ^ k) * ((∏ α : Fin 4, M α : ℕ) : ℝ)) * stage1CancelRate N) :=
            le_trans hmono (mul_le_mul_of_nonneg_left hact_exp hCk_nn)
        _ = ((∏ α : Fin 4, M α : ℕ) : ℝ) *
              ((152534016 * ((16 : ℝ) ^ k) * (((8 : ℝ) ^ k - 1) / 7) *
                (N : ℝ) ^ 2 * stage1CancelRate N) / β) := by
            dsimp only [Ck]
            ring
    exact le_of_mul_le_mul_left hprod_ineq hvol_pos

private theorem multiscale_condRGVariance_and_correlator_inv_beta_m44
    {N : ℕ} (hN : 2 ≤ N) (k : ℕ) {M : Fin 4 → ℕ} [∀ α, NeZero (M α)]
    (hM2 : ∀ α : Fin 4, 2 ≤ M α) {β : ℝ} (hβ : 1 ≤ β)
    (hlogLs : ∀ i : Fin 3, Real.log β ≤ ((rgScaleLattice k M i.succ : ℕ) : ℝ))
    {S : Finset (Link4D (rgScaleLattice k M))} {C_F : ℝ} (hCF : 0 ≤ C_F)
    {F : GaugeConfig N (rgScaleLattice k M) → ℝ} (hF_cont : Continuous F)
    (hF_gauge : ∀ (Γ : Site4D (rgScaleLattice k M) → SUN N) U, F (gaugeTransform Γ U) = F U)
    (hlip : IsLinkFrobQuadLipschitz S C_F F) :
    let w0 := boltzmannWeight (N := N) (L := rgScaleLattice k M) β
    let wk := iteratedPushWeight k w0
    let Ek := iteratedCondExpectation k w0 F
    let B_k : ℝ :=
      (C_F * (S.card : ℝ) * 152534016 * ((16 : ℝ) ^ k) * (((8 : ℝ) ^ k - 1) / 7) *
        (N : ℝ) ^ 2 * stage1CancelRate N) / β
    iteratedExpectedUVVarianceSum k w0 F +
        weightedExpectation wk (fun V => (Ek V - F (prolongRGScale k V)) ^ 2) ≤ B_k ∧
    iteratedExpectedUVVarianceSum k w0 F ≤ B_k ∧
    weightedExpectation wk (fun V => (Ek V - F (prolongRGScale k V)) ^ 2) ≤ B_k ∧
    ∀ τ : ℕ,
      |sliceConnectedCorrelator N (rgScaleLattice k M) β F (2 ^ k * τ) -
          weightedConnectedCorrelator wk Ek τ| ≤ B_k := by
  let w0 := boltzmannWeight (N := N) (L := rgScaleLattice k M) β
  let wk := iteratedPushWeight k w0
  let Ek := iteratedCondExpectation k w0 F
  let G : GaugeConfig N M → ℝ := fun V => F (prolongRGScale k V)
  let B_k : ℝ :=
    (C_F * (S.card : ℝ) * 152534016 * ((16 : ℝ) ^ k) * (((8 : ℝ) ^ k - 1) / 7) *
      (N : ℝ) ^ 2 * stage1CancelRate N) / β
  have hw0_cont : Continuous w0 := continuous_boltzmannWeight β
  have hw0_pos : ∀ U : GaugeConfig N (rgScaleLattice k M), 0 < w0 U := boltzmannWeight_pos β
  have hw0_gauge :
      ∀ (Γ : Site4D (rgScaleLattice k M) → SUN N) (U : GaugeConfig N (rgScaleLattice k M)),
        w0 (gaugeTransform Γ U) = w0 U := by
    intro Γ U; dsimp only [w0]; unfold boltzmannWeight; rw [wilsonAction_gaugeTransform]
  rcases multiscale_weighted_rg_core_m44 k hw0_cont hw0_pos hw0_gauge with
    ⟨hkw_cont, hkw_pos, _, _, _, hk_F⟩
  rcases hk_F hF_cont hF_gauge with
    ⟨_, _, _, _, _, _, hpyth⟩
  have hG_cont : Continuous G := hF_cont.comp (continuous_prolongRGScale_m44 k)
  have hvar_id := hpyth hG_cont
  have hpt : ∀ U : GaugeConfig N (rgScaleLattice k M),
      (F U - G (pureRGDecimate k U)) ^ 2 ≤
        C_F * ∑ e ∈ S,
          frobNormSq
            ((multiscaleBlockAxialGaugeFix k U e).1 -
              (prolongRGScale k (pureRGDecimate k U) e).1) := by
    intro U
    have hFU : F U = F (multiscaleBlockAxialGaugeFix k U) :=
      (hF_gauge (multiscaleCornerHolonomy k U) U).symm
    dsimp only [G]
    rw [hFU]
    exact hlip (multiscaleBlockAxialGaugeFix k U) (prolongRGScale k (pureRGDecimate k U))
  have hZ_pos : 0 < partitionFunction N (rgScaleLattice k M) β :=
    partitionFunction_pos N (rgScaleLattice k M) β
  have hlhs_cont :
      Continuous (fun U : GaugeConfig N (rgScaleLattice k M) =>
        (F U - G (pureRGDecimate k U)) ^ 2) :=
    (hF_cont.sub (hG_cont.comp (continuous_pureRGDecimate_m44 k))).pow 2
  have hδ_cont : ∀ e : Link4D (rgScaleLattice k M),
      Continuous (fun U : GaugeConfig N (rgScaleLattice k M) =>
        frobNormSq
          ((multiscaleBlockAxialGaugeFix k U e).1 -
            (prolongRGScale k (pureRGDecimate k U) e).1)) :=
    fun e => continuous_multiscaleProlongationDiff_m44 k e
  have hrhs_cont : Continuous (fun U : GaugeConfig N (rgScaleLattice k M) =>
      C_F * ∑ e ∈ S,
        frobNormSq
          ((multiscaleBlockAxialGaugeFix k U e).1 -
            (prolongRGScale k (pureRGDecimate k U) e).1)) :=
    continuous_const.mul (continuous_finsetSum S fun e _ => hδ_cont e)
  have hmono :
      wilsonExpectation N (rgScaleLattice k M) β
          (fun U => (F U - G (pureRGDecimate k U)) ^ 2) ≤
        wilsonExpectation N (rgScaleLattice k M) β
          (fun U => C_F * ∑ e ∈ S,
            frobNormSq
              ((multiscaleBlockAxialGaugeFix k U e).1 -
                (prolongRGScale k (pureRGDecimate k U) e).1)) := by
    unfold wilsonExpectation
    refine div_le_div_of_nonneg_right ?_ (le_of_lt hZ_pos)
    exact integral_mono
      ((hlhs_cont.mul hw0_cont).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _))
      ((hrhs_cont.mul hw0_cont).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _))
      fun U => mul_le_mul_of_nonneg_right (hpt U) (le_of_lt (boltzmannWeight_pos β U))
  rw [wilsonExpectation_const_mul,
    wilsonExpectation_finset_sum_m44 β S _ (fun e _ => hδ_cont e)] at hmono
  have hsum_S :
      (∑ e ∈ S,
        wilsonExpectation N (rgScaleLattice k M) β
          (fun U =>
            frobNormSq
              ((multiscaleBlockAxialGaugeFix k U e).1 -
                (prolongRGScale k (pureRGDecimate k U) e).1))) ≤
      (S.card : ℝ) *
        ((152534016 * ((16 : ℝ) ^ k) * (((8 : ℝ) ^ k - 1) / 7) *
          (N : ℝ) ^ 2 * stage1CancelRate N) / β) := by
    have h1 := Finset.sum_le_sum (s := S) fun e _ =>
      singleLink_multiscale_prolongation_moment_volumeFree_m44 hN k hM2 hβ hlogLs e
    rwa [Finset.sum_const, nsmul_eq_mul] at h1
  have hsum_bound :
      iteratedExpectedUVVarianceSum k w0 F +
          weightedExpectation wk (fun V => (Ek V - F (prolongRGScale k V)) ^ 2) ≤ B_k := by
    change iteratedExpectedUVVarianceSum k w0 F +
      weightedExpectation wk (fun V => (Ek V - G V) ^ 2) ≤ B_k
    rw [hvar_id]
    change wilsonExpectation N (rgScaleLattice k M) β
      (fun U => (F U - G (pureRGDecimate k U)) ^ 2) ≤ B_k
    calc wilsonExpectation N (rgScaleLattice k M) β
            (fun U => (F U - G (pureRGDecimate k U)) ^ 2)
        ≤ C_F * ((S.card : ℝ) *
            ((152534016 * ((16 : ℝ) ^ k) * (((8 : ℝ) ^ k - 1) / 7) *
              (N : ℝ) ^ 2 * stage1CancelRate N) / β)) :=
          le_trans hmono (mul_le_mul_of_nonneg_left hsum_S hCF)
      _ = B_k := by dsimp only [B_k]; ring
  have hdisc_nn :
      0 ≤ weightedExpectation wk (fun V => (Ek V - F (prolongRGScale k V)) ^ 2) := by
    unfold weightedExpectation
    exact div_nonneg
      (integral_nonneg fun V => mul_nonneg (sq_nonneg _) (le_of_lt (hkw_pos V)))
      (le_of_lt (weighted_integral_pos_m44 hkw_cont hkw_pos))
  have huv_nn : 0 ≤ iteratedExpectedUVVarianceSum k w0 F :=
    (hk_F hF_cont hF_gauge).2.2.1
  have huv_le : iteratedExpectedUVVarianceSum k w0 F ≤ B_k := by linarith
  have hdisc_le :
      weightedExpectation wk (fun V => (Ek V - F (prolongRGScale k V)) ^ 2) ≤ B_k := by linarith
  have hcorr := multiscale_boltzmann_correlator_cascade_m44 k β hF_cont hF_gauge
  refine ⟨hsum_bound, huv_le, hdisc_le, fun τ => le_trans (hcorr.2.2 τ).2 huv_le⟩

/-- **Flagship Theorem 4 (Multi-Scale Block-Axial Gauge Telescope `multiscaleBlockAxialGaugeFix`,
`4^k` Pure-Decimation Action Stability, All-Coupling Global `k`-Scale UV Coercivity, and
4D-Volume-Uniform `M`-Independent Constructive `O_{N, k}(β⁻¹)` Multi-Scale Conditional Variance &
Macroscopic-Lag `2^k · τ` Correlator Convergence)**:
1. **`N`-Free `4^k` Pure-Decimation Action Stability & Multi-Scale Block-Axial Gauge Telescope**:
   - For every `1 ≤ N`, `0 ≤ β`, and fine configuration `U : GaugeConfig N (2 • M)`, non-Abelian
     `2 × 2` surface-lasso factorization across pairwise disjoint 4-plaquette tiles proves
     `wilsonAction β (pureDecimatedGaugeConfig U) ≤ 4 * wilsonAction β U`, and across `k` scales
     `wilsonAction β (pureRGDecimate k U) ≤ 4^k * wilsonAction β U` (with color-independent base `4`);
   - `multiscaleBlockAxialGaugeFix k` is continuous on `GaugeConfig N (rgScaleLattice k M)`,
     equals `gaugeTransform (multiscaleCornerHolonomy k U) U` (preserving `wilsonAction β` and all
     gauge-invariant observables), commutes with `2^k`-sublattice translations
     `configTranslate (embedRGScaleSite k z)`, and satisfies unconditional all-coupling (`∀ β > 0`)
     4D-volume-free global `k`-scale UV mass coercivity
     `∑_e frobNormSq ((multiscaleBlockAxialGaugeFix k U e).1 - (prolongRGScale k (pureRGDecimate k U) e).1) ≤ ((25422336 * ((64^k - 1) / 63) * N²) / β) * wilsonAction β U`
     and `2^k`-sublattice coercivity
     `∑_{z : Site4D M} frobNormSq ((multiscaleBlockAxialGaugeFix k U (e.1 + 2^k z, e.2)).1 - (prolongRGScale k (pureRGDecimate k U) (e.1 + 2^k z, e.2)).1) ≤ ((25422336 * ((8^k - 1) / 7) * N²) / β) * wilsonAction β U`.
2. **4D-Volume-Uniform (`M`-Independent) Constructive Weak-Coupling `O_{N, k}(β⁻¹)` Decay of
   Multi-Scale UV Conditional Variance, Prolongation Discrepancy, and Macroscopic-Lag Correlators**:
   For every `2 ≤ N`, scale depth `k : ℕ`, coarse lattice `M` (`∀ α, 2 ≤ M α`), and `1 ≤ β`
   satisfying `∀ i : Fin 3, Real.log β ≤ (rgScaleLattice k M i.succ : ℝ)`:
   - Every link `e : Link4D (rgScaleLattice k M)` satisfies the `M`-independent `O_{N, k}(β⁻¹)`
     bound
     `wilsonExpectation N (rgScaleLattice k M) β (fun U => frobNormSq ((multiscaleBlockAxialGaugeFix k U e).1 - (prolongRGScale k (pureRGDecimate k U) e).1)) ≤ (152534016 * 16^k * ((8^k - 1) / 7) * N² * stage1CancelRate N) / β`;
   - For every continuous gauge-invariant observable `F : GaugeConfig N (rgScaleLattice k M) → ℝ`
     satisfying `IsLinkFrobQuadLipschitz S C_F F` (`0 ≤ C_F`), letting
     `B_k := (C_F * S.card * 152534016 * 16^k * ((8^k - 1) / 7) * N² * stage1CancelRate N) / β`,
     both the cumulative `k`-scale expected UV conditional variance sum
     `iteratedExpectedUVVarianceSum k (boltzmannWeight β) F` and the `k`-scale tree-level
     prolongation discrepancy
     `weightedExpectation (iteratedPushWeight k (boltzmannWeight β)) ((iteratedCondExpectation k (boltzmannWeight β) F - F ∘ prolongRGScale k)²)`—as
     well as their sum and the macroscopic-lag (`2^k · τ`) effective-RG temporal correlator error
     `|sliceConnectedCorrelator N (rgScaleLattice k M) β F (2^k * τ) - weightedConnectedCorrelator (iteratedPushWeight k (boltzmannWeight β)) (iteratedCondExpectation k (boltzmannWeight β) F) τ|`
     uniformly across **all** `τ : ℕ`—are bounded above by the **4D-volume-free (`M`-independent)**
     `O_{N, k}(β⁻¹)` constant `B_k`. -/
theorem multiscaleCondRGVariance_volumeFree_inv_beta_decay_and_correlator_approximation
    {N : ℕ} {M : Fin 4 → ℕ} [∀ α, NeZero (M α)] :
    ((1 ≤ N → ∀ {β : ℝ}, 0 ≤ β →
        (∀ U : GaugeConfig N (fun α => 2 * M α),
          wilsonAction β (pureDecimatedGaugeConfig U) ≤ 4 * wilsonAction β U) ∧
        (∀ (k : ℕ) (U : GaugeConfig N (rgScaleLattice k M)),
          wilsonAction β (pureRGDecimate k U) ≤ ((4 : ℝ) ^ k) * wilsonAction β U)) ∧
      (∀ k : ℕ,
        Continuous (multiscaleBlockAxialGaugeFix (N := N) (M := M) k) ∧
        (∀ U : GaugeConfig N (rgScaleLattice k M),
          multiscaleBlockAxialGaugeFix k U =
            gaugeTransform (multiscaleCornerHolonomy k U) U ∧
          ∀ β : ℝ, wilsonAction β (multiscaleBlockAxialGaugeFix k U) = wilsonAction β U) ∧
        (∀ (z : Site4D M) (U : GaugeConfig N (rgScaleLattice k M)),
          multiscaleBlockAxialGaugeFix k (configTranslate (embedRGScaleSite k z) U) =
            configTranslate (embedRGScaleSite k z) (multiscaleBlockAxialGaugeFix k U)) ∧
        (1 ≤ N → ∀ {β : ℝ}, 0 < β → ∀ U : GaugeConfig N (rgScaleLattice k M),
          (∑ e : Link4D (rgScaleLattice k M),
            frobNormSq
              ((multiscaleBlockAxialGaugeFix k U e).1 -
                (prolongRGScale k (pureRGDecimate k U) e).1)) ≤
            ((25422336 * (((64 : ℝ) ^ k - 1) / 63) * (N : ℝ) ^ 2) / β) * wilsonAction β U ∧
          ∀ e : Link4D (rgScaleLattice k M),
            (∑ z : Site4D M,
              frobNormSq
                ((multiscaleBlockAxialGaugeFix k U
                    (siteTranslate (embedRGScaleSite k z) e.1, e.2)).1 -
                  (prolongRGScale k (pureRGDecimate k U)
                    (siteTranslate (embedRGScaleSite k z) e.1, e.2)).1)) ≤
            ((25422336 * (((8 : ℝ) ^ k - 1) / 7) * (N : ℝ) ^ 2) / β) * wilsonAction β U))) ∧
    (2 ≤ N → (∀ α : Fin 4, 2 ≤ M α) →
      ∀ (k : ℕ) {β : ℝ}, 1 ≤ β →
        (∀ i : Fin 3, Real.log β ≤ ((rgScaleLattice k M i.succ : ℕ) : ℝ)) →
          (∀ e : Link4D (rgScaleLattice k M),
            wilsonExpectation N (rgScaleLattice k M) β
              (fun U =>
                frobNormSq
                  ((multiscaleBlockAxialGaugeFix k U e).1 -
                    (prolongRGScale k (pureRGDecimate k U) e).1)) ≤
              (152534016 * ((16 : ℝ) ^ k) * (((8 : ℝ) ^ k - 1) / 7) *
                (N : ℝ) ^ 2 * stage1CancelRate N) / β) ∧
          (∀ {S : Finset (Link4D (rgScaleLattice k M))} {C_F : ℝ}, 0 ≤ C_F →
            ∀ {F : GaugeConfig N (rgScaleLattice k M) → ℝ}, Continuous F →
              (∀ (Γ : Site4D (rgScaleLattice k M) → SUN N) U,
                F (gaugeTransform Γ U) = F U) →
              IsLinkFrobQuadLipschitz S C_F F →
                let Lk := rgScaleLattice k M
                let w0 := boltzmannWeight (N := N) (L := Lk) β
                let wk := iteratedPushWeight k w0
                let Ek := iteratedCondExpectation k w0 F
                let B_k : ℝ :=
                  (C_F * (S.card : ℝ) * 152534016 * ((16 : ℝ) ^ k) * (((8 : ℝ) ^ k - 1) / 7) *
                    (N : ℝ) ^ 2 * stage1CancelRate N) / β
                iteratedExpectedUVVarianceSum k w0 F +
                    weightedExpectation wk (fun V => (Ek V - F (prolongRGScale k V)) ^ 2) ≤ B_k ∧
                iteratedExpectedUVVarianceSum k w0 F ≤ B_k ∧
                weightedExpectation wk (fun V => (Ek V - F (prolongRGScale k V)) ^ 2) ≤ B_k ∧
                ∀ τ : ℕ,
                  |sliceConnectedCorrelator N Lk β F (2 ^ k * τ) -
                      weightedConnectedCorrelator wk Ek τ| ≤ B_k)) :=
  ⟨⟨fun hN1 {_β} hβ =>
      ⟨fun U => wilsonAction_pureDecimatedGaugeConfig_le_four_mul_m44 hN1 hβ U,
       fun k U => wilsonAction_pureRGDecimate_le_four_pow_m44 hN1 k hβ U⟩,
    fun k =>
      ⟨continuous_multiscaleBlockAxialGaugeFix_m44 k,
       fun U => ⟨rfl, fun β => wilsonAction_gaugeTransform β (multiscaleCornerHolonomy k U) U⟩,
       fun z U => (multiscale_configTranslate_equivariance_m44 k z).2.1 U,
       fun hN1 {_β} hβ U =>
         ⟨global_multiscale_prolongation_coercivity_m44 hN1 k hβ U,
          fun e => sublattice_sum_multiscale_prolongation_coercivity_m44 hN1 k hβ U e⟩⟩⟩,
   fun hN hM2 k {_β} hβ hlog =>
     ⟨fun e => singleLink_multiscale_prolongation_moment_volumeFree_m44 hN k hM2 hβ hlog e,
      fun {_S} {_CF} hCF {_F} hF_cont hF_gauge hlip =>
        multiscale_condRGVariance_and_correlator_inv_beta_m44
          hN k hM2 hβ hlog hCF hF_cont hF_gauge hlip⟩⟩

end TruthMines.YangMills4DMassGap
