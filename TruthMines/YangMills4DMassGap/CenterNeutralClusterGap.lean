module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Integral.Prod
public import TruthMines.YangMills4DMassGap.FoldedSliceDecomposition
public import TruthMines.YangMills4DMassGap.SingleLinkDobrushin
public import TruthMines.YangMills4DMassGap.SliceCorrelatorHankel

/-!
# Center-Neutral `SU(N)` Conditional-Transfer Contraction and All-Observable Cylinder Exponential Clustering

Establishes unconditional exponential clustering across the **entire algebra of continuous
zero-slice spatial observables** (including `ℤ_N`-center-neutral spatial plaquette observables such
as `zeroSliceSpatialPlaquette` and `zeroSliceCubicScalarPlaquette`) on 4D periodic `SU(N)` tori
`L 0 = 2 * M`:

1. **Exact Temporal `ℤ_N` Center-Neutrality of Zero-Slice Spatial Observables**
   (`IsZeroSliceSpatialObservable.temporalCenterTwist_eq`,
   `zeroSliceSpatialPlaquette_temporalCenterTwist`):
   Every zero-slice spatial observable is strictly invariant under all temporal hyperplane `ℤ_N`
   center twists `temporalCenterTwist t₀ k`, explaining directly on 4D `SU(N)` why `ℤ_N` center
   symmetry alone cannot disorder spatial-plaquette slice correlators.
2. **Folded-Slice Conditional Gibbs Transfer Operator & Doeblin `L²`-Contraction**
   (`foldedTransfer`, `continuous_foldedTransfer`, `foldedTransfer_congr_succ`,
   `wilsonExpectation_foldedTransfer_mul`, `wilsonExpectation_foldedTransfer_sq_le`):
   Conditioning an `IsPastFoldedLink M k`-supported mean-zero observable `h` on the complement
   `¬ IsPastFoldedLink M k` cancels `actionComp M k`, produces a continuous mean-zero observable
   `foldedTransfer M k β h` supported on `IsPastFoldedLink M (k + 1)`, preserves inner products
   against observables supported on `¬ IsPastFoldedLink M k`, and contracts Gibbs `L²` variance by
   `1 - exp (-12 * β * L_1 * L_2 * L_3)` at every folded rung `0 ≤ k < M`.
3. **Full-Spectrum All-Coupling Exponential Decay and Periodic Wrap-Around**
   (`sliceConnectedCorrelator_sq_le_cylinderDecay`,
   `abs_sliceConnectedCorrelator_le_cylinderDecay`,
   `sliceConnectedCorrelator_periodic_mirror`,
   `abs_sliceConnectedCorrelator_le_foldedCylinderDecay`,
   `sliceConnectedCorrelator_even_pos_and_expDecay`,
   `zeroSliceSpatialPlaquette_centerNeutral_pos_and_expDecay`):
   Proves `(C_O(τ))² ≤ (1 - e^{-12 β L_1 L_2 L_3})^τ * (C_O(0))²` for all `0 ≤ τ ≤ M`, exponential
   decay `|C_O(τ)| ≤ C_O(0) * exp(-m_cyl(L, β) * min(τ, 2M - τ))` across the full periodic circle
   `0 ≤ τ ≤ 2M` with `m_cyl(L, β) = -(1/2) ln(1 - e^{-12 β L_1 L_2 L_3}) > 0`, and simultaneous
   `0 < C_{P_{12}}(0)` plus OS-positive exponential decay `0 ≤ C_{P_{12}}(2t) ≤ C_{P_{12}}(0) e^{-2 m_cyl t}`
   on the half-torus `2 * t ≤ M` for the zero-slice spatial plaquette observable.
4. **Thickness-`ℓ` Block Conditional-Transfer Contraction, Remainder Control & OS Log-Convex Endpoint Interpolation**
   (`blockFoldedTransfer`, `HasBlockTransferContraction`, `hasBlockTransferContraction_of_doeblin`,
   `sliceConnectedCorrelator_le_of_blockTransferContraction`, `logConvex_pow_le_endpoints`,
   `sliceConnectedCorrelator_even_le_of_blockTransferContraction`):
   Iterating thickness-`ℓ` block transfer operators yields the integer-floor half-torus bound
   `|C_O(τ)| ≤ C_O(0) * q ^ (τ / ℓ)` across arbitrary `0 ≤ τ ≤ M` (handling incomplete remainder
   blocks automatically via conditional tower orthogonality), and combining even-block (`ℓ = 2 b`)
   endpoint contraction with 4D `SU(N)` OS reflection log-convexity eliminates remainder loss
   completely, yielding exact fractional decay `C_O(2t) ≤ C_O(0) * exp(-((-ln q) / (2b)) * (2t))`
   for all `0 ≤ t ≤ (M / (2b)) * b`.
5. **Direct Multiscale Slab Collapse, Elitzur Pure-Gauge Annihilation, and Two-Region Gauge-Invariant Slab Covariance Equivalence**
   (`foldedTransfer_gaugeTransform`, `blockFoldedTransfer_eq_foldedTransfer_last`,
   `pastGaugeProject`, `blockFoldedTransfer_pastGaugeProject_eq`,
   `blockFoldedTransfer_sub_pastGaugeProject_eq_zero`,
   `HasGaugeInvariantBlockTransferContraction`, `hasBlockTransferContraction_iff_gaugeInvariant`,
   `HasGaugeInvariantSlabCovarianceDecay`,
   `hasBlockTransferContraction_iff_gaugeInvariantSlabCovariance`,
   `HasCenteredGaugeInvariantSlabCovarianceDecay`,
   `hasBlockTransferContraction_iff_centeredGaugeInvariantSlabCovariance`,
   `wilsonExpectation_foldedTransfer_pythagoras`,
   `HasGaugeInvariantSlabConditionalVarianceFloor`,
   `hasBlockTransferContraction_iff_slabConditionalVarianceFloor`):
   Collapses the `ℓ`-fold iterated block operator `blockFoldedTransfer M k β ℓ h` identically to
   the single direct slab conditional expectation `foldedTransfer M (k + ℓ - 1) β h`, proves exact
   annihilation (`= 0`) of all pure-gauge fluctuations `h - pastGaugeProject M k h` for `2 ≤ ℓ` at
   all couplings `β ∈ ℝ`, and establishes exact equivalences between `HasBlockTransferContraction`,
   centered two-region `L²` covariance–variance decay `Cov_β(h, g)² ≤ q² Var_β(h) Var_β(g)` across
   thickness `ℓ - 1`, and the interior-slab gauge-invariant conditional-variance Poincaré floor
   `(1 - q²) Var_β(h) ≤ 𝔼_β[(h - T_{sℓ+ℓ-1} h)²]`.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.YangMills4DMassGap

open MeasureTheory Set Finset Matrix
open scoped BigOperators Matrix

/-! ## Section 1: Temporal `ℤ_N` Center-Neutrality & Periodic Time-Circle Mirror Symmetry -/

/-- Every zero-slice spatial observable is strictly invariant under all temporal hyperplane `ℤ_N`
center twists `temporalCenterTwist t₀ k`. -/
theorem IsZeroSliceSpatialObservable.temporalCenterTwist_eq {N : ℕ} [NeZero N]
    {L : Fin 4 → ℕ} {O : GaugeConfig N L → ℝ} (hO : IsZeroSliceSpatialObservable O)
    (t₀ : ZMod (L 0)) (k : ZMod N) (U : GaugeConfig N L) :
    O (temporalCenterTwist t₀ k U) = O U := by
  refine hO (temporalCenterTwist t₀ k U) U fun e hμ _ => ?_
  unfold temporalCenterTwist temporalCenterMultiplier
  dsimp only [Pi.mul_apply]
  simp [hμ]

/-- The local `SU(N)` gauge-invariant spatial plaquette observable `zeroSliceSpatialPlaquette`
is strictly neutral under every temporal hyperplane `ℤ_N` center twist. -/
theorem zeroSliceSpatialPlaquette_temporalCenterTwist {N : ℕ} [NeZero N]
    {L : Fin 4 → ℕ} (x : Site4D L) (t₀ : ZMod (L 0)) (k : ZMod N) (U : GaugeConfig N L) :
    zeroSliceSpatialPlaquette x (temporalCenterTwist t₀ k U) =
      zeroSliceSpatialPlaquette x U :=
  (isZeroSliceSpatialObservable_zeroSliceSpatialPlaquette x).temporalCenterTwist_eq t₀ k U

/-- Exact periodic mirror symmetry `C_O(L_0 - τ) = C_O(τ)` (`0 ≤ τ ≤ L_0`) of real two-point
Euclidean time-slice correlators on a periodic 4D torus. -/
theorem sliceConnectedCorrelator_periodic_mirror {N : ℕ}
    {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] (β : ℝ)
    (O : GaugeConfig N L → ℝ) {τ : ℕ} (hτ : τ ≤ L 0) :
    sliceConnectedCorrelator N L β O (L 0 - τ) =
      sliceConnectedCorrelator N L β O τ := by
  set σ : ℕ := L 0 - τ
  set μO : ℝ := wilsonExpectation N L β O
  unfold sliceConnectedCorrelator
  change wilsonExpectation N L β (fun U =>
      (O U - μO) * (O (timeShiftConfig (σ : ZMod (L 0)) U) - μO)) =
    wilsonExpectation N L β (fun U =>
      (O U - μO) * (O (timeShiftConfig (τ : ZMod (L 0)) U) - μO))
  rw [← wilsonExpectation_timeShiftConfig β (σ : ZMod (L 0))
    (fun U => (O U - μO) * (O (timeShiftConfig (τ : ZMod (L 0)) U) - μO))]
  congr 1
  funext U
  have hsum : ((σ : ZMod (L 0)) + (τ : ZMod (L 0))) = 0 := by
    rw [← Nat.cast_add, show σ + τ = L 0 by omega, ZMod.natCast_self]
  have hshift :
      timeShiftConfig (τ : ZMod (L 0)) (timeShiftConfig (σ : ZMod (L 0)) U) = U := by
    rw [timeShiftConfig_add, hsum, timeShiftConfig_zero]
  rw [hshift, mul_comm]

/-! ## Section 2: Folded-Slice Conditional Gibbs Transfer Operator and Tower Identity -/

abbrev PastSub (M k : ℕ) (L : Fin 4 → ℕ) :=
  { e : Link4D L // IsPastFoldedLink M k e }

abbrev CompSub (M k : ℕ) (L : Fin 4 → ℕ) :=
  { e : Link4D L // ¬IsPastFoldedLink M k e }

noncomputable def foldedSplitEquiv (M k N : ℕ) (L : Fin 4 → ℕ) :
    GaugeConfig N L ≃ᵐ ((PastSub M k L → SUN N) × (CompSub M k L → SUN N)) :=
  MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Link4D L => SUN N) (IsPastFoldedLink M k)

noncomputable def mergeFoldedCfg {M k N : ℕ} {L : Fin 4 → ℕ}
    (uP : PastSub M k L → SUN N) (uC : CompSub M k L → SUN N) : GaugeConfig N L :=
  (foldedSplitEquiv M k N L).symm (uP, uC)

noncomputable def pastOnlyCfg {M k N : ℕ} {L : Fin 4 → ℕ}
    (uP : PastSub M k L → SUN N) : GaugeConfig N L :=
  mergeFoldedCfg uP (fun _ => 1)

noncomputable def compOnlyCfg {M k N : ℕ} {L : Fin 4 → ℕ}
    (uC : CompSub M k L → SUN N) : GaugeConfig N L :=
  mergeFoldedCfg (fun _ => 1) uC

private theorem mergeFoldedCfg_apply_past {M k N : ℕ} {L : Fin 4 → ℕ}
    (uP : PastSub M k L → SUN N) (uC : CompSub M k L → SUN N)
    {e : Link4D L} (he : IsPastFoldedLink M k e) :
    mergeFoldedCfg uP uC e = uP ⟨e, he⟩ := by
  change (Equiv.piEquivPiSubtypeProd (IsPastFoldedLink M k) (fun _ : Link4D L => SUN N)).symm
    (uP, uC) e = uP ⟨e, he⟩
  simp [Equiv.piEquivPiSubtypeProd_symm_apply, he]

private theorem mergeFoldedCfg_apply_comp {M k N : ℕ} {L : Fin 4 → ℕ}
    (uP : PastSub M k L → SUN N) (uC : CompSub M k L → SUN N)
    {e : Link4D L} (he : ¬IsPastFoldedLink M k e) :
    mergeFoldedCfg uP uC e = uC ⟨e, he⟩ := by
  change (Equiv.piEquivPiSubtypeProd (IsPastFoldedLink M k) (fun _ : Link4D L => SUN N)).symm
    (uP, uC) e = uC ⟨e, he⟩
  simp [Equiv.piEquivPiSubtypeProd_symm_apply, he]

private theorem continuous_mergeFoldedCfg (M k N : ℕ) (L : Fin 4 → ℕ) :
    Continuous (fun q : (PastSub M k L → SUN N) × (CompSub M k L → SUN N) =>
      mergeFoldedCfg q.1 q.2) := by
  refine continuous_pi fun e => ?_
  by_cases he : IsPastFoldedLink M k e
  · let ep : PastSub M k L := ⟨e, he⟩
    have hfn : (fun q : (PastSub M k L → SUN N) × (CompSub M k L → SUN N) =>
        mergeFoldedCfg q.1 q.2 e) = fun q => q.1 ep :=
      funext fun q => mergeFoldedCfg_apply_past q.1 q.2 he
    rw [hfn]
    exact (continuous_apply ep).comp continuous_fst
  · let ec : CompSub M k L := ⟨e, he⟩
    have hfn : (fun q : (PastSub M k L → SUN N) × (CompSub M k L → SUN N) =>
        mergeFoldedCfg q.1 q.2 e) = fun q => q.2 ec :=
      funext fun q => mergeFoldedCfg_apply_comp q.1 q.2 he
    rw [hfn]
    exact (continuous_apply ec).comp continuous_snd

private theorem continuous_pastOnlyCfg (M k N : ℕ) (L : Fin 4 → ℕ) :
    Continuous (pastOnlyCfg (M := M) (k := k) (N := N) (L := L)) := by
  refine continuous_pi fun e => ?_
  by_cases he : IsPastFoldedLink M k e
  · let ep : PastSub M k L := ⟨e, he⟩
    have hfn : (fun uP : PastSub M k L → SUN N => pastOnlyCfg uP e) =
        fun uP => uP ep := funext fun uP => mergeFoldedCfg_apply_past uP _ he
    rw [hfn]; exact continuous_apply ep
  · have hfn : (fun uP : PastSub M k L → SUN N => pastOnlyCfg uP e) =
        fun _ => (1 : SUN N) := funext fun uP => mergeFoldedCfg_apply_comp uP _ he
    rw [hfn]; exact continuous_const

private theorem continuous_mergeFoldedCfg_left (M k N : ℕ) {L : Fin 4 → ℕ}
    (uC : CompSub M k L → SUN N) :
    Continuous (fun uP : PastSub M k L → SUN N => mergeFoldedCfg uP uC) := by
  refine continuous_pi fun e => ?_
  by_cases he : IsPastFoldedLink M k e
  · let ep : PastSub M k L := ⟨e, he⟩
    have hfn : (fun uP : PastSub M k L → SUN N => mergeFoldedCfg uP uC e) =
        fun uP => uP ep := funext fun uP => mergeFoldedCfg_apply_past uP uC he
    rw [hfn]; exact continuous_apply ep
  · have hfn : (fun uP : PastSub M k L → SUN N => mergeFoldedCfg uP uC e) =
        fun _ => uC ⟨e, he⟩ := funext fun uP => mergeFoldedCfg_apply_comp uP uC he
    rw [hfn]; exact continuous_const

noncomputable def extractCompCfg {M k N : ℕ} {L : Fin 4 → ℕ}
    (U : GaugeConfig N L) : CompSub M k L → SUN N :=
  fun ec => U ec.1

private theorem continuous_extractCompCfg (M k N : ℕ) (L : Fin 4 → ℕ) :
    Continuous (extractCompCfg (M := M) (k := k) (N := N) (L := L)) :=
  continuous_pi fun ec => continuous_apply ec.1

private theorem extractCompCfg_mergeFoldedCfg {M k N : ℕ} {L : Fin 4 → ℕ}
    (uP : PastSub M k L → SUN N) (uC : CompSub M k L → SUN N) :
    extractCompCfg (mergeFoldedCfg uP uC) = uC := by
  funext ec
  exact mergeFoldedCfg_apply_comp uP uC ec.2

noncomputable def pastHaar (M k N : ℕ) (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)] :
    Measure (PastSub M k L → SUN N) :=
  Measure.pi fun _ => sunHaar N

noncomputable def compHaar (M k N : ℕ) (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)] :
    Measure (CompSub M k L → SUN N) :=
  Measure.pi fun _ => sunHaar N

instance instIsProbabilityMeasurePastHaar (M k N : ℕ) (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)] :
    IsProbabilityMeasure (pastHaar M k N L) := by
  unfold pastHaar; infer_instance

private instance instIsOpenPosMeasurePastHaar (M k N : ℕ) (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)] :
    Measure.IsOpenPosMeasure (pastHaar M k N L) := by
  unfold pastHaar; infer_instance

private instance instIsProbabilityMeasureCompHaar (M k N : ℕ) (L : Fin 4 → ℕ)
    [∀ μ, NeZero (L μ)] :
    IsProbabilityMeasure (compHaar M k N L) := by
  unfold compHaar; infer_instance

noncomputable def rungKernel {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (M k : ℕ) (β : ℝ) (uP : PastSub M k L → SUN N) (uC : CompSub M k L → SUN N) : ℝ :=
  Real.exp (-actionPast M k β (pastOnlyCfg uP)) *
    Real.exp (-actionRung M k β (mergeFoldedCfg uP uC))

noncomputable def rungDenom {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (M k : ℕ) (β : ℝ) (uC : CompSub M k L → SUN N) : ℝ :=
  ∫ uP, rungKernel M k β uP uC ∂(pastHaar M k N L)

private theorem continuous_rungKernel_uncurry {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (M k : ℕ) (β : ℝ) :
    Continuous (fun q : (CompSub M k L → SUN N) × (PastSub M k L → SUN N) =>
      rungKernel M k β q.2 q.1) := by
  unfold rungKernel
  have h1 : Continuous (fun q : (CompSub M k L → SUN N) × (PastSub M k L → SUN N) =>
      Real.exp (-actionPast M k β (pastOnlyCfg q.2))) :=
    Real.continuous_exp.comp
      (((continuous_actionPast M k β).comp (continuous_pastOnlyCfg M k N L)).neg.comp
        continuous_snd)
  have h2 : Continuous (fun q : (CompSub M k L → SUN N) × (PastSub M k L → SUN N) =>
      Real.exp (-actionRung M k β (mergeFoldedCfg q.2 q.1))) :=
    Real.continuous_exp.comp
      (((continuous_actionRung M k β).comp
        ((continuous_mergeFoldedCfg M k N L).comp continuous_swap)).neg)
  exact h1.mul h2

private theorem continuous_rungDenom {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (M k : ℕ) (β : ℝ) :
    Continuous (rungDenom (N := N) (L := L) M k β) := by
  have hc := continuous_parametric_integral_of_continuous
    (μ := pastHaar M k N L)
    (f := fun (uC : CompSub M k L → SUN N) (uP : PastSub M k L → SUN N) =>
      rungKernel M k β uP uC)
    (continuous_rungKernel_uncurry M k β)
    (s := Set.univ) isCompact_univ
  unfold rungDenom
  simpa only [Measure.restrict_univ] using hc

private theorem pastBasePartition_pos {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (M k : ℕ) (β : ℝ) :
    0 < ∫ uP : PastSub M k L → SUN N,
      Real.exp (-actionPast M k β (pastOnlyCfg (L := L) uP)) ∂(pastHaar M k N L) := by
  let g : (PastSub M k L → SUN N) → ℝ := fun uP =>
    Real.exp (-actionPast M k β (pastOnlyCfg (L := L) uP))
  have hg_cont : Continuous g :=
    Real.continuous_exp.comp
      (((continuous_actionPast M k β).comp (continuous_pastOnlyCfg M k N L)).neg)
  let uP₀ : PastSub M k L → SUN N := fun _ => 1
  have hg_nn : 0 ≤ g := fun _ => le_of_lt (Real.exp_pos _)
  have hg_ne : g uP₀ ≠ 0 := ne_of_gt (Real.exp_pos _)
  exact hg_cont.integral_pos_of_hasCompactSupport_nonneg_nonzero
    (HasCompactSupport.of_compactSpace _) hg_nn hg_ne

private theorem rungKernel_pos {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (M k : ℕ) (β : ℝ) (uP : PastSub M k L → SUN N) (uC : CompSub M k L → SUN N) :
    0 < rungKernel M k β uP uC := by
  unfold rungKernel
  exact mul_pos (Real.exp_pos _) (Real.exp_pos _)

private theorem continuous_rungKernel_left {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (M k : ℕ) (β : ℝ) (uC : CompSub M k L → SUN N) :
    Continuous (fun uP : PastSub M k L → SUN N => rungKernel M k β uP uC) := by
  unfold rungKernel
  exact (Real.continuous_exp.comp
    (((continuous_actionPast M k β).comp (continuous_pastOnlyCfg M k N L)).neg)).mul
    (Real.continuous_exp.comp
      (((continuous_actionRung M k β).comp (continuous_mergeFoldedCfg_left M k N uC)).neg))

private theorem rungDenom_pos {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (M k : ℕ) (β : ℝ) (uC : CompSub M k L → SUN N) :
    0 < rungDenom M k β uC := by
  unfold rungDenom
  let g : (PastSub M k L → SUN N) → ℝ := fun uP => rungKernel M k β uP uC
  have hg_cont : Continuous g := continuous_rungKernel_left M k β uC
  let uP₀ : PastSub M k L → SUN N := fun _ => 1
  have hg_nn : 0 ≤ g := fun uP => le_of_lt (rungKernel_pos M k β uP uC)
  have hg_ne : g uP₀ ≠ 0 := ne_of_gt (rungKernel_pos M k β uP₀ uC)
  exact hg_cont.integral_pos_of_hasCompactSupport_nonneg_nonzero
    (HasCompactSupport.of_compactSpace _) hg_nn hg_ne

/-- Folded-slice conditional Gibbs transfer operator `T_k h(U) := 𝔼_β[h | ¬ IsPastFoldedLink M k](U)`,
obtained by integrating out `IsPastFoldedLink M k` after cancelling `actionComp M k`. -/
noncomputable def foldedTransfer {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (M k : ℕ) (β : ℝ) (h : GaugeConfig N L → ℝ) (U : GaugeConfig N L) : ℝ :=
  (∫ uP, h (pastOnlyCfg uP) * rungKernel M k β uP (extractCompCfg U) ∂(pastHaar M k N L)) /
    rungDenom M k β (extractCompCfg U)

theorem continuous_foldedTransfer {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (M k : ℕ) (β : ℝ) {h : GaugeConfig N L → ℝ} (hh : Continuous h) :
    Continuous (foldedTransfer M k β h) := by
  have hnum_uC : Continuous (fun uC : CompSub M k L → SUN N =>
      ∫ uP, h (pastOnlyCfg uP) * rungKernel M k β uP uC ∂(pastHaar M k N L)) := by
    have hunc : Continuous (fun q : (CompSub M k L → SUN N) × (PastSub M k L → SUN N) =>
        h (pastOnlyCfg q.2) * rungKernel M k β q.2 q.1) :=
      ((hh.comp (continuous_pastOnlyCfg M k N L)).comp continuous_snd).mul
        (continuous_rungKernel_uncurry M k β)
    have hc := continuous_parametric_integral_of_continuous
      (μ := pastHaar M k N L)
      (f := fun (uC : CompSub M k L → SUN N) (uP : PastSub M k L → SUN N) =>
        h (pastOnlyCfg uP) * rungKernel M k β uP uC)
      hunc (s := Set.univ) isCompact_univ
    simpa only [Measure.restrict_univ] using hc
  unfold foldedTransfer
  exact (hnum_uC.comp (continuous_extractCompCfg M k N L)).div
    ((continuous_rungDenom M k β).comp (continuous_extractCompCfg M k N L))
    (fun U => ne_of_gt (rungDenom_pos M k β (extractCompCfg U)))

/-- **Support Advancement (`IsPastFoldedLink M k → IsPastFoldedLink M (k + 1)`)**:
Because `actionComp M k` cancels out of `foldedTransfer M k β h`, `foldedTransfer M k β h` depends
exclusively on links in `IsPastFoldedLink M (k + 1)` (`0 ≤ k < M`, `L 0 = 2 * M`). -/
theorem foldedTransfer_congr_succ {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    {M k : ℕ} (heven : L 0 = 2 * M) (hk : k < M) (β : ℝ) (h : GaugeConfig N L → ℝ)
    {U₁ U₂ : GaugeConfig N L}
    (heq : ∀ e : Link4D L, IsPastFoldedLink M (k + 1) e → U₁ e = U₂ e) :
    foldedTransfer M k β h U₁ = foldedTransfer M k β h U₂ := by
  have hker : ∀ uP : PastSub M k L → SUN N,
      rungKernel M k β uP (extractCompCfg U₁) =
        rungKernel M k β uP (extractCompCfg U₂) := by
    intro uP
    unfold rungKernel
    have hact : actionRung M k β (mergeFoldedCfg uP (extractCompCfg U₁)) =
        actionRung M k β (mergeFoldedCfg uP (extractCompCfg U₂)) := by
      refine actionRung_congr_succ heven hk β fun e he1 => ?_
      by_cases he0 : IsPastFoldedLink M k e
      · rw [mergeFoldedCfg_apply_past _ _ he0, mergeFoldedCfg_apply_past _ _ he0]
      · rw [mergeFoldedCfg_apply_comp _ _ he0, mergeFoldedCfg_apply_comp _ _ he0]
        exact heq e he1
    rw [hact]
  unfold foldedTransfer rungDenom
  simp_rw [hker]

private theorem boltzmannWeight_mergeFoldedCfg {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    {M k : ℕ} (heven : L 0 = 2 * M) (hk : k < M) (β : ℝ)
    (uP : PastSub M k L → SUN N) (uC : CompSub M k L → SUN N) :
    boltzmannWeight β (mergeFoldedCfg uP uC) =
      rungKernel M k β uP uC * Real.exp (-actionComp M k β (compOnlyCfg uC)) := by
  unfold boltzmannWeight rungKernel
  rw [wilsonAction_folded_decomposition heven hk β (mergeFoldedCfg uP uC),
    actionPast_congr heven hk β (V := pastOnlyCfg uP) (fun e he => by
      rw [mergeFoldedCfg_apply_past _ _ he]; exact (mergeFoldedCfg_apply_past _ _ he).symm),
    actionComp_congr heven hk β (V := compOnlyCfg uC) (fun e he => by
      rw [mergeFoldedCfg_apply_comp _ _ he]; exact (mergeFoldedCfg_apply_comp _ _ he).symm)]
  rw [neg_add_rev, neg_add_rev, Real.exp_add, Real.exp_add]
  ring

/-- **Exact Conditional Gibbs Tower Identity**:
For every continuous `h` supported on `IsPastFoldedLink M k` and every continuous `ψ` supported on
`¬ IsPastFoldedLink M k`,
`⟨foldedTransfer M k β h * ψ⟩_{N, L, β} = ⟨h * ψ⟩_{N, L, β}`. -/
theorem wilsonExpectation_foldedTransfer_mul {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    {M k : ℕ} (heven : L 0 = 2 * M) (hk : k < M) (β : ℝ)
    {h ψ : GaugeConfig N L → ℝ} (hh : Continuous h) (hψ : Continuous ψ)
    (hh_supp : ∀ U₁ U₂ : GaugeConfig N L,
      (∀ e : Link4D L, IsPastFoldedLink M k e → U₁ e = U₂ e) → h U₁ = h U₂)
    (hψ_supp : ∀ U₁ U₂ : GaugeConfig N L,
      (∀ e : Link4D L, ¬IsPastFoldedLink M k e → U₁ e = U₂ e) → ψ U₁ = ψ U₂) :
    wilsonExpectation N L β (fun U => foldedTransfer M k β h U * ψ U) =
      wilsonExpectation N L β (fun U => h U * ψ U) := by
  unfold wilsonExpectation
  congr 1
  have hmp : MeasurePreserving (foldedSplitEquiv M k N L)
      (configHaar N L) ((pastHaar M k N L).prod (compHaar M k N L)) := by
    unfold foldedSplitEquiv configHaar pastHaar compHaar
    exact measurePreserving_piEquivPiSubtypeProd (fun _ : Link4D L => sunHaar N)
      (IsPastFoldedLink M k)
  have hTh_cont : Continuous (foldedTransfer M k β h) := continuous_foldedTransfer M k β hh
  rw [← hmp.symm.integral_comp' (fun U => foldedTransfer M k β h U * ψ U * boltzmannWeight β U),
    ← hmp.symm.integral_comp' (fun U => h U * ψ U * boltzmannWeight β U)]
  have hintL : Integrable
      (fun q : (PastSub M k L → SUN N) × (CompSub M k L → SUN N) =>
        foldedTransfer M k β h (mergeFoldedCfg q.1 q.2) *
          ψ (mergeFoldedCfg q.1 q.2) * boltzmannWeight β (mergeFoldedCfg q.1 q.2))
      ((pastHaar M k N L).prod (compHaar M k N L)) :=
    (((hTh_cont.mul hψ).mul (continuous_boltzmannWeight β)).comp
      (continuous_mergeFoldedCfg M k N L)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hintR : Integrable
      (fun q : (PastSub M k L → SUN N) × (CompSub M k L → SUN N) =>
        h (mergeFoldedCfg q.1 q.2) *
          ψ (mergeFoldedCfg q.1 q.2) * boltzmannWeight β (mergeFoldedCfg q.1 q.2))
      ((pastHaar M k N L).prod (compHaar M k N L)) :=
    (((hh.mul hψ).mul (continuous_boltzmannWeight β)).comp
      (continuous_mergeFoldedCfg M k N L)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  change (∫ q, foldedTransfer M k β h (mergeFoldedCfg q.1 q.2) *
      ψ (mergeFoldedCfg q.1 q.2) * boltzmannWeight β (mergeFoldedCfg q.1 q.2)
      ∂((pastHaar M k N L).prod (compHaar M k N L))) =
    ∫ q, h (mergeFoldedCfg q.1 q.2) *
      ψ (mergeFoldedCfg q.1 q.2) * boltzmannWeight β (mergeFoldedCfg q.1 q.2)
      ∂((pastHaar M k N L).prod (compHaar M k N L))
  rw [integral_prod_symm _ hintL, integral_prod_symm _ hintR]
  refine integral_congr_ae (Filter.Eventually.of_forall fun uC => ?_)
  have hψ_eq : ∀ uP, ψ (mergeFoldedCfg uP uC) = ψ (compOnlyCfg uC) := fun uP =>
    hψ_supp _ _ fun e he => by
      rw [mergeFoldedCfg_apply_comp _ _ he, compOnlyCfg, mergeFoldedCfg_apply_comp _ _ he]
  have hh_eq : ∀ uP, h (mergeFoldedCfg uP uC) = h (pastOnlyCfg uP) := fun uP =>
    hh_supp _ _ fun e he => by
      rw [mergeFoldedCfg_apply_past _ _ he, pastOnlyCfg, mergeFoldedCfg_apply_past _ _ he]
  have hTh_eq : ∀ uP, foldedTransfer M k β h (mergeFoldedCfg uP uC) =
      (∫ vP, h (pastOnlyCfg vP) * rungKernel M k β vP uC ∂(pastHaar M k N L)) /
        rungDenom M k β uC := by
    intro uP
    unfold foldedTransfer
    rw [extractCompCfg_mergeFoldedCfg]
  simp_rw [hψ_eq, hh_eq, hTh_eq, boltzmannWeight_mergeFoldedCfg heven hk β]
  set I_h : ℝ := ∫ vP, h (pastOnlyCfg vP) * rungKernel M k β vP uC ∂(pastHaar M k N L)
  set wC : ℝ := Real.exp (-actionComp M k β (compOnlyCfg uC))
  have hL_pt : (fun uP : PastSub M k L → SUN N =>
      (I_h / rungDenom M k β uC) * ψ (compOnlyCfg uC) * (rungKernel M k β uP uC * wC)) =
      fun uP => ((I_h / rungDenom M k β uC) * ψ (compOnlyCfg uC) * wC) *
        rungKernel M k β uP uC := by
    funext uP; ring
  have hR_pt : (fun uP : PastSub M k L → SUN N =>
      h (pastOnlyCfg uP) * ψ (compOnlyCfg uC) * (rungKernel M k β uP uC * wC)) =
      fun uP => (ψ (compOnlyCfg uC) * wC) *
        (h (pastOnlyCfg uP) * rungKernel M k β uP uC) := by
    funext uP; ring
  rw [hL_pt, integral_const_mul, hR_pt, integral_const_mul]
  change ((I_h / rungDenom M k β uC) * ψ (compOnlyCfg uC) * wC) * rungDenom M k β uC =
    (ψ (compOnlyCfg uC) * wC) * I_h
  have hden_ne : rungDenom M k β uC ≠ 0 := ne_of_gt (rungDenom_pos M k β uC)
  field_simp [hden_ne]

theorem wilsonExpectation_foldedTransfer {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    {M k : ℕ} (heven : L 0 = 2 * M) (hk : k < M) (β : ℝ)
    {h : GaugeConfig N L → ℝ} (hh : Continuous h)
    (hh_supp : ∀ U₁ U₂ : GaugeConfig N L,
      (∀ e : Link4D L, IsPastFoldedLink M k e → U₁ e = U₂ e) → h U₁ = h U₂) :
    wilsonExpectation N L β (foldedTransfer M k β h) = wilsonExpectation N L β h := by
  have h1 := wilsonExpectation_foldedTransfer_mul heven hk β hh
    (ψ := fun _ => 1) continuous_const hh_supp (fun _ _ _ => rfl)
  simpa only [mul_one] using h1

/-! ## Section 3: Weighted Integral Cauchy–Schwarz & Doeblin `L²`-Contraction -/

private theorem weighted_integral_sq_le {Y : Type*}
    [TopologicalSpace Y] [CompactSpace Y] [MeasurableSpace Y] [OpensMeasurableSpace Y]
    (μ : Measure Y) [IsFiniteMeasure μ]
    {f w : Y → ℝ} (hf : Continuous f) (hw : Continuous w) (hw_nn : ∀ y, 0 ≤ w y) :
    (∫ y, f y * w y ∂μ) ^ 2 ≤ (∫ y, w y ∂μ) * (∫ y, (f y) ^ 2 * w y ∂μ) := by
  set A : ℝ := ∫ y, w y ∂μ
  set B : ℝ := ∫ y, f y * w y ∂μ
  set C : ℝ := ∫ y, (f y) ^ 2 * w y ∂μ
  have hwi : Integrable w μ :=
    hw.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hfwi : Integrable (fun y => f y * w y) μ :=
    (hf.mul hw).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hf2wi : Integrable (fun y => (f y) ^ 2 * w y) μ :=
    ((hf.pow 2).mul hw).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hquad : ∀ t : ℝ, 0 ≤ C + 2 * B * t + A * t ^ 2 := by
    intro t
    have hnn : 0 ≤ ∫ y, (f y + t) ^ 2 * w y ∂μ :=
      integral_nonneg fun y => mul_nonneg (sq_nonneg _) (hw_nn y)
    have hexp : (fun y => (f y + t) ^ 2 * w y) =
        fun y => ((f y) ^ 2 * w y + (2 * t) * (f y * w y)) + t ^ 2 * w y := by
      funext y; ring
    rw [hexp,
      integral_add (f := fun y => (f y) ^ 2 * w y + (2 * t) * (f y * w y))
        (g := fun y => t ^ 2 * w y)
        (hf2wi.add (hfwi.const_mul (2 * t))) (hwi.const_mul (t ^ 2)),
      integral_add (f := fun y => (f y) ^ 2 * w y) (g := fun y => (2 * t) * (f y * w y))
        hf2wi (hfwi.const_mul (2 * t)),
      integral_const_mul, integral_const_mul] at hnn
    change 0 ≤ (C + 2 * t * B) + t ^ 2 * A at hnn
    linarith
  have hA_nn : 0 ≤ A := integral_nonneg hw_nn
  rcases eq_or_lt_of_le hA_nn with hA0 | hA_pos
  · rw [← hA0, zero_mul]
    by_contra hB_pos
    have hB_ne : B ≠ 0 := fun h0 => hB_pos (by simp [h0])
    have hq := hquad (-(C + 1) / (2 * B))
    rw [← hA0, zero_mul, add_zero] at hq
    have hsimp : 2 * B * (-(C + 1) / (2 * B)) = -(C + 1) := by
      field_simp [hB_ne]
    linarith
  · have hq := hquad (-B / A)
    have hmul := mul_le_mul_of_nonneg_left hq (le_of_lt hA_pos)
    have hsimp : A * (C + 2 * B * (-B / A) + A * (-B / A) ^ 2) = A * C - B ^ 2 := by
      field_simp [ne_of_gt hA_pos]
      ring
    linarith

/-- **Doeblin Conditional-Transfer `L²` Variance Contraction on 4D `SU(N)`**:
For every `N ≥ 1`, `β ≥ 0`, `k < M` (`L 0 = 2 * M`), and every continuous mean-zero observable
`h` (`⟨h⟩_{N, L, β} = 0`) supported on `IsPastFoldedLink M k`,
`⟨(foldedTransfer M k β h)²⟩_{N, L, β} ≤ (1 - e^{-12 β L_1 L_2 L_3}) * ⟨h²⟩_{N, L, β}`. -/
theorem wilsonExpectation_foldedTransfer_sq_le {N : ℕ} (hN : 1 ≤ N)
    {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    {M k : ℕ} (heven : L 0 = 2 * M) (hk : k < M) {β : ℝ} (hβ : 0 ≤ β)
    {h : GaugeConfig N L → ℝ} (hh : Continuous h)
    (hh_supp : ∀ U₁ U₂ : GaugeConfig N L,
      (∀ e : Link4D L, IsPastFoldedLink M k e → U₁ e = U₂ e) → h U₁ = h U₂)
    (hh_mean : wilsonExpectation N L β h = 0) :
    wilsonExpectation N L β (fun U => (foldedTransfer M k β h U) ^ 2) ≤
      (1 - Real.exp (-12 * β * ((L 1 * L 2 * L 3 : ℕ) : ℝ))) *
        wilsonExpectation N L β (fun U => (h U) ^ 2) := by
  set ε : ℝ := Real.exp (-12 * β * ((L 1 * L 2 * L 3 : ℕ) : ℝ))
  have hε_pos : 0 < ε := Real.exp_pos _
  have hε_le1 : ε ≤ 1 := by
    dsimp only [ε]
    rw [Real.exp_le_one_iff]
    have : 0 ≤ 12 * β * ((L 1 * L 2 * L 3 : ℕ) : ℝ) := by positivity
    linarith
  let wP : (PastSub M k L → SUN N) → ℝ := fun uP =>
    Real.exp (-actionPast M k β (pastOnlyCfg uP))
  have hwP_cont : Continuous wP :=
    Real.continuous_exp.comp
      (((continuous_actionPast M k β).comp (continuous_pastOnlyCfg M k N L)).neg)
  set Z0 : ℝ := ∫ uP, wP uP ∂(pastHaar M k N L)
  have hZ0_pos : 0 < Z0 := pastBasePartition_pos M k β
  have hZ0_ne : Z0 ≠ 0 := ne_of_gt hZ0_pos
  set μ0 : ℝ := (∫ uP, h (pastOnlyCfg uP) * wP uP ∂(pastHaar M k N L)) / Z0
  let fP : (PastSub M k L → SUN N) → ℝ := fun uP => h (pastOnlyCfg uP) - μ0
  have hfP_cont : Continuous fP :=
    (hh.comp (continuous_pastOnlyCfg M k N L)).sub continuous_const
  have hfP_wP_zero : ∫ uP, fP uP * wP uP ∂(pastHaar M k N L) = 0 := by
    have hhwP_int : Integrable (fun uP => h (pastOnlyCfg uP) * wP uP) (pastHaar M k N L) :=
      ((hh.comp (continuous_pastOnlyCfg M k N L)).mul hwP_cont).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hwP_int : Integrable wP (pastHaar M k N L) :=
      hwP_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hpt : (fun uP => fP uP * wP uP) =
        fun uP => h (pastOnlyCfg uP) * wP uP + (-μ0) * wP uP := by
      funext uP; dsimp only [fP]; ring
    rw [hpt, integral_add hhwP_int (hwP_int.const_mul (-μ0)), integral_const_mul]
    change (∫ uP, h (pastOnlyCfg uP) * wP uP ∂(pastHaar M k N L)) + (-μ0) * Z0 = 0
    dsimp only [μ0]
    field_simp [hZ0_ne]
    ring
  -- Fiberwise Doeblin inequality for every `uC : CompSub M k L → SUN N`
  have hfiber : ∀ uC : CompSub M k L → SUN N,
      (((∫ uP, h (pastOnlyCfg uP) * rungKernel M k β uP uC ∂(pastHaar M k N L)) /
          rungDenom M k β uC) - μ0) ^ 2 * rungDenom M k β uC ≤
        (1 - ε) * (∫ uP, (fP uP) ^ 2 * rungKernel M k β uP uC ∂(pastHaar M k N L)) := by
    intro uC
    set ZR : ℝ := rungDenom M k β uC
    have hZR_pos : 0 < ZR := rungDenom_pos M k β uC
    have hZR_ne : ZR ≠ 0 := ne_of_gt hZR_pos
    have hwR_bds : ∀ uP : PastSub M k L → SUN N,
        ε ≤ Real.exp (-actionRung M k β (mergeFoldedCfg uP uC)) ∧
          Real.exp (-actionRung M k β (mergeFoldedCfg uP uC)) ≤ 1 := by
      intro uP
      have hb := actionRung_bounds hN M k hβ (mergeFoldedCfg uP uC)
      refine ⟨Real.exp_le_exp.mpr (by linarith [hb.2]),
        Real.exp_le_one_iff.mpr (by linarith [hb.1])⟩
    have hZR_le_Z0 : ZR ≤ Z0 := by
      refine integral_mono
        (((continuous_rungKernel_uncurry M k β).comp
          (Continuous.prodMk_right uC)).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _))
        (hwP_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
        fun uP => ?_
      unfold rungKernel
      exact mul_le_of_le_one_right (le_of_lt (Real.exp_pos _)) (hwR_bds uP).2
    let w : (PastSub M k L → SUN N) → ℝ := fun uP =>
      rungKernel M k β uP uC / ZR - (ε / Z0) * wP uP
    have hw_cont : Continuous w :=
      (((continuous_rungKernel_uncurry M k β).comp (Continuous.prodMk_right uC)).div_const ZR).sub
        (continuous_const.mul hwP_cont)
    have hw_nn : ∀ uP, 0 ≤ w uP := by
      intro uP
      dsimp only [w, rungKernel, wP]
      have h1 : ε / Z0 ≤ ε / ZR :=
        div_le_div_of_nonneg_left (le_of_lt hε_pos) hZR_pos hZR_le_Z0
      have h2 : ε / ZR ≤ Real.exp (-actionRung M k β (mergeFoldedCfg uP uC)) / ZR :=
        div_le_div_of_nonneg_right (hwR_bds uP).1 (le_of_lt hZR_pos)
      have h3 : (ε / Z0) * Real.exp (-actionPast M k β (pastOnlyCfg uP)) ≤
          (Real.exp (-actionRung M k β (mergeFoldedCfg uP uC)) / ZR) *
            Real.exp (-actionPast M k β (pastOnlyCfg uP)) :=
        mul_le_mul_of_nonneg_right (le_trans h1 h2) (le_of_lt (Real.exp_pos _))
      linarith [show (Real.exp (-actionRung M k β (mergeFoldedCfg uP uC)) / ZR) *
          Real.exp (-actionPast M k β (pastOnlyCfg uP)) =
        (Real.exp (-actionPast M k β (pastOnlyCfg uP)) *
          Real.exp (-actionRung M k β (mergeFoldedCfg uP uC))) / ZR by ring]
    have hker_int : Integrable (fun uP => rungKernel M k β uP uC) (pastHaar M k N L) :=
      ((continuous_rungKernel_uncurry M k β).comp
        (Continuous.prodMk_right uC)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hwP_int : Integrable wP (pastHaar M k N L) :=
      hwP_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hA_eq : ∫ uP, w uP ∂(pastHaar M k N L) = 1 - ε := by
      have hpt : w = fun uP => (1 / ZR) * rungKernel M k β uP uC + (-(ε / Z0)) * wP uP := by
        funext uP; dsimp only [w]; ring
      rw [hpt, integral_add (hker_int.const_mul _) (hwP_int.const_mul _),
        integral_const_mul, integral_const_mul]
      change (1 / ZR) * ZR + (-(ε / Z0)) * Z0 = 1 - ε
      field_simp [hZR_ne, hZ0_ne]
      ring
    have hB_eq : ∫ uP, fP uP * w uP ∂(pastHaar M k N L) =
        ((∫ uP, h (pastOnlyCfg uP) * rungKernel M k β uP uC ∂(pastHaar M k N L)) / ZR) - μ0 := by
      have hfker_int : Integrable (fun uP => h (pastOnlyCfg uP) * rungKernel M k β uP uC)
          (pastHaar M k N L) :=
        ((hh.comp (continuous_pastOnlyCfg M k N L)).mul
          (continuous_rungKernel_left M k β uC)).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      have hfwP_int : Integrable (fun uP => fP uP * wP uP) (pastHaar M k N L) :=
        (hfP_cont.mul hwP_cont).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      have hpt : (fun uP => fP uP * w uP) =
          fun uP => ((1 / ZR) * (h (pastOnlyCfg uP) * rungKernel M k β uP uC) +
              (-μ0 / ZR) * rungKernel M k β uP uC) +
            (-(ε / Z0)) * (fP uP * wP uP) := by
        funext uP; dsimp only [fP, w]; ring
      rw [hpt,
        integral_add
          (f := fun uP => (1 / ZR) * (h (pastOnlyCfg uP) * rungKernel M k β uP uC) +
            (-μ0 / ZR) * rungKernel M k β uP uC)
          (g := fun uP => (-(ε / Z0)) * (fP uP * wP uP))
          ((hfker_int.const_mul _).add (hker_int.const_mul _)) (hfwP_int.const_mul _),
        integral_add
          (f := fun uP => (1 / ZR) * (h (pastOnlyCfg uP) * rungKernel M k β uP uC))
          (g := fun uP => (-μ0 / ZR) * rungKernel M k β uP uC)
          (hfker_int.const_mul _) (hker_int.const_mul _),
        integral_const_mul, integral_const_mul, integral_const_mul, hfP_wP_zero, mul_zero, add_zero]
      change (1 / ZR) * (∫ uP, h (pastOnlyCfg uP) * rungKernel M k β uP uC ∂(pastHaar M k N L)) +
        (-μ0 / ZR) * ZR = _
      field_simp [hZR_ne]
      ring
    have hC_le : ∫ uP, (fP uP) ^ 2 * w uP ∂(pastHaar M k N L) ≤
        (∫ uP, (fP uP) ^ 2 * rungKernel M k β uP uC ∂(pastHaar M k N L)) / ZR := by
      rw [← integral_div]
      refine integral_mono
        (((hfP_cont.pow 2).mul hw_cont).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _))
        ((((hfP_cont.pow 2).mul (continuous_rungKernel_left M k β uC)).div_const ZR).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _))
        fun uP => ?_
      dsimp only [w]
      have hsub : rungKernel M k β uP uC / ZR - (ε / Z0) * wP uP ≤
          rungKernel M k β uP uC / ZR := by
        have : 0 ≤ (ε / Z0) * wP uP :=
          mul_nonneg (div_nonneg (le_of_lt hε_pos) (le_of_lt hZ0_pos)) (le_of_lt (Real.exp_pos _))
        linarith
      have hmul := mul_le_mul_of_nonneg_left hsub (sq_nonneg (fP uP))
      rwa [← mul_div_assoc] at hmul
    have hcs := weighted_integral_sq_le (pastHaar M k N L) hfP_cont hw_cont hw_nn
    rw [hA_eq, hB_eq] at hcs
    have hcs2 :
        (((∫ uP, h (pastOnlyCfg uP) * rungKernel M k β uP uC ∂(pastHaar M k N L)) / ZR) - μ0) ^ 2 ≤
          (1 - ε) * ((∫ uP, (fP uP) ^ 2 * rungKernel M k β uP uC ∂(pastHaar M k N L)) / ZR) :=
      le_trans hcs (mul_le_mul_of_nonneg_left hC_le (by linarith))
    have hmul := mul_le_mul_of_nonneg_right hcs2 (le_of_lt hZR_pos)
    rwa [mul_assoc, div_mul_cancel₀ _ hZR_ne] at hmul
  -- Integrate `hfiber` against `exp (-actionComp M k β (compOnlyCfg uC))` over `compHaar`
  have hglobal :
      wilsonExpectation N L β (fun U => (foldedTransfer M k β h U - μ0) ^ 2) ≤
        (1 - ε) * wilsonExpectation N L β (fun U => (h U - μ0) ^ 2) := by
    have hmp : MeasurePreserving (foldedSplitEquiv M k N L)
        (configHaar N L) ((pastHaar M k N L).prod (compHaar M k N L)) := by
      unfold foldedSplitEquiv configHaar pastHaar compHaar
      exact measurePreserving_piEquivPiSubtypeProd (fun _ : Link4D L => sunHaar N)
        (IsPastFoldedLink M k)
    have hTh_cont : Continuous (foldedTransfer M k β h) := continuous_foldedTransfer M k β hh
    have hZ_pos : 0 < partitionFunction N L β := partitionFunction_pos N L β
    unfold wilsonExpectation
    rw [← mul_div_assoc]
    refine div_le_div_of_nonneg_right ?_ (le_of_lt hZ_pos)
    rw [← integral_const_mul,
      ← hmp.symm.integral_comp'
        (fun U => (foldedTransfer M k β h U - μ0) ^ 2 * boltzmannWeight β U),
      ← hmp.symm.integral_comp'
        (fun U => (1 - ε) * ((h U - μ0) ^ 2 * boltzmannWeight β U))]
    have hintL : Integrable
        (fun q : (PastSub M k L → SUN N) × (CompSub M k L → SUN N) =>
          (foldedTransfer M k β h (mergeFoldedCfg q.1 q.2) - μ0) ^ 2 *
            boltzmannWeight β (mergeFoldedCfg q.1 q.2))
        ((pastHaar M k N L).prod (compHaar M k N L)) :=
      ((((hTh_cont.sub continuous_const).pow 2).mul (continuous_boltzmannWeight β)).comp
        (continuous_mergeFoldedCfg M k N L)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hintR : Integrable
        (fun q : (PastSub M k L → SUN N) × (CompSub M k L → SUN N) =>
          (1 - ε) * ((h (mergeFoldedCfg q.1 q.2) - μ0) ^ 2 *
            boltzmannWeight β (mergeFoldedCfg q.1 q.2)))
        ((pastHaar M k N L).prod (compHaar M k N L)) :=
      ((continuous_const.mul (((hh.sub continuous_const).pow 2).mul
        (continuous_boltzmannWeight β))).comp
        (continuous_mergeFoldedCfg M k N L)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    change (∫ q, (foldedTransfer M k β h (mergeFoldedCfg q.1 q.2) - μ0) ^ 2 *
        boltzmannWeight β (mergeFoldedCfg q.1 q.2)
        ∂((pastHaar M k N L).prod (compHaar M k N L))) ≤
      ∫ q, (1 - ε) * ((h (mergeFoldedCfg q.1 q.2) - μ0) ^ 2 *
        boltzmannWeight β (mergeFoldedCfg q.1 q.2))
        ∂((pastHaar M k N L).prod (compHaar M k N L))
    rw [integral_prod_symm _ hintL, integral_prod_symm _ hintR]
    refine integral_mono hintL.swap.integral_prod_left hintR.swap.integral_prod_left fun uC => ?_
    dsimp only
    have hh_eq : ∀ uP, h (mergeFoldedCfg uP uC) - μ0 = fP uP := fun uP => by
      dsimp only [fP]
      congr 1
      refine hh_supp _ _ fun e he => ?_
      dsimp only [pastOnlyCfg]
      rw [mergeFoldedCfg_apply_past _ _ he, mergeFoldedCfg_apply_past _ _ he]
    have hTh_eq : ∀ uP, foldedTransfer M k β h (mergeFoldedCfg uP uC) =
        (∫ vP, h (pastOnlyCfg vP) * rungKernel M k β vP uC ∂(pastHaar M k N L)) /
          rungDenom M k β uC := fun uP => by
      unfold foldedTransfer; rw [extractCompCfg_mergeFoldedCfg]
    simp_rw [hh_eq, hTh_eq, boltzmannWeight_mergeFoldedCfg heven hk β]
    set cC : ℝ := Real.exp (-actionComp M k β (compOnlyCfg uC))
    have hcC_nn : 0 ≤ cC := le_of_lt (Real.exp_pos _)
    set mC : ℝ :=
      (∫ vP, h (pastOnlyCfg vP) * rungKernel M k β vP uC ∂(pastHaar M k N L)) /
        rungDenom M k β uC
    have hL_pt : (fun uP : PastSub M k L → SUN N =>
        (mC - μ0) ^ 2 * (rungKernel M k β uP uC * cC)) =
        fun uP => (cC * (mC - μ0) ^ 2) * rungKernel M k β uP uC := by
      funext uP; ring
    have hR_pt : (fun uP : PastSub M k L → SUN N =>
        (1 - ε) * ((fP uP) ^ 2 * (rungKernel M k β uP uC * cC))) =
        fun uP => (cC * (1 - ε)) * ((fP uP) ^ 2 * rungKernel M k β uP uC) := by
      funext uP; ring
    rw [hL_pt, integral_const_mul, hR_pt, integral_const_mul]
    change (cC * (mC - μ0) ^ 2) * rungDenom M k β uC ≤
      (cC * (1 - ε)) * ∫ uP, (fP uP) ^ 2 * rungKernel M k β uP uC ∂(pastHaar M k N L)
    have hmul := mul_le_mul_of_nonneg_left (hfiber uC) hcC_nn
    linarith
  -- Expand squares using `⟨h⟩_β = 0` and `⟨foldedTransfer M k β h⟩_β = 0`
  have hTh_cont : Continuous (foldedTransfer M k β h) := continuous_foldedTransfer M k β hh
  have hTh_mean : wilsonExpectation N L β (foldedTransfer M k β h) = 0 := by
    rw [wilsonExpectation_foldedTransfer heven hk β hh hh_supp, hh_mean]
  have hsq_expand : ∀ (g : GaugeConfig N L → ℝ), Continuous g →
      wilsonExpectation N L β g = 0 →
      wilsonExpectation N L β (fun U => (g U - μ0) ^ 2) =
        wilsonExpectation N L β (fun U => (g U) ^ 2) + μ0 ^ 2 := by
    intro g hg hg_mean
    have hpt : (fun U => (g U - μ0) ^ 2) =
        fun U => ((g U) ^ 2 + (-2 * μ0) * g U) + μ0 ^ 2 := by
      funext U; ring
    rw [hpt,
      wilsonExpectation_add β
        (f := fun U => (g U) ^ 2 + (-2 * μ0) * g U) (g := fun _ => μ0 ^ 2)
        ((hg.pow 2).add (continuous_const.mul hg)) continuous_const,
      wilsonExpectation_add β
        (f := fun U => (g U) ^ 2) (g := fun U => (-2 * μ0) * g U)
        (hg.pow 2) (continuous_const.mul hg),
      wilsonExpectation_const_mul, wilsonExpectation_const, hg_mean, mul_zero, add_zero]
  rw [hsq_expand _ hTh_cont hTh_mean, hsq_expand _ hh hh_mean] at hglobal
  have hμ0_nn : 0 ≤ ε * μ0 ^ 2 := mul_nonneg (le_of_lt hε_pos) (sq_nonneg μ0)
  linarith

/-! ## Section 4: Full-Spectrum Cylinder Exponential Clustering & Spatial-Plaquette Witness -/

/-- Iterated folded conditional transfer `h_0 = h`, `h_{m + 1} = foldedTransfer M m β h_m`. -/
noncomputable def iterFoldedTransfer {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (M : ℕ) (β : ℝ) (h : GaugeConfig N L → ℝ) : ℕ → GaugeConfig N L → ℝ
  | 0 => h
  | m + 1 => foldedTransfer M m β (iterFoldedTransfer M β h m)

private theorem iterFoldedTransfer_properties {N : ℕ} (hN : 1 ≤ N)
    {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] {M : ℕ} (heven : L 0 = 2 * M)
    {β : ℝ} (hβ : 0 ≤ β) {O : GaugeConfig N L → ℝ}
    (hO : IsZeroSliceSpatialObservable O) (hO_cont : Continuous O) :
    let Otilde : GaugeConfig N L → ℝ := fun U => O U - wilsonExpectation N L β O
    let q : ℝ := 1 - Real.exp (-12 * β * ((L 1 * L 2 * L 3 : ℕ) : ℝ))
    ∀ m : ℕ, m ≤ M →
      Continuous (iterFoldedTransfer M β Otilde m) ∧
      wilsonExpectation N L β (iterFoldedTransfer M β Otilde m) = 0 ∧
      (m < M → ∀ U₁ U₂ : GaugeConfig N L,
        (∀ e : Link4D L, IsPastFoldedLink M m e → U₁ e = U₂ e) →
          iterFoldedTransfer M β Otilde m U₁ = iterFoldedTransfer M β Otilde m U₂) ∧
      wilsonExpectation N L β (fun U => (iterFoldedTransfer M β Otilde m U) ^ 2) ≤
        q ^ m * wilsonExpectation N L β (fun U => (Otilde U) ^ 2) ∧
      (∀ τ : ℕ, m ≤ τ → τ ≤ M → 1 ≤ τ →
        wilsonExpectation N L β
            (fun U => iterFoldedTransfer M β Otilde m U *
              Otilde (timeShiftConfig (τ : ZMod (L 0)) U)) =
          sliceConnectedCorrelator N L β O τ) := by
  intro Otilde q m
  have hq_nn : 0 ≤ q := by
    dsimp only [q]
    have hexp_le : Real.exp (-12 * β * ((L 1 * L 2 * L 3 : ℕ) : ℝ)) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      have : 0 ≤ 12 * β * ((L 1 * L 2 * L 3 : ℕ) : ℝ) := by positivity
      linarith
    linarith
  induction m with
  | zero =>
    intro _
    have hOt_cont : Continuous Otilde := hO_cont.sub continuous_const
    have hOt_mean : wilsonExpectation N L β Otilde = 0 := by
      dsimp only [Otilde]
      have hpt : (fun U => O U - wilsonExpectation N L β O) =
          fun U => O U + (-wilsonExpectation N L β O) := by funext U; ring
      rw [hpt, wilsonExpectation_add β hO_cont continuous_const, wilsonExpectation_const]
      ring
    have hOt_supp : ∀ U₁ U₂ : GaugeConfig N L,
        (∀ e : Link4D L, IsPastFoldedLink M 0 e → U₁ e = U₂ e) → Otilde U₁ = Otilde U₂ := by
      intro U₁ U₂ heq
      refine (hO.sub_const _) U₁ U₂ fun e hμ hx0 => heq e ?_
      exact (isPastFoldedLink_zero_iff heven e).mpr ⟨hμ, hx0⟩
    refine ⟨hOt_cont, hOt_mean, fun _ => hOt_supp, by simp [iterFoldedTransfer], fun τ _ _ _ => rfl⟩
  | succ k ih =>
    intro hk1M
    have hkM : k < M := by omega
    obtain ⟨hcont_k, hmean_k, hsupp_k_imp, hvar_k, hcorr_k⟩ := ih (le_of_lt hkM)
    have hsupp_k := hsupp_k_imp hkM
    have hcont_k1 : Continuous (iterFoldedTransfer M β Otilde (k + 1)) :=
      continuous_foldedTransfer M k β hcont_k
    have hmean_k1 : wilsonExpectation N L β (iterFoldedTransfer M β Otilde (k + 1)) = 0 := by
      change wilsonExpectation N L β (foldedTransfer M k β (iterFoldedTransfer M β Otilde k)) = 0
      rw [wilsonExpectation_foldedTransfer heven hkM β hcont_k hsupp_k, hmean_k]
    have hsupp_k1 : k + 1 < M → ∀ U₁ U₂ : GaugeConfig N L,
        (∀ e : Link4D L, IsPastFoldedLink M (k + 1) e → U₁ e = U₂ e) →
          iterFoldedTransfer M β Otilde (k + 1) U₁ =
            iterFoldedTransfer M β Otilde (k + 1) U₂ :=
      fun _ U₁ U₂ heq => foldedTransfer_congr_succ heven hkM β _ heq
    have hvar_k1 :
        wilsonExpectation N L β (fun U => (iterFoldedTransfer M β Otilde (k + 1) U) ^ 2) ≤
          q ^ (k + 1) * wilsonExpectation N L β (fun U => (Otilde U) ^ 2) := by
      calc
        wilsonExpectation N L β (fun U => (foldedTransfer M k β (iterFoldedTransfer M β Otilde k) U) ^ 2)
            ≤ q * wilsonExpectation N L β (fun U => (iterFoldedTransfer M β Otilde k U) ^ 2) :=
              wilsonExpectation_foldedTransfer_sq_le hN heven hkM hβ hcont_k hsupp_k hmean_k
        _ ≤ q * (q ^ k * wilsonExpectation N L β (fun U => (Otilde U) ^ 2)) :=
              mul_le_mul_of_nonneg_left hvar_k hq_nn
        _ = q ^ (k + 1) * wilsonExpectation N L β (fun U => (Otilde U) ^ 2) := by
              rw [pow_succ']; ring
    have hcorr_k1 : ∀ τ : ℕ, k + 1 ≤ τ → τ ≤ M → 1 ≤ τ →
        wilsonExpectation N L β
            (fun U => iterFoldedTransfer M β Otilde (k + 1) U *
              Otilde (timeShiftConfig (τ : ZMod (L 0)) U)) =
          sliceConnectedCorrelator N L β O τ := by
      intro τ hk1τ hτM hτ1
      have hOt_shift_cont : Continuous (fun U => Otilde (timeShiftConfig (τ : ZMod (L 0)) U)) :=
        (hO_cont.sub continuous_const).comp (continuous_timeShiftConfig _)
      have hOt_shift_supp : ∀ U₁ U₂ : GaugeConfig N L,
          (∀ e : Link4D L, ¬IsPastFoldedLink M k e → U₁ e = U₂ e) →
            Otilde (timeShiftConfig (τ : ZMod (L 0)) U₁) =
              Otilde (timeShiftConfig (τ : ZMod (L 0)) U₂) := by
        intro U₁ U₂ heq
        refine (hO.sub_const _).timeShift_congr_not_isPastFoldedLink heven hτ1 hτM fun e hnot => ?_
        exact heq e fun hk_in => hnot (IsPastFoldedLink.mono (by omega : k ≤ τ - 1) hk_in)
      change wilsonExpectation N L β
          (fun U => foldedTransfer M k β (iterFoldedTransfer M β Otilde k) U *
            Otilde (timeShiftConfig (τ : ZMod (L 0)) U)) = _
      rw [wilsonExpectation_foldedTransfer_mul heven hkM β hcont_k hOt_shift_cont
        hsupp_k hOt_shift_supp]
      exact hcorr_k τ (by omega) hτM hτ1
    exact ⟨hcont_k1, hmean_k1, hsupp_k1, hvar_k1, hcorr_k1⟩

private theorem wilsonExpectation_mul_sq_le {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (β : ℝ) {f g : GaugeConfig N L → ℝ} (hf : Continuous f) (hg : Continuous g) :
    (wilsonExpectation N L β (fun U => f U * g U)) ^ 2 ≤
      wilsonExpectation N L β (fun U => (f U) ^ 2) *
        wilsonExpectation N L β (fun U => (g U) ^ 2) := by
  have hZ_pos : 0 < partitionFunction N L β := partitionFunction_pos N L β
  set A : ℝ := wilsonExpectation N L β (fun U => (g U) ^ 2)
  set B : ℝ := wilsonExpectation N L β (fun U => f U * g U)
  set C : ℝ := wilsonExpectation N L β (fun U => (f U) ^ 2)
  have hexp_nn : ∀ φ : GaugeConfig N L → ℝ, (∀ U, 0 ≤ φ U) →
      0 ≤ wilsonExpectation N L β φ := fun φ hφ => by
    unfold wilsonExpectation
    exact div_nonneg
      (integral_nonneg fun U => mul_nonneg (hφ U) (le_of_lt (boltzmannWeight_pos β U)))
      (le_of_lt hZ_pos)
  have hquad : ∀ t : ℝ, 0 ≤ C + 2 * B * t + A * t ^ 2 := by
    intro t
    have hnn := hexp_nn (fun U => (f U + t * g U) ^ 2) (fun _ => sq_nonneg _)
    have hpt : (fun U => (f U + t * g U) ^ 2) =
        fun U => ((f U) ^ 2 + (2 * t) * (f U * g U)) + t ^ 2 * (g U) ^ 2 := by
      funext U; ring
    rw [hpt,
      wilsonExpectation_add β
        (f := fun U => (f U) ^ 2 + (2 * t) * (f U * g U))
        (g := fun U => t ^ 2 * (g U) ^ 2)
        ((hf.pow 2).add (continuous_const.mul (hf.mul hg)))
        (continuous_const.mul (hg.pow 2)),
      wilsonExpectation_add β
        (f := fun U => (f U) ^ 2)
        (g := fun U => (2 * t) * (f U * g U))
        (hf.pow 2) (continuous_const.mul (hf.mul hg)),
      wilsonExpectation_const_mul, wilsonExpectation_const_mul] at hnn
    change 0 ≤ (C + 2 * t * B) + t ^ 2 * A at hnn
    linarith
  have hA_nn : 0 ≤ A := hexp_nn _ (fun _ => sq_nonneg _)
  rcases eq_or_lt_of_le hA_nn with hA0 | hA_pos
  · rw [← hA0, mul_zero]
    by_contra hB_pos
    have hB_ne : B ≠ 0 := fun h0 => hB_pos (by simp [h0])
    have hq := hquad (-(C + 1) / (2 * B))
    rw [← hA0, zero_mul, add_zero] at hq
    have hsimp : 2 * B * (-(C + 1) / (2 * B)) = -(C + 1) := by field_simp [hB_ne]
    linarith
  · have hq := hquad (-B / A)
    have hmul := mul_le_mul_of_nonneg_left hq (le_of_lt hA_pos)
    have hsimp : A * (C + 2 * B * (-B / A) + A * (-B / A) ^ 2) = A * C - B ^ 2 := by
      field_simp [ne_of_gt hA_pos]; ring
    linarith

/-- **Unconditional All-Observable, All-Coupling Squared Correlator Contraction (`0 ≤ τ ≤ M`)**:
For every `N ≥ 1`, `β ≥ 0`, even-time 4D periodic torus `L 0 = 2 * M`, and **every** continuous
zero-slice spatial observable `O`,
`(C_O(τ))² ≤ (1 - e^{-12 β L_1 L_2 L_3})^τ * (C_O(0))²` for all `0 ≤ τ ≤ M`. -/
theorem sliceConnectedCorrelator_sq_le_cylinderDecay {N : ℕ} (hN : 1 ≤ N)
    {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] {M : ℕ} (heven : L 0 = 2 * M)
    {β : ℝ} (hβ : 0 ≤ β) {O : GaugeConfig N L → ℝ}
    (hO : IsZeroSliceSpatialObservable O) (hO_cont : Continuous O)
    {τ : ℕ} (hτ : τ ≤ M) :
    (sliceConnectedCorrelator N L β O τ) ^ 2 ≤
      (1 - Real.exp (-12 * β * ((L 1 * L 2 * L 3 : ℕ) : ℝ))) ^ τ *
        (sliceConnectedCorrelator N L β O 0) ^ 2 := by
  by_cases hτ0 : τ = 0
  · subst hτ0; simp
  · have hτ1 : 1 ≤ τ := by omega
    let Otilde : GaugeConfig N L → ℝ := fun U => O U - wilsonExpectation N L β O
    obtain ⟨hcont_τ, _, _, hvar_τ, hcorr_τ⟩ :=
      iterFoldedTransfer_properties hN heven hβ hO hO_cont τ hτ
    have hOt_cont : Continuous Otilde := hO_cont.sub continuous_const
    have hOt_shift_cont : Continuous (fun U => Otilde (timeShiftConfig (τ : ZMod (L 0)) U)) :=
      hOt_cont.comp (continuous_timeShiftConfig _)
    have h0_eq : wilsonExpectation N L β (fun U => (Otilde U) ^ 2) =
        sliceConnectedCorrelator N L β O 0 := by
      unfold sliceConnectedCorrelator
      simp [Otilde, sq, timeShiftConfig_zero]
    have hshift_eq :
        wilsonExpectation N L β (fun U => (Otilde (timeShiftConfig (τ : ZMod (L 0)) U)) ^ 2) =
          sliceConnectedCorrelator N L β O 0 := by
      rw [wilsonExpectation_timeShiftConfig β (τ : ZMod (L 0)) (fun U => (Otilde U) ^ 2), h0_eq]
    have hC0_nn : 0 ≤ sliceConnectedCorrelator N L β O 0 :=
      le_trans (abs_nonneg _) (abs_sliceConnectedCorrelator_le_zero β hO_cont 0)
    have hcs := wilsonExpectation_mul_sq_le β hcont_τ hOt_shift_cont
    rw [hcorr_τ τ le_rfl hτ hτ1, hshift_eq] at hcs
    rw [h0_eq] at hvar_τ
    calc
      (sliceConnectedCorrelator N L β O τ) ^ 2
          ≤ wilsonExpectation N L β (fun U => (iterFoldedTransfer M β Otilde τ U) ^ 2) *
              sliceConnectedCorrelator N L β O 0 := hcs
      _ ≤ ((1 - Real.exp (-12 * β * ((L 1 * L 2 * L 3 : ℕ) : ℝ))) ^ τ *
            sliceConnectedCorrelator N L β O 0) * sliceConnectedCorrelator N L β O 0 :=
            mul_le_mul_of_nonneg_right hvar_τ hC0_nn
      _ = (1 - Real.exp (-12 * β * ((L 1 * L 2 * L 3 : ℕ) : ℝ))) ^ τ *
            (sliceConnectedCorrelator N L β O 0) ^ 2 := by ring

/-- Finite-cross-section 4D `SU(N)` cylinder spectral mass gap
`m_cyl(L, β) := -(1 / 2) * log (1 - exp (-12 * β * L_1 * L_2 * L_3))`. -/
noncomputable def cylinderMassGap (L : Fin 4 → ℕ) (β : ℝ) : ℝ :=
  -(1 / 2 : ℝ) * Real.log (1 - Real.exp (-12 * β * ((L 1 * L 2 * L 3 : ℕ) : ℝ)))

theorem cylinderMassGap_pos {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] {β : ℝ} (hβ : 0 < β) :
    0 < cylinderMassGap L β := by
  have hV_pos : (0 : ℝ) < ((L 1 * L 2 * L 3 : ℕ) : ℝ) := by
    exact_mod_cast Nat.mul_pos (Nat.mul_pos (Nat.pos_of_ne_zero (NeZero.ne (L 1)))
      (Nat.pos_of_ne_zero (NeZero.ne (L 2)))) (Nat.pos_of_ne_zero (NeZero.ne (L 3)))
  have harg_neg : -12 * β * ((L 1 * L 2 * L 3 : ℕ) : ℝ) < 0 := by nlinarith
  have hexp_lt1 : Real.exp (-12 * β * ((L 1 * L 2 * L 3 : ℕ) : ℝ)) < 1 :=
    Real.exp_lt_one_iff.mpr harg_neg
  have hq_pos : 0 < 1 - Real.exp (-12 * β * ((L 1 * L 2 * L 3 : ℕ) : ℝ)) := by linarith
  have hq_lt1 : 1 - Real.exp (-12 * β * ((L 1 * L 2 * L 3 : ℕ) : ℝ)) < 1 := by
    linarith [Real.exp_pos (-12 * β * ((L 1 * L 2 * L 3 : ℕ) : ℝ))]
  have hlog_neg : Real.log (1 - Real.exp (-12 * β * ((L 1 * L 2 * L 3 : ℕ) : ℝ))) < 0 :=
    Real.log_neg hq_pos hq_lt1
  unfold cylinderMassGap
  linarith

/-- **Unconditional All-Observable Exponential Decay on the Half-Torus (`0 ≤ τ ≤ M`, `β > 0`)**:
`|C_O(τ)| ≤ C_O(0) * exp (-cylinderMassGap L β * τ)` for every continuous zero-slice spatial
observable `O`. -/
theorem abs_sliceConnectedCorrelator_le_cylinderDecay {N : ℕ} (hN : 1 ≤ N)
    {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] {M : ℕ} (heven : L 0 = 2 * M)
    {β : ℝ} (hβ : 0 < β) {O : GaugeConfig N L → ℝ}
    (hO : IsZeroSliceSpatialObservable O) (hO_cont : Continuous O)
    {τ : ℕ} (hτ : τ ≤ M) :
    |sliceConnectedCorrelator N L β O τ| ≤
      sliceConnectedCorrelator N L β O 0 *
        Real.exp (-cylinderMassGap L β * (τ : ℝ)) := by
  have hV_pos : (0 : ℝ) < ((L 1 * L 2 * L 3 : ℕ) : ℝ) := by
    exact_mod_cast Nat.mul_pos (Nat.mul_pos (Nat.pos_of_ne_zero (NeZero.ne (L 1)))
      (Nat.pos_of_ne_zero (NeZero.ne (L 2)))) (Nat.pos_of_ne_zero (NeZero.ne (L 3)))
  set q : ℝ := 1 - Real.exp (-12 * β * ((L 1 * L 2 * L 3 : ℕ) : ℝ))
  have hq_pos : 0 < q := by
    dsimp only [q]
    have : Real.exp (-12 * β * ((L 1 * L 2 * L 3 : ℕ) : ℝ)) < 1 :=
      Real.exp_lt_one_iff.mpr (by nlinarith)
    linarith
  have hC0_nn : 0 ≤ sliceConnectedCorrelator N L β O 0 :=
    le_trans (abs_nonneg _) (abs_sliceConnectedCorrelator_le_zero β hO_cont 0)
  have hsq := sliceConnectedCorrelator_sq_le_cylinderDecay hN heven (le_of_lt hβ) hO hO_cont hτ
  have hq_pow : q ^ τ = (Real.exp (-cylinderMassGap L β * (τ : ℝ))) ^ 2 := by
    have hq_exp : q = Real.exp (Real.log q) := (Real.exp_log hq_pos).symm
    conv_lhs => rw [hq_exp, ← Real.exp_nat_mul]
    rw [← Real.exp_nat_mul]
    congr 1
    unfold cylinderMassGap
    change (τ : ℝ) * Real.log q = ((2 : ℕ) : ℝ) * (-(-(1 / 2 : ℝ) * Real.log q) * (τ : ℝ))
    push_cast; ring
  have hrhs_sq :
      q ^ τ * (sliceConnectedCorrelator N L β O 0) ^ 2 =
        (sliceConnectedCorrelator N L β O 0 *
          Real.exp (-cylinderMassGap L β * (τ : ℝ))) ^ 2 := by
    rw [hq_pow]; ring
  rw [hrhs_sq] at hsq
  have hrhs_nn : 0 ≤ sliceConnectedCorrelator N L β O 0 *
      Real.exp (-cylinderMassGap L β * (τ : ℝ)) :=
    mul_nonneg hC0_nn (le_of_lt (Real.exp_pos _))
  exact abs_le_of_sq_le_sq hsq hrhs_nn

/-- **Full-Circle Periodic Wrap-Around Exponential Clustering (`0 ≤ τ ≤ 2M`)**:
Across the entire periodic Euclidean time circle `0 ≤ τ ≤ 2 * M` (`L 0 = 2 * M`), every continuous
zero-slice spatial observable `O` obeys folded exponential decay
`|C_O(τ)| ≤ C_O(0) * exp (-cylinderMassGap L β * min(τ, 2M - τ))`. -/
theorem abs_sliceConnectedCorrelator_le_foldedCylinderDecay {N : ℕ} (hN : 1 ≤ N)
    {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] {M : ℕ} (heven : L 0 = 2 * M)
    {β : ℝ} (hβ : 0 < β) {O : GaugeConfig N L → ℝ}
    (hO : IsZeroSliceSpatialObservable O) (hO_cont : Continuous O)
    {τ : ℕ} (hτ : τ ≤ 2 * M) :
    |sliceConnectedCorrelator N L β O τ| ≤
      sliceConnectedCorrelator N L β O 0 *
        Real.exp (-cylinderMassGap L β * ((min τ (2 * M - τ) : ℕ) : ℝ)) := by
  by_cases hle : τ ≤ M
  · rw [Nat.min_eq_left (by omega : τ ≤ 2 * M - τ)]
    exact abs_sliceConnectedCorrelator_le_cylinderDecay hN heven hβ hO hO_cont hle
  · rw [Nat.min_eq_right (by omega : 2 * M - τ ≤ τ)]
    have hmir := sliceConnectedCorrelator_periodic_mirror (N := N) (L := L) β O
      (τ := 2 * M - τ) (by omega)
    rw [show L 0 - (2 * M - τ) = τ by omega] at hmir
    rw [hmir]
    exact abs_sliceConnectedCorrelator_le_cylinderDecay hN heven hβ hO hO_cont (by omega)

/-- **OS-Positive Even-Time Exponential Mass-Gap Bound on the Half-Torus (`2 * t ≤ M`)**:
For every continuous zero-slice spatial observable `O` and every `t` with `2 * t ≤ M`,
`0 ≤ C_O(2t) ≤ C_O(0) * exp (-cylinderMassGap L β * (2t))`. -/
theorem sliceConnectedCorrelator_even_pos_and_expDecay {N : ℕ} (hN : 1 ≤ N)
    {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] {M : ℕ} (heven : L 0 = 2 * M)
    {β : ℝ} (hβ : 0 < β) {O : GaugeConfig N L → ℝ}
    (hO : IsZeroSliceSpatialObservable O) (hO_cont : Continuous O)
    {t : ℕ} (ht : 2 * t ≤ M) :
    0 ≤ sliceConnectedCorrelator N L β O (2 * t) ∧
      sliceConnectedCorrelator N L β O (2 * t) ≤
        sliceConnectedCorrelator N L β O 0 *
          Real.exp (-cylinderMassGap L β * ((2 * t : ℕ) : ℝ)) := by
  have hnn := (sliceConnectedCorrelator_even_nonneg heven β hO hO_cont (by omega : t ≤ M)).1
  have habs := abs_sliceConnectedCorrelator_le_cylinderDecay hN heven hβ hO hO_cont ht
  exact ⟨hnn, le_trans (le_abs_self _) habs⟩

/-- **Concrete 4D Periodic `SU(N)` Center-Neutral Spatial-Plaquette Satisfiability & Exponential
Clustering Theorem**:
For every `N ≥ 2`, 4D periodic torus `L` (`∀ μ, 2 ≤ L μ`, `L 0 = 2 * M`), `β > 0`, and spatial site
`x : Site4D L`, the local gauge-invariant, `ℤ_N`-center-neutral spatial plaquette observable
`zeroSliceSpatialPlaquette x` simultaneously satisfies:
1. `0 < cylinderMassGap L β`;
2. `0 < sliceConnectedCorrelator N L β (zeroSliceSpatialPlaquette x) 0` (non-degenerate variance);
3. `0 ≤ C_{P_{12}}(2t) ≤ C_{P_{12}}(0) * exp (-cylinderMassGap L β * (2t))` for all `2 * t ≤ M`. -/
theorem zeroSliceSpatialPlaquette_centerNeutral_pos_and_expDecay
    {N : ℕ} (hN : 2 ≤ N) {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] (hL : ∀ μ, 2 ≤ L μ)
    {M : ℕ} (heven : L 0 = 2 * M) {β : ℝ} (hβ : 0 < β) (x : Site4D L) :
    0 < cylinderMassGap L β ∧
      0 < sliceConnectedCorrelator N L β (zeroSliceSpatialPlaquette x) 0 ∧
      ∀ t : ℕ, 2 * t ≤ M →
        0 ≤ sliceConnectedCorrelator N L β (zeroSliceSpatialPlaquette x) (2 * t) ∧
          sliceConnectedCorrelator N L β (zeroSliceSpatialPlaquette x) (2 * t) ≤
            sliceConnectedCorrelator N L β (zeroSliceSpatialPlaquette x) 0 *
              Real.exp (-cylinderMassGap L β * ((2 * t : ℕ) : ℝ)) :=
  ⟨cylinderMassGap_pos hβ,
    zeroSliceSpatialPlaquette_correlator_zero_pos hN hL β x,
    fun _ ht => sliceConnectedCorrelator_even_pos_and_expDecay (by omega) heven hβ
      (isZeroSliceSpatialObservable_zeroSliceSpatialPlaquette x)
      (continuous_zeroSliceSpatialPlaquette x) ht⟩

/-! ## Section 5: Thickness-`ℓ` Block Conditional-Transfer Contraction, Remainder Control & OS Log-Convex Endpoint Interpolation -/

/-- Thickness-`ℓ` block folded conditional-transfer operator advancing from folded slice `k` across
`ℓ` consecutive rungs (`k, k + 1, ..., k + ℓ - 1`). -/
noncomputable def blockFoldedTransfer {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (M k : ℕ) (β : ℝ) : ℕ → (GaugeConfig N L → ℝ) → GaugeConfig N L → ℝ
  | 0, h => h
  | j + 1, h => foldedTransfer M (k + j) β (blockFoldedTransfer M k β j h)

private theorem iterFoldedTransfer_add {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (M : ℕ) (β : ℝ) (h : GaugeConfig N L → ℝ) (k j : ℕ) :
    iterFoldedTransfer M β h (k + j) =
      blockFoldedTransfer M k β j (iterFoldedTransfer M β h k) := by
  induction j with
  | zero => rfl
  | succ r ih =>
    change foldedTransfer M (k + r) β (iterFoldedTransfer M β h (k + r)) =
      foldedTransfer M (k + r) β (blockFoldedTransfer M k β r (iterFoldedTransfer M β h k))
    rw [ih]

/-- **Thickness-`ℓ` Block Conditional-Transfer `L²`-Variance Contraction**:
Across every complete thickness-`ℓ` folded block `[s * ℓ, (s + 1) * ℓ]` (`(s + 1) * ℓ ≤ M`) on an
even-time 4D `SU(N)` periodic torus `L 0 = 2 * M`, `blockFoldedTransfer M (s * ℓ) β ℓ` contracts
the Wilson `L²` variance of every continuous mean-zero observable supported on
`IsPastFoldedLink M (s * ℓ)` by factor `q ^ 2`. -/
def HasBlockTransferContraction (N : ℕ) (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)]
    (M ℓ : ℕ) (β q : ℝ) : Prop :=
  ∀ (s : ℕ), (s + 1) * ℓ ≤ M →
    ∀ (h : GaugeConfig N L → ℝ), Continuous h →
      (∀ U₁ U₂ : GaugeConfig N L,
        (∀ e : Link4D L, IsPastFoldedLink M (s * ℓ) e → U₁ e = U₂ e) → h U₁ = h U₂) →
      wilsonExpectation N L β h = 0 →
      wilsonExpectation N L β (fun U => (blockFoldedTransfer M (s * ℓ) β ℓ h U) ^ 2) ≤
        q ^ 2 * wilsonExpectation N L β (fun U => (h U) ^ 2)

/-- Concrete finite-torus 4D `SU(N)` satisfiability witness for `HasBlockTransferContraction` at
every block thickness `ℓ : ℕ` and coupling `β ≥ 0` via iterated Doeblin conditional-transfer
contraction (`q = (1 - exp(-12 β V))^(ℓ / 2)`). Note: because `ℓ` cancels out of `-ln(q) / (ℓ a)`,
this witness certifies non-vacuity of `HasBlockTransferContraction` at fixed `(L, β)` and does not
by itself discharge the weak-coupling (`β → ∞`, `a L → ∞`) continuum rate hypothesis (see
`cylinderMassGap_div_twoLoopSpacing_tendsto_zero`). -/
theorem hasBlockTransferContraction_of_doeblin {N : ℕ} (hN : 1 ≤ N)
    {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] {M : ℕ} (heven : L 0 = 2 * M)
    (ℓ : ℕ) {β : ℝ} (hβ : 0 ≤ β) :
    HasBlockTransferContraction N L M ℓ β
      (Real.sqrt (1 - Real.exp (-12 * β * ((L 1 * L 2 * L 3 : ℕ) : ℝ))) ^ ℓ) := by
  set ρ : ℝ := 1 - Real.exp (-12 * β * ((L 1 * L 2 * L 3 : ℕ) : ℝ))
  have hρ_nn : 0 ≤ ρ := by
    dsimp only [ρ]
    have hnn : 0 ≤ 12 * β * ((L 1 * L 2 * L 3 : ℕ) : ℝ) := by positivity
    have : Real.exp (-12 * β * ((L 1 * L 2 * L 3 : ℕ) : ℝ)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by linarith)
    linarith
  intro s hsM h hh_cont hh_supp hh_mean
  have hstep : ∀ j : ℕ, j ≤ ℓ →
      Continuous (blockFoldedTransfer M (s * ℓ) β j h) ∧
      wilsonExpectation N L β (blockFoldedTransfer M (s * ℓ) β j h) = 0 ∧
      (s * ℓ + j < M → ∀ U₁ U₂ : GaugeConfig N L,
        (∀ e : Link4D L, IsPastFoldedLink M (s * ℓ + j) e → U₁ e = U₂ e) →
          blockFoldedTransfer M (s * ℓ) β j h U₁ =
            blockFoldedTransfer M (s * ℓ) β j h U₂) ∧
      wilsonExpectation N L β (fun U => (blockFoldedTransfer M (s * ℓ) β j h U) ^ 2) ≤
        ρ ^ j * wilsonExpectation N L β (fun U => (h U) ^ 2) := by
    intro j
    induction j with
    | zero =>
      intro _
      refine ⟨hh_cont, hh_mean, ?_, by simp [blockFoldedTransfer]⟩
      intro _ U₁ U₂ heq
      exact hh_supp U₁ U₂ (by simpa using heq)
    | succ r ih =>
      intro hr1
      have hrM : s * ℓ + r < M := by
        have : (s + 1) * ℓ = s * ℓ + ℓ := Nat.succ_mul s ℓ
        omega
      obtain ⟨hcont_r, hmean_r, hsupp_r_imp, hvar_r⟩ := ih (by omega)
      have hsupp_r := hsupp_r_imp hrM
      refine ⟨continuous_foldedTransfer M (s * ℓ + r) β hcont_r, ?_, ?_, ?_⟩
      · change wilsonExpectation N L β
          (foldedTransfer M (s * ℓ + r) β (blockFoldedTransfer M (s * ℓ) β r h)) = 0
        rw [wilsonExpectation_foldedTransfer heven hrM β hcont_r hsupp_r, hmean_r]
      · intro _ U₁ U₂ heq
        exact foldedTransfer_congr_succ heven hrM β _
          (by simpa only [Nat.add_assoc] using heq)
      · calc
          wilsonExpectation N L β
              (fun U => (foldedTransfer M (s * ℓ + r) β (blockFoldedTransfer M (s * ℓ) β r h) U) ^ 2)
              ≤ ρ * wilsonExpectation N L β
                  (fun U => (blockFoldedTransfer M (s * ℓ) β r h U) ^ 2) :=
                wilsonExpectation_foldedTransfer_sq_le hN heven hrM hβ hcont_r hsupp_r hmean_r
          _ ≤ ρ * (ρ ^ r * wilsonExpectation N L β (fun U => (h U) ^ 2)) :=
                mul_le_mul_of_nonneg_left hvar_r hρ_nn
          _ = ρ ^ (r + 1) * wilsonExpectation N L β (fun U => (h U) ^ 2) := by
                rw [pow_succ']; ring
  have hfinal := (hstep ℓ le_rfl).2.2.2
  have hsq_eq : (Real.sqrt ρ ^ ℓ) ^ 2 = ρ ^ ℓ := by
    rw [← pow_mul, Nat.mul_comm, pow_mul, Real.sq_sqrt hρ_nn]
  rwa [hsq_eq]

private theorem iterFoldedTransfer_structural {N : ℕ}
    {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] {M : ℕ} (heven : L 0 = 2 * M)
    (β : ℝ) {O : GaugeConfig N L → ℝ}
    (hO : IsZeroSliceSpatialObservable O) (hO_cont : Continuous O) :
    let Otilde : GaugeConfig N L → ℝ := fun U => O U - wilsonExpectation N L β O
    ∀ m : ℕ, m ≤ M →
      Continuous (iterFoldedTransfer M β Otilde m) ∧
      wilsonExpectation N L β (iterFoldedTransfer M β Otilde m) = 0 ∧
      (m < M → ∀ U₁ U₂ : GaugeConfig N L,
        (∀ e : Link4D L, IsPastFoldedLink M m e → U₁ e = U₂ e) →
          iterFoldedTransfer M β Otilde m U₁ = iterFoldedTransfer M β Otilde m U₂) ∧
      (∀ τ : ℕ, m ≤ τ → τ ≤ M → 1 ≤ τ →
        wilsonExpectation N L β
            (fun U => iterFoldedTransfer M β Otilde m U *
              Otilde (timeShiftConfig (τ : ZMod (L 0)) U)) =
          sliceConnectedCorrelator N L β O τ) := by
  intro Otilde m
  induction m with
  | zero =>
    intro _
    have hOt_cont : Continuous Otilde := hO_cont.sub continuous_const
    have hOt_mean : wilsonExpectation N L β Otilde = 0 := by
      dsimp only [Otilde]
      have hpt : (fun U => O U - wilsonExpectation N L β O) =
          fun U => O U + (-wilsonExpectation N L β O) := by funext U; ring
      rw [hpt, wilsonExpectation_add β hO_cont continuous_const, wilsonExpectation_const]
      ring
    have hOt_supp : ∀ U₁ U₂ : GaugeConfig N L,
        (∀ e : Link4D L, IsPastFoldedLink M 0 e → U₁ e = U₂ e) → Otilde U₁ = Otilde U₂ := by
      intro U₁ U₂ heq
      refine (hO.sub_const _) U₁ U₂ fun e hμ hx0 => heq e ?_
      exact (isPastFoldedLink_zero_iff heven e).mpr ⟨hμ, hx0⟩
    exact ⟨hOt_cont, hOt_mean, fun _ => hOt_supp, fun _ _ _ _ => rfl⟩
  | succ k ih =>
    intro hk1M
    have hkM : k < M := by omega
    obtain ⟨hcont_k, hmean_k, hsupp_k_imp, hcorr_k⟩ := ih (le_of_lt hkM)
    have hsupp_k := hsupp_k_imp hkM
    refine ⟨continuous_foldedTransfer M k β hcont_k, ?_,
      fun _ _ _ heq => foldedTransfer_congr_succ heven hkM β _ heq, ?_⟩
    · change wilsonExpectation N L β (foldedTransfer M k β (iterFoldedTransfer M β Otilde k)) = 0
      rw [wilsonExpectation_foldedTransfer heven hkM β hcont_k hsupp_k, hmean_k]
    · intro τ hk1τ hτM hτ1
      have hOt_shift_cont : Continuous (fun U => Otilde (timeShiftConfig (τ : ZMod (L 0)) U)) :=
        (hO_cont.sub continuous_const).comp (continuous_timeShiftConfig _)
      have hOt_shift_supp : ∀ U₁ U₂ : GaugeConfig N L,
          (∀ e : Link4D L, ¬IsPastFoldedLink M k e → U₁ e = U₂ e) →
            Otilde (timeShiftConfig (τ : ZMod (L 0)) U₁) =
              Otilde (timeShiftConfig (τ : ZMod (L 0)) U₂) := by
        intro U₁ U₂ heq
        refine (hO.sub_const _).timeShift_congr_not_isPastFoldedLink heven hτ1 hτM fun e hnot => ?_
        exact heq e fun hk_in => hnot (IsPastFoldedLink.mono (by omega : k ≤ τ - 1) hk_in)
      change wilsonExpectation N L β
          (fun U => foldedTransfer M k β (iterFoldedTransfer M β Otilde k) U *
            Otilde (timeShiftConfig (τ : ZMod (L 0)) U)) = _
      rw [wilsonExpectation_foldedTransfer_mul heven hkM β hcont_k hOt_shift_cont
        hsupp_k hOt_shift_supp]
      exact hcorr_k τ (by omega) hτM hτ1

/-- **Half-Torus Integer-Floor Decay Derived from Actual Block-Transfer Contraction (`0 ≤ τ ≤ M`)**:
If thickness-`ℓ` (`1 ≤ ℓ`) block conditional-transfer operators satisfy
`HasBlockTransferContraction N L M ℓ β q` (`0 ≤ q`) on an even-time 4D `SU(N)` torus `L 0 = 2 * M`,
then **every** continuous zero-slice spatial observable `O` obeys
`|sliceConnectedCorrelator N L β O τ| ≤ sliceConnectedCorrelator N L β O 0 * q ^ (τ / ℓ)`
across all `0 ≤ τ ≤ M` (handling the incomplete remainder interval `[⌊τ/ℓ⌋ ℓ, τ]` automatically
via conditional tower orthogonality). -/
theorem sliceConnectedCorrelator_le_of_blockTransferContraction {N : ℕ}
    {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] {M ℓ : ℕ} (heven : L 0 = 2 * M) (hℓ : 1 ≤ ℓ)
    {β q : ℝ} (hq_nn : 0 ≤ q)
    (hblk : HasBlockTransferContraction N L M ℓ β q)
    {O : GaugeConfig N L → ℝ} (hO : IsZeroSliceSpatialObservable O) (hO_cont : Continuous O)
    {τ : ℕ} (hτ : τ ≤ M) :
    |sliceConnectedCorrelator N L β O τ| ≤
      sliceConnectedCorrelator N L β O 0 * q ^ (τ / ℓ) := by
  have hC0_nn : 0 ≤ sliceConnectedCorrelator N L β O 0 :=
    le_trans (abs_nonneg _) (abs_sliceConnectedCorrelator_le_zero β hO_cont 0)
  by_cases hτ0 : τ = 0
  · subst hτ0
    simp [abs_of_nonneg hC0_nn]
  · have hτ1 : 1 ≤ τ := by omega
    let Otilde : GaugeConfig N L → ℝ := fun U => O U - wilsonExpectation N L β O
    have h0_eq : wilsonExpectation N L β (fun U => (Otilde U) ^ 2) =
        sliceConnectedCorrelator N L β O 0 := by
      unfold sliceConnectedCorrelator
      simp [Otilde, sq, timeShiftConfig_zero]
    have hvar_blocks : ∀ s : ℕ, s * ℓ ≤ M →
        wilsonExpectation N L β (fun U => (iterFoldedTransfer M β Otilde (s * ℓ) U) ^ 2) ≤
          (q ^ s) ^ 2 * sliceConnectedCorrelator N L β O 0 := by
      intro s
      induction s with
      | zero =>
        intro _
        simpa [iterFoldedTransfer] using le_of_eq h0_eq
      | succ r ih =>
        intro hr1M
        have hrM : r * ℓ < M := by
          have : (r + 1) * ℓ = r * ℓ + ℓ := Nat.succ_mul r ℓ
          omega
        obtain ⟨hcont_r, hmean_r, hsupp_r_imp, _⟩ :=
          iterFoldedTransfer_structural heven β hO hO_cont (r * ℓ) (le_of_lt hrM)
        have hstep := hblk r hr1M _ hcont_r (hsupp_r_imp hrM) hmean_r
        have hcomp : iterFoldedTransfer M β Otilde ((r + 1) * ℓ) =
            blockFoldedTransfer M (r * ℓ) β ℓ (iterFoldedTransfer M β Otilde (r * ℓ)) := by
          rw [Nat.succ_mul, iterFoldedTransfer_add]
        rw [← hcomp] at hstep
        calc
          wilsonExpectation N L β
              (fun U => (iterFoldedTransfer M β Otilde ((r + 1) * ℓ) U) ^ 2)
              ≤ q ^ 2 * wilsonExpectation N L β
                  (fun U => (iterFoldedTransfer M β Otilde (r * ℓ) U) ^ 2) := hstep
          _ ≤ q ^ 2 * ((q ^ r) ^ 2 * sliceConnectedCorrelator N L β O 0) :=
                mul_le_mul_of_nonneg_left (ih (le_of_lt hrM)) (sq_nonneg q)
          _ = (q ^ (r + 1)) ^ 2 * sliceConnectedCorrelator N L β O 0 := by
                rw [pow_succ']; ring
    set s : ℕ := τ / ℓ
    have hsτ : s * ℓ ≤ τ := Nat.div_mul_le_self τ ℓ
    have hsM : s * ℓ ≤ M := le_trans hsτ hτ
    obtain ⟨hcont_s, _, _, hcorr_s⟩ :=
      iterFoldedTransfer_structural heven β hO hO_cont (s * ℓ) hsM
    have hOt_shift_cont : Continuous (fun U => Otilde (timeShiftConfig (τ : ZMod (L 0)) U)) :=
      (hO_cont.sub continuous_const).comp (continuous_timeShiftConfig _)
    have hshift_eq :
        wilsonExpectation N L β (fun U => (Otilde (timeShiftConfig (τ : ZMod (L 0)) U)) ^ 2) =
          sliceConnectedCorrelator N L β O 0 := by
      rw [wilsonExpectation_timeShiftConfig β (τ : ZMod (L 0)) (fun U => (Otilde U) ^ 2), h0_eq]
    have hcs := wilsonExpectation_mul_sq_le β hcont_s hOt_shift_cont
    rw [hcorr_s τ hsτ hτ hτ1, hshift_eq] at hcs
    have hsq_le :
        (sliceConnectedCorrelator N L β O τ) ^ 2 ≤
          (sliceConnectedCorrelator N L β O 0 * q ^ s) ^ 2 := by
      calc
        (sliceConnectedCorrelator N L β O τ) ^ 2
            ≤ wilsonExpectation N L β
                (fun U => (iterFoldedTransfer M β Otilde (s * ℓ) U) ^ 2) *
              sliceConnectedCorrelator N L β O 0 := hcs
        _ ≤ ((q ^ s) ^ 2 * sliceConnectedCorrelator N L β O 0) *
              sliceConnectedCorrelator N L β O 0 :=
              mul_le_mul_of_nonneg_right (hvar_blocks s hsM) hC0_nn
        _ = (sliceConnectedCorrelator N L β O 0 * q ^ s) ^ 2 := by ring
    exact abs_le_of_sq_le_sq hsq_le (mul_nonneg hC0_nn (pow_nonneg hq_nn s))

/-- **Discrete Three-Point Log-Convex Endpoint Interpolation**:
For any non-negative sequence `f : ℕ → ℝ` on `[0, K]` (`1 ≤ K`) satisfying three-point log-convexity
`(f j)² ≤ f (j - 1) * f (j + 1)` (`1 ≤ j`, `j + 1 ≤ K`), every interior or boundary point `t ≤ K`
obeys `(f t) ^ K ≤ (f 0) ^ (K - t) * (f K) ^ t`. -/
theorem logConvex_pow_le_endpoints {f : ℕ → ℝ} {K : ℕ} (hK : 1 ≤ K)
    (hnn : ∀ j, j ≤ K → 0 ≤ f j)
    (hlc : ∀ j, 1 ≤ j → j + 1 ≤ K → (f j) ^ 2 ≤ f (j - 1) * f (j + 1)) :
    ∀ {t : ℕ}, t ≤ K → (f t) ^ K ≤ (f 0) ^ (K - t) * (f K) ^ t := by
  induction K with
  | zero => omega
  | succ m ih =>
    rcases eq_or_lt_of_le (Nat.zero_le m) with hm0 | hm_pos
    · subst hm0
      intro t ht
      interval_cases t <;> simp
    · have hm1 : 1 ≤ m := hm_pos
      have ih_m : ∀ {t : ℕ}, t ≤ m → (f t) ^ m ≤ (f 0) ^ (m - t) * (f m) ^ t :=
        ih hm1
          (fun j hj => hnn j (Nat.le_succ_of_le hj))
          (fun j hj1 hjK => hlc j hj1 (Nat.le_succ_of_le hjK))
      have hend : (f m) ^ (m + 1) ≤ f 0 * (f (m + 1)) ^ m := by
        rcases eq_or_lt_of_le (hnn m (Nat.le_succ m)) with hfm0 | hfm_pos
        · rw [← hfm0, zero_pow (by omega)]
          exact mul_nonneg (hnn 0 (by omega)) (pow_nonneg (hnn (m + 1) le_rfl) m)
        · have hlc_m := hlc m hm1 le_rfl
          have hpow_m : ((f m) ^ 2) ^ m ≤ (f (m - 1)) ^ m * (f (m + 1)) ^ m := by
            rw [← mul_pow]
            exact pow_le_pow_left₀ (sq_nonneg _) hlc_m m
          have hprev := ih_m (t := m - 1) (Nat.sub_le m 1)
          rw [show m - (m - 1) = 1 by omega, pow_one] at hprev
          have hcomb : ((f m) ^ 2) ^ m ≤
              (f m) ^ (m - 1) * (f 0 * (f (m + 1)) ^ m) := by
            calc
              ((f m) ^ 2) ^ m ≤ (f (m - 1)) ^ m * (f (m + 1)) ^ m := hpow_m
              _ ≤ (f 0 * (f m) ^ (m - 1)) * (f (m + 1)) ^ m :=
                    mul_le_mul_of_nonneg_right hprev (pow_nonneg (hnn (m + 1) le_rfl) m)
              _ = (f m) ^ (m - 1) * (f 0 * (f (m + 1)) ^ m) := by ring
          have hlhs : ((f m) ^ 2) ^ m = (f m) ^ (m - 1) * (f m) ^ (m + 1) := by
            rw [← pow_mul, ← pow_add]
            congr 1
            omega
          rw [hlhs] at hcomb
          exact le_of_mul_le_mul_left hcomb (pow_pos hfm_pos (m - 1))
      intro t ht
      by_cases htm1 : t = m + 1
      · subst htm1; simp
      · have htm : t ≤ m := by omega
        have ht_ih := ih_m htm
        have hpow1 : ((f t) ^ (m + 1)) ^ m ≤
            ((f 0) ^ (m - t) * (f m) ^ t) ^ (m + 1) := by
          have hl : ((f t) ^ (m + 1)) ^ m = ((f t) ^ m) ^ (m + 1) := by
            rw [← pow_mul, ← pow_mul, Nat.mul_comm]
          rw [hl]
          exact pow_le_pow_left₀ (pow_nonneg (hnn t (by omega)) m) ht_ih (m + 1)
        have hpow2 : ((f 0) ^ (m - t) * (f m) ^ t) ^ (m + 1) ≤
            ((f 0) ^ (m + 1 - t) * (f (m + 1)) ^ t) ^ m := by
          have hr1 : ((f 0) ^ (m - t) * (f m) ^ t) ^ (m + 1) =
              (f 0) ^ ((m - t) * (m + 1)) * ((f m) ^ (m + 1)) ^ t := by
            rw [mul_pow, ← pow_mul, ← pow_mul, Nat.mul_comm t (m + 1), pow_mul (f m) (m + 1) t]
          rw [hr1]
          have hstep : ((f m) ^ (m + 1)) ^ t ≤ (f 0 * (f (m + 1)) ^ m) ^ t :=
            pow_le_pow_left₀ (pow_nonneg (hnn m (Nat.le_succ m)) (m + 1)) hend t
          have hexp_eq : (m - t) * (m + 1) + t = (m + 1 - t) * m := by
            have hsub : m + 1 - t = (m - t) + 1 := by omega
            have hadd : (m - t) + t = m := Nat.sub_add_cancel htm
            calc (m - t) * (m + 1) + t
                = (m - t) * m + ((m - t) + t) := by ring
              _ = (m - t) * m + m := by rw [hadd]
              _ = ((m - t) + 1) * m := by ring
              _ = (m + 1 - t) * m := by rw [hsub]
          calc
            (f 0) ^ ((m - t) * (m + 1)) * ((f m) ^ (m + 1)) ^ t
                ≤ (f 0) ^ ((m - t) * (m + 1)) * (f 0 * (f (m + 1)) ^ m) ^ t :=
                  mul_le_mul_of_nonneg_left hstep (pow_nonneg (hnn 0 (by omega)) _)
            _ = ((f 0) ^ ((m - t) * (m + 1)) * (f 0) ^ t) * ((f (m + 1)) ^ m) ^ t := by
                  rw [mul_pow]; ring
            _ = (f 0) ^ ((m - t) * (m + 1) + t) * (f (m + 1)) ^ (t * m) := by
                  rw [← pow_add, ← pow_mul, Nat.mul_comm m t]
            _ = ((f 0) ^ (m + 1 - t) * (f (m + 1)) ^ t) ^ m := by
                  rw [mul_pow, ← pow_mul, ← pow_mul, hexp_eq]
        exact le_of_pow_le_pow_left₀ (by omega : m ≠ 0)
          (mul_nonneg (pow_nonneg (hnn 0 (by omega)) _) (pow_nonneg (hnn (m + 1) le_rfl) _))
          (le_trans hpow1 hpow2)

/-- **Exact Fractional Even-Time Half-Torus Decay from Even-Block Transfer Contraction (`ℓ = 2 * b`)**:
Combining `HasBlockTransferContraction N L M (2 * b) β q` (`1 ≤ b`, `0 < q`) with 4D `SU(N)`
Osterwalder–Seiler reflection log-convexity (`sliceConnectedCorrelator_even_logConvex`) eliminates
the incomplete-block remainder factor completely: for every continuous zero-slice spatial observable
`O` and every `t ≤ (M / (2 * b)) * b`,
`0 ≤ C_O(2t) ≤ C_O(0) * exp(-((-ln q) / (2b)) * (2t))`. -/
theorem sliceConnectedCorrelator_even_le_of_blockTransferContraction {N : ℕ}
    {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] {M b : ℕ} (heven : L 0 = 2 * M) (hb : 1 ≤ b)
    {β q : ℝ} (hq_pos : 0 < q)
    (hblk : HasBlockTransferContraction N L M (2 * b) β q)
    {O : GaugeConfig N L → ℝ} (hO : IsZeroSliceSpatialObservable O) (hO_cont : Continuous O)
    {t : ℕ} (ht : t ≤ (M / (2 * b)) * b) :
    0 ≤ sliceConnectedCorrelator N L β O (2 * t) ∧
      sliceConnectedCorrelator N L β O (2 * t) ≤
        sliceConnectedCorrelator N L β O 0 *
          Real.exp (-((-Real.log q) / ((2 * b : ℕ) : ℝ)) * ((2 * t : ℕ) : ℝ)) := by
  set S : ℕ := M / (2 * b)
  have h2K_le_M : 2 * (S * b) ≤ M := by
    calc 2 * (S * b) = S * (2 * b) := by ring
      _ ≤ M := Nat.div_mul_le_self M (2 * b)
  have htM : t ≤ M := le_trans ht (by omega)
  have hnn_t : 0 ≤ sliceConnectedCorrelator N L β O (2 * t) :=
    (sliceConnectedCorrelator_even_nonneg heven β hO hO_cont htM).1
  refine ⟨hnn_t, ?_⟩
  rcases eq_or_lt_of_le (Nat.zero_le S) with hS0 | hS_pos
  · have ht0 : t = 0 := by rw [← hS0, zero_mul] at ht; omega
    subst ht0
    simp
  · set K : ℕ := S * b
    have hK_pos : 1 ≤ K := by
      have : 1 ≤ S := hS_pos
      exact Nat.le_mul_of_pos_left b (by omega) |> le_trans hb
    let f : ℕ → ℝ := fun j => sliceConnectedCorrelator N L β O (2 * j)
    have hf_nn : ∀ j, j ≤ K → 0 ≤ f j := fun j hj =>
      (sliceConnectedCorrelator_even_nonneg heven β hO hO_cont (by omega : j ≤ M)).1
    have hf_lc : ∀ j, 1 ≤ j → j + 1 ≤ K → (f j) ^ 2 ≤ f (j - 1) * f (j + 1) :=
      fun j hj1 hjK => sliceConnectedCorrelator_even_logConvex heven β hO hO_cont hj1 (by omega)
    have hinterp := logConvex_pow_le_endpoints hK_pos hf_nn hf_lc ht
    have hend_raw := sliceConnectedCorrelator_le_of_blockTransferContraction
      heven (by omega : 1 ≤ 2 * b) (le_of_lt hq_pos) hblk hO hO_cont h2K_le_M
    have hdiv_eq : (2 * K) / (2 * b) = S := by
      rw [show 2 * K = S * (2 * b) by dsimp only [K]; ring]
      exact Nat.mul_div_cancel S (by omega : 0 < 2 * b)
    rw [hdiv_eq] at hend_raw
    have hend_le : f K ≤ f 0 * q ^ S := le_trans (le_abs_self _) hend_raw
    have hpow_end : (f K) ^ t ≤ (f 0 * q ^ S) ^ t :=
      pow_le_pow_left₀ (hf_nn K le_rfl) hend_le t
    have hpow_comb : (f t) ^ K ≤ (f 0) ^ K * q ^ (S * t) := by
      calc
        (f t) ^ K ≤ (f 0) ^ (K - t) * (f K) ^ t := hinterp
        _ ≤ (f 0) ^ (K - t) * (f 0 * q ^ S) ^ t :=
              mul_le_mul_of_nonneg_left hpow_end (pow_nonneg (hf_nn 0 (by omega)) _)
        _ = ((f 0) ^ (K - t) * (f 0) ^ t) * (q ^ S) ^ t := by rw [mul_pow]; ring
        _ = (f 0) ^ K * q ^ (S * t) := by
              rw [← pow_add, Nat.sub_add_cancel ht, ← pow_mul]
    have h2b_ne : ((2 * b : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hq_pow_eq :
        q ^ (S * t) =
          (Real.exp (-((-Real.log q) / ((2 * b : ℕ) : ℝ)) * ((2 * t : ℕ) : ℝ))) ^ K := by
      conv_lhs => rw [← Real.exp_log hq_pos]
      rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]
      congr 1
      dsimp only [K]
      push_cast
      field_simp [h2b_ne]
    have hrhs_pow :
        (f 0) ^ K * q ^ (S * t) =
          (f 0 * Real.exp (-((-Real.log q) / ((2 * b : ℕ) : ℝ)) * ((2 * t : ℕ) : ℝ))) ^ K := by
      rw [mul_pow, hq_pow_eq]
    rw [hrhs_pow] at hpow_comb
    exact le_of_pow_le_pow_left₀ (by omega : K ≠ 0)
      (mul_nonneg (hf_nn 0 (by omega)) (le_of_lt (Real.exp_pos _)))
      hpow_comb

/-! ## Section 6: Direct Multiscale Slab Reduction, Elitzur Pure-Gauge Annihilation, and Two-Region Gauge-Invariant Slab Covariance Equivalence -/

/-- Folded site slab `x_0 ∈ [0, k] ∪ [2M - k, 2M - 1]` containing both endpoints of every link in
`IsPastFoldedLink M k`. -/
def IsPastFoldedSite (M k : ℕ) {L : Fin 4 → ℕ} (x : Site4D L) : Prop :=
  (x 0).val ≤ k ∨ 2 * M - k ≤ (x 0).val

instance instDecidablePredIsPastFoldedSite (M k : ℕ) {L : Fin 4 → ℕ} :
    DecidablePred (IsPastFoldedSite M k (L := L)) := by
  intro x; unfold IsPastFoldedSite; infer_instance

abbrev PastSiteSub (M k : ℕ) (L : Fin 4 → ℕ) :=
  { x : Site4D L // IsPastFoldedSite M k x }

/-- Extension of a folded-past site gauge transformation `gP : PastSiteSub M k L → SUN N` by the
identity `1 ∈ SU(N)` outside `IsPastFoldedSite M k`. -/
def extendPastSiteGauge {N M k : ℕ} {L : Fin 4 → ℕ}
    (gP : PastSiteSub M k L → SUN N) (x : Site4D L) : SUN N :=
  if hx : IsPastFoldedSite M k x then gP ⟨x, hx⟩ else 1

noncomputable def pastSiteHaar (M k N : ℕ) (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)] :
    Measure (PastSiteSub M k L → SUN N) :=
  Measure.pi fun _ => sunHaar N

instance instIsProbabilityMeasurePastSiteHaar (M k N : ℕ) (L : Fin 4 → ℕ)
    [∀ μ, NeZero (L μ)] :
    IsProbabilityMeasure (pastSiteHaar M k N L) := by
  unfold pastSiteHaar; infer_instance

/-- **Folded-Past Haar Gauge-Orbit Projection (`pastGaugeProject M k`)**:
Averages an observable `h : GaugeConfig N L → ℝ` over all local `SU(N)` gauge transformations
supported on `IsPastFoldedSite M k`. -/
noncomputable def pastGaugeProject {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (M k : ℕ) (h : GaugeConfig N L → ℝ) (U : GaugeConfig N L) : ℝ :=
  ∫ gP : (PastSiteSub M k L → SUN N),
    h (gaugeTransform (extendPastSiteGauge gP) U)
    ∂(pastSiteHaar M k N L)

private theorem zmod_val_shiftSite_zero {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] (y : Site4D L) :
    ((shiftSite y 0) 0).val = if (y 0).val + 1 < L 0 then (y 0).val + 1 else 0 := by
  simp only [shiftSite, Function.update_self]
  have hlt : (y 0).val < L 0 := ZMod.val_lt (y 0)
  have hcast : y 0 + 1 = (((y 0).val + 1 : ℕ) : ZMod (L 0)) := by
    rw [Nat.cast_add, Nat.cast_one, ZMod.natCast_zmod_val]
  rw [hcast]
  split_ifs with h
  · exact ZMod.val_natCast_of_lt h
  · have heq : (y 0).val + 1 = L 0 := by omega
    rw [heq, ZMod.natCast_self, ZMod.val_zero]

private theorem endpoints_isPastFoldedSite_of_isPastFoldedLink {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    {M k : ℕ} (heven : L 0 = 2 * M) (hkM : k ≤ M) {e : Link4D L}
    (he : IsPastFoldedLink M k e) :
    IsPastFoldedSite M k e.1 ∧ IsPastFoldedSite M k (shiftSite e.1 e.2) := by
  rcases e with ⟨y, μ⟩
  dsimp only
  have hlt : (y 0).val < 2 * M := by rw [← heven]; exact ZMod.val_lt (y 0)
  unfold IsPastFoldedLink at he
  dsimp only at he
  by_cases hμ : μ = 0
  · subst hμ
    simp only [↓reduceIte] at he
    refine ⟨?_, ?_⟩
    · unfold IsPastFoldedSite; omega
    · unfold IsPastFoldedSite
      rw [zmod_val_shiftSite_zero]
      split_ifs with h <;> omega
  · simp only [hμ, ↓reduceIte] at he
    refine ⟨he, ?_⟩
    unfold IsPastFoldedSite
    simpa [shiftSite, Function.update_of_ne (Ne.symm hμ)] using he

private theorem endpoints_not_isPastFoldedSite_of_not_isPastFoldedLink_succ
    {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    {M k : ℕ} (heven : L 0 = 2 * M) (hk1M : k + 1 ≤ M) {e : Link4D L}
    (he : ¬IsPastFoldedLink M (k + 1) e) :
    ¬IsPastFoldedSite M k e.1 ∧ ¬IsPastFoldedSite M k (shiftSite e.1 e.2) := by
  rcases e with ⟨y, μ⟩
  dsimp only
  have hlt : (y 0).val < 2 * M := by rw [← heven]; exact ZMod.val_lt (y 0)
  unfold IsPastFoldedLink at he
  dsimp only at he
  by_cases hμ : μ = 0
  · subst hμ
    simp only [↓reduceIte] at he
    refine ⟨?_, ?_⟩
    · unfold IsPastFoldedSite; omega
    · unfold IsPastFoldedSite
      rw [zmod_val_shiftSite_zero]
      have hlt2 : (y 0).val + 1 < L 0 := by omega
      simp only [hlt2, ↓reduceIte]
      omega
  · simp only [hμ, ↓reduceIte] at he
    refine ⟨?_, ?_⟩
    · unfold IsPastFoldedSite; omega
    · unfold IsPastFoldedSite
      simp only [shiftSite, Function.update_of_ne (Ne.symm hμ)]
      omega

private theorem continuous_pastGaugeTransform_uncurry (M k N : ℕ) (L : Fin 4 → ℕ) :
    Continuous (fun q : GaugeConfig N L × (PastSiteSub M k L → SUN N) =>
      gaugeTransform (extendPastSiteGauge q.2) q.1) := by
  refine continuous_pi fun ⟨y, μ⟩ => ?_
  dsimp only [gaugeTransform]
  have hc1 : Continuous (fun q : GaugeConfig N L × (PastSiteSub M k L → SUN N) =>
      extendPastSiteGauge q.2 y) := by
    unfold extendPastSiteGauge
    by_cases hy : IsPastFoldedSite M k y
    · simp only [hy, ↓reduceDIte]
      exact (continuous_apply (⟨y, hy⟩ : PastSiteSub M k L)).comp continuous_snd
    · simp only [hy, ↓reduceDIte]; exact continuous_const
  have hc2 : Continuous (fun q : GaugeConfig N L × (PastSiteSub M k L → SUN N) =>
      q.1 (y, μ)) :=
    (continuous_apply (y, μ)).comp continuous_fst
  have hc3 : Continuous (fun q : GaugeConfig N L × (PastSiteSub M k L → SUN N) =>
      (extendPastSiteGauge q.2 (shiftSite y μ))⁻¹) := by
    refine Continuous.inv ?_
    unfold extendPastSiteGauge
    by_cases hs : IsPastFoldedSite M k (shiftSite y μ)
    · simp only [hs, ↓reduceDIte]
      exact (continuous_apply (⟨shiftSite y μ, hs⟩ : PastSiteSub M k L)).comp continuous_snd
    · simp only [hs, ↓reduceDIte]; exact continuous_const
  exact (hc1.mul hc2).mul hc3

private theorem continuous_pastGaugeTransform_right {N : ℕ} {L : Fin 4 → ℕ}
    (M k : ℕ) (U : GaugeConfig N L) :
    Continuous (fun gP : PastSiteSub M k L → SUN N =>
      gaugeTransform (extendPastSiteGauge gP) U) := by
  refine continuous_pi fun ⟨y, μ⟩ => ?_
  dsimp only [gaugeTransform]
  have hc1 : Continuous (fun gP : PastSiteSub M k L → SUN N => extendPastSiteGauge gP y) := by
    unfold extendPastSiteGauge
    by_cases hy : IsPastFoldedSite M k y
    · simp only [hy, ↓reduceDIte]; exact continuous_apply (⟨y, hy⟩ : PastSiteSub M k L)
    · simp only [hy, ↓reduceDIte]; exact continuous_const
  have hc3 : Continuous (fun gP : PastSiteSub M k L → SUN N =>
      (extendPastSiteGauge gP (shiftSite y μ))⁻¹) := by
    refine Continuous.inv ?_
    unfold extendPastSiteGauge
    by_cases hs : IsPastFoldedSite M k (shiftSite y μ)
    · simp only [hs, ↓reduceDIte]
      exact continuous_apply (⟨shiftSite y μ, hs⟩ : PastSiteSub M k L)
    · simp only [hs, ↓reduceDIte]; exact continuous_const
  exact (hc1.mul continuous_const).mul hc3

theorem continuous_pastGaugeProject {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (M k : ℕ) {h : GaugeConfig N L → ℝ} (hh : Continuous h) :
    Continuous (pastGaugeProject M k h) := by
  have hc := continuous_parametric_integral_of_continuous
    (μ := pastSiteHaar M k N L)
    (f := fun (U : GaugeConfig N L) (gP : PastSiteSub M k L → SUN N) =>
      h (gaugeTransform (extendPastSiteGauge gP) U))
    (hh.comp (continuous_pastGaugeTransform_uncurry M k N L))
    (s := Set.univ) isCompact_univ
  unfold pastGaugeProject
  simpa only [Measure.restrict_univ] using hc

theorem pastGaugeProject_congr_past {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (M k : ℕ) {h : GaugeConfig N L → ℝ}
    (hsupp : ∀ U₁ U₂ : GaugeConfig N L,
      (∀ e : Link4D L, IsPastFoldedLink M k e → U₁ e = U₂ e) → h U₁ = h U₂)
    {U₁ U₂ : GaugeConfig N L}
    (heq : ∀ e : Link4D L, IsPastFoldedLink M k e → U₁ e = U₂ e) :
    pastGaugeProject M k h U₁ = pastGaugeProject M k h U₂ := by
  unfold pastGaugeProject
  congr 1; funext gP
  refine hsupp _ _ fun e he => ?_
  dsimp only [gaugeTransform]
  rw [heq e he]

/-- **Global 4D `SU(N)` Gauge Invariance of `pastGaugeProject M k h`**:
For any observable `h` supported on `IsPastFoldedLink M k` (`k ≤ M`, `L 0 = 2 * M`), averaging over
`PastSiteSub M k L → SUN N` produces an observable invariant under **all** 4D torus gauge
transformations `g : Site4D L → SUN N`. -/
theorem pastGaugeProject_gaugeTransform {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    {M k : ℕ} (heven : L 0 = 2 * M) (hkM : k ≤ M)
    {h : GaugeConfig N L → ℝ}
    (hsupp : ∀ U₁ U₂ : GaugeConfig N L,
      (∀ e : Link4D L, IsPastFoldedLink M k e → U₁ e = U₂ e) → h U₁ = h U₂)
    (g : Site4D L → SUN N) (U : GaugeConfig N L) :
    pastGaugeProject M k h (gaugeTransform g U) = pastGaugeProject M k h U := by
  let μG : Measure (PastSiteSub M k L → SUN N) := Measure.pi fun _ => sunHaar N
  let Rg : (PastSiteSub M k L → SUN N) ≃ᵐ (PastSiteSub M k L → SUN N) :=
    { toEquiv :=
        { toFun := fun gP x => gP x * g x.1
          invFun := fun gP x => gP x * (g x.1)⁻¹
          left_inv := fun gP => by funext x; simp [mul_assoc]
          right_inv := fun gP => by funext x; simp [mul_assoc] }
      measurable_toFun :=
        Measurable.of_eval fun x => (measurable_pi_apply x).mul measurable_const
      measurable_invFun :=
        Measurable.of_eval fun x => (measurable_pi_apply x).mul measurable_const }
  have hmp : MeasurePreserving Rg μG μG := by
    refine measurePreserving_pi
      (μ := fun _ : PastSiteSub M k L => sunHaar N)
      (ν := fun _ : PastSiteSub M k L => sunHaar N)
      (f := fun (x : PastSiteSub M k L) (w : SUN N) => w * g x.1) fun x => ?_
    exact measurePreserving_mul_right (sunHaar N) (g x.1)
  have hpt : ∀ gP : PastSiteSub M k L → SUN N,
      h (gaugeTransform (extendPastSiteGauge gP) (gaugeTransform g U)) =
        h (gaugeTransform (extendPastSiteGauge (Rg gP)) U) := by
    intro gP
    refine hsupp _ _ fun e he => ?_
    rcases endpoints_isPastFoldedSite_of_isPastFoldedLink heven hkM he with ⟨hy, hs⟩
    rcases e with ⟨y, μ⟩
    dsimp only [gaugeTransform, extendPastSiteGauge, Rg, MeasurableEquiv.coe_mk, Equiv.coe_fn_mk]
    simp only [hy, hs, ↓reduceDIte]
    group
  unfold pastGaugeProject pastSiteHaar
  change (∫ gP, h (gaugeTransform (extendPastSiteGauge gP) (gaugeTransform g U)) ∂μG) =
    ∫ gP, h (gaugeTransform (extendPastSiteGauge gP) U) ∂μG
  simp_rw [hpt]
  exact hmp.integral_comp' (fun gP => h (gaugeTransform (extendPastSiteGauge gP) U))

theorem wilsonExpectation_pastGaugeProject {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (M k : ℕ) (β : ℝ) {h : GaugeConfig N L → ℝ} (hh : Continuous h) :
    wilsonExpectation N L β (pastGaugeProject M k h) = wilsonExpectation N L β h := by
  unfold wilsonExpectation
  congr 1
  let F : GaugeConfig N L × (PastSiteSub M k L → SUN N) → ℝ := fun q =>
    h (gaugeTransform (extendPastSiteGauge q.2) q.1) * boltzmannWeight β q.1
  have hF_cont : Continuous F :=
    (hh.comp (continuous_pastGaugeTransform_uncurry M k N L)).mul
      ((continuous_boltzmannWeight β).comp continuous_fst)
  have hF_int : Integrable F ((configHaar N L).prod (pastSiteHaar M k N L)) :=
    hF_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hlhs :
      (∫ U : GaugeConfig N L, pastGaugeProject M k h U * boltzmannWeight β U ∂(configHaar N L)) =
        ∫ U : GaugeConfig N L, (∫ gP, F (U, gP) ∂(pastSiteHaar M k N L)) ∂(configHaar N L) := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun U => ?_)
    dsimp only [pastGaugeProject, F]
    rw [mul_comm _ (boltzmannWeight β U), ← integral_const_mul]
    exact integral_congr_ae (Filter.Eventually.of_forall fun _ => mul_comm _ _)
  rw [hlhs, integral_integral_swap hF_int]
  have hconst : ∀ gP : PastSiteSub M k L → SUN N,
      (∫ U : GaugeConfig N L, F (U, gP) ∂(configHaar N L)) =
        ∫ U : GaugeConfig N L, h U * boltzmannWeight β U ∂(configHaar N L) := by
    intro gP
    have hfun : (fun U : GaugeConfig N L => F (U, gP)) =
        fun U => (fun W => h W * boltzmannWeight β W) (gaugeTransform (extendPastSiteGauge gP) U) := by
      funext U; simp [F, boltzmannWeight, wilsonAction_gaugeTransform]
    rw [hfun]
    exact integral_gaugeTransform_eq_self (extendPastSiteGauge gP)
      (fun W => h W * boltzmannWeight β W)
  simp_rw [hconst, integral_const]
  have h1 : (pastSiteHaar M k N L).real Set.univ = 1 := by simp [Measure.real]
  rw [h1, one_smul]

theorem wilsonExpectation_pastGaugeProject_sq_le {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (M k : ℕ) (β : ℝ) {h : GaugeConfig N L → ℝ} (hh : Continuous h) :
    wilsonExpectation N L β (fun U => (pastGaugeProject M k h U) ^ 2) ≤
      wilsonExpectation N L β (fun U => (h U) ^ 2) := by
  have hpt : ∀ U : GaugeConfig N L,
      (pastGaugeProject M k h U) ^ 2 ≤ pastGaugeProject M k (fun W => (h W) ^ 2) U := by
    intro U
    let f : (PastSiteSub M k L → SUN N) → ℝ := fun gP =>
      h (gaugeTransform (extendPastSiteGauge gP) U)
    have hf_cont : Continuous f := hh.comp (continuous_pastGaugeTransform_right M k U)
    have hf_int : Integrable f (pastSiteHaar M k N L) :=
      hf_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hf2_int : Integrable (fun gP => (f gP) ^ 2) (pastSiteHaar M k N L) :=
      (hf_cont.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    set c : ℝ := ∫ gP, f gP ∂(pastSiteHaar M k N L)
    have hnn : 0 ≤ ∫ gP, (f gP - c) ^ 2 ∂(pastSiteHaar M k N L) :=
      integral_nonneg fun _ => sq_nonneg _
    have hexp : (fun gP => (f gP - c) ^ 2) =
        fun gP => ((f gP) ^ 2 + (-2 * c) * f gP) + c ^ 2 := by
      funext gP; ring
    have heval : (∫ gP, (f gP - c) ^ 2 ∂(pastSiteHaar M k N L)) =
        (∫ gP, (f gP) ^ 2 ∂(pastSiteHaar M k N L)) - c ^ 2 := by
      rw [hexp,
        integral_add
          (f := fun gP => (f gP) ^ 2 + (-2 * c) * f gP)
          (g := fun _ => c ^ 2)
          (hf2_int.add (hf_int.const_mul (-2 * c))) (integrable_const (c ^ 2)),
        integral_add
          (f := fun gP => (f gP) ^ 2)
          (g := fun gP => (-2 * c) * f gP)
          hf2_int (hf_int.const_mul (-2 * c)),
        integral_const_mul, integral_const]
      have h1 : (pastSiteHaar M k N L).real Set.univ = 1 := by simp [Measure.real]
      rw [h1, smul_eq_mul, one_mul]
      change (∫ gP, (f gP) ^ 2 ∂(pastSiteHaar M k N L)) + (-2 * c) * c + c ^ 2 = _
      ring
    rw [heval] at hnn
    unfold pastGaugeProject
    change c ^ 2 ≤ ∫ gP, (f gP) ^ 2 ∂(pastSiteHaar M k N L)
    linarith
  have hmono :
      wilsonExpectation N L β (fun U => (pastGaugeProject M k h U) ^ 2) ≤
        wilsonExpectation N L β (pastGaugeProject M k (fun W => (h W) ^ 2)) := by
    have hZ_pos : 0 < partitionFunction N L β := partitionFunction_pos N L β
    unfold wilsonExpectation
    refine div_le_div_of_nonneg_right ?_ (le_of_lt hZ_pos)
    refine integral_mono
      ((((continuous_pastGaugeProject M k hh).pow 2).mul
        (continuous_boltzmannWeight β)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _))
      (((continuous_pastGaugeProject M k (hh.pow 2)).mul
        (continuous_boltzmannWeight β)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _))
      fun U => mul_le_mul_of_nonneg_right (hpt U) (le_of_lt (boltzmannWeight_pos β U))
  exact le_trans hmono (le_of_eq (wilsonExpectation_pastGaugeProject M k β (hh.pow 2)))

private theorem foldedTransfer_congr_comp {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (M k : ℕ) (β : ℝ) (h : GaugeConfig N L → ℝ) {U₁ U₂ : GaugeConfig N L}
    (heq : ∀ e : Link4D L, ¬IsPastFoldedLink M k e → U₁ e = U₂ e) :
    foldedTransfer M k β h U₁ = foldedTransfer M k β h U₂ := by
  have hext : extractCompCfg (M := M) (k := k) U₁ = extractCompCfg (M := M) (k := k) U₂ := by
    funext ec; exact heq ec.1 ec.2
  unfold foldedTransfer
  rw [hext]

private theorem eq_zero_of_wilsonExpectation_sq_eq_zero {N : ℕ}
    {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] (β : ℝ)
    {ψ : GaugeConfig N L → ℝ} (hψ : Continuous ψ)
    (hzero : wilsonExpectation N L β (fun U => (ψ U) ^ 2) = 0) :
    ∀ U : GaugeConfig N L, ψ U = 0 := by
  intro U₀
  by_contra hne
  have hZ_ne : partitionFunction N L β ≠ 0 := ne_of_gt (partitionFunction_pos N L β)
  unfold wilsonExpectation at hzero
  have hint0 : (∫ U : GaugeConfig N L, (ψ U) ^ 2 * boltzmannWeight β U ∂(configHaar N L)) = 0 :=
    (div_eq_zero_iff.mp hzero).resolve_right hZ_ne
  let g : GaugeConfig N L → ℝ := fun U => (ψ U) ^ 2 * boltzmannWeight β U
  have hg_cont : Continuous g := (hψ.pow 2).mul (continuous_boltzmannWeight β)
  have hg_nn : 0 ≤ g := fun U => mul_nonneg (sq_nonneg _) (le_of_lt (boltzmannWeight_pos β U))
  have hg_ne : g U₀ ≠ 0 :=
    ne_of_gt (mul_pos (sq_pos_of_ne_zero hne) (boltzmannWeight_pos β U₀))
  have hpos : 0 < ∫ U : GaugeConfig N L, g U ∂(configHaar N L) :=
    hg_cont.integral_pos_of_hasCompactSupport_nonneg_nonzero
      (HasCompactSupport.of_compactSpace _) hg_nn hg_ne
  linarith

private theorem continuous_gaugeTransform_fixed {N : ℕ} {L : Fin 4 → ℕ}
    (g : Site4D L → SUN N) :
    Continuous (gaugeTransform g : GaugeConfig N L → GaugeConfig N L) :=
  continuous_pi fun ⟨y, μ⟩ =>
    (continuous_const.mul (continuous_apply (y, μ))).mul continuous_const

private theorem gaugeTransform_inv_cancel {N : ℕ} {L : Fin 4 → ℕ}
    (g : Site4D L → SUN N) (U : GaugeConfig N L) :
    gaugeTransform (fun x => (g x)⁻¹) (gaugeTransform g U) = U := by
  funext ⟨y, μ⟩
  dsimp only [gaugeTransform]
  group

/-- **Global 4D `SU(N)` Gauge-Invariance Preservation by `foldedTransfer`**:
Whenever `h` is continuous, supported on `IsPastFoldedLink M k` (`k < M`, `L 0 = 2 * M`), and
invariant under all 4D torus gauge transformations, `foldedTransfer M k β h` is likewise invariant
under all 4D torus gauge transformations at every coupling `β ∈ ℝ`. -/
theorem foldedTransfer_gaugeTransform {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    {M k : ℕ} (heven : L 0 = 2 * M) (hk : k < M) (β : ℝ)
    {h : GaugeConfig N L → ℝ} (hh : Continuous h)
    (hsupp : ∀ U₁ U₂ : GaugeConfig N L,
      (∀ e : Link4D L, IsPastFoldedLink M k e → U₁ e = U₂ e) → h U₁ = h U₂)
    (hgauge : ∀ (g : Site4D L → SUN N) (U : GaugeConfig N L), h (gaugeTransform g U) = h U)
    (g : Site4D L → SUN N) (U : GaugeConfig N L) :
    foldedTransfer M k β h (gaugeTransform g U) = foldedTransfer M k β h U := by
  let Th := foldedTransfer M k β h
  have hTh_cont : Continuous Th := continuous_foldedTransfer M k β hh
  let Thg : GaugeConfig N L → ℝ := fun W => Th (gaugeTransform g W)
  have hThg_cont : Continuous Thg := hTh_cont.comp (continuous_gaugeTransform_fixed g)
  let ψ : GaugeConfig N L → ℝ := fun W => Thg W - Th W
  have hψ_cont : Continuous ψ := hThg_cont.sub hTh_cont
  have hψ_comp : ∀ U₁ U₂ : GaugeConfig N L,
      (∀ e : Link4D L, ¬IsPastFoldedLink M k e → U₁ e = U₂ e) → ψ U₁ = ψ U₂ := by
    intro U₁ U₂ heq
    have heqg : ∀ e : Link4D L, ¬IsPastFoldedLink M k e →
        gaugeTransform g U₁ e = gaugeTransform g U₂ e := by
      intro ⟨y, μ⟩ he
      dsimp only [gaugeTransform]
      rw [heq (y, μ) he]
    dsimp only [ψ, Thg, Th]
    rw [foldedTransfer_congr_comp M k β h heqg, foldedTransfer_congr_comp M k β h heq]
  let ginv : Site4D L → SUN N := fun x => (g x)⁻¹
  let ψinv : GaugeConfig N L → ℝ := fun W => ψ (gaugeTransform ginv W)
  have hψinv_cont : Continuous ψinv := hψ_cont.comp (continuous_gaugeTransform_fixed ginv)
  have hψinv_comp : ∀ U₁ U₂ : GaugeConfig N L,
      (∀ e : Link4D L, ¬IsPastFoldedLink M k e → U₁ e = U₂ e) → ψinv U₁ = ψinv U₂ := by
    intro U₁ U₂ heq
    refine hψ_comp _ _ fun ⟨y, μ⟩ he => ?_
    dsimp only [gaugeTransform]
    rw [heq (y, μ) he]
  have h1 :
      wilsonExpectation N L β (fun W => Thg W * ψ W) =
        wilsonExpectation N L β (fun W => h W * ψ W) := by
    have hrew1 : (fun W : GaugeConfig N L => Thg W * ψ W) =
        fun W => (fun V => Th V * ψinv V) (gaugeTransform g W) := by
      funext W; dsimp only [Thg, ψinv]; rw [gaugeTransform_inv_cancel g W]
    have hrew2 : (fun W : GaugeConfig N L => (fun V => h V * ψinv V) (gaugeTransform g W)) =
        fun W => h W * ψ W := by
      funext W; dsimp only [ψinv]; rw [hgauge g W, gaugeTransform_inv_cancel g W]
    rw [hrew1, wilsonExpectation_of_gaugeInvariant β g (fun V => Th V * ψinv V),
      wilsonExpectation_foldedTransfer_mul heven hk β hh hψinv_cont hsupp hψinv_comp,
      ← wilsonExpectation_of_gaugeInvariant β g (fun V => h V * ψinv V), hrew2]
  have h2 :
      wilsonExpectation N L β (fun W => Th W * ψ W) =
        wilsonExpectation N L β (fun W => h W * ψ W) :=
    wilsonExpectation_foldedTransfer_mul heven hk β hh hψ_cont hsupp hψ_comp
  have hsq0 : wilsonExpectation N L β (fun W => (ψ W) ^ 2) = 0 := by
    have hsplit : (fun W : GaugeConfig N L => (ψ W) ^ 2) =
        fun W => Thg W * ψ W + (-1 : ℝ) * (Th W * ψ W) := by
      funext W; dsimp only [ψ]; ring
    rw [hsplit,
      wilsonExpectation_add β
        (f := fun W => Thg W * ψ W)
        (g := fun W => (-1 : ℝ) * (Th W * ψ W))
        (hThg_cont.mul hψ_cont) (continuous_const.mul (hTh_cont.mul hψ_cont)),
      wilsonExpectation_const_mul, h1, h2]
    ring
  have h0 := eq_zero_of_wilsonExpectation_sq_eq_zero β hψ_cont hsq0 U
  dsimp only [ψ, Thg, Th] at h0
  linarith

/-- **Direct Multiscale Slab Collapse of `blockFoldedTransfer` (`blockFoldedTransfer_eq_foldedTransfer_last`)**:
For every block thickness `1 ≤ ℓ` (`k + ℓ ≤ M`, `L 0 = 2 * M`) and every continuous observable `h`
supported on `IsPastFoldedLink M k`, the `ℓ`-fold iterated conditional transfer
`blockFoldedTransfer M k β ℓ h` collapses **identically** to the single direct slab conditional
expectation `foldedTransfer M (k + ℓ - 1) β h` across the interior buffer slab of thickness `ℓ - 1`. -/
theorem blockFoldedTransfer_eq_foldedTransfer_last {N : ℕ}
    {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] {M k ℓ : ℕ}
    (heven : L 0 = 2 * M) (hℓ : 1 ≤ ℓ) (hkM : k + ℓ ≤ M) (β : ℝ)
    {h : GaugeConfig N L → ℝ} (hh : Continuous h)
    (hsupp : ∀ U₁ U₂ : GaugeConfig N L,
      (∀ e : Link4D L, IsPastFoldedLink M k e → U₁ e = U₂ e) → h U₁ = h U₂) :
    blockFoldedTransfer M k β ℓ h = foldedTransfer M (k + ℓ - 1) β h := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hℓ
  rw [show k + (d + 1) - 1 = k + d by omega]
  induction d with
  | zero =>
    simp [blockFoldedTransfer]
  | succ r ih =>
    have hkr_lt : k + r < M := by omega
    have hkr1_lt : k + (r + 1) < M := by omega
    have hprev : blockFoldedTransfer M k β (r + 1) h = foldedTransfer M (k + r) β h :=
      ih (by omega) (by omega)
    change foldedTransfer M (k + (r + 1)) β (blockFoldedTransfer M k β (r + 1) h) =
      foldedTransfer M (k + (r + 1)) β h
    rw [hprev]
    let Tr := foldedTransfer M (k + r) β h
    have hTr_cont : Continuous Tr := continuous_foldedTransfer M (k + r) β hh
    have hTr_supp : ∀ U₁ U₂ : GaugeConfig N L,
        (∀ e : Link4D L, IsPastFoldedLink M (k + (r + 1)) e → U₁ e = U₂ e) →
          Tr U₁ = Tr U₂ := by
      intro U₁ U₂ heq
      rw [show k + (r + 1) = (k + r) + 1 by omega] at heq
      exact foldedTransfer_congr_succ heven hkr_lt β h heq
    have hh_supp_r : ∀ U₁ U₂ : GaugeConfig N L,
        (∀ e : Link4D L, IsPastFoldedLink M (k + r) e → U₁ e = U₂ e) → h U₁ = h U₂ :=
      fun U₁ U₂ heq => hsupp U₁ U₂ fun e he0 =>
        heq e (IsPastFoldedLink.mono (by omega : k ≤ k + r) he0)
    have hh_supp_r1 : ∀ U₁ U₂ : GaugeConfig N L,
        (∀ e : Link4D L, IsPastFoldedLink M (k + (r + 1)) e → U₁ e = U₂ e) → h U₁ = h U₂ :=
      fun U₁ U₂ heq => hsupp U₁ U₂ fun e he0 =>
        heq e (IsPastFoldedLink.mono (by omega : k ≤ k + (r + 1)) he0)
    let A := foldedTransfer M (k + (r + 1)) β Tr
    let B := foldedTransfer M (k + (r + 1)) β h
    have hA_cont : Continuous A := continuous_foldedTransfer M (k + (r + 1)) β hTr_cont
    have hB_cont : Continuous B := continuous_foldedTransfer M (k + (r + 1)) β hh
    let ψ : GaugeConfig N L → ℝ := fun U => A U - B U
    have hψ_cont : Continuous ψ := hA_cont.sub hB_cont
    have hψ_comp1 : ∀ U₁ U₂ : GaugeConfig N L,
        (∀ e : Link4D L, ¬IsPastFoldedLink M (k + (r + 1)) e → U₁ e = U₂ e) →
          ψ U₁ = ψ U₂ := by
      intro U₁ U₂ heq
      dsimp only [ψ, A, B]
      rw [foldedTransfer_congr_comp M (k + (r + 1)) β Tr heq,
        foldedTransfer_congr_comp M (k + (r + 1)) β h heq]
    have hψ_comp0 : ∀ U₁ U₂ : GaugeConfig N L,
        (∀ e : Link4D L, ¬IsPastFoldedLink M (k + r) e → U₁ e = U₂ e) → ψ U₁ = ψ U₂ :=
      fun U₁ U₂ heq => hψ_comp1 U₁ U₂ fun e he1 =>
        heq e fun he0 => he1 (IsPastFoldedLink.mono (by omega : k + r ≤ k + (r + 1)) he0)
    have hA_mul :
        wilsonExpectation N L β (fun U => A U * ψ U) =
          wilsonExpectation N L β (fun U => h U * ψ U) := by
      rw [wilsonExpectation_foldedTransfer_mul heven hkr1_lt β hTr_cont hψ_cont hTr_supp hψ_comp1,
        wilsonExpectation_foldedTransfer_mul heven hkr_lt β hh hψ_cont hh_supp_r hψ_comp0]
    have hB_mul :
        wilsonExpectation N L β (fun U => B U * ψ U) =
          wilsonExpectation N L β (fun U => h U * ψ U) :=
      wilsonExpectation_foldedTransfer_mul heven hkr1_lt β hh hψ_cont hh_supp_r1 hψ_comp1
    have hsq0 : wilsonExpectation N L β (fun U => (ψ U) ^ 2) = 0 := by
      have hsplit : (fun U : GaugeConfig N L => (ψ U) ^ 2) =
          fun U => A U * ψ U + (-1 : ℝ) * (B U * ψ U) := by
        funext U; dsimp only [ψ]; ring
      rw [hsplit,
        wilsonExpectation_add β
          (f := fun U => A U * ψ U)
          (g := fun U => (-1 : ℝ) * (B U * ψ U))
          (hA_cont.mul hψ_cont) (continuous_const.mul (hB_cont.mul hψ_cont)),
        wilsonExpectation_const_mul, hA_mul, hB_mul]
      ring
    funext U
    have h0 := eq_zero_of_wilsonExpectation_sq_eq_zero β hψ_cont hsq0 U
    dsimp only [ψ, A, B] at h0
    linarith

private theorem blockFoldedTransfer_add {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (M k : ℕ) (β : ℝ) (a b : ℕ) (h : GaugeConfig N L → ℝ) :
    blockFoldedTransfer M k β (a + b) h =
      blockFoldedTransfer M (k + a) β b (blockFoldedTransfer M k β a h) := by
  induction b with
  | zero => rfl
  | succ j ih =>
    change foldedTransfer M (k + (a + j)) β (blockFoldedTransfer M k β (a + j) h) =
      foldedTransfer M ((k + a) + j) β
        (blockFoldedTransfer M (k + a) β j (blockFoldedTransfer M k β a h))
    rw [ih, Nat.add_assoc]

/-- **Exact Two-Step Invariance of `blockFoldedTransfer` Under Folded-Past Gauge Projection**:
For every block thickness `2 ≤ ℓ` (`k + ℓ ≤ M`, `L 0 = 2 * M`), coupling `β ∈ ℝ` (arbitrary weak
or strong coupling!), and continuous observable `h` supported on `IsPastFoldedLink M k`,
`blockFoldedTransfer M k β ℓ (pastGaugeProject M k h) = blockFoldedTransfer M k β ℓ h`. -/
theorem blockFoldedTransfer_pastGaugeProject_eq {N : ℕ}
    {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] {M k ℓ : ℕ}
    (heven : L 0 = 2 * M) (hℓ : 2 ≤ ℓ) (hkM : k + ℓ ≤ M) (β : ℝ)
    {h : GaugeConfig N L → ℝ} (hh : Continuous h)
    (hsupp : ∀ U₁ U₂ : GaugeConfig N L,
      (∀ e : Link4D L, IsPastFoldedLink M k e → U₁ e = U₂ e) → h U₁ = h U₂) :
    blockFoldedTransfer M k β ℓ (pastGaugeProject M k h) =
      blockFoldedTransfer M k β ℓ h := by
  have hk_lt : k < M := by omega
  have hk1_lt : k + 1 < M := by omega
  have h2_eq :
      blockFoldedTransfer M k β 2 (pastGaugeProject M k h) =
        blockFoldedTransfer M k β 2 h := by
    let hP := pastGaugeProject M k h
    have hhP_cont : Continuous hP := continuous_pastGaugeProject M k hh
    have hhP_supp : ∀ U₁ U₂ : GaugeConfig N L,
        (∀ e : Link4D L, IsPastFoldedLink M k e → U₁ e = U₂ e) → hP U₁ = hP U₂ :=
      fun _ _ heq => pastGaugeProject_congr_past M k hsupp heq
    let T2P := blockFoldedTransfer M k β 2 hP
    let T2 := blockFoldedTransfer M k β 2 h
    have hT2P_cont : Continuous T2P :=
      continuous_foldedTransfer M (k + 1) β (continuous_foldedTransfer M k β hhP_cont)
    have hT2_cont : Continuous T2 :=
      continuous_foldedTransfer M (k + 1) β (continuous_foldedTransfer M k β hh)
    let ψ : GaugeConfig N L → ℝ := fun U => T2P U - T2 U
    have hψ_cont : Continuous ψ := hT2P_cont.sub hT2_cont
    have hψ_comp1 : ∀ U₁ U₂ : GaugeConfig N L,
        (∀ e : Link4D L, ¬IsPastFoldedLink M (k + 1) e → U₁ e = U₂ e) → ψ U₁ = ψ U₂ := by
      intro U₁ U₂ heq
      dsimp only [ψ, T2P, T2, blockFoldedTransfer]
      rw [foldedTransfer_congr_comp M (k + 1) β _ heq,
        foldedTransfer_congr_comp M (k + 1) β _ heq]
    have hψ_comp0 : ∀ U₁ U₂ : GaugeConfig N L,
        (∀ e : Link4D L, ¬IsPastFoldedLink M k e → U₁ e = U₂ e) → ψ U₁ = ψ U₂ :=
      fun U₁ U₂ heq => hψ_comp1 U₁ U₂ fun e he1 =>
        heq e fun he0 => he1 (IsPastFoldedLink.mono (Nat.le_succ k) he0)
    have hT2P_mul :
        wilsonExpectation N L β (fun U => T2P U * ψ U) =
          wilsonExpectation N L β (fun U => hP U * ψ U) := by
      change wilsonExpectation N L β
          (fun U => foldedTransfer M (k + 1) β (foldedTransfer M k β hP) U * ψ U) = _
      rw [wilsonExpectation_foldedTransfer_mul heven hk1_lt β
          (continuous_foldedTransfer M k β hhP_cont) hψ_cont
          (fun _ _ heq => foldedTransfer_congr_succ heven hk_lt β hP heq) hψ_comp1,
        wilsonExpectation_foldedTransfer_mul heven hk_lt β hhP_cont hψ_cont hhP_supp hψ_comp0]
    have hT2_mul :
        wilsonExpectation N L β (fun U => T2 U * ψ U) =
          wilsonExpectation N L β (fun U => h U * ψ U) := by
      change wilsonExpectation N L β
          (fun U => foldedTransfer M (k + 1) β (foldedTransfer M k β h) U * ψ U) = _
      rw [wilsonExpectation_foldedTransfer_mul heven hk1_lt β
          (continuous_foldedTransfer M k β hh) hψ_cont
          (fun _ _ heq => foldedTransfer_congr_succ heven hk_lt β h heq) hψ_comp1,
        wilsonExpectation_foldedTransfer_mul heven hk_lt β hh hψ_cont hsupp hψ_comp0]
    have hψ_gauge : ∀ (gP : PastSiteSub M k L → SUN N) (U : GaugeConfig N L),
        ψ (gaugeTransform (extendPastSiteGauge gP) U) = ψ U := by
      intro gP U
      refine hψ_comp1 _ _ fun e he => ?_
      rcases endpoints_not_isPastFoldedSite_of_not_isPastFoldedLink_succ
        heven (by omega : k + 1 ≤ M) he with ⟨hy, hs⟩
      rcases e with ⟨y, μ⟩
      dsimp only [gaugeTransform, extendPastSiteGauge]
      simp [hy, hs]
    have hhP_ψ_eq :
        wilsonExpectation N L β (fun U => hP U * ψ U) =
          wilsonExpectation N L β (fun U => h U * ψ U) := by
      have habsorb :
          (fun U : GaugeConfig N L => hP U * ψ U) =
            pastGaugeProject M k (fun W => h W * ψ W) := by
        funext U
        dsimp only [hP, pastGaugeProject]
        rw [mul_comm _ (ψ U), ← integral_const_mul]
        refine integral_congr_ae (Filter.Eventually.of_forall fun gP => ?_)
        dsimp only
        rw [hψ_gauge gP U, mul_comm]
      rw [habsorb]
      exact wilsonExpectation_pastGaugeProject M k β (hh.mul hψ_cont)
    have hsq_zero : wilsonExpectation N L β (fun U => (ψ U) ^ 2) = 0 := by
      have hsplit : (fun U : GaugeConfig N L => (ψ U) ^ 2) =
          fun U => T2P U * ψ U + (-1 : ℝ) * (T2 U * ψ U) := by
        funext U; dsimp only [ψ]; ring
      rw [hsplit,
        wilsonExpectation_add β
          (f := fun U => T2P U * ψ U)
          (g := fun U => (-1 : ℝ) * (T2 U * ψ U))
          (hT2P_cont.mul hψ_cont) (continuous_const.mul (hT2_cont.mul hψ_cont)),
        wilsonExpectation_const_mul, hT2P_mul, hT2_mul, hhP_ψ_eq]
      ring
    funext U
    have h0 := eq_zero_of_wilsonExpectation_sq_eq_zero β hψ_cont hsq_zero U
    dsimp only [ψ] at h0
    linarith
  have hℓ_split : ℓ = 2 + (ℓ - 2) := by omega
  rw [hℓ_split, blockFoldedTransfer_add, blockFoldedTransfer_add, h2_eq]

/-- **Elitzur Pure-Gauge Zero-Mode Annihilation by `blockFoldedTransfer` (`ℓ ≥ 2`, All `β ∈ ℝ`)**:
For every block thickness `2 ≤ ℓ` (`k + ℓ ≤ M`, `L 0 = 2 * M`) and **every** inverse coupling
`β ∈ ℝ` (including arbitrarily large weak coupling `β → ∞` and arbitrary spatial volume), the
pure-gauge fluctuation component `h - pastGaugeProject M k h` is **identically annihilated**
(`= 0`, exact contraction eigenvalue `q_gauge = 0`) by `blockFoldedTransfer M k β ℓ`. -/
theorem blockFoldedTransfer_sub_pastGaugeProject_eq_zero {N : ℕ}
    {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] {M k ℓ : ℕ}
    (heven : L 0 = 2 * M) (hℓ : 2 ≤ ℓ) (hkM : k + ℓ ≤ M) (β : ℝ)
    {h : GaugeConfig N L → ℝ} (hh : Continuous h)
    (hsupp : ∀ U₁ U₂ : GaugeConfig N L,
      (∀ e : Link4D L, IsPastFoldedLink M k e → U₁ e = U₂ e) → h U₁ = h U₂)
    (U : GaugeConfig N L) :
    blockFoldedTransfer M k β ℓ (fun W => h W - pastGaugeProject M k h W) U = 0 := by
  let hP := pastGaugeProject M k h
  have hhP_cont : Continuous hP := continuous_pastGaugeProject M k hh
  have hhP_supp : ∀ U₁ U₂ : GaugeConfig N L,
      (∀ e : Link4D L, IsPastFoldedLink M k e → U₁ e = U₂ e) → hP U₁ = hP U₂ :=
    fun _ _ heq => pastGaugeProject_congr_past M k hsupp heq
  have hidem : pastGaugeProject M k (fun W => h W - hP W) = fun _ => 0 := by
    funext W
    have hP_inv : ∀ gP : PastSiteSub M k L → SUN N,
        hP (gaugeTransform (extendPastSiteGauge gP) W) = hP W :=
      fun gP => pastGaugeProject_gaugeTransform heven (by omega : k ≤ M) hsupp
        (extendPastSiteGauge gP) W
    unfold pastGaugeProject
    have hpt : (fun gP : PastSiteSub M k L → SUN N =>
        h (gaugeTransform (extendPastSiteGauge gP) W) -
          hP (gaugeTransform (extendPastSiteGauge gP) W)) =
        fun gP => h (gaugeTransform (extendPastSiteGauge gP) W) - hP W := by
      funext gP; rw [hP_inv gP]
    rw [hpt]
    have hf_cont : Continuous (fun gP : PastSiteSub M k L → SUN N =>
        h (gaugeTransform (extendPastSiteGauge gP) W)) :=
      hh.comp (continuous_pastGaugeTransform_right M k W)
    change (∫ gP, (h (gaugeTransform (extendPastSiteGauge gP) W) - hP W) ∂(pastSiteHaar M k N L)) = 0
    rw [integral_sub
        (hf_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
        (integrable_const (hP W)),
      integral_const]
    have h1 : (pastSiteHaar M k N L).real Set.univ = 1 := by simp [Measure.real]
    rw [h1, smul_eq_mul, one_mul]
    dsimp only [hP, pastGaugeProject, pastSiteHaar]
    ring
  have hdiff_supp : ∀ U₁ U₂ : GaugeConfig N L,
      (∀ e : Link4D L, IsPastFoldedLink M k e → U₁ e = U₂ e) →
        (h U₁ - hP U₁) = (h U₂ - hP U₂) := by
    intro U₁ U₂ heq; rw [hsupp U₁ U₂ heq, hhP_supp U₁ U₂ heq]
  change blockFoldedTransfer M k β ℓ (fun W => h W - hP W) U = 0
  rw [← blockFoldedTransfer_pastGaugeProject_eq (h := fun W => h W - hP W)
      heven hℓ hkM β (hh.sub hhP_cont) hdiff_supp,
    hidem]
  have hzero_blk : ∀ (j m : ℕ),
      blockFoldedTransfer (N := N) (L := L) M m β j (fun _ => (0 : ℝ)) = fun _ => 0 := by
    intro j
    induction j with
    | zero => intro _; rfl
    | succ r ih =>
      intro m
      change foldedTransfer M (m + r) β (blockFoldedTransfer M m β r (fun _ => 0)) = fun _ => 0
      rw [ih m]
      funext V
      unfold foldedTransfer
      simp
  exact congrFun (hzero_blk ℓ k) U

/-- **Gauge-Invariant Thickness-`ℓ` Block Conditional-Transfer `L²`-Variance Contraction**:
Restricts `HasBlockTransferContraction` solely to globally `SU(N)` gauge-invariant continuous
mean-zero observables `h` (`∀ g U, h (gaugeTransform g U) = h U`), excluding pure-gauge flat-valley
degrees of freedom. -/
def HasGaugeInvariantBlockTransferContraction (N : ℕ) (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)]
    (M ℓ : ℕ) (β q : ℝ) : Prop :=
  ∀ (s : ℕ), (s + 1) * ℓ ≤ M →
    ∀ (h : GaugeConfig N L → ℝ), Continuous h →
      (∀ (g : Site4D L → SUN N) (U : GaugeConfig N L), h (gaugeTransform g U) = h U) →
      (∀ U₁ U₂ : GaugeConfig N L,
        (∀ e : Link4D L, IsPastFoldedLink M (s * ℓ) e → U₁ e = U₂ e) → h U₁ = h U₂) →
      wilsonExpectation N L β h = 0 →
      wilsonExpectation N L β (fun U => (blockFoldedTransfer M (s * ℓ) β ℓ h U) ^ 2) ≤
        q ^ 2 * wilsonExpectation N L β (fun U => (h U) ^ 2)

/-- Concrete finite-torus 4D `SU(N)` satisfiability witness for
`HasGaugeInvariantBlockTransferContraction` at every block thickness `ℓ : ℕ` and `β ≥ 0`. -/
theorem hasGaugeInvariantBlockTransferContraction_of_doeblin {N : ℕ} (hN : 1 ≤ N)
    {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] {M : ℕ} (heven : L 0 = 2 * M)
    (ℓ : ℕ) {β : ℝ} (hβ : 0 ≤ β) :
    HasGaugeInvariantBlockTransferContraction N L M ℓ β
      (Real.sqrt (1 - Real.exp (-12 * β * ((L 1 * L 2 * L 3 : ℕ) : ℝ))) ^ ℓ) :=
  fun s hs h hh _ hsupp hmean =>
    hasBlockTransferContraction_of_doeblin hN heven ℓ hβ s hs h hh hsupp hmean

/-- **Exact Elitzur Equivalence Between All-Observable and Gauge-Invariant Block-Transfer Contraction (`ℓ ≥ 2`)**:
On any even-time 4D `SU(N)` periodic torus `L 0 = 2 * M`, for every block thickness `2 ≤ ℓ`,
inverse coupling `β ∈ ℝ` (weak or strong!), and contraction factor `q : ℝ`,
`HasBlockTransferContraction N L M ℓ β q` holds across **all** continuous observables `h` **if and
only if** `HasGaugeInvariantBlockTransferContraction N L M ℓ β q` holds across globally `SU(N)`
gauge-invariant observables. -/
theorem hasBlockTransferContraction_iff_gaugeInvariant {N : ℕ}
    {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] {M ℓ : ℕ}
    (heven : L 0 = 2 * M) (hℓ : 2 ≤ ℓ) (β q : ℝ) :
    HasBlockTransferContraction N L M ℓ β q ↔
      HasGaugeInvariantBlockTransferContraction N L M ℓ β q := by
  constructor
  · intro hblk s hs h hh _ hsupp hmean
    exact hblk s hs h hh hsupp hmean
  · intro hgi s hs h hh hsupp hmean
    have hk_add : s * ℓ + ℓ ≤ M := by
      have : s * ℓ + ℓ = (s + 1) * ℓ := by ring
      omega
    have hkM : s * ℓ ≤ M := by omega
    let hP := pastGaugeProject M (s * ℓ) h
    have hhP_cont : Continuous hP := continuous_pastGaugeProject M (s * ℓ) hh
    have hhP_gauge : ∀ (g : Site4D L → SUN N) (U : GaugeConfig N L),
        hP (gaugeTransform g U) = hP U :=
      fun g U => pastGaugeProject_gaugeTransform heven hkM hsupp g U
    have hhP_supp : ∀ U₁ U₂ : GaugeConfig N L,
        (∀ e : Link4D L, IsPastFoldedLink M (s * ℓ) e → U₁ e = U₂ e) → hP U₁ = hP U₂ :=
      fun _ _ heq => pastGaugeProject_congr_past M (s * ℓ) hsupp heq
    have hhP_mean : wilsonExpectation N L β hP = 0 := by
      rw [wilsonExpectation_pastGaugeProject M (s * ℓ) β hh, hmean]
    have hblk_eq :
        blockFoldedTransfer M (s * ℓ) β ℓ hP = blockFoldedTransfer M (s * ℓ) β ℓ h :=
      blockFoldedTransfer_pastGaugeProject_eq heven hℓ hk_add β hh hsupp
    calc
      wilsonExpectation N L β (fun U => (blockFoldedTransfer M (s * ℓ) β ℓ h U) ^ 2)
          = wilsonExpectation N L β (fun U => (blockFoldedTransfer M (s * ℓ) β ℓ hP U) ^ 2) := by
            rw [hblk_eq]
      _ ≤ q ^ 2 * wilsonExpectation N L β (fun U => (hP U) ^ 2) :=
            hgi s hs hP hhP_cont hhP_gauge hhP_supp hhP_mean
      _ ≤ q ^ 2 * wilsonExpectation N L β (fun U => (h U) ^ 2) :=
            mul_le_mul_of_nonneg_left
              (wilsonExpectation_pastGaugeProject_sq_le M (s * ℓ) β hh)
              (sq_nonneg q)

/-- **Two-Region Gauge-Invariant Buffer-Slab `L²` Covariance Decay Across Thickness `ℓ - 1`**:
Across every folded block `[s * ℓ, s * ℓ + ℓ - 1]` (`(s + 1) * ℓ ≤ M`), every pair of continuous
**globally `SU(N)` gauge-invariant** observables `(h, g)`—with `h` mean-zero on
`IsPastFoldedLink M (s * ℓ)` and `g` supported on `¬IsPastFoldedLink M (s * ℓ + ℓ - 1)` across the
interior buffer slab of thickness `ℓ - 1`—obeys
`⟨h * g⟩_β² ≤ q² * ⟨h²⟩_β * ⟨g²⟩_β`. -/
def HasGaugeInvariantSlabCovarianceDecay (N : ℕ) (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)]
    (M ℓ : ℕ) (β q : ℝ) : Prop :=
  ∀ (s : ℕ), (s + 1) * ℓ ≤ M →
    ∀ (h g : GaugeConfig N L → ℝ), Continuous h → Continuous g →
      (∀ (γ : Site4D L → SUN N) (U : GaugeConfig N L), h (gaugeTransform γ U) = h U) →
      (∀ (γ : Site4D L → SUN N) (U : GaugeConfig N L), g (gaugeTransform γ U) = g U) →
      (∀ U₁ U₂ : GaugeConfig N L,
        (∀ e : Link4D L, IsPastFoldedLink M (s * ℓ) e → U₁ e = U₂ e) → h U₁ = h U₂) →
      (∀ U₁ U₂ : GaugeConfig N L,
        (∀ e : Link4D L, ¬IsPastFoldedLink M (s * ℓ + ℓ - 1) e → U₁ e = U₂ e) → g U₁ = g U₂) →
      wilsonExpectation N L β h = 0 →
      (wilsonExpectation N L β (fun U => h U * g U)) ^ 2 ≤
        q ^ 2 * wilsonExpectation N L β (fun U => (h U) ^ 2) *
          wilsonExpectation N L β (fun U => (g U) ^ 2)

/-- **Exact Multiscale Equivalence Between All-Observable Block-Transfer Contraction and Two-Region
Gauge-Invariant Slab Covariance Decay (`ℓ ≥ 2`)**:
Combines `blockFoldedTransfer_eq_foldedTransfer_last`, `foldedTransfer_gaugeTransform`, and
`hasBlockTransferContraction_iff_gaugeInvariant`: for `2 ≤ ℓ` on `L 0 = 2 * M`, single-slice
iteration and pure-gauge flat directions are both eliminated simultaneously, reducing
`HasBlockTransferContraction N L M ℓ β q` **if and only if** to two-region `L²` mixing of globally
`SU(N)` gauge-invariant observables separated across a buffer slab of thickness `ℓ - 1`. -/
theorem hasBlockTransferContraction_iff_gaugeInvariantSlabCovariance {N : ℕ}
    {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] {M ℓ : ℕ}
    (heven : L 0 = 2 * M) (hℓ : 2 ≤ ℓ) (β q : ℝ) :
    HasBlockTransferContraction N L M ℓ β q ↔
      HasGaugeInvariantSlabCovarianceDecay N L M ℓ β q := by
  rw [hasBlockTransferContraction_iff_gaugeInvariant heven hℓ β q]
  constructor
  · intro hgi s hs h g hh hg hhg hgg hsupp_h hsupp_g hmean
    have hk_add : s * ℓ + ℓ ≤ M := by
      have : s * ℓ + ℓ = (s + 1) * ℓ := by ring
      omega
    have hm_lt : s * ℓ + ℓ - 1 < M := by omega
    have hh_supp_m : ∀ U₁ U₂ : GaugeConfig N L,
        (∀ e : Link4D L, IsPastFoldedLink M (s * ℓ + ℓ - 1) e → U₁ e = U₂ e) → h U₁ = h U₂ :=
      fun U₁ U₂ heq => hsupp_h U₁ U₂ fun e he0 =>
        heq e (IsPastFoldedLink.mono (by omega : s * ℓ ≤ s * ℓ + ℓ - 1) he0)
    have hcollapse := blockFoldedTransfer_eq_foldedTransfer_last
      heven (by omega : 1 ≤ ℓ) hk_add β hh hsupp_h
    have hcov :
        wilsonExpectation N L β (fun U => h U * g U) =
          wilsonExpectation N L β
            (fun U => blockFoldedTransfer M (s * ℓ) β ℓ h U * g U) := by
      rw [hcollapse]
      exact (wilsonExpectation_foldedTransfer_mul heven hm_lt β hh hg hh_supp_m hsupp_g).symm
    have hblk_cont : Continuous (blockFoldedTransfer M (s * ℓ) β ℓ h) := by
      rw [hcollapse]
      exact continuous_foldedTransfer M (s * ℓ + ℓ - 1) β hh
    have hcs := wilsonExpectation_mul_sq_le β hblk_cont hg
    have hvar_g_nn : 0 ≤ wilsonExpectation N L β (fun U => (g U) ^ 2) := by
      unfold wilsonExpectation
      exact div_nonneg
        (integral_nonneg fun U =>
          mul_nonneg (sq_nonneg _) (le_of_lt (boltzmannWeight_pos β U)))
        (le_of_lt (partitionFunction_pos N L β))
    calc
      (wilsonExpectation N L β (fun U => h U * g U)) ^ 2
          = (wilsonExpectation N L β
              (fun U => blockFoldedTransfer M (s * ℓ) β ℓ h U * g U)) ^ 2 := by rw [hcov]
      _ ≤ wilsonExpectation N L β
            (fun U => (blockFoldedTransfer M (s * ℓ) β ℓ h U) ^ 2) *
          wilsonExpectation N L β (fun U => (g U) ^ 2) := hcs
      _ ≤ (q ^ 2 * wilsonExpectation N L β (fun U => (h U) ^ 2)) *
          wilsonExpectation N L β (fun U => (g U) ^ 2) :=
            mul_le_mul_of_nonneg_right
              (hgi s hs h hh hhg hsupp_h hmean) hvar_g_nn
      _ = q ^ 2 * wilsonExpectation N L β (fun U => (h U) ^ 2) *
          wilsonExpectation N L β (fun U => (g U) ^ 2) := by ring
  · intro hslab s hs h hh hhg hsupp_h hmean
    have hk_add : s * ℓ + ℓ ≤ M := by
      have : s * ℓ + ℓ = (s + 1) * ℓ := by ring
      omega
    set m : ℕ := s * ℓ + ℓ - 1
    have hm_lt : m < M := by dsimp [m]; omega
    have hh_supp_m : ∀ U₁ U₂ : GaugeConfig N L,
        (∀ e : Link4D L, IsPastFoldedLink M m e → U₁ e = U₂ e) → h U₁ = h U₂ :=
      fun U₁ U₂ heq => hsupp_h U₁ U₂ fun e he0 =>
        heq e (IsPastFoldedLink.mono (by dsimp [m]; omega : s * ℓ ≤ m) he0)
    have hcollapse : blockFoldedTransfer M (s * ℓ) β ℓ h = foldedTransfer M m β h :=
      blockFoldedTransfer_eq_foldedTransfer_last heven (by omega : 1 ≤ ℓ) hk_add β hh hsupp_h
    rw [hcollapse]
    let g := foldedTransfer M m β h
    have hg_cont : Continuous g := continuous_foldedTransfer M m β hh
    have hg_gauge : ∀ (γ : Site4D L → SUN N) (U : GaugeConfig N L),
        g (gaugeTransform γ U) = g U :=
      fun γ U => foldedTransfer_gaugeTransform heven hm_lt β hh hh_supp_m hhg γ U
    have hg_comp : ∀ U₁ U₂ : GaugeConfig N L,
        (∀ e : Link4D L, ¬IsPastFoldedLink M m e → U₁ e = U₂ e) → g U₁ = g U₂ :=
      fun _ _ heq => foldedTransfer_congr_comp M m β h heq
    have hself :
        wilsonExpectation N L β (fun U => h U * g U) =
          wilsonExpectation N L β (fun U => (g U) ^ 2) := by
      have ht := wilsonExpectation_foldedTransfer_mul heven hm_lt β hh hg_cont hh_supp_m hg_comp
      simpa only [g, sq] using ht.symm
    have hbound := hslab s hs h g hh hg_cont hhg hg_gauge hsupp_h hg_comp hmean
    rw [hself] at hbound
    set Vg : ℝ := wilsonExpectation N L β (fun U => (g U) ^ 2)
    have hVg_nn : 0 ≤ Vg := by
      dsimp only [Vg]
      unfold wilsonExpectation
      exact div_nonneg
        (integral_nonneg fun U =>
          mul_nonneg (sq_nonneg _) (le_of_lt (boltzmannWeight_pos β U)))
        (le_of_lt (partitionFunction_pos N L β))
    have hVh_nn : 0 ≤ wilsonExpectation N L β (fun U => (h U) ^ 2) := by
      unfold wilsonExpectation
      exact div_nonneg
        (integral_nonneg fun U =>
          mul_nonneg (sq_nonneg _) (le_of_lt (boltzmannWeight_pos β U)))
        (le_of_lt (partitionFunction_pos N L β))
    by_cases hVg0 : Vg = 0
    · change Vg ≤ _
      rw [hVg0]
      exact mul_nonneg (sq_nonneg q) hVh_nn
    · have hVg_pos : 0 < Vg := lt_of_le_of_ne hVg_nn (Ne.symm hVg0)
      change Vg ^ 2 ≤ (q ^ 2 * wilsonExpectation N L β (fun U => (h U) ^ 2)) * Vg at hbound
      rw [sq] at hbound
      exact le_of_mul_le_mul_right hbound hVg_pos

/-- Concrete finite-torus 4D `SU(N)` satisfiability witness for
`HasGaugeInvariantSlabCovarianceDecay` at every block thickness `2 ≤ ℓ` and `β ≥ 0`. -/
theorem hasGaugeInvariantSlabCovarianceDecay_of_doeblin {N : ℕ} (hN : 1 ≤ N)
    {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] {M ℓ : ℕ} (heven : L 0 = 2 * M)
    (hℓ : 2 ≤ ℓ) {β : ℝ} (hβ : 0 ≤ β) :
    HasGaugeInvariantSlabCovarianceDecay N L M ℓ β
      (Real.sqrt (1 - Real.exp (-12 * β * ((L 1 * L 2 * L 3 : ℕ) : ℝ))) ^ ℓ) :=
  (hasBlockTransferContraction_iff_gaugeInvariantSlabCovariance heven hℓ β _).mp
    (hasBlockTransferContraction_of_doeblin hN heven ℓ hβ)

/-- Gibbs variance `Var_{N, L, β}(f) = ⟨(f - ⟨f⟩_β)²⟩_β` under the 4D `SU(N)` Wilson measure. -/
noncomputable def wilsonVariance (N : ℕ) (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)]
    (β : ℝ) (f : GaugeConfig N L → ℝ) : ℝ :=
  wilsonExpectation N L β (fun U => (f U - wilsonExpectation N L β f) ^ 2)

/-- Gibbs covariance `Cov_{N, L, β}(h, g) = ⟨(h - ⟨h⟩_β)(g - ⟨g⟩_β)⟩_β` under the 4D `SU(N)` Wilson measure. -/
noncomputable def wilsonCovariance (N : ℕ) (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)]
    (β : ℝ) (h g : GaugeConfig N L → ℝ) : ℝ :=
  wilsonExpectation N L β
    (fun U => (h U - wilsonExpectation N L β h) * (g U - wilsonExpectation N L β g))

/-- **Centered Two-Region Gauge-Invariant Buffer-Slab Covariance–Variance Decay Across Thickness `ℓ - 1`**:
Across every folded block `[s * ℓ, s * ℓ + ℓ - 1]` (`(s + 1) * ℓ ≤ M`), every pair of continuous
**globally `SU(N)` gauge-invariant** observables `(h, g)`—with `h` supported on
`IsPastFoldedLink M (s * ℓ)` and `g` supported on `¬IsPastFoldedLink M (s * ℓ + ℓ - 1)` across the
interior buffer slab of thickness `ℓ - 1`, **with no mean-zero restriction on `h` or `g`**—obeys
`Cov_β(h, g)² ≤ q² * Var_β(h) * Var_β(g)`. -/
def HasCenteredGaugeInvariantSlabCovarianceDecay (N : ℕ) (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)]
    (M ℓ : ℕ) (β q : ℝ) : Prop :=
  ∀ (s : ℕ), (s + 1) * ℓ ≤ M →
    ∀ (h g : GaugeConfig N L → ℝ), Continuous h → Continuous g →
      (∀ (γ : Site4D L → SUN N) (U : GaugeConfig N L), h (gaugeTransform γ U) = h U) →
      (∀ (γ : Site4D L → SUN N) (U : GaugeConfig N L), g (gaugeTransform γ U) = g U) →
      (∀ U₁ U₂ : GaugeConfig N L,
        (∀ e : Link4D L, IsPastFoldedLink M (s * ℓ) e → U₁ e = U₂ e) → h U₁ = h U₂) →
      (∀ U₁ U₂ : GaugeConfig N L,
        (∀ e : Link4D L, ¬IsPastFoldedLink M (s * ℓ + ℓ - 1) e → U₁ e = U₂ e) → g U₁ = g U₂) →
      (wilsonCovariance N L β h g) ^ 2 ≤
        q ^ 2 * wilsonVariance N L β h * wilsonVariance N L β g

/-- **Exact Equivalence Between All-Observable Block-Transfer Contraction and Centered Two-Region
Gauge-Invariant Slab Covariance–Variance Decay (`ℓ ≥ 2`)**: -/
theorem hasBlockTransferContraction_iff_centeredGaugeInvariantSlabCovariance {N : ℕ}
    {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] {M ℓ : ℕ}
    (heven : L 0 = 2 * M) (hℓ : 2 ≤ ℓ) (β q : ℝ) :
    HasBlockTransferContraction N L M ℓ β q ↔
      HasCenteredGaugeInvariantSlabCovarianceDecay N L M ℓ β q := by
  rw [hasBlockTransferContraction_iff_gaugeInvariantSlabCovariance heven hℓ β q]
  constructor
  · intro hslab s hs h g hh hg hhg hgg hsupp_h hsupp_g
    set μh : ℝ := wilsonExpectation N L β h
    set μg : ℝ := wilsonExpectation N L β g
    let h₀ : GaugeConfig N L → ℝ := fun U => h U - μh
    let g₀ : GaugeConfig N L → ℝ := fun U => g U - μg
    have hh₀_cont : Continuous h₀ := hh.sub continuous_const
    have hg₀_cont : Continuous g₀ := hg.sub continuous_const
    have hh₀_gauge : ∀ (γ : Site4D L → SUN N) (U : GaugeConfig N L),
        h₀ (gaugeTransform γ U) = h₀ U := fun γ U => by dsimp [h₀]; rw [hhg γ U]
    have hg₀_gauge : ∀ (γ : Site4D L → SUN N) (U : GaugeConfig N L),
        g₀ (gaugeTransform γ U) = g₀ U := fun γ U => by dsimp [g₀]; rw [hgg γ U]
    have hh₀_supp : ∀ U₁ U₂ : GaugeConfig N L,
        (∀ e : Link4D L, IsPastFoldedLink M (s * ℓ) e → U₁ e = U₂ e) → h₀ U₁ = h₀ U₂ :=
      fun U₁ U₂ heq => by dsimp [h₀]; rw [hsupp_h U₁ U₂ heq]
    have hg₀_supp : ∀ U₁ U₂ : GaugeConfig N L,
        (∀ e : Link4D L, ¬IsPastFoldedLink M (s * ℓ + ℓ - 1) e → U₁ e = U₂ e) → g₀ U₁ = g₀ U₂ :=
      fun U₁ U₂ heq => by dsimp [g₀]; rw [hsupp_g U₁ U₂ heq]
    have hh₀_mean : wilsonExpectation N L β h₀ = 0 := by
      have hrew : h₀ = fun U => h U + (-μh) := by funext U; dsimp [h₀]; ring
      rw [hrew, wilsonExpectation_add β (f := h) (g := fun _ => -μh) hh continuous_const,
        wilsonExpectation_const]
      dsimp [μh]; ring
    exact hslab s hs h₀ g₀ hh₀_cont hg₀_cont hh₀_gauge hg₀_gauge hh₀_supp hg₀_supp hh₀_mean
  · intro hcent s hs h g hh hg hhg hgg hsupp_h hsupp_g hmean
    have hcov_eq : wilsonCovariance N L β h g = wilsonExpectation N L β (fun U => h U * g U) := by
      unfold wilsonCovariance
      rw [hmean]
      set μg : ℝ := wilsonExpectation N L β g
      have hrew : (fun U : GaugeConfig N L => (h U - 0) * (g U - μg)) =
          fun U => h U * g U + (-μg) * h U := by funext U; ring
      rw [hrew,
        wilsonExpectation_add β (f := fun U => h U * g U) (g := fun U => (-μg) * h U)
          (hh.mul hg) (continuous_const.mul hh),
        wilsonExpectation_const_mul, hmean, mul_zero, add_zero]
    have hvar_h_eq : wilsonVariance N L β h = wilsonExpectation N L β (fun U => (h U) ^ 2) := by
      unfold wilsonVariance
      rw [hmean]
      simp only [sub_zero]
    have hvar_g_le : wilsonVariance N L β g ≤ wilsonExpectation N L β (fun U => (g U) ^ 2) := by
      unfold wilsonVariance
      set μg : ℝ := wilsonExpectation N L β g
      have hrew : (fun U : GaugeConfig N L => (g U - μg) ^ 2) =
          fun U => ((g U) ^ 2 + (-2 * μg) * g U) + μg ^ 2 := by funext U; ring
      rw [hrew,
        wilsonExpectation_add β
          (f := fun U => (g U) ^ 2 + (-2 * μg) * g U)
          (g := fun _ => μg ^ 2)
          ((hg.pow 2).add (continuous_const.mul hg)) continuous_const,
        wilsonExpectation_add β
          (f := fun U => (g U) ^ 2)
          (g := fun U => (-2 * μg) * g U)
          (hg.pow 2) (continuous_const.mul hg),
        wilsonExpectation_const_mul, wilsonExpectation_const]
      change wilsonExpectation N L β (fun U => (g U) ^ 2) + (-2 * μg) * μg + μg ^ 2 ≤ _
      nlinarith [sq_nonneg μg]
    have hVh_nn : 0 ≤ wilsonExpectation N L β (fun U => (h U) ^ 2) := by
      unfold wilsonExpectation
      exact div_nonneg
        (integral_nonneg fun U =>
          mul_nonneg (sq_nonneg _) (le_of_lt (boltzmannWeight_pos β U)))
        (le_of_lt (partitionFunction_pos N L β))
    have hc := hcent s hs h g hh hg hhg hgg hsupp_h hsupp_g
    rw [hcov_eq, hvar_h_eq] at hc
    exact le_trans hc
      (mul_le_mul_of_nonneg_left hvar_g_le (mul_nonneg (sq_nonneg q) hVh_nn))

/-- Concrete finite-torus 4D `SU(N)` satisfiability witness for
`HasCenteredGaugeInvariantSlabCovarianceDecay` at every `2 ≤ ℓ` and `β ≥ 0`. -/
theorem hasCenteredGaugeInvariantSlabCovarianceDecay_of_doeblin {N : ℕ} (hN : 1 ≤ N)
    {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] {M ℓ : ℕ} (heven : L 0 = 2 * M)
    (hℓ : 2 ≤ ℓ) {β : ℝ} (hβ : 0 ≤ β) :
    HasCenteredGaugeInvariantSlabCovarianceDecay N L M ℓ β
      (Real.sqrt (1 - Real.exp (-12 * β * ((L 1 * L 2 * L 3 : ℕ) : ℝ))) ^ ℓ) :=
  (hasBlockTransferContraction_iff_centeredGaugeInvariantSlabCovariance heven hℓ β _).mp
    (hasBlockTransferContraction_of_doeblin hN heven ℓ hβ)

/-- **Spatial-Volume-Uniform Satisfiability Witness (`β = 0`, `q = 0 < 1` Across All 4D Tori)**:
At `β = 0`, `HasCenteredGaugeInvariantSlabCovarianceDecay N L M ℓ 0 0` holds with uniform
contraction constant `q = 0 < 1` simultaneously across **all** 4D periodic tori `L` (`L 0 = 2 * M`,
arbitrary spatial volume `L 1 * L 2 * L 3`) and all block thicknesses `2 ≤ ℓ`. -/
theorem hasCenteredGaugeInvariantSlabCovarianceDecay_zero_coupling {N : ℕ} (hN : 1 ≤ N)
    {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] {M ℓ : ℕ} (heven : L 0 = 2 * M)
    (hℓ : 2 ≤ ℓ) :
    HasCenteredGaugeInvariantSlabCovarianceDecay N L M ℓ 0 0 := by
  have hw := hasCenteredGaugeInvariantSlabCovarianceDecay_of_doeblin hN heven hℓ (le_refl (0 : ℝ))
  have h0 : Real.sqrt (1 - Real.exp (-12 * (0 : ℝ) * ((L 1 * L 2 * L 3 : ℕ) : ℝ))) ^ ℓ = 0 := by
    simp [zero_pow (by omega : ℓ ≠ 0)]
  rwa [h0] at hw

/-- **Exact Pythagorean Conditional-Variance Identity for `foldedTransfer`**:
`⟨(h - foldedTransfer M k β h)²⟩_β + ⟨(foldedTransfer M k β h)²⟩_β = ⟨h²⟩_β` for every continuous
observable `h` supported on `IsPastFoldedLink M k` (`k < M`, `L 0 = 2 * M`, `β ∈ ℝ`). -/
theorem wilsonExpectation_foldedTransfer_pythagoras {N : ℕ}
    {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] {M k : ℕ}
    (heven : L 0 = 2 * M) (hk : k < M) (β : ℝ)
    {h : GaugeConfig N L → ℝ} (hh : Continuous h)
    (hsupp : ∀ U₁ U₂ : GaugeConfig N L,
      (∀ e : Link4D L, IsPastFoldedLink M k e → U₁ e = U₂ e) → h U₁ = h U₂) :
    wilsonExpectation N L β (fun U => (h U - foldedTransfer M k β h U) ^ 2) +
      wilsonExpectation N L β (fun U => (foldedTransfer M k β h U) ^ 2) =
    wilsonExpectation N L β (fun U => (h U) ^ 2) := by
  let T := foldedTransfer M k β h
  have hT_cont : Continuous T := continuous_foldedTransfer M k β hh
  have hT_comp : ∀ U₁ U₂ : GaugeConfig N L,
      (∀ e : Link4D L, ¬IsPastFoldedLink M k e → U₁ e = U₂ e) → T U₁ = T U₂ :=
    fun _ _ heq => foldedTransfer_congr_comp M k β h heq
  have hproj :
      wilsonExpectation N L β (fun U => (T U) ^ 2) =
        wilsonExpectation N L β (fun U => h U * T U) := by
    have ht := wilsonExpectation_foldedTransfer_mul heven hk β hh hT_cont hsupp hT_comp
    simpa only [T, sq] using ht
  have hexp : (fun U : GaugeConfig N L => (h U - T U) ^ 2) =
      fun U => ((h U) ^ 2 + (-2 : ℝ) * (h U * T U)) + (T U) ^ 2 := by
    funext U; ring
  change wilsonExpectation N L β (fun U => (h U - T U) ^ 2) +
      wilsonExpectation N L β (fun U => (T U) ^ 2) = _
  rw [hexp,
    wilsonExpectation_add β
      (f := fun U => (h U) ^ 2 + (-2 : ℝ) * (h U * T U))
      (g := fun U => (T U) ^ 2)
      ((hh.pow 2).add (continuous_const.mul (hh.mul hT_cont))) (hT_cont.pow 2),
    wilsonExpectation_add β
      (f := fun U => (h U) ^ 2)
      (g := fun U => (-2 : ℝ) * (h U * T U))
      (hh.pow 2) (continuous_const.mul (hh.mul hT_cont)),
    wilsonExpectation_const_mul, ← hproj]
  ring

/-- **Interior-Slab Gauge-Invariant Conditional-Variance Poincaré Floor Across Thickness `ℓ - 1`**:
States that conditioning on the exterior complement `¬IsPastFoldedLink M (s * ℓ + ℓ - 1)` at
distance `ℓ - 1` leaves at least fraction `1 - q²` of the global variance of every globally `SU(N)`
gauge-invariant mean-zero observable `h` supported on `IsPastFoldedLink M (s * ℓ)`. -/
def HasGaugeInvariantSlabConditionalVarianceFloor (N : ℕ) (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)]
    (M ℓ : ℕ) (β q : ℝ) : Prop :=
  ∀ (s : ℕ), (s + 1) * ℓ ≤ M →
    ∀ (h : GaugeConfig N L → ℝ), Continuous h →
      (∀ (γ : Site4D L → SUN N) (U : GaugeConfig N L), h (gaugeTransform γ U) = h U) →
      (∀ U₁ U₂ : GaugeConfig N L,
        (∀ e : Link4D L, IsPastFoldedLink M (s * ℓ) e → U₁ e = U₂ e) → h U₁ = h U₂) →
      wilsonExpectation N L β h = 0 →
      (1 - q ^ 2) * wilsonExpectation N L β (fun U => (h U) ^ 2) ≤
        wilsonExpectation N L β
          (fun U => (h U - foldedTransfer M (s * ℓ + ℓ - 1) β h U) ^ 2)

/-- **Exact Equivalence Between Block-Transfer Contraction and Interior-Slab Gauge-Invariant
Conditional-Variance Poincaré Floor (`ℓ ≥ 2`)**: -/
theorem hasBlockTransferContraction_iff_slabConditionalVarianceFloor {N : ℕ}
    {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] {M ℓ : ℕ}
    (heven : L 0 = 2 * M) (hℓ : 2 ≤ ℓ) (β q : ℝ) :
    HasBlockTransferContraction N L M ℓ β q ↔
      HasGaugeInvariantSlabConditionalVarianceFloor N L M ℓ β q := by
  rw [hasBlockTransferContraction_iff_gaugeInvariant heven hℓ β q]
  constructor
  · intro hgi s hs h hh hhg hsupp hmean
    have hk_add : s * ℓ + ℓ ≤ M := by
      have : s * ℓ + ℓ = (s + 1) * ℓ := by ring
      omega
    set m : ℕ := s * ℓ + ℓ - 1
    have hm_lt : m < M := by dsimp [m]; omega
    have hh_supp_m : ∀ U₁ U₂ : GaugeConfig N L,
        (∀ e : Link4D L, IsPastFoldedLink M m e → U₁ e = U₂ e) → h U₁ = h U₂ :=
      fun U₁ U₂ heq => hsupp U₁ U₂ fun e he0 =>
        heq e (IsPastFoldedLink.mono (by dsimp [m]; omega : s * ℓ ≤ m) he0)
    have hcollapse := blockFoldedTransfer_eq_foldedTransfer_last
      heven (by omega : 1 ≤ ℓ) hk_add β hh hsupp
    have hpyth := wilsonExpectation_foldedTransfer_pythagoras heven hm_lt β hh hh_supp_m
    have hbd := hgi s hs h hh hhg hsupp hmean
    rw [hcollapse] at hbd
    linarith
  · intro hfl s hs h hh hhg hsupp hmean
    have hk_add : s * ℓ + ℓ ≤ M := by
      have : s * ℓ + ℓ = (s + 1) * ℓ := by ring
      omega
    set m : ℕ := s * ℓ + ℓ - 1
    have hm_lt : m < M := by dsimp [m]; omega
    have hh_supp_m : ∀ U₁ U₂ : GaugeConfig N L,
        (∀ e : Link4D L, IsPastFoldedLink M m e → U₁ e = U₂ e) → h U₁ = h U₂ :=
      fun U₁ U₂ heq => hsupp U₁ U₂ fun e he0 =>
        heq e (IsPastFoldedLink.mono (by dsimp [m]; omega : s * ℓ ≤ m) he0)
    have hcollapse := blockFoldedTransfer_eq_foldedTransfer_last
      heven (by omega : 1 ≤ ℓ) hk_add β hh hsupp
    have hpyth := wilsonExpectation_foldedTransfer_pythagoras heven hm_lt β hh hh_supp_m
    have hbd := hfl s hs h hh hhg hsupp hmean
    rw [hcollapse]
    linarith

/-- Concrete finite-torus 4D `SU(N)` satisfiability witness for
`HasGaugeInvariantSlabConditionalVarianceFloor` at every `2 ≤ ℓ` and `β ≥ 0`. -/
theorem hasGaugeInvariantSlabConditionalVarianceFloor_of_doeblin {N : ℕ} (hN : 1 ≤ N)
    {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] {M ℓ : ℕ} (heven : L 0 = 2 * M)
    (hℓ : 2 ≤ ℓ) {β : ℝ} (hβ : 0 ≤ β) :
    HasGaugeInvariantSlabConditionalVarianceFloor N L M ℓ β
      (Real.sqrt (1 - Real.exp (-12 * β * ((L 1 * L 2 * L 3 : ℕ) : ℝ))) ^ ℓ) :=
  (hasBlockTransferContraction_iff_slabConditionalVarianceFloor heven hℓ β _).mp
    (hasBlockTransferContraction_of_doeblin hN heven ℓ hβ)

private theorem blockFoldedTransfer_structural {N : ℕ}
    {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] {M k : ℕ} (heven : L 0 = 2 * M)
    (β : ℝ) {h : GaugeConfig N L → ℝ} (hh : Continuous h)
    (hsupp : ∀ U₁ U₂ : GaugeConfig N L,
      (∀ e : Link4D L, IsPastFoldedLink M k e → U₁ e = U₂ e) → h U₁ = h U₂)
    (hmean : wilsonExpectation N L β h = 0) :
    ∀ j : ℕ, k + j ≤ M →
      Continuous (blockFoldedTransfer M k β j h) ∧
      wilsonExpectation N L β (blockFoldedTransfer M k β j h) = 0 ∧
      (k + j < M → ∀ U₁ U₂ : GaugeConfig N L,
        (∀ e : Link4D L, IsPastFoldedLink M (k + j) e → U₁ e = U₂ e) →
          blockFoldedTransfer M k β j h U₁ = blockFoldedTransfer M k β j h U₂) := by
  intro j
  induction j with
  | zero =>
    intro _
    exact ⟨hh, hmean, fun _ U₁ U₂ heq => hsupp U₁ U₂ (by simpa using heq)⟩
  | succ r ih =>
    intro hkr1
    have hkr : k + r < M := by omega
    obtain ⟨hcont_r, hmean_r, hsupp_r_imp⟩ := ih (le_of_lt hkr)
    have hsupp_r := hsupp_r_imp hkr
    refine ⟨continuous_foldedTransfer M (k + r) β hcont_r, ?_, fun _ U₁ U₂ heq => ?_⟩
    · change wilsonExpectation N L β (foldedTransfer M (k + r) β (blockFoldedTransfer M k β r h)) = 0
      rw [wilsonExpectation_foldedTransfer heven hkr β hcont_r hsupp_r, hmean_r]
    · exact foldedTransfer_congr_succ heven hkr β _ (by simpa only [Nat.add_assoc] using heq)

/-- **Exact Slab-Thickness Submultiplicative Amplification for `HasBlockTransferContraction`**:
If thickness-`ℓ` block transfer contracts by `q` (`0 ≤ q`), then every integer multiple
thickness `m * ℓ` (`1 ≤ m`) contracts by `q ^ m`. -/
theorem hasBlockTransferContraction_mul {N : ℕ}
    {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] {M ℓ : ℕ}
    (heven : L 0 = 2 * M) (hℓ : 1 ≤ ℓ) (β q : ℝ)
    (hblk : HasBlockTransferContraction N L M ℓ β q)
    (m : ℕ) :
    HasBlockTransferContraction N L M (m * ℓ) β (q ^ m) := by
  intro s hs h hh_cont hh_supp hh_mean
  have hstep : ∀ j : ℕ, j ≤ m →
      Continuous (blockFoldedTransfer M (s * (m * ℓ)) β (j * ℓ) h) ∧
      wilsonExpectation N L β (blockFoldedTransfer M (s * (m * ℓ)) β (j * ℓ) h) = 0 ∧
      (s * (m * ℓ) + j * ℓ < M → ∀ U₁ U₂ : GaugeConfig N L,
        (∀ e : Link4D L, IsPastFoldedLink M (s * (m * ℓ) + j * ℓ) e → U₁ e = U₂ e) →
          blockFoldedTransfer M (s * (m * ℓ)) β (j * ℓ) h U₁ =
            blockFoldedTransfer M (s * (m * ℓ)) β (j * ℓ) h U₂) ∧
      wilsonExpectation N L β (fun U => (blockFoldedTransfer M (s * (m * ℓ)) β (j * ℓ) h U) ^ 2) ≤
        (q ^ j) ^ 2 * wilsonExpectation N L β (fun U => (h U) ^ 2) := by
    intro j
    induction j with
    | zero =>
      intro _
      simp only [zero_mul, blockFoldedTransfer, pow_zero, one_pow, one_mul, add_zero]
      exact ⟨hh_cont, hh_mean, fun _ U₁ U₂ heq => hh_supp U₁ U₂ heq, le_rfl⟩
    | succ r ih =>
      intro hr1
      have hrm : s * (m * ℓ) + (r + 1) * ℓ ≤ M := by
        have hmul : (r + 1) * ℓ ≤ m * ℓ := Nat.mul_le_mul_right ℓ hr1
        have hsm : s * (m * ℓ) + m * ℓ = (s + 1) * (m * ℓ) := by rw [Nat.add_mul, one_mul]
        exact le_trans (Nat.add_le_add_left hmul _) (by rw [hsm]; exact hs)
      obtain ⟨hcont_r, hmean_r, hsupp_r_imp, hvar_r⟩ := ih (by omega)
      have hsr_lt : s * (m * ℓ) + r * ℓ < M := by
        have hlt_mul : r * ℓ < (r + 1) * ℓ := by nlinarith
        omega
      have hsupp_r := hsupp_r_imp hsr_lt
      have hblk_idx : (s * m + r + 1) * ℓ ≤ M := by
        have hrew : (s * m + r + 1) * ℓ = s * (m * ℓ) + (r + 1) * ℓ := by ring
        rw [hrew]; exact hrm
      have hidx_eq : s * (m * ℓ) + r * ℓ = (s * m + r) * ℓ := by ring
      have hadd_eq : s * (m * ℓ) + (r + 1) * ℓ = s * (m * ℓ) + r * ℓ + ℓ := by ring
      have hsupp_r' : ∀ U₁ U₂ : GaugeConfig N L,
          (∀ e : Link4D L, IsPastFoldedLink M ((s * m + r) * ℓ) e → U₁ e = U₂ e) →
            blockFoldedTransfer M (s * (m * ℓ)) β (r * ℓ) h U₁ =
              blockFoldedTransfer M (s * (m * ℓ)) β (r * ℓ) h U₂ := by
        simpa only [← hidx_eq] using hsupp_r
      have hst := blockFoldedTransfer_structural (k := (s * m + r) * ℓ) heven β hcont_r
        hsupp_r' hmean_r ℓ (by rw [← hidx_eq, ← hadd_eq]; exact hrm)
      rw [← hidx_eq, ← blockFoldedTransfer_add, show r * ℓ + ℓ = (r + 1) * ℓ by ring] at hst
      refine ⟨hst.1, hst.2.1, ?_, ?_⟩
      · simpa only [← hadd_eq] using hst.2.2
      have hcon := hblk (s * m + r) hblk_idx (blockFoldedTransfer M (s * (m * ℓ)) β (r * ℓ) h)
        hcont_r hsupp_r' hmean_r
      rw [← hidx_eq, ← blockFoldedTransfer_add, show r * ℓ + ℓ = (r + 1) * ℓ by ring] at hcon
      calc
        wilsonExpectation N L β
            (fun U => (blockFoldedTransfer M (s * (m * ℓ)) β ((r + 1) * ℓ) h U) ^ 2)
            ≤ q ^ 2 * wilsonExpectation N L β
                (fun U => (blockFoldedTransfer M (s * (m * ℓ)) β (r * ℓ) h U) ^ 2) := hcon
        _ ≤ q ^ 2 * ((q ^ r) ^ 2 * wilsonExpectation N L β (fun U => (h U) ^ 2)) :=
              mul_le_mul_of_nonneg_left hvar_r (sq_nonneg q)
        _ = (q ^ (r + 1)) ^ 2 * wilsonExpectation N L β (fun U => (h U) ^ 2) := by
              rw [pow_succ']; ring
  exact (hstep m le_rfl).2.2.2

/-- **Exact Slab-Thickness Submultiplicative Amplification for
`HasCenteredGaugeInvariantSlabCovarianceDecay` (`2 ≤ ℓ`, `1 ≤ m`)**: -/
theorem hasCenteredGaugeInvariantSlabCovarianceDecay_mul_thickness {N : ℕ}
    {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] {M ℓ : ℕ}
    (heven : L 0 = 2 * M) (hℓ : 2 ≤ ℓ) {β q : ℝ}
    (hcov : HasCenteredGaugeInvariantSlabCovarianceDecay N L M ℓ β q)
    {m : ℕ} (hm : 1 ≤ m) :
    HasCenteredGaugeInvariantSlabCovarianceDecay N L M (m * ℓ) β (q ^ m) := by
  have hmℓ : 2 ≤ m * ℓ := by nlinarith
  exact (hasBlockTransferContraction_iff_centeredGaugeInvariantSlabCovariance heven hmℓ β _).mp
    (hasBlockTransferContraction_mul heven (by omega) β q
      ((hasBlockTransferContraction_iff_centeredGaugeInvariantSlabCovariance heven hℓ β q).mpr
        hcov) m)

/-- **Exact Slab-Thickness Submultiplicative Amplification for
`HasGaugeInvariantSlabConditionalVarianceFloor` (`2 ≤ ℓ`, `1 ≤ m`)**:
If conditioning across physical thickness `ℓ - 1` leaves at least fraction `1 - q²` of the variance
for every gauge-invariant past observable, then conditioning across `m * ℓ - 1` leaves at least
fraction `1 - (q ^ m)²` (amplifying any single-slab contraction `q < 1` exponentially in `m`). -/
theorem hasGaugeInvariantSlabConditionalVarianceFloor_mul_thickness {N : ℕ}
    {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] {M ℓ : ℕ}
    (heven : L 0 = 2 * M) (hℓ : 2 ≤ ℓ) {β q : ℝ}
    (hfl : HasGaugeInvariantSlabConditionalVarianceFloor N L M ℓ β q)
    {m : ℕ} (hm : 1 ≤ m) :
    HasGaugeInvariantSlabConditionalVarianceFloor N L M (m * ℓ) β (q ^ m) := by
  have hmℓ : 2 ≤ m * ℓ := by nlinarith
  exact (hasBlockTransferContraction_iff_slabConditionalVarianceFloor heven hmℓ β _).mp
    (hasBlockTransferContraction_mul heven (by omega) β q
      ((hasBlockTransferContraction_iff_slabConditionalVarianceFloor heven hℓ β q).mpr hfl) m)

/-! ## Section 7: Exact 4D `SU(N)` Markov 3D Spatial-Boundary-Slice Projection and Reduction of Slab Covariance Decay -/

/-- Pure 3D spatial-link collar on the folded Euclidean time boundary at radius `k` (`L 0 = 2 * M`):
spatial links (`e.2 ≠ 0`) lying on slice `(e.1 0).val = k` or `(e.1 0).val + k = 2 * M`
(at `k = 0`, the single 3D spatial slice `x_0 = 0`; at `1 ≤ k < M`, the two 3D spatial slices
`x_0 = k` and `x_0 = 2M - k`; at `k = M`, the single midpoint 3D spatial slice `x_0 = M`). -/
def IsFoldedBoundarySpatialLink (M k : ℕ) {L : Fin 4 → ℕ} (e : Link4D L) : Prop :=
  e.2 ≠ 0 ∧ ((e.1 0).val = k ∨ (e.1 0).val + k = 2 * M)

instance instDecidablePredIsFoldedBoundarySpatialLink (M k : ℕ) {L : Fin 4 → ℕ} :
    DecidablePred (IsFoldedBoundarySpatialLink M k (L := L)) := by
  intro e; unfold IsFoldedBoundarySpatialLink; infer_instance

theorem IsFoldedBoundarySpatialLink.isPastFoldedLink {M k : ℕ} {L : Fin 4 → ℕ}
    {e : Link4D L} (he : IsFoldedBoundarySpatialLink M k e) :
    IsPastFoldedLink M k e := by
  unfold IsFoldedBoundarySpatialLink at he
  unfold IsPastFoldedLink
  rcases he with ⟨hμ, ht⟩
  simp only [hμ, ↓reduceIte]
  omega

theorem isFoldedBoundarySpatialLink_zero_iff {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    {M : ℕ} (heven : L 0 = 2 * M) (e : Link4D L) :
    IsFoldedBoundarySpatialLink M 0 e ↔ IsPastFoldedLink M 0 e := by
  have hlt : (e.1 0).val < 2 * M := by rw [← heven]; exact ZMod.val_lt (e.1 0)
  unfold IsFoldedBoundarySpatialLink IsPastFoldedLink
  by_cases hμ : e.2 = 0
  · simp [hμ]; omega
  · simp only [hμ, ne_eq, not_false_eq_true, true_and, ↓reduceIte]
    omega

theorem IsFoldedBoundarySpatialLink.not_isPastFoldedLink_pred
    {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] {M k : ℕ}
    (heven : L 0 = 2 * M) (hk1 : 1 ≤ k) (hkM : k ≤ M)
    {e : Link4D L} (he : IsFoldedBoundarySpatialLink M k e) :
    ¬IsPastFoldedLink M (k - 1) e := by
  have hlt : (e.1 0).val < 2 * M := by rw [← heven]; exact ZMod.val_lt (e.1 0)
  unfold IsFoldedBoundarySpatialLink at he
  unfold IsPastFoldedLink
  rcases he with ⟨hμ, ht⟩
  simp only [hμ, ↓reduceIte]
  omega

private theorem zmod_val_add_one_boundary {n : ℕ} [NeZero n] (t : ZMod n) :
    (t + 1).val = if t.val + 1 < n then t.val + 1 else 0 := by
  have hlt : t.val < n := ZMod.val_lt t
  have hcast : t + 1 = ((t.val + 1 : ℕ) : ZMod n) := by
    rw [Nat.cast_add, Nat.cast_one, ZMod.natCast_zmod_val]
  rw [hcast]
  split_ifs with h
  · exact ZMod.val_natCast_of_lt h
  · have heq : t.val + 1 = n := by omega
    rw [heq, ZMod.natCast_self, ZMod.val_zero]

/-- Every boundary link of `IsRungPlaquette M k` (`k < M`, `L 0 = 2 * M`) lies in
`(¬IsPastFoldedLink M k) ∪ IsFoldedBoundarySpatialLink M k`, with zero dependence on the strict
past interior `IsPastFoldedLink M k \ IsFoldedBoundarySpatialLink M k`. -/
theorem actionRung_congr_comp_and_boundary {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    {M k : ℕ} (heven : L 0 = 2 * M) (hk : k < M) (β : ℝ)
    {U V : GaugeConfig N L}
    (hUV : ∀ e : Link4D L,
      (¬IsPastFoldedLink M k e ∨ IsFoldedBoundarySpatialLink M k e) → U e = V e) :
    actionRung M k β U = actionRung M k β V := by
  unfold actionRung
  apply congrArg (β * ·)
  refine Finset.sum_congr rfl fun p hp => ?_
  have hpR := (Finset.mem_filter.mp hp).2
  rcases p with ⟨⟨x, μ, ν⟩, hlt⟩
  rcases hpR with ⟨hμ0, ht⟩
  dsimp only at hlt hμ0 ht
  subst hμ0
  have hν0 : ν ≠ 0 := ne_of_gt hlt
  have hxlt : (x 0).val < 2 * M := by rw [← heven]; exact ZMod.val_lt (x 0)
  have hshiftν0 : shiftSite x ν 0 = x 0 := by
    unfold shiftSite; exact Function.update_of_ne hν0.symm _ x
  have h1 : ¬IsPastFoldedLink M k (x, 0) ∨ IsFoldedBoundarySpatialLink M k (x, 0) := by
    left; unfold IsPastFoldedLink; simp only [↓reduceIte]; omega
  have h3 : ¬IsPastFoldedLink M k (shiftSite x ν, 0) ∨
      IsFoldedBoundarySpatialLink M k (shiftSite x ν, 0) := by
    left; unfold IsPastFoldedLink; simp only [↓reduceIte, hshiftν0]; omega
  have h4 : ¬IsPastFoldedLink M k (x, ν) ∨ IsFoldedBoundarySpatialLink M k (x, ν) := by
    rcases ht with htk | ht2
    · right; exact ⟨hν0, Or.inl htk⟩
    · left; unfold IsPastFoldedLink; simp only [hν0, ↓reduceIte]; omega
  have h2 : ¬IsPastFoldedLink M k (shiftSite x 0, ν) ∨
      IsFoldedBoundarySpatialLink M k (shiftSite x 0, ν) := by
    have hval1 : (shiftSite x 0 0).val = if (x 0).val + 1 < 2 * M then (x 0).val + 1 else 0 := by
      simp only [shiftSite, Function.update_self, zmod_val_add_one_boundary, heven]
    rcases ht with htk | ht2
    · left
      unfold IsPastFoldedLink
      simp only [hν0, ↓reduceIte, hval1]
      split_ifs <;> omega
    · right
      refine ⟨hν0, ?_⟩
      rw [hval1]
      split_ifs <;> omega
  unfold plaquetteHolonomy
  dsimp only
  rw [hUV _ h1, hUV _ h2, hUV _ h3, hUV _ h4]

noncomputable def extractPastCfg {M k N : ℕ} {L : Fin 4 → ℕ}
    (U : GaugeConfig N L) : PastSub M k L → SUN N :=
  fun ep => U ep.1

private theorem continuous_extractPastCfg (M k N : ℕ) (L : Fin 4 → ℕ) :
    Continuous (extractPastCfg (M := M) (k := k) (N := N) (L := L)) :=
  continuous_pi fun ep => continuous_apply ep.1

private theorem extractPastCfg_mergeFoldedCfg {M k N : ℕ} {L : Fin 4 → ℕ}
    (uP : PastSub M k L → SUN N) (uC : CompSub M k L → SUN N) :
    extractPastCfg (mergeFoldedCfg uP uC) = uP := by
  funext ep
  exact mergeFoldedCfg_apply_past uP uC ep.2

private theorem continuous_actionComp_local {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (M k : ℕ) (β : ℝ) :
    Continuous (actionComp (N := N) (L := L) M k β) := by
  unfold actionComp
  refine continuous_const.mul (continuous_finsetSum _ fun p _ => continuous_const.sub ?_)
  exact (Complex.continuous_re.comp
    ((continuous_plaquetteHolonomy p).subtype_val.matrix_trace)).div_const _

private theorem continuous_compOnlyCfg (M k N : ℕ) (L : Fin 4 → ℕ) :
    Continuous (compOnlyCfg (M := M) (k := k) (N := N) (L := L)) := by
  refine continuous_pi fun e => ?_
  by_cases he : IsPastFoldedLink M k e
  · have hfn : (fun uC : CompSub M k L → SUN N => compOnlyCfg uC e) =
        fun _ => (1 : SUN N) := funext fun uC => mergeFoldedCfg_apply_past _ uC he
    rw [hfn]; exact continuous_const
  · let ec : CompSub M k L := ⟨e, he⟩
    have hfn : (fun uC : CompSub M k L → SUN N => compOnlyCfg uC e) =
        fun uC => uC ec := funext fun uC => mergeFoldedCfg_apply_comp _ uC he
    rw [hfn]; exact continuous_apply ec

private theorem continuous_mergeFoldedCfg_right (M k N : ℕ) {L : Fin 4 → ℕ}
    (uP : PastSub M k L → SUN N) :
    Continuous (fun uC : CompSub M k L → SUN N => mergeFoldedCfg uP uC) := by
  refine continuous_pi fun e => ?_
  by_cases he : IsPastFoldedLink M k e
  · have hfn : (fun uC : CompSub M k L → SUN N => mergeFoldedCfg uP uC e) =
        fun _ => uP ⟨e, he⟩ := funext fun uC => mergeFoldedCfg_apply_past uP uC he
    rw [hfn]; exact continuous_const
  · let ec : CompSub M k L := ⟨e, he⟩
    have hfn : (fun uC : CompSub M k L → SUN N => mergeFoldedCfg uP uC e) =
        fun uC => uC ec := funext fun uC => mergeFoldedCfg_apply_comp uP uC he
    rw [hfn]; exact continuous_apply ec

private instance instIsOpenPosMeasureCompHaar (M k N : ℕ) (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)] :
    Measure.IsOpenPosMeasure (compHaar M k N L) := by
  unfold compHaar; infer_instance

noncomputable def compKernel {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (M k : ℕ) (β : ℝ) (uP : PastSub M k L → SUN N) (uC : CompSub M k L → SUN N) : ℝ :=
  Real.exp (-actionRung M k β (mergeFoldedCfg uP uC)) *
    Real.exp (-actionComp M k β (compOnlyCfg uC))

private theorem compKernel_pos {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (M k : ℕ) (β : ℝ) (uP : PastSub M k L → SUN N) (uC : CompSub M k L → SUN N) :
    0 < compKernel M k β uP uC :=
  mul_pos (Real.exp_pos _) (Real.exp_pos _)

private theorem continuous_compKernel_uncurry {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (M k : ℕ) (β : ℝ) :
    Continuous (fun q : (PastSub M k L → SUN N) × (CompSub M k L → SUN N) =>
      compKernel M k β q.1 q.2) := by
  unfold compKernel
  exact (Real.continuous_exp.comp
      (((continuous_actionRung M k β).comp (continuous_mergeFoldedCfg M k N L)).neg)).mul
    (Real.continuous_exp.comp
      ((((continuous_actionComp_local M k β).comp (continuous_compOnlyCfg M k N L)).neg).comp
        continuous_snd))

private theorem continuous_compKernel_right {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (M k : ℕ) (β : ℝ) (uP : PastSub M k L → SUN N) :
    Continuous (fun uC : CompSub M k L → SUN N => compKernel M k β uP uC) := by
  unfold compKernel
  exact (Real.continuous_exp.comp
      (((continuous_actionRung M k β).comp (continuous_mergeFoldedCfg_right M k N uP)).neg)).mul
    (Real.continuous_exp.comp
      (((continuous_actionComp_local M k β).comp (continuous_compOnlyCfg M k N L)).neg))

noncomputable def compDenom {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (M k : ℕ) (β : ℝ) (uP : PastSub M k L → SUN N) : ℝ :=
  ∫ uC, compKernel M k β uP uC ∂(compHaar M k N L)

private theorem compDenom_pos {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (M k : ℕ) (β : ℝ) (uP : PastSub M k L → SUN N) :
    0 < compDenom M k β uP := by
  unfold compDenom
  let g : (CompSub M k L → SUN N) → ℝ := fun uC => compKernel M k β uP uC
  have hg_cont : Continuous g := continuous_compKernel_right M k β uP
  let uC₀ : CompSub M k L → SUN N := fun _ => 1
  have hg_nn : 0 ≤ g := fun uC => le_of_lt (compKernel_pos M k β uP uC)
  have hg_ne : g uC₀ ≠ 0 := ne_of_gt (compKernel_pos M k β uP uC₀)
  exact hg_cont.integral_pos_of_hasCompactSupport_nonneg_nonzero
    (HasCompactSupport.of_compactSpace _) hg_nn hg_ne

private theorem continuous_compDenom {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (M k : ℕ) (β : ℝ) :
    Continuous (compDenom (N := N) (L := L) M k β) := by
  have hc := continuous_parametric_integral_of_continuous
    (μ := compHaar M k N L)
    (f := fun (uP : PastSub M k L → SUN N) (uC : CompSub M k L → SUN N) =>
      compKernel M k β uP uC)
    (continuous_compKernel_uncurry M k β) (s := Set.univ) isCompact_univ
  unfold compDenom
  simpa only [Measure.restrict_univ] using hc

/-- **Future-to-Boundary Markov Conditional Gibbs Projection (`compBoundaryTransfer`)**:
Integrates out the future folded complement `¬IsPastFoldedLink M k` (`k < M`, `L 0 = 2 * M`) after
cancelling `actionPast M k`. Whenever `f` depends only on
`(¬IsPastFoldedLink M k) ∪ IsFoldedBoundarySpatialLink M k`, `compBoundaryTransfer M k β f` depends
**exclusively on the pure 3D spatial boundary slice(s) `IsFoldedBoundarySpatialLink M k`**. -/
noncomputable def compBoundaryTransfer {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (M k : ℕ) (β : ℝ) (f : GaugeConfig N L → ℝ) (U : GaugeConfig N L) : ℝ :=
  (∫ uC, f (mergeFoldedCfg (extractPastCfg U) uC) *
      compKernel M k β (extractPastCfg U) uC ∂(compHaar M k N L)) /
    compDenom M k β (extractPastCfg U)

theorem continuous_compBoundaryTransfer {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (M k : ℕ) (β : ℝ) {f : GaugeConfig N L → ℝ} (hf : Continuous f) :
    Continuous (compBoundaryTransfer M k β f) := by
  have hnum_uP : Continuous (fun uP : PastSub M k L → SUN N =>
      ∫ uC, f (mergeFoldedCfg uP uC) * compKernel M k β uP uC ∂(compHaar M k N L)) := by
    have hunc : Continuous (fun q : (PastSub M k L → SUN N) × (CompSub M k L → SUN N) =>
        f (mergeFoldedCfg q.1 q.2) * compKernel M k β q.1 q.2) :=
      (hf.comp (continuous_mergeFoldedCfg M k N L)).mul (continuous_compKernel_uncurry M k β)
    have hc := continuous_parametric_integral_of_continuous
      (μ := compHaar M k N L)
      (f := fun (uP : PastSub M k L → SUN N) (uC : CompSub M k L → SUN N) =>
        f (mergeFoldedCfg uP uC) * compKernel M k β uP uC)
      hunc (s := Set.univ) isCompact_univ
    simpa only [Measure.restrict_univ] using hc
  unfold compBoundaryTransfer
  exact (hnum_uP.comp (continuous_extractPastCfg M k N L)).div
    ((continuous_compDenom M k β).comp (continuous_extractPastCfg M k N L))
    (fun U => ne_of_gt (compDenom_pos M k β (extractPastCfg U)))

theorem compBoundaryTransfer_congr_past {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (M k : ℕ) (β : ℝ) (f : GaugeConfig N L → ℝ) {U₁ U₂ : GaugeConfig N L}
    (heq : ∀ e : Link4D L, IsPastFoldedLink M k e → U₁ e = U₂ e) :
    compBoundaryTransfer M k β f U₁ = compBoundaryTransfer M k β f U₂ := by
  have hext : extractPastCfg (M := M) (k := k) U₁ = extractPastCfg (M := M) (k := k) U₂ := by
    funext ep; exact heq ep.1 ep.2
  unfold compBoundaryTransfer
  rw [hext]

/-- **Markov Collapse onto the Pure 3D Spatial Boundary Slice `IsFoldedBoundarySpatialLink M k`**:
Whenever `f` depends only on `(¬IsPastFoldedLink M k) ∪ IsFoldedBoundarySpatialLink M k`,
`compBoundaryTransfer M k β f` depends exclusively on the 3D spatial boundary slice(s)
`IsFoldedBoundarySpatialLink M k`. -/
theorem compBoundaryTransfer_congr_boundary {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    {M k : ℕ} (heven : L 0 = 2 * M) (hk : k < M) (β : ℝ)
    {f : GaugeConfig N L → ℝ}
    (hf_supp : ∀ U₁ U₂ : GaugeConfig N L,
      (∀ e : Link4D L,
        (¬IsPastFoldedLink M k e ∨ IsFoldedBoundarySpatialLink M k e) → U₁ e = U₂ e) →
      f U₁ = f U₂)
    {U₁ U₂ : GaugeConfig N L}
    (heq : ∀ e : Link4D L, IsFoldedBoundarySpatialLink M k e → U₁ e = U₂ e) :
    compBoundaryTransfer M k β f U₁ = compBoundaryTransfer M k β f U₂ := by
  have hmerge : ∀ (uC : CompSub M k L → SUN N) (e : Link4D L),
      (¬IsPastFoldedLink M k e ∨ IsFoldedBoundarySpatialLink M k e) →
      mergeFoldedCfg (extractPastCfg U₁) uC e = mergeFoldedCfg (extractPastCfg U₂) uC e := by
    intro uC e hcond
    rcases hcond with hnc | hbd
    · rw [mergeFoldedCfg_apply_comp _ _ hnc, mergeFoldedCfg_apply_comp _ _ hnc]
    · have hp : IsPastFoldedLink M k e := hbd.isPastFoldedLink
      rw [mergeFoldedCfg_apply_past _ _ hp, mergeFoldedCfg_apply_past _ _ hp]
      exact heq e hbd
  have hker : ∀ uC : CompSub M k L → SUN N,
      compKernel M k β (extractPastCfg U₁) uC = compKernel M k β (extractPastCfg U₂) uC := by
    intro uC
    unfold compKernel
    rw [actionRung_congr_comp_and_boundary heven hk β (hmerge uC)]
  have hf_eq : ∀ uC : CompSub M k L → SUN N,
      f (mergeFoldedCfg (extractPastCfg U₁) uC) =
        f (mergeFoldedCfg (extractPastCfg U₂) uC) :=
    fun uC => hf_supp _ _ (hmerge uC)
  unfold compBoundaryTransfer compDenom
  simp_rw [hf_eq, hker]

/-- **Exact Conditional Gibbs Tower Identity for `compBoundaryTransfer`**:
For every continuous `f` and every continuous `ψ` supported on `IsPastFoldedLink M k` (`k < M`,
`L 0 = 2 * M`), `⟨compBoundaryTransfer M k β f * ψ⟩_β = ⟨f * ψ⟩_β`. -/
theorem wilsonExpectation_compBoundaryTransfer_mul {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    {M k : ℕ} (heven : L 0 = 2 * M) (hk : k < M) (β : ℝ)
    {f ψ : GaugeConfig N L → ℝ} (hf : Continuous f) (hψ : Continuous ψ)
    (hψ_supp : ∀ U₁ U₂ : GaugeConfig N L,
      (∀ e : Link4D L, IsPastFoldedLink M k e → U₁ e = U₂ e) → ψ U₁ = ψ U₂) :
    wilsonExpectation N L β (fun U => compBoundaryTransfer M k β f U * ψ U) =
      wilsonExpectation N L β (fun U => f U * ψ U) := by
  unfold wilsonExpectation
  congr 1
  have hmp : MeasurePreserving (foldedSplitEquiv M k N L)
      (configHaar N L) ((pastHaar M k N L).prod (compHaar M k N L)) := by
    unfold foldedSplitEquiv configHaar pastHaar compHaar
    exact measurePreserving_piEquivPiSubtypeProd (fun _ : Link4D L => sunHaar N)
      (IsPastFoldedLink M k)
  have hTf_cont : Continuous (compBoundaryTransfer M k β f) :=
    continuous_compBoundaryTransfer M k β hf
  rw [← hmp.symm.integral_comp'
      (fun U => compBoundaryTransfer M k β f U * ψ U * boltzmannWeight β U),
    ← hmp.symm.integral_comp' (fun U => f U * ψ U * boltzmannWeight β U)]
  have hintL : Integrable
      (fun q : (PastSub M k L → SUN N) × (CompSub M k L → SUN N) =>
        compBoundaryTransfer M k β f (mergeFoldedCfg q.1 q.2) *
          ψ (mergeFoldedCfg q.1 q.2) * boltzmannWeight β (mergeFoldedCfg q.1 q.2))
      ((pastHaar M k N L).prod (compHaar M k N L)) :=
    (((hTf_cont.mul hψ).mul (continuous_boltzmannWeight β)).comp
      (continuous_mergeFoldedCfg M k N L)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hintR : Integrable
      (fun q : (PastSub M k L → SUN N) × (CompSub M k L → SUN N) =>
        f (mergeFoldedCfg q.1 q.2) *
          ψ (mergeFoldedCfg q.1 q.2) * boltzmannWeight β (mergeFoldedCfg q.1 q.2))
      ((pastHaar M k N L).prod (compHaar M k N L)) :=
    (((hf.mul hψ).mul (continuous_boltzmannWeight β)).comp
      (continuous_mergeFoldedCfg M k N L)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  change (∫ q, compBoundaryTransfer M k β f (mergeFoldedCfg q.1 q.2) *
      ψ (mergeFoldedCfg q.1 q.2) * boltzmannWeight β (mergeFoldedCfg q.1 q.2)
      ∂((pastHaar M k N L).prod (compHaar M k N L))) =
    ∫ q, f (mergeFoldedCfg q.1 q.2) *
      ψ (mergeFoldedCfg q.1 q.2) * boltzmannWeight β (mergeFoldedCfg q.1 q.2)
      ∂((pastHaar M k N L).prod (compHaar M k N L))
  rw [integral_prod _ hintL, integral_prod _ hintR]
  refine integral_congr_ae (Filter.Eventually.of_forall fun uP => ?_)
  have hψ_eq : ∀ uC, ψ (mergeFoldedCfg uP uC) = ψ (pastOnlyCfg uP) := fun uC =>
    hψ_supp _ _ fun e he => by
      rw [mergeFoldedCfg_apply_past _ _ he, pastOnlyCfg, mergeFoldedCfg_apply_past _ _ he]
  have hbw_eq : ∀ uC, boltzmannWeight β (mergeFoldedCfg uP uC) =
      Real.exp (-actionPast M k β (pastOnlyCfg uP)) * compKernel M k β uP uC := by
    intro uC
    rw [boltzmannWeight_mergeFoldedCfg heven hk β uP uC]
    unfold rungKernel compKernel
    ring
  have hTf_eq : ∀ uC, compBoundaryTransfer M k β f (mergeFoldedCfg uP uC) =
      (∫ vC, f (mergeFoldedCfg uP vC) * compKernel M k β uP vC ∂(compHaar M k N L)) /
        compDenom M k β uP := by
    intro uC
    unfold compBoundaryTransfer
    rw [extractPastCfg_mergeFoldedCfg]
  simp_rw [hψ_eq, hTf_eq, hbw_eq]
  set I_f : ℝ := ∫ vC, f (mergeFoldedCfg uP vC) * compKernel M k β uP vC ∂(compHaar M k N L)
  set wP : ℝ := Real.exp (-actionPast M k β (pastOnlyCfg uP))
  have hL_pt : (fun uC : CompSub M k L → SUN N =>
      (I_f / compDenom M k β uP) * ψ (pastOnlyCfg uP) * (wP * compKernel M k β uP uC)) =
      fun uC => ((I_f / compDenom M k β uP) * ψ (pastOnlyCfg uP) * wP) *
        compKernel M k β uP uC := by
    funext uC; ring
  have hR_pt : (fun uC : CompSub M k L → SUN N =>
      f (mergeFoldedCfg uP uC) * ψ (pastOnlyCfg uP) * (wP * compKernel M k β uP uC)) =
      fun uC => (ψ (pastOnlyCfg uP) * wP) *
        (f (mergeFoldedCfg uP uC) * compKernel M k β uP uC) := by
    funext uC; ring
  rw [hL_pt, integral_const_mul, hR_pt, integral_const_mul]
  change ((I_f / compDenom M k β uP) * ψ (pastOnlyCfg uP) * wP) * compDenom M k β uP =
    (ψ (pastOnlyCfg uP) * wP) * I_f
  have hden_ne : compDenom M k β uP ≠ 0 := ne_of_gt (compDenom_pos M k β uP)
  field_simp [hden_ne]

theorem wilsonExpectation_compBoundaryTransfer {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    {M k : ℕ} (heven : L 0 = 2 * M) (hk : k < M) (β : ℝ)
    {f : GaugeConfig N L → ℝ} (hf : Continuous f) :
    wilsonExpectation N L β (compBoundaryTransfer M k β f) = wilsonExpectation N L β f := by
  have h1 := wilsonExpectation_compBoundaryTransfer_mul heven hk β hf
    (ψ := fun _ => 1) continuous_const (fun _ _ _ => rfl)
  simpa only [mul_one] using h1

theorem wilsonVariance_compBoundaryTransfer_le {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    {M k : ℕ} (heven : L 0 = 2 * M) (hk : k < M) (β : ℝ)
    {f : GaugeConfig N L → ℝ} (hf : Continuous f) :
    wilsonVariance N L β (compBoundaryTransfer M k β f) ≤ wilsonVariance N L β f := by
  let T := compBoundaryTransfer M k β f
  have hT_cont : Continuous T := continuous_compBoundaryTransfer M k β hf
  have hT_past : ∀ U₁ U₂ : GaugeConfig N L,
      (∀ e : Link4D L, IsPastFoldedLink M k e → U₁ e = U₂ e) → T U₁ = T U₂ :=
    fun _ _ heq => compBoundaryTransfer_congr_past M k β f heq
  have hmean : wilsonExpectation N L β T = wilsonExpectation N L β f :=
    wilsonExpectation_compBoundaryTransfer heven hk β hf
  set μ : ℝ := wilsonExpectation N L β f
  let Tm : GaugeConfig N L → ℝ := fun U => T U - μ
  let fm : GaugeConfig N L → ℝ := fun U => f U - μ
  have hTm_cont : Continuous Tm := hT_cont.sub continuous_const
  have hfm_cont : Continuous fm := hf.sub continuous_const
  have hproj : wilsonExpectation N L β (fun U => (Tm U) ^ 2) =
      wilsonExpectation N L β (fun U => fm U * Tm U) := by
    have ht := wilsonExpectation_compBoundaryTransfer_mul heven hk β hf
      (ψ := Tm) hTm_cont
      (fun U₁ U₂ heq => by dsimp only [Tm]; rw [hT_past U₁ U₂ heq])
    have hexp1 : (fun U : GaugeConfig N L => (Tm U) ^ 2) =
        fun U => T U * Tm U + (-μ) * Tm U := by funext U; dsimp only [Tm]; ring
    have hexp2 : (fun U : GaugeConfig N L => fm U * Tm U) =
        fun U => f U * Tm U + (-μ) * Tm U := by funext U; dsimp only [fm]; ring
    rw [hexp1, hexp2,
      wilsonExpectation_add β (f := fun U => T U * Tm U) (g := fun U => (-μ) * Tm U)
        (hT_cont.mul hTm_cont) (continuous_const.mul hTm_cont),
      wilsonExpectation_add β (f := fun U => f U * Tm U) (g := fun U => (-μ) * Tm U)
        (hf.mul hTm_cont) (continuous_const.mul hTm_cont),
      ht]
  have hdiff_nn : 0 ≤ wilsonExpectation N L β (fun U => (fm U - Tm U) ^ 2) := by
    unfold wilsonExpectation
    exact div_nonneg
      (integral_nonneg fun U => mul_nonneg (sq_nonneg _) (le_of_lt (boltzmannWeight_pos β U)))
      (le_of_lt (partitionFunction_pos N L β))
  have hexp : (fun U : GaugeConfig N L => (fm U - Tm U) ^ 2) =
      fun U => ((fm U) ^ 2 + (-2 : ℝ) * (fm U * Tm U)) + (Tm U) ^ 2 := by
    funext U; ring
  rw [hexp,
    wilsonExpectation_add β
      (f := fun U => (fm U) ^ 2 + (-2 : ℝ) * (fm U * Tm U))
      (g := fun U => (Tm U) ^ 2)
      ((hfm_cont.pow 2).add (continuous_const.mul (hfm_cont.mul hTm_cont)))
      (hTm_cont.pow 2),
    wilsonExpectation_add β
      (f := fun U => (fm U) ^ 2)
      (g := fun U => (-2 : ℝ) * (fm U * Tm U))
      (hfm_cont.pow 2)
      (continuous_const.mul (hfm_cont.mul hTm_cont)),
    wilsonExpectation_const_mul, ← hproj] at hdiff_nn
  change wilsonExpectation N L β (fun U => (fm U) ^ 2) +
      (-2 : ℝ) * wilsonExpectation N L β (fun U => (Tm U) ^ 2) +
      wilsonExpectation N L β (fun U => (Tm U) ^ 2) ≥ 0 at hdiff_nn
  unfold wilsonVariance
  rw [hmean]
  change wilsonExpectation N L β (fun U => (Tm U) ^ 2) ≤
    wilsonExpectation N L β (fun U => (fm U) ^ 2)
  linarith

theorem compBoundaryTransfer_gaugeTransform {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    {M k : ℕ} (heven : L 0 = 2 * M) (hk : k < M) (β : ℝ)
    {f : GaugeConfig N L → ℝ} (hf : Continuous f)
    (hgauge : ∀ (γ : Site4D L → SUN N) (U : GaugeConfig N L), f (gaugeTransform γ U) = f U)
    (γ : Site4D L → SUN N) (U : GaugeConfig N L) :
    compBoundaryTransfer M k β f (gaugeTransform γ U) = compBoundaryTransfer M k β f U := by
  let Tf := compBoundaryTransfer M k β f
  have hTf_cont : Continuous Tf := continuous_compBoundaryTransfer M k β hf
  let Tfg : GaugeConfig N L → ℝ := fun W => Tf (gaugeTransform γ W)
  have hTfg_cont : Continuous Tfg := hTf_cont.comp (continuous_gaugeTransform_fixed γ)
  let ψ : GaugeConfig N L → ℝ := fun W => Tfg W - Tf W
  have hψ_cont : Continuous ψ := hTfg_cont.sub hTf_cont
  have hψ_past : ∀ U₁ U₂ : GaugeConfig N L,
      (∀ e : Link4D L, IsPastFoldedLink M k e → U₁ e = U₂ e) → ψ U₁ = ψ U₂ := by
    intro U₁ U₂ heq
    have heqg : ∀ e : Link4D L, IsPastFoldedLink M k e →
        gaugeTransform γ U₁ e = gaugeTransform γ U₂ e := by
      intro ⟨y, μ⟩ he
      dsimp only [gaugeTransform]
      rw [heq (y, μ) he]
    dsimp only [ψ, Tfg, Tf]
    rw [compBoundaryTransfer_congr_past M k β f heqg, compBoundaryTransfer_congr_past M k β f heq]
  let γinv : Site4D L → SUN N := fun x => (γ x)⁻¹
  let ψinv : GaugeConfig N L → ℝ := fun W => ψ (gaugeTransform γinv W)
  have hψinv_cont : Continuous ψinv := hψ_cont.comp (continuous_gaugeTransform_fixed γinv)
  have hψinv_past : ∀ U₁ U₂ : GaugeConfig N L,
      (∀ e : Link4D L, IsPastFoldedLink M k e → U₁ e = U₂ e) → ψinv U₁ = ψinv U₂ := by
    intro U₁ U₂ heq
    refine hψ_past _ _ fun ⟨y, μ⟩ he => ?_
    dsimp only [gaugeTransform]
    rw [heq (y, μ) he]
  have h1 :
      wilsonExpectation N L β (fun W => Tfg W * ψ W) =
        wilsonExpectation N L β (fun W => f W * ψ W) := by
    have hrew1 : (fun W : GaugeConfig N L => Tfg W * ψ W) =
        fun W => (fun V => Tf V * ψinv V) (gaugeTransform γ W) := by
      funext W; dsimp only [Tfg, ψinv]; rw [gaugeTransform_inv_cancel γ W]
    have hrew2 : (fun W : GaugeConfig N L => (fun V => f V * ψinv V) (gaugeTransform γ W)) =
        fun W => f W * ψ W := by
      funext W; dsimp only [ψinv]; rw [hgauge γ W, gaugeTransform_inv_cancel γ W]
    rw [hrew1, wilsonExpectation_of_gaugeInvariant β γ (fun V => Tf V * ψinv V),
      wilsonExpectation_compBoundaryTransfer_mul heven hk β hf hψinv_cont hψinv_past,
      ← wilsonExpectation_of_gaugeInvariant β γ (fun V => f V * ψinv V), hrew2]
  have h2 :
      wilsonExpectation N L β (fun W => Tf W * ψ W) =
        wilsonExpectation N L β (fun W => f W * ψ W) :=
    wilsonExpectation_compBoundaryTransfer_mul heven hk β hf hψ_cont hψ_past
  have hsq0 : wilsonExpectation N L β (fun W => (ψ W) ^ 2) = 0 := by
    have hsplit : (fun W : GaugeConfig N L => (ψ W) ^ 2) =
        fun W => Tfg W * ψ W + (-1 : ℝ) * (Tf W * ψ W) := by
      funext W; dsimp only [ψ]; ring
    rw [hsplit,
      wilsonExpectation_add β
        (f := fun W => Tfg W * ψ W)
        (g := fun W => (-1 : ℝ) * (Tf W * ψ W))
        (hTfg_cont.mul hψ_cont)
        (continuous_const.mul (hTf_cont.mul hψ_cont)),
      wilsonExpectation_const_mul, h1, h2]
    ring
  have h0 := eq_zero_of_wilsonExpectation_sq_eq_zero β hψ_cont hsq0 U
  dsimp only [ψ, Tfg, Tf] at h0
  linarith

private theorem val_timeShiftSite_half {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    {M : ℕ} (heven : L 0 = 2 * M) (x : Site4D L) :
    (timeShiftSite (M : ZMod (L 0)) x 0).val =
      if (x 0).val < M then (x 0).val + M else (x 0).val - M := by
  have hlt : (x 0).val < 2 * M := by rw [← heven]; exact ZMod.val_lt (x 0)
  simp only [timeShiftSite, Function.update_self]
  split_ifs with h
  · have hsum : (x 0) + (M : ZMod (L 0)) = (((x 0).val + M : ℕ) : ZMod (L 0)) := by
      rw [Nat.cast_add, ZMod.natCast_zmod_val]
    rw [hsum, ZMod.val_natCast_of_lt (by omega)]
  · have hsum : (x 0) + (M : ZMod (L 0)) = (((x 0).val - M : ℕ) : ZMod (L 0)) := by
      have heq : (x 0).val + M = L 0 + ((x 0).val - M) := by omega
      calc
        (x 0) + (M : ZMod (L 0)) = (((x 0).val + M : ℕ) : ZMod (L 0)) := by
          rw [Nat.cast_add, ZMod.natCast_zmod_val]
        _ = ((L 0 + ((x 0).val - M) : ℕ) : ZMod (L 0)) := by rw [heq]
        _ = (((x 0).val - M : ℕ) : ZMod (L 0)) := by
          rw [Nat.cast_add, ZMod.natCast_self, zero_add]
    rw [hsum, ZMod.val_natCast_of_lt (by omega)]

private theorem timeShiftSite_half_involutive {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    {M : ℕ} (heven : L 0 = 2 * M) (x : Site4D L) :
    timeShiftSite (M : ZMod (L 0)) (timeShiftSite (M : ZMod (L 0)) x) = x := by
  funext μ
  unfold timeShiftSite
  by_cases hμ : μ = 0
  · subst hμ
    simp only [Function.update_self, add_assoc]
    have h2M : (M : ZMod (L 0)) + (M : ZMod (L 0)) = 0 := by
      rw [← Nat.cast_add, show M + M = L 0 by omega, ZMod.natCast_self]
    rw [h2M, add_zero]
  · simp [Function.update_of_ne hμ]

private theorem timeShiftConfig_half_involutive {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    {M : ℕ} (heven : L 0 = 2 * M) (U : GaugeConfig N L) :
    timeShiftConfig (M : ZMod (L 0)) (timeShiftConfig (M : ZMod (L 0)) U) = U := by
  have h2M : (M : ZMod (L 0)) + (M : ZMod (L 0)) = 0 := by
    rw [← Nat.cast_add, show M + M = L 0 by omega, ZMod.natCast_self]
  rw [timeShiftConfig_add, h2M, timeShiftConfig_zero]

private theorem isFoldedBoundarySpatialLink_antipodal_iff {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    {M k : ℕ} (heven : L 0 = 2 * M) (hk1 : 1 ≤ k) (hkM : k < M) (e : Link4D L) :
    IsFoldedBoundarySpatialLink M (M - k) (timeShiftSite (M : ZMod (L 0)) e.1, e.2) ↔
      IsFoldedBoundarySpatialLink M k e := by
  have hlt : (e.1 0).val < 2 * M := by rw [← heven]; exact ZMod.val_lt (e.1 0)
  unfold IsFoldedBoundarySpatialLink
  dsimp only
  rw [val_timeShiftSite_half heven e.1]
  split_ifs <;> omega

private theorem not_isPastFoldedLink_antipodal_iff {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    {M k : ℕ} (heven : L 0 = 2 * M) (hk1 : 1 ≤ k) (hkM : k < M) (e : Link4D L) :
    ¬IsPastFoldedLink M (M - k) (timeShiftSite (M : ZMod (L 0)) e.1, e.2) ↔
      (IsPastFoldedLink M k e ∧ ¬IsFoldedBoundarySpatialLink M k e) := by
  have hlt : (e.1 0).val < 2 * M := by rw [← heven]; exact ZMod.val_lt (e.1 0)
  unfold IsPastFoldedLink IsFoldedBoundarySpatialLink
  dsimp only
  rw [val_timeShiftSite_half heven e.1]
  by_cases hμ : e.2 = 0
  · simp only [hμ, ↓reduceIte, ne_eq, not_true_eq_false, false_and, not_false_eq_true, and_true]
    split_ifs <;> omega
  · simp only [hμ, ↓reduceIte, ne_eq, not_false_eq_true, true_and]
    split_ifs <;> omega

private theorem shiftSite_timeShiftSite_comm {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (τ : ZMod (L 0)) (x : Site4D L) (μ : Fin 4) :
    shiftSite (timeShiftSite τ x) μ = timeShiftSite τ (shiftSite x μ) := by
  funext ν
  unfold shiftSite timeShiftSite
  by_cases hμ0 : μ = 0
  · subst hμ0
    by_cases hν0 : ν = 0
    · subst hν0; simp [add_right_comm]
    · simp [Function.update_of_ne hν0]
  · by_cases hν0 : ν = 0
    · subst hν0; simp [Function.update_of_ne (Ne.symm hμ0)]
    · by_cases hνμ : ν = μ
      · subst hνμ; simp [Function.update_of_ne hμ0]
      · simp [Function.update_of_ne hν0, Function.update_of_ne hνμ]

/-- **Past-to-Boundary Markov Conditional Gibbs Projection (`pastBoundaryTransfer`)**:
For `k = 0`, `IsPastFoldedLink M 0` is already the single 3D spatial slice `x_0 = 0`; for
`1 ≤ k < M` (`L 0 = 2 * M`), conjugates `compBoundaryTransfer M (M - k) β` by the antipodal
half-torus time shift `timeShiftConfig (M : ZMod (L 0))` to integrate out the strict past interior
`IsPastFoldedLink M k \ IsFoldedBoundarySpatialLink M k` onto `IsFoldedBoundarySpatialLink M k`. -/
noncomputable def pastBoundaryTransfer {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (M k : ℕ) (β : ℝ) (h : GaugeConfig N L → ℝ) (U : GaugeConfig N L) : ℝ :=
  if k = 0 then h U
  else
    compBoundaryTransfer M (M - k) β
      (fun W => h (timeShiftConfig (M : ZMod (L 0)) W))
      (timeShiftConfig (M : ZMod (L 0)) U)

theorem continuous_pastBoundaryTransfer {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (M k : ℕ) (β : ℝ) {h : GaugeConfig N L → ℝ} (hh : Continuous h) :
    Continuous (pastBoundaryTransfer M k β h) := by
  unfold pastBoundaryTransfer
  split_ifs with hk0
  · exact hh
  · exact (continuous_compBoundaryTransfer M (M - k) β
      (hh.comp (continuous_timeShiftConfig _))).comp (continuous_timeShiftConfig _)

theorem pastBoundaryTransfer_congr_boundary {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    {M k : ℕ} (heven : L 0 = 2 * M) (hk : k < M) (β : ℝ)
    {h : GaugeConfig N L → ℝ}
    (hh_supp : ∀ U₁ U₂ : GaugeConfig N L,
      (∀ e : Link4D L, IsPastFoldedLink M k e → U₁ e = U₂ e) → h U₁ = h U₂)
    {U₁ U₂ : GaugeConfig N L}
    (heq : ∀ e : Link4D L, IsFoldedBoundarySpatialLink M k e → U₁ e = U₂ e) :
    pastBoundaryTransfer M k β h U₁ = pastBoundaryTransfer M k β h U₂ := by
  unfold pastBoundaryTransfer
  split_ifs with hk0
  · subst hk0
    exact hh_supp U₁ U₂ fun e he => heq e ((isFoldedBoundarySpatialLink_zero_iff heven e).mpr he)
  · have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk0
    have hMk_lt : M - k < M := by omega
    have hMk1 : 1 ≤ M - k := by omega
    refine compBoundaryTransfer_congr_boundary heven hMk_lt β
      (f := fun W => h (timeShiftConfig (M : ZMod (L 0)) W)) ?_ ?_
    · intro W₁ W₂ hW
      refine hh_supp _ _ fun ⟨x, μ⟩ he => ?_
      rw [timeShiftConfig_apply, timeShiftConfig_apply]
      refine hW (timeShiftSite (M : ZMod (L 0)) x, μ) ?_
      by_cases hbd : IsFoldedBoundarySpatialLink M k (x, μ)
      · exact Or.inr ((isFoldedBoundarySpatialLink_antipodal_iff heven hk1 hk (x, μ)).mpr hbd)
      · exact Or.inl ((not_isPastFoldedLink_antipodal_iff heven hk1 hk (x, μ)).mpr ⟨he, hbd⟩)
    · intro ⟨x', μ'⟩ he'
      rw [timeShiftConfig_apply, timeShiftConfig_apply]
      refine heq (timeShiftSite (M : ZMod (L 0)) x', μ') ?_
      have hiff := isFoldedBoundarySpatialLink_antipodal_iff heven hMk1 hMk_lt (x', μ')
      simpa only [show M - (M - k) = k by omega] using hiff.mpr he'

theorem wilsonExpectation_pastBoundaryTransfer_mul {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    {M k : ℕ} (heven : L 0 = 2 * M) (hk : k < M) (β : ℝ)
    {h ψ : GaugeConfig N L → ℝ} (hh : Continuous h) (hψ : Continuous ψ)
    (hψ_supp : ∀ U₁ U₂ : GaugeConfig N L,
      (∀ e : Link4D L,
        (¬IsPastFoldedLink M k e ∨ IsFoldedBoundarySpatialLink M k e) → U₁ e = U₂ e) →
      ψ U₁ = ψ U₂) :
    wilsonExpectation N L β (fun U => pastBoundaryTransfer M k β h U * ψ U) =
      wilsonExpectation N L β (fun U => h U * ψ U) := by
  unfold pastBoundaryTransfer
  split_ifs with hk0
  · rfl
  · have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk0
    have hMk_lt : M - k < M := by omega
    let τ : ZMod (L 0) := (M : ZMod (L 0))
    let hS : GaugeConfig N L → ℝ := fun W => h (timeShiftConfig τ W)
    let ψS : GaugeConfig N L → ℝ := fun W => ψ (timeShiftConfig τ W)
    have hhS_cont : Continuous hS := hh.comp (continuous_timeShiftConfig τ)
    have hψS_cont : Continuous ψS := hψ.comp (continuous_timeShiftConfig τ)
    have hψS_past : ∀ W₁ W₂ : GaugeConfig N L,
        (∀ e' : Link4D L, IsPastFoldedLink M (M - k) e' → W₁ e' = W₂ e') → ψS W₁ = ψS W₂ := by
      intro W₁ W₂ hW
      refine hψ_supp _ _ fun ⟨x, μ⟩ he => ?_
      rw [timeShiftConfig_apply, timeShiftConfig_apply]
      refine hW (timeShiftSite τ x, μ) ?_
      by_contra hnot
      have hstrict := (not_isPastFoldedLink_antipodal_iff heven hk1 hk (x, μ)).mp hnot
      rcases he with hnp | hbd
      · exact hnp hstrict.1
      · exact hstrict.2 hbd
    have hrewL : (fun U : GaugeConfig N L => compBoundaryTransfer M (M - k) β hS (timeShiftConfig τ U) * ψ U) =
        fun U => (fun W => compBoundaryTransfer M (M - k) β hS W * ψS W) (timeShiftConfig τ U) := by
      funext U; dsimp only [ψS]; rw [timeShiftConfig_half_involutive heven U]
    have hrewR : (fun U : GaugeConfig N L => (fun W => hS W * ψS W) (timeShiftConfig τ U)) =
        fun U => h U * ψ U := by
      funext U; dsimp only [hS, ψS]; rw [timeShiftConfig_half_involutive heven U]
    rw [hrewL, wilsonExpectation_timeShiftConfig β τ
        (fun W => compBoundaryTransfer M (M - k) β hS W * ψS W),
      wilsonExpectation_compBoundaryTransfer_mul heven hMk_lt β hhS_cont hψS_cont hψS_past,
      ← wilsonExpectation_timeShiftConfig β τ (fun W => hS W * ψS W), hrewR]

theorem wilsonExpectation_pastBoundaryTransfer {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    {M k : ℕ} (heven : L 0 = 2 * M) (hk : k < M) (β : ℝ)
    {h : GaugeConfig N L → ℝ} (hh : Continuous h) :
    wilsonExpectation N L β (pastBoundaryTransfer M k β h) = wilsonExpectation N L β h := by
  have h1 := wilsonExpectation_pastBoundaryTransfer_mul heven hk β hh
    (ψ := fun _ => 1) continuous_const (fun _ _ _ => rfl)
  simpa only [mul_one] using h1

private theorem wilsonVariance_timeShiftConfig_local {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (β : ℝ) (τ : ZMod (L 0)) (f : GaugeConfig N L → ℝ) :
    wilsonVariance N L β (fun U => f (timeShiftConfig τ U)) = wilsonVariance N L β f := by
  unfold wilsonVariance
  rw [wilsonExpectation_timeShiftConfig β τ f]
  exact wilsonExpectation_timeShiftConfig β τ (fun U => (f U - wilsonExpectation N L β f) ^ 2)

theorem wilsonVariance_pastBoundaryTransfer_le {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    {M k : ℕ} (heven : L 0 = 2 * M) (hk : k < M) (β : ℝ)
    {h : GaugeConfig N L → ℝ} (hh : Continuous h) :
    wilsonVariance N L β (pastBoundaryTransfer M k β h) ≤ wilsonVariance N L β h := by
  unfold pastBoundaryTransfer
  split_ifs with hk0
  · exact le_rfl
  · have hMk_lt : M - k < M := by omega
    let τ : ZMod (L 0) := (M : ZMod (L 0))
    let hS : GaugeConfig N L → ℝ := fun W => h (timeShiftConfig τ W)
    have hhS_cont : Continuous hS := hh.comp (continuous_timeShiftConfig τ)
    have hv1 : wilsonVariance N L β (fun U => compBoundaryTransfer M (M - k) β hS (timeShiftConfig τ U)) =
        wilsonVariance N L β (compBoundaryTransfer M (M - k) β hS) :=
      wilsonVariance_timeShiftConfig_local β τ (compBoundaryTransfer M (M - k) β hS)
    have hv2 : wilsonVariance N L β hS = wilsonVariance N L β h :=
      wilsonVariance_timeShiftConfig_local β τ h
    rw [hv1]
    exact le_trans (wilsonVariance_compBoundaryTransfer_le heven hMk_lt β hhS_cont) (le_of_eq hv2)

theorem pastBoundaryTransfer_gaugeTransform {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    {M k : ℕ} (heven : L 0 = 2 * M) (hk : k < M) (β : ℝ)
    {h : GaugeConfig N L → ℝ} (hh : Continuous h)
    (hgauge : ∀ (γ : Site4D L → SUN N) (U : GaugeConfig N L), h (gaugeTransform γ U) = h U)
    (γ : Site4D L → SUN N) (U : GaugeConfig N L) :
    pastBoundaryTransfer M k β h (gaugeTransform γ U) = pastBoundaryTransfer M k β h U := by
  unfold pastBoundaryTransfer
  split_ifs with hk0
  · exact hgauge γ U
  · have hMk_lt : M - k < M := by omega
    let τ : ZMod (L 0) := (M : ZMod (L 0))
    let hS : GaugeConfig N L → ℝ := fun W => h (timeShiftConfig τ W)
    have hhS_cont : Continuous hS := hh.comp (continuous_timeShiftConfig τ)
    have hcomm : ∀ (ξ : Site4D L → SUN N) (W : GaugeConfig N L),
        timeShiftConfig τ (gaugeTransform ξ W) =
          gaugeTransform (fun x => ξ (timeShiftSite τ x)) (timeShiftConfig τ W) := by
      intro ξ W
      funext ⟨x, μ⟩
      rw [timeShiftConfig_apply]
      dsimp only [gaugeTransform]
      rw [timeShiftConfig_apply, shiftSite_timeShiftSite_comm]
    have hhS_gauge : ∀ (ξ : Site4D L → SUN N) (W : GaugeConfig N L),
        hS (gaugeTransform ξ W) = hS W := by
      intro ξ W
      dsimp only [hS]
      rw [hcomm ξ W]
      exact hgauge _ _
    rw [hcomm γ U]
    exact compBoundaryTransfer_gaugeTransform heven hMk_lt β hhS_cont hhS_gauge _ _

/-- **Exact Two-Sided Markov Boundary-Slice Covariance Preservation (`k₁ ≤ k₂ < M`)**:
For every continuous `h` supported on `IsPastFoldedLink M k₁` and every continuous `g` supported on
`¬IsPastFoldedLink M k₂` (`k₁ ≤ k₂ < M`, `L 0 = 2 * M`), projecting `h` onto the 3D spatial boundary
`IsFoldedBoundarySpatialLink M k₁` and `g` onto the 3D spatial boundary
`IsFoldedBoundarySpatialLink M k₂` preserves `wilsonCovariance` identically. -/
theorem wilsonCovariance_past_comp_boundaryTransfer_eq {N : ℕ}
    {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] {M k₁ k₂ : ℕ}
    (heven : L 0 = 2 * M) (hk12 : k₁ ≤ k₂) (hk2 : k₂ < M) (β : ℝ)
    {h g : GaugeConfig N L → ℝ} (hh : Continuous h) (hg : Continuous g)
    (hh_supp : ∀ U₁ U₂ : GaugeConfig N L,
      (∀ e : Link4D L, IsPastFoldedLink M k₁ e → U₁ e = U₂ e) → h U₁ = h U₂)
    (hg_supp : ∀ U₁ U₂ : GaugeConfig N L,
      (∀ e : Link4D L, ¬IsPastFoldedLink M k₂ e → U₁ e = U₂ e) → g U₁ = g U₂) :
    wilsonCovariance N L β
        (pastBoundaryTransfer M k₁ β h) (compBoundaryTransfer M k₂ β g) =
      wilsonCovariance N L β h g := by
  have hk1 : k₁ < M := lt_of_le_of_lt hk12 hk2
  let hB := pastBoundaryTransfer M k₁ β h
  let gB := compBoundaryTransfer M k₂ β g
  have hhB_cont : Continuous hB := continuous_pastBoundaryTransfer M k₁ β hh
  have hgB_cont : Continuous gB := continuous_compBoundaryTransfer M k₂ β hg
  have hμh : wilsonExpectation N L β hB = wilsonExpectation N L β h :=
    wilsonExpectation_pastBoundaryTransfer heven hk1 β hh
  have hμg : wilsonExpectation N L β gB = wilsonExpectation N L β g :=
    wilsonExpectation_compBoundaryTransfer heven hk2 β hg
  set μh : ℝ := wilsonExpectation N L β h
  set μg : ℝ := wilsonExpectation N L β g
  have hhB_supp_k2 : ∀ U₁ U₂ : GaugeConfig N L,
      (∀ e : Link4D L, IsPastFoldedLink M k₂ e → U₁ e = U₂ e) →
      (hB U₁ - μh) = (hB U₂ - μh) := by
    intro U₁ U₂ heq
    have hbd : hB U₁ = hB U₂ :=
      pastBoundaryTransfer_congr_boundary heven hk1 β hh_supp fun e he =>
        heq e (IsPastFoldedLink.mono hk12 he.isPastFoldedLink)
    rw [hbd]
  have hg_supp_k1 : ∀ U₁ U₂ : GaugeConfig N L,
      (∀ e : Link4D L,
        (¬IsPastFoldedLink M k₁ e ∨ IsFoldedBoundarySpatialLink M k₁ e) → U₁ e = U₂ e) →
      (g U₁ - μg) = (g U₂ - μg) := by
    intro U₁ U₂ heq
    have hg_eq : g U₁ = g U₂ :=
      hg_supp U₁ U₂ fun e he2 =>
        heq e (Or.inl fun he1 => he2 (IsPastFoldedLink.mono hk12 he1))
    rw [hg_eq]
  let hBm : GaugeConfig N L → ℝ := fun U => hB U - μh
  let gm : GaugeConfig N L → ℝ := fun U => g U - μg
  have hhBm_cont : Continuous hBm := hhB_cont.sub continuous_const
  have hgm_cont : Continuous gm := hg.sub continuous_const
  have hstep1 :
      wilsonExpectation N L β (fun U => hBm U * (gB U - μg)) =
        wilsonExpectation N L β (fun U => hBm U * gm U) := by
    have ht := wilsonExpectation_compBoundaryTransfer_mul heven hk2 β hg
      (ψ := hBm) hhBm_cont hhB_supp_k2
    have hexpL : (fun U : GaugeConfig N L => hBm U * (gB U - μg)) =
        fun U => gB U * hBm U + (-μg) * hBm U := by funext U; ring
    have hexpR : (fun U : GaugeConfig N L => hBm U * gm U) =
        fun U => g U * hBm U + (-μg) * hBm U := by funext U; dsimp only [gm]; ring
    rw [hexpL, hexpR,
      wilsonExpectation_add β
        (f := fun U => gB U * hBm U) (g := fun U => (-μg) * hBm U)
        (hgB_cont.mul hhBm_cont) (continuous_const.mul hhBm_cont),
      wilsonExpectation_add β
        (f := fun U => g U * hBm U) (g := fun U => (-μg) * hBm U)
        (hg.mul hhBm_cont) (continuous_const.mul hhBm_cont),
      ht]
  have hstep2 :
      wilsonExpectation N L β (fun U => hBm U * gm U) =
        wilsonExpectation N L β (fun U => (h U - μh) * gm U) := by
    have ht := wilsonExpectation_pastBoundaryTransfer_mul heven hk1 β hh
      (ψ := gm) hgm_cont hg_supp_k1
    have hexpL : (fun U : GaugeConfig N L => hBm U * gm U) =
        fun U => hB U * gm U + (-μh) * gm U := by funext U; dsimp only [hBm]; ring
    have hexpR : (fun U : GaugeConfig N L => (h U - μh) * gm U) =
        fun U => h U * gm U + (-μh) * gm U := by funext U; ring
    rw [hexpL, hexpR,
      wilsonExpectation_add β
        (f := fun U => hB U * gm U) (g := fun U => (-μh) * gm U)
        (hhB_cont.mul hgm_cont) (continuous_const.mul hgm_cont),
      wilsonExpectation_add β
        (f := fun U => h U * gm U) (g := fun U => (-μh) * gm U)
        (hh.mul hgm_cont) (continuous_const.mul hgm_cont),
      ht]
  unfold wilsonCovariance
  change wilsonExpectation N L β (fun U => (hB U - wilsonExpectation N L β hB) *
      (gB U - wilsonExpectation N L β gB)) =
    wilsonExpectation N L β (fun U => (h U - μh) * gm U)
  rw [hμh, hμg]
  exact hstep1.trans hstep2

/-- One-sided past boundary projection preserves Gibbs covariance whenever `g` has no dependence on
the strict past interior `IsPastFoldedLink M k₁ \ IsFoldedBoundarySpatialLink M k₁` (`k₁ < M`,
including when `g` lives at the midpoint `x_0 = M`). -/
theorem wilsonCovariance_pastBoundaryTransfer_left_eq {N : ℕ}
    {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] {M k₁ : ℕ}
    (heven : L 0 = 2 * M) (hk1 : k₁ < M) (β : ℝ)
    {h g : GaugeConfig N L → ℝ} (hh : Continuous h) (hg : Continuous g)
    (hg_supp : ∀ U₁ U₂ : GaugeConfig N L,
      (∀ e : Link4D L,
        (¬IsPastFoldedLink M k₁ e ∨ IsFoldedBoundarySpatialLink M k₁ e) → U₁ e = U₂ e) →
      g U₁ = g U₂) :
    wilsonCovariance N L β (pastBoundaryTransfer M k₁ β h) g =
      wilsonCovariance N L β h g := by
  let hB := pastBoundaryTransfer M k₁ β h
  have hhB_cont : Continuous hB := continuous_pastBoundaryTransfer M k₁ β hh
  have hμh : wilsonExpectation N L β hB = wilsonExpectation N L β h :=
    wilsonExpectation_pastBoundaryTransfer heven hk1 β hh
  set μh : ℝ := wilsonExpectation N L β h
  set μg : ℝ := wilsonExpectation N L β g
  let gm : GaugeConfig N L → ℝ := fun U => g U - μg
  have hgm_cont : Continuous gm := hg.sub continuous_const
  have hgm_supp : ∀ U₁ U₂ : GaugeConfig N L,
      (∀ e : Link4D L,
        (¬IsPastFoldedLink M k₁ e ∨ IsFoldedBoundarySpatialLink M k₁ e) → U₁ e = U₂ e) →
      gm U₁ = gm U₂ := fun U₁ U₂ heq => by
    dsimp only [gm]; rw [hg_supp U₁ U₂ heq]
  have ht := wilsonExpectation_pastBoundaryTransfer_mul heven hk1 β hh
    (ψ := gm) hgm_cont hgm_supp
  unfold wilsonCovariance
  rw [hμh]
  change wilsonExpectation N L β (fun U => (hB U - μh) * gm U) =
    wilsonExpectation N L β (fun U => (h U - μh) * gm U)
  have hexpL : (fun U : GaugeConfig N L => (hB U - μh) * gm U) =
      fun U => hB U * gm U + (-μh) * gm U := by funext U; ring
  have hexpR : (fun U : GaugeConfig N L => (h U - μh) * gm U) =
      fun U => h U * gm U + (-μh) * gm U := by funext U; ring
  rw [hexpL, hexpR,
    wilsonExpectation_add β
      (f := fun U => hB U * gm U) (g := fun U => (-μh) * gm U)
      (hhB_cont.mul hgm_cont) (continuous_const.mul hgm_cont),
    wilsonExpectation_add β
      (f := fun U => h U * gm U) (g := fun U => (-μh) * gm U)
      (hh.mul hgm_cont) (continuous_const.mul hgm_cont),
    ht]

/-- One-sided complement boundary projection preserves Gibbs covariance with any past-supported `φ`
(`k₂ < M`), requiring **no** support restriction on `g`. -/
theorem wilsonCovariance_compBoundaryTransfer_right_eq {N : ℕ}
    {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] {M k₂ : ℕ}
    (heven : L 0 = 2 * M) (hk2 : k₂ < M) (β : ℝ)
    {φ g : GaugeConfig N L → ℝ} (hφ : Continuous φ) (hg : Continuous g)
    (hφ_supp : ∀ U₁ U₂ : GaugeConfig N L,
      (∀ e : Link4D L, IsPastFoldedLink M k₂ e → U₁ e = U₂ e) → φ U₁ = φ U₂) :
    wilsonCovariance N L β φ (compBoundaryTransfer M k₂ β g) =
      wilsonCovariance N L β φ g := by
  let gB := compBoundaryTransfer M k₂ β g
  have hgB_cont : Continuous gB := continuous_compBoundaryTransfer M k₂ β hg
  have hμg : wilsonExpectation N L β gB = wilsonExpectation N L β g :=
    wilsonExpectation_compBoundaryTransfer heven hk2 β hg
  set μφ : ℝ := wilsonExpectation N L β φ
  set μg : ℝ := wilsonExpectation N L β g
  let φm : GaugeConfig N L → ℝ := fun U => φ U - μφ
  have hφm_cont : Continuous φm := hφ.sub continuous_const
  have hφm_supp : ∀ U₁ U₂ : GaugeConfig N L,
      (∀ e : Link4D L, IsPastFoldedLink M k₂ e → U₁ e = U₂ e) → φm U₁ = φm U₂ :=
    fun U₁ U₂ heq => by dsimp only [φm]; rw [hφ_supp U₁ U₂ heq]
  have ht := wilsonExpectation_compBoundaryTransfer_mul heven hk2 β hg
    (ψ := φm) hφm_cont hφm_supp
  unfold wilsonCovariance
  rw [hμg]
  change wilsonExpectation N L β (fun U => φm U * (gB U - μg)) =
    wilsonExpectation N L β (fun U => φm U * (g U - μg))
  have hexpL : (fun U : GaugeConfig N L => φm U * (gB U - μg)) =
      fun U => gB U * φm U + (-μg) * φm U := by funext U; ring
  have hexpR : (fun U : GaugeConfig N L => φm U * (g U - μg)) =
      fun U => g U * φm U + (-μg) * φm U := by funext U; ring
  rw [hexpL, hexpR,
    wilsonExpectation_add β
      (f := fun U => gB U * φm U) (g := fun U => (-μg) * φm U)
      (hgB_cont.mul hφm_cont) (continuous_const.mul hφm_cont),
    wilsonExpectation_add β
      (f := fun U => g U * φm U) (g := fun U => (-μg) * φm U)
      (hg.mul hφm_cont) (continuous_const.mul hφm_cont),
    ht]

/-- At the torus midpoint `k = M` (`L 0 = 2 * M`), `IsPastFoldedLink M M` covers all 4D links
(`¬IsPastFoldedLink M M` is empty). -/
theorem isPastFoldedLink_self {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    {M : ℕ} (heven : L 0 = 2 * M) (e : Link4D L) :
    IsPastFoldedLink M M e := by
  have hlt : (e.1 0).val < 2 * M := by rw [← heven]; exact ZMod.val_lt (e.1 0)
  unfold IsPastFoldedLink
  split_ifs <;> omega

/-- At the torus midpoint `k = M`, the folded spatial boundary `IsFoldedBoundarySpatialLink M M`
collapses to the single 3D spatial slice `(e.1 0).val = M` (`e.2 ≠ 0`). -/
theorem isFoldedBoundarySpatialLink_midpoint_iff {M : ℕ} {L : Fin 4 → ℕ} (e : Link4D L) :
    IsFoldedBoundarySpatialLink M M e ↔ (e.2 ≠ 0 ∧ (e.1 0).val = M) := by
  unfold IsFoldedBoundarySpatialLink
  constructor
  · rintro ⟨hμ, h⟩; refine ⟨hμ, ?_⟩; omega
  · rintro ⟨hμ, h⟩; exact ⟨hμ, Or.inl h⟩

/-- Single-slice 3D spatial `SU(N)` gauge action acting solely on spatial links at Euclidean time
`(e.1 0).val = t` and leaving all other spatial slices and all temporal links untouched. -/
def singleSliceGaugeTransform {N : ℕ} {L : Fin 4 → ℕ}
    (t : ℕ) (γs : Site4D L → SUN N) (U : GaugeConfig N L) : GaugeConfig N L :=
  fun e =>
    if e.2 ≠ 0 ∧ (e.1 0).val = t then
      γs e.1 * U e * (γs (shiftSite e.1 e.2))⁻¹
    else U e

/-- **Decoupled Two-Slice `G_3D × G_3D` Gauge Invariance on Folded Spatial Boundary Collars**:
Every globally `SU(N)` gauge-invariant observable `f` supported on `IsFoldedBoundarySpatialLink M k`
is **independently** invariant under 3D spatial gauge transformations acting on a single slice `t`
(holding the complementary slice of the folded collar fixed when `1 ≤ k < M`), although `f` may
still be a nonlinear joint function of both slices `(x_0 = k, x_0 = 2M - k)` evaluated under the
full 4D Wilson Gibbs measure. -/
theorem isFoldedBoundarySpatialLink_singleSliceGaugeTransform {N : ℕ} {L : Fin 4 → ℕ}
    {M k t : ℕ} {f : GaugeConfig N L → ℝ}
    (hfg : ∀ (γ : Site4D L → SUN N) (U : GaugeConfig N L), f (gaugeTransform γ U) = f U)
    (hf_supp : ∀ U₁ U₂ : GaugeConfig N L,
      (∀ e : Link4D L, IsFoldedBoundarySpatialLink M k e → U₁ e = U₂ e) → f U₁ = f U₂)
    (γs : Site4D L → SUN N) (U : GaugeConfig N L) :
    f (singleSliceGaugeTransform t γs U) = f U := by
  let γ : Site4D L → SUN N := fun x => if (x 0).val = t then γs x else 1
  have hcong : f (singleSliceGaugeTransform t γs U) = f (gaugeTransform γ U) := by
    refine hf_supp _ _ fun ⟨x, μ⟩ he => ?_
    have hμ : μ ≠ 0 := he.1
    have hsh0 : shiftSite x μ 0 = x 0 := by
      unfold shiftSite; exact Function.update_of_ne hμ.symm _ x
    unfold singleSliceGaugeTransform gaugeTransform
    dsimp only [γ]
    rw [hsh0]
    by_cases hxt : (x 0).val = t
    · simp [hμ, hxt]
    · simp [hxt]
  rw [hcong, hfg γ U]

private def prevTimeSite {L : Fin 4 → ℕ} (x : Site4D L) : Site4D L :=
  Function.update x 0 (x 0 - 1)

private theorem prevTimeSite_shiftSite_zero {L : Fin 4 → ℕ} (x : Site4D L) :
    prevTimeSite (shiftSite x 0) = x := by
  ext μ
  unfold prevTimeSite shiftSite
  by_cases hμ : μ = 0
  · subst hμ; simp
  · simp [Function.update_of_ne hμ]

private def crownAxialGauge (M m : ℕ) {N : ℕ} {L : Fin 4 → ℕ}
    (U : GaugeConfig N L) (x : Site4D L) : SUN N :=
  if (x 0).val = m then (U (x, 0))⁻¹
  else if (x 0).val + m = 2 * M then U (prevTimeSite x, 0)
  else 1

/-- **Temporal-Crown Local Axial Gauge Elimination (`2 ≤ k₂ ≤ M`)**:
Because `¬IsPastFoldedLink M (k₂ - 1)` contains **no** spatial links on the outer slices
`x_0 = k₂ - 1` and `x_0 = 2M - k₂ + 1` (which are disjoint whenever `2 ≤ k₂ ≤ M`), all temporal
links connecting `k₂ - 1 → k₂` and `2M - k₂ → 2M - k₂ + 1` meet degree-1 pendant vertices in the
support of `¬IsPastFoldedLink M (k₂ - 1)` and are simultaneously gauged to `1` by `crownAxialGauge`.
Consequently, **every** globally `SU(N)` gauge-invariant observable `g` supported on
`¬IsPastFoldedLink M (k₂ - 1)` depends exclusively on
`(¬IsPastFoldedLink M k₂) ∪ IsFoldedBoundarySpatialLink M k₂`. -/
theorem gaugeInvariant_congr_comp_and_boundary_of_not_past_pred {N : ℕ}
    {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] {M k₂ : ℕ}
    (heven : L 0 = 2 * M) (hk2_ge : 2 ≤ k₂) (hk2_le : k₂ ≤ M)
    {g : GaugeConfig N L → ℝ}
    (hgg : ∀ (γ : Site4D L → SUN N) (U : GaugeConfig N L), g (gaugeTransform γ U) = g U)
    (hg_supp : ∀ U₁ U₂ : GaugeConfig N L,
      (∀ e : Link4D L, ¬IsPastFoldedLink M (k₂ - 1) e → U₁ e = U₂ e) → g U₁ = g U₂)
    {U₁ U₂ : GaugeConfig N L}
    (heq : ∀ e : Link4D L,
      (¬IsPastFoldedLink M k₂ e ∨ IsFoldedBoundarySpatialLink M k₂ e) → U₁ e = U₂ e) :
    g U₁ = g U₂ := by
  set m : ℕ := k₂ - 1
  have hm1 : 1 ≤ m := by omega
  have hmM : m < M := by omega
  have hmk2 : m + 1 = k₂ := by omega
  rw [← hgg (crownAxialGauge M m U₁) U₁, ← hgg (crownAxialGauge M m U₂) U₂]
  refine hg_supp _ _ fun ⟨x, μ⟩ he => ?_
  have hx_lt : (x 0).val < 2 * M := by rw [← heven]; exact ZMod.val_lt (x 0)
  by_cases hμ : μ = 0
  · subst hμ
    have he_bounds : m ≤ (x 0).val ∧ (x 0).val + m < 2 * M := by
      unfold IsPastFoldedLink at he
      simp only [↓reduceIte] at he
      omega
    have hsh_val : (shiftSite x 0 0).val = (x 0).val + 1 := by
      have hlt1 : (x 0).val + 1 < L 0 := by omega
      simp only [shiftSite, Function.update_self, zmod_val_add_one_boundary, hlt1, ↓reduceIte]
    have hval_crown : ∀ U : GaugeConfig N L,
        gaugeTransform (crownAxialGauge M m U) U (x, 0) =
          if (x 0).val = m ∨ (x 0).val + m + 1 = 2 * M then 1 else U (x, 0) := by
      intro U
      by_cases hxm : (x 0).val = m
      · have hsh_ne1 : (shiftSite x 0 0).val ≠ m := by omega
        have hsh_ne2 : (shiftSite x 0 0).val + m ≠ 2 * M := by omega
        simp [gaugeTransform, crownAxialGauge, hxm, hsh_ne1, hsh_ne2]
      · by_cases hx2 : (x 0).val + m + 1 = 2 * M
        · have hx_ne2 : (x 0).val + m ≠ 2 * M := by omega
          have hsh_ne1 : (shiftSite x 0 0).val ≠ m := by omega
          have hsh_eq2 : (shiftSite x 0 0).val + m = 2 * M := by omega
          simp [gaugeTransform, crownAxialGauge, hxm, hx2, hx_ne2, hsh_ne1, hsh_eq2,
            prevTimeSite_shiftSite_zero]
        · have hx_ne2 : (x 0).val + m ≠ 2 * M := by omega
          have hsh_ne1 : (shiftSite x 0 0).val ≠ m := by omega
          have hsh_ne2 : (shiftSite x 0 0).val + m ≠ 2 * M := by omega
          simp [gaugeTransform, crownAxialGauge, hxm, hx2, hx_ne2, hsh_ne1, hsh_ne2]
    rw [hval_crown U₁, hval_crown U₂]
    split_ifs with hcrown
    · rfl
    · refine heq (x, 0) (Or.inl ?_)
      rw [← hmk2]
      unfold IsPastFoldedLink
      simp only [↓reduceIte]
      omega
  · have he_bounds : m < (x 0).val ∧ (x 0).val + m < 2 * M := by
      unfold IsPastFoldedLink at he
      simp only [hμ, ↓reduceIte] at he
      omega
    have hsh0 : shiftSite x μ 0 = x 0 := by
      unfold shiftSite; exact Function.update_of_ne (Ne.symm hμ) _ x
    have hx_ne1 : (x 0).val ≠ m := by omega
    have hx_ne2 : (x 0).val + m ≠ 2 * M := by omega
    have hval_sp : ∀ U : GaugeConfig N L,
        gaugeTransform (crownAxialGauge M m U) U (x, μ) = U (x, μ) := by
      intro U
      unfold gaugeTransform crownAxialGauge
      dsimp only
      rw [hsh0]
      simp [hx_ne1, hx_ne2]
    rw [hval_sp U₁, hval_sp U₂]
    refine heq (x, μ) ?_
    rw [← hmk2]
    by_cases hbd : (x 0).val = m + 1 ∨ (x 0).val + (m + 1) = 2 * M
    · exact Or.inr ⟨hμ, hbd⟩
    · refine Or.inl ?_
      unfold IsPastFoldedLink
      simp only [hμ, ↓reduceIte]
      omega

/-- **Midpoint Endpoint Reduction (`k₂ = M`, `2 ≤ M`)**:
At the torus midpoint `k₂ = M` (`L 0 = 2 * M`), every globally `SU(N)` gauge-invariant observable `g`
supported on `¬IsPastFoldedLink M (M - 1)` depends **exclusively** on the single midpoint 3D spatial
slice `IsFoldedBoundarySpatialLink M M` (`x_0 = M`), with all `2 * L 1 * L 2 * L 3` adjacent
temporal links (`M - 1 → M` and `M → M + 1`) gauged away simultaneously. -/
theorem gaugeInvariant_congr_midpointSpatialSlice_of_not_past_pred {N : ℕ}
    {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] {M : ℕ}
    (heven : L 0 = 2 * M) (hM : 2 ≤ M)
    {g : GaugeConfig N L → ℝ}
    (hgg : ∀ (γ : Site4D L → SUN N) (U : GaugeConfig N L), g (gaugeTransform γ U) = g U)
    (hg_supp : ∀ U₁ U₂ : GaugeConfig N L,
      (∀ e : Link4D L, ¬IsPastFoldedLink M (M - 1) e → U₁ e = U₂ e) → g U₁ = g U₂)
    {U₁ U₂ : GaugeConfig N L}
    (heq : ∀ e : Link4D L, IsFoldedBoundarySpatialLink M M e → U₁ e = U₂ e) :
    g U₁ = g U₂ := by
  refine gaugeInvariant_congr_comp_and_boundary_of_not_past_pred heven hM le_rfl hgg hg_supp
    fun e he => ?_
  rcases he with hnp | hbd
  · exact absurd (isPastFoldedLink_self heven e) hnp
  · exact heq e hbd

/-- **Pure 3D Spatial-Boundary-Slice Gauge-Invariant Covariance–Variance Decay**:
Bounds `Cov_β(h, g)² ≤ q² * Var_β(h) * Var_β(g)` under the 4D `SU(N)` Wilson measure **exclusively**
for continuous globally `SU(N)` gauge-invariant observables `(h, g)` supported on the two pure 3D
spatial boundary collars `IsFoldedBoundarySpatialLink M k₁` and `IsFoldedBoundarySpatialLink M k₂`,
eliminating all temporal-link observables and all 4D bulk degrees of freedom outside those collars.
(Note: at `k = 0` and `k = M`, `IsFoldedBoundarySpatialLink M k` is a single 3D spatial slice
`x_0 = 0` or `x_0 = M`; at interior radii `1 ≤ k < M`, it consists of the two spatial slices
`x_0 = k` and `x_0 = 2M - k`, and `h` or `g` may depend jointly on both slices of its collar.) -/
def HasSpatialBoundarySliceCovarianceDecay (N : ℕ) (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)]
    (M k₁ k₂ : ℕ) (β q : ℝ) : Prop :=
  ∀ (h g : GaugeConfig N L → ℝ), Continuous h → Continuous g →
    (∀ (γ : Site4D L → SUN N) (U : GaugeConfig N L), h (gaugeTransform γ U) = h U) →
    (∀ (γ : Site4D L → SUN N) (U : GaugeConfig N L), g (gaugeTransform γ U) = g U) →
    (∀ U₁ U₂ : GaugeConfig N L,
      (∀ e : Link4D L, IsFoldedBoundarySpatialLink M k₁ e → U₁ e = U₂ e) → h U₁ = h U₂) →
    (∀ U₁ U₂ : GaugeConfig N L,
      (∀ e : Link4D L, IsFoldedBoundarySpatialLink M k₂ e → U₁ e = U₂ e) → g U₁ = g U₂) →
    (wilsonCovariance N L β h g) ^ 2 ≤
      q ^ 2 * wilsonVariance N L β h * wilsonVariance N L β g

/-- **Exact Sufficiency of Pure 3D Spatial-Boundary-Slice Covariance Decay at Full Separation `ℓ`
for 4D Bulk `HasCenteredGaugeInvariantSlabCovarianceDecay` (`ℓ ≥ 2`)**:
Combining `crownAxialGauge` temporal-link elimination on `¬IsPastFoldedLink M ((s + 1) * ℓ - 1)`
with Markov conditional Gibbs projections (`pastBoundaryTransfer`, and `compBoundaryTransfer` when
`(s + 1) * ℓ < M` or direct midpoint collapse when `(s + 1) * ℓ = M`) upgrades pure 3D
spatial-boundary-slice covariance decay at **full separation `ℓ`** (`s * ℓ` to `(s + 1) * ℓ`)
directly to `HasCenteredGaugeInvariantSlabCovarianceDecay N L M ℓ β q`. -/
theorem hasCenteredGaugeInvariantSlabCovarianceDecay_of_spatialBoundarySlices {N : ℕ}
    {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] {M ℓ : ℕ}
    (heven : L 0 = 2 * M) (hℓ : 2 ≤ ℓ) (β q : ℝ)
    (hspatial : ∀ s : ℕ, (s + 1) * ℓ ≤ M →
      HasSpatialBoundarySliceCovarianceDecay N L M (s * ℓ) ((s + 1) * ℓ) β q) :
    HasCenteredGaugeInvariantSlabCovarianceDecay N L M ℓ β q := by
  intro s hs h g hh hg hhg hgg hh_supp hg_supp
  set k₁ : ℕ := s * ℓ
  set k₂ : ℕ := (s + 1) * ℓ
  have hk2_eq : k₂ = s * ℓ + ℓ := Nat.succ_mul s ℓ
  have hk2_pred : k₂ - 1 = s * ℓ + ℓ - 1 := by rw [hk2_eq]
  have hk2_ge : 2 ≤ k₂ := by omega
  have hk1_lt_M : k₁ < M := by omega
  have hk1_le_pred : k₁ ≤ s * ℓ + ℓ - 1 := by omega
  let hB := pastBoundaryTransfer M k₁ β h
  have hhB_cont : Continuous hB := continuous_pastBoundaryTransfer M k₁ β hh
  have hhB_gauge : ∀ (γ : Site4D L → SUN N) (U : GaugeConfig N L),
      hB (gaugeTransform γ U) = hB U :=
    pastBoundaryTransfer_gaugeTransform heven hk1_lt_M β hh hhg
  have hhB_bd : ∀ U₁ U₂ : GaugeConfig N L,
      (∀ e : Link4D L, IsFoldedBoundarySpatialLink M k₁ e → U₁ e = U₂ e) → hB U₁ = hB U₂ :=
    fun _ _ heq => pastBoundaryTransfer_congr_boundary heven hk1_lt_M β hh_supp heq
  have hg_supp_k1 : ∀ U₁ U₂ : GaugeConfig N L,
      (∀ e : Link4D L,
        (¬IsPastFoldedLink M k₁ e ∨ IsFoldedBoundarySpatialLink M k₁ e) → U₁ e = U₂ e) →
      g U₁ = g U₂ := fun U₁ U₂ heq =>
    hg_supp U₁ U₂ fun e he2 =>
      heq e (Or.inl fun he1 => he2 (IsPastFoldedLink.mono hk1_le_pred he1))
  have hcov_past : wilsonCovariance N L β hB g = wilsonCovariance N L β h g :=
    wilsonCovariance_pastBoundaryTransfer_left_eq heven hk1_lt_M β hh hg hg_supp_k1
  have hvar_h : wilsonVariance N L β hB ≤ wilsonVariance N L β h :=
    wilsonVariance_pastBoundaryTransfer_le heven hk1_lt_M β hh
  have hVhB_nn : 0 ≤ wilsonVariance N L β hB := by
    unfold wilsonVariance wilsonExpectation
    exact div_nonneg
      (integral_nonneg fun U => mul_nonneg (sq_nonneg _) (le_of_lt (boltzmannWeight_pos β U)))
      (le_of_lt (partitionFunction_pos N L β))
  have hVg_nn : 0 ≤ wilsonVariance N L β g := by
    unfold wilsonVariance wilsonExpectation
    exact div_nonneg
      (integral_nonneg fun U => mul_nonneg (sq_nonneg _) (le_of_lt (boltzmannWeight_pos β U)))
      (le_of_lt (partitionFunction_pos N L β))
  have hVh_nn : 0 ≤ wilsonVariance N L β h := le_trans hVhB_nn hvar_h
  have hg_pred : ∀ U₁ U₂ : GaugeConfig N L,
      (∀ e : Link4D L, ¬IsPastFoldedLink M (k₂ - 1) e → U₁ e = U₂ e) → g U₁ = g U₂ := by
    simpa only [hk2_pred] using hg_supp
  by_cases hk2_lt : k₂ < M
  · have hk12 : k₁ ≤ k₂ := by omega
    let gB := compBoundaryTransfer M k₂ β g
    have hgB_cont : Continuous gB := continuous_compBoundaryTransfer M k₂ β hg
    have hgB_gauge : ∀ (γ : Site4D L → SUN N) (U : GaugeConfig N L),
        gB (gaugeTransform γ U) = gB U :=
      compBoundaryTransfer_gaugeTransform heven hk2_lt β hg hgg
    have hg_crown : ∀ U₁ U₂ : GaugeConfig N L,
        (∀ e : Link4D L,
          (¬IsPastFoldedLink M k₂ e ∨ IsFoldedBoundarySpatialLink M k₂ e) → U₁ e = U₂ e) →
        g U₁ = g U₂ := fun _ _ heq =>
      gaugeInvariant_congr_comp_and_boundary_of_not_past_pred heven hk2_ge hs hgg hg_pred heq
    have hgB_bd : ∀ U₁ U₂ : GaugeConfig N L,
        (∀ e : Link4D L, IsFoldedBoundarySpatialLink M k₂ e → U₁ e = U₂ e) → gB U₁ = gB U₂ :=
      fun _ _ heq => compBoundaryTransfer_congr_boundary heven hk2_lt β hg_crown heq
    have hhB_past_k2 : ∀ U₁ U₂ : GaugeConfig N L,
        (∀ e : Link4D L, IsPastFoldedLink M k₂ e → U₁ e = U₂ e) → hB U₁ = hB U₂ :=
      fun _ _ heq => hhB_bd _ _ fun e he => heq e (IsPastFoldedLink.mono hk12 he.isPastFoldedLink)
    have hcov_comp : wilsonCovariance N L β hB gB = wilsonCovariance N L β hB g :=
      wilsonCovariance_compBoundaryTransfer_right_eq heven hk2_lt β hhB_cont hg hhB_past_k2
    have hvar_g : wilsonVariance N L β gB ≤ wilsonVariance N L β g :=
      wilsonVariance_compBoundaryTransfer_le heven hk2_lt β hg
    have hVgB_nn : 0 ≤ wilsonVariance N L β gB := by
      unfold wilsonVariance wilsonExpectation
      exact div_nonneg
        (integral_nonneg fun U => mul_nonneg (sq_nonneg _) (le_of_lt (boltzmannWeight_pos β U)))
        (le_of_lt (partitionFunction_pos N L β))
    calc
      (wilsonCovariance N L β h g) ^ 2
          = (wilsonCovariance N L β hB gB) ^ 2 := by rw [← hcov_past, ← hcov_comp]
      _ ≤ q ^ 2 * wilsonVariance N L β hB * wilsonVariance N L β gB :=
            hspatial s hs hB gB hhB_cont hgB_cont hhB_gauge hgB_gauge hhB_bd hgB_bd
      _ ≤ q ^ 2 * wilsonVariance N L β h * wilsonVariance N L β gB :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hvar_h (sq_nonneg q)) hVgB_nn
      _ ≤ q ^ 2 * wilsonVariance N L β h * wilsonVariance N L β g :=
            mul_le_mul_of_nonneg_left hvar_g (mul_nonneg (sq_nonneg q) hVh_nn)
  · have hk2_eqM : k₂ = M := by omega
    have hM2 : 2 ≤ M := by omega
    have hg_mid : ∀ U₁ U₂ : GaugeConfig N L,
        (∀ e : Link4D L, IsFoldedBoundarySpatialLink M k₂ e → U₁ e = U₂ e) → g U₁ = g U₂ := by
      intro U₁ U₂ heq
      rw [hk2_eqM] at hg_pred heq
      exact gaugeInvariant_congr_midpointSpatialSlice_of_not_past_pred heven hM2 hgg hg_pred heq
    calc
      (wilsonCovariance N L β h g) ^ 2
          = (wilsonCovariance N L β hB g) ^ 2 := by rw [← hcov_past]
      _ ≤ q ^ 2 * wilsonVariance N L β hB * wilsonVariance N L β g :=
            hspatial s hs hB g hhB_cont hg hhB_gauge hgg hhB_bd hg_mid
      _ ≤ q ^ 2 * wilsonVariance N L β h * wilsonVariance N L β g :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hvar_h (sq_nonneg q)) hVg_nn

/-- **Exact Necessity of Pure 3D Spatial-Boundary-Slice Covariance Decay at Separation `ℓ`**:
Conversely, `HasCenteredGaugeInvariantSlabCovarianceDecay N L M ℓ β q` (`2 ≤ ℓ`, `L 0 = 2 * M`)
immediately implies `HasSpatialBoundarySliceCovarianceDecay N L M (s * ℓ) ((s + 1) * ℓ) β q` for
every `(s + 1) * ℓ ≤ M`. -/
theorem hasSpatialBoundarySliceCovarianceDecay_of_centeredSlabCovariance {N : ℕ}
    {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] {M ℓ : ℕ}
    (heven : L 0 = 2 * M) (hℓ : 2 ≤ ℓ) {β q : ℝ}
    (hcov : HasCenteredGaugeInvariantSlabCovarianceDecay N L M ℓ β q) :
    ∀ s : ℕ, (s + 1) * ℓ ≤ M →
      HasSpatialBoundarySliceCovarianceDecay N L M (s * ℓ) ((s + 1) * ℓ) β q := by
  intro s hs h g hh hg hhg hgg hh_bd hg_bd
  have h1 : 1 ≤ (s + 1) * ℓ := by
    have : ℓ ≤ (s + 1) * ℓ := Nat.le_mul_of_pos_left ℓ (Nat.succ_pos s)
    omega
  have heq_pred : (s + 1) * ℓ - 1 = s * ℓ + ℓ - 1 := by
    rw [Nat.succ_mul]
  refine hcov s hs h g hh hg hhg hgg
    (fun U₁ U₂ heq => hh_bd U₁ U₂ fun e he => heq e he.isPastFoldedLink)
    (fun U₁ U₂ heq => hg_bd U₁ U₂ fun e he => heq e ?_)
  rw [← heq_pred]
  exact he.not_isPastFoldedLink_pred heven h1 hs

/-- **Exact If-And-Only-If Equivalence Between Full 4D Centered Slab Covariance Decay and Pure 3D
Spatial-Boundary-Slice Covariance Decay at Identical Separation `ℓ` (`2 ≤ ℓ`)**: -/
theorem hasCenteredGaugeInvariantSlabCovarianceDecay_iff_spatialBoundarySlices {N : ℕ}
    {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] {M ℓ : ℕ}
    (heven : L 0 = 2 * M) (hℓ : 2 ≤ ℓ) (β q : ℝ) :
    HasCenteredGaugeInvariantSlabCovarianceDecay N L M ℓ β q ↔
      (∀ s : ℕ, (s + 1) * ℓ ≤ M →
        HasSpatialBoundarySliceCovarianceDecay N L M (s * ℓ) ((s + 1) * ℓ) β q) :=
  ⟨hasSpatialBoundarySliceCovarianceDecay_of_centeredSlabCovariance heven hℓ,
   hasCenteredGaugeInvariantSlabCovarianceDecay_of_spatialBoundarySlices heven hℓ β q⟩

/-- Concrete finite-torus 4D `SU(N)` satisfiability witness directly satisfying the exact sufficient
and necessary condition `(s * ℓ)` to `((s + 1) * ℓ)` (`2 ≤ ℓ`, `β ≥ 0`). Note that the Doeblin
contraction factor `(1 - exp(-12 β L_1 L_2 L_3))^{ℓ / 2}` approaches `1` in the weak-coupling or
large-spatial-volume limit and serves solely as a finite-torus non-vacuity witness. -/
theorem hasSpatialBoundarySliceCovarianceDecay_of_doeblin {N : ℕ} (hN : 1 ≤ N)
    {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] {M ℓ : ℕ} (heven : L 0 = 2 * M)
    (hℓ : 2 ≤ ℓ) {β : ℝ} (hβ : 0 ≤ β) :
    ∀ s : ℕ, (s + 1) * ℓ ≤ M →
      HasSpatialBoundarySliceCovarianceDecay N L M (s * ℓ) ((s + 1) * ℓ) β
        (Real.sqrt (1 - Real.exp (-12 * β * ((L 1 * L 2 * L 3 : ℕ) : ℝ))) ^ ℓ) :=
  hasSpatialBoundarySliceCovarianceDecay_of_centeredSlabCovariance heven hℓ
    (hasCenteredGaugeInvariantSlabCovarianceDecay_of_doeblin hN heven hℓ hβ)

/-- Spatial-volume-uniform `β = 0` satisfiability witness (`q = 0 < 1` across all 4D tori `L` and
all `2 ≤ ℓ`) directly for the exact sufficient and necessary condition `(s * ℓ)` to `((s + 1) * ℓ)`. -/
theorem hasSpatialBoundarySliceCovarianceDecay_zero_coupling {N : ℕ} (hN : 1 ≤ N)
    {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] {M ℓ : ℕ} (heven : L 0 = 2 * M)
    (hℓ : 2 ≤ ℓ) :
    ∀ s : ℕ, (s + 1) * ℓ ≤ M →
      HasSpatialBoundarySliceCovarianceDecay N L M (s * ℓ) ((s + 1) * ℓ) 0 0 :=
  hasSpatialBoundarySliceCovarianceDecay_of_centeredSlabCovariance heven hℓ
    (hasCenteredGaugeInvariantSlabCovarianceDecay_zero_coupling hN heven hℓ)

/-- **Centered Pythagorean Variance Identity for `foldedTransfer` (No Mean-Zero Restriction)**:
`⟨(h - foldedTransfer M m β h)²⟩_β + Var_β(foldedTransfer M m β h) = Var_β(h)` for every continuous
`h` supported on `IsPastFoldedLink M m` (`m < M`, `L 0 = 2 * M`). -/
theorem wilsonVariance_foldedTransfer_pythagoras {N : ℕ}
    {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] {M m : ℕ}
    (heven : L 0 = 2 * M) (hm : m < M) (β : ℝ)
    {h : GaugeConfig N L → ℝ} (hh : Continuous h)
    (hsupp : ∀ U₁ U₂ : GaugeConfig N L,
      (∀ e : Link4D L, IsPastFoldedLink M m e → U₁ e = U₂ e) → h U₁ = h U₂) :
    wilsonExpectation N L β (fun U => (h U - foldedTransfer M m β h U) ^ 2) +
      wilsonVariance N L β (foldedTransfer M m β h) =
    wilsonVariance N L β h := by
  let T := foldedTransfer M m β h
  have hT_cont : Continuous T := continuous_foldedTransfer M m β hh
  have hT_comp : ∀ U₁ U₂ : GaugeConfig N L,
      (∀ e : Link4D L, ¬IsPastFoldedLink M m e → U₁ e = U₂ e) → T U₁ = T U₂ :=
    fun _ _ heq => foldedTransfer_congr_comp M m β h heq
  have hmean : wilsonExpectation N L β T = wilsonExpectation N L β h :=
    wilsonExpectation_foldedTransfer heven hm β hh hsupp
  set μ : ℝ := wilsonExpectation N L β h
  let hm₀ : GaugeConfig N L → ℝ := fun U => h U - μ
  let Tm₀ : GaugeConfig N L → ℝ := fun U => T U - μ
  have hhm₀_cont : Continuous hm₀ := hh.sub continuous_const
  have hTm₀_cont : Continuous Tm₀ := hT_cont.sub continuous_const
  have hTm₀_comp : ∀ U₁ U₂ : GaugeConfig N L,
      (∀ e : Link4D L, ¬IsPastFoldedLink M m e → U₁ e = U₂ e) → Tm₀ U₁ = Tm₀ U₂ :=
    fun U₁ U₂ heq => by dsimp only [Tm₀]; rw [hT_comp U₁ U₂ heq]
  have hproj :
      wilsonExpectation N L β (fun U => hm₀ U * Tm₀ U) =
        wilsonExpectation N L β (fun U => (Tm₀ U) ^ 2) := by
    have ht := wilsonExpectation_foldedTransfer_mul heven hm β hh hTm₀_cont hsupp hTm₀_comp
    have hexp1 : (fun U : GaugeConfig N L => hm₀ U * Tm₀ U) =
        fun U => h U * Tm₀ U + (-μ) * Tm₀ U := by funext U; dsimp only [hm₀]; ring
    have hexp2 : (fun U : GaugeConfig N L => (Tm₀ U) ^ 2) =
        fun U => T U * Tm₀ U + (-μ) * Tm₀ U := by funext U; dsimp only [Tm₀]; ring
    rw [hexp1, hexp2,
      wilsonExpectation_add β (f := fun U => h U * Tm₀ U) (g := fun U => (-μ) * Tm₀ U)
        (hh.mul hTm₀_cont) (continuous_const.mul hTm₀_cont),
      wilsonExpectation_add β (f := fun U => T U * Tm₀ U) (g := fun U => (-μ) * Tm₀ U)
        (hT_cont.mul hTm₀_cont) (continuous_const.mul hTm₀_cont),
      ht]
  have hexp : (fun U : GaugeConfig N L => (h U - T U) ^ 2) =
      fun U => ((hm₀ U) ^ 2 + (-2 : ℝ) * (hm₀ U * Tm₀ U)) + (Tm₀ U) ^ 2 := by
    funext U; dsimp only [hm₀, Tm₀]; ring
  unfold wilsonVariance
  rw [hmean]
  change wilsonExpectation N L β (fun U => (h U - T U) ^ 2) +
      wilsonExpectation N L β (fun U => (Tm₀ U) ^ 2) =
    wilsonExpectation N L β (fun U => (hm₀ U) ^ 2)
  rw [hexp,
    wilsonExpectation_add β
      (f := fun U => (hm₀ U) ^ 2 + (-2 : ℝ) * (hm₀ U * Tm₀ U))
      (g := fun U => (Tm₀ U) ^ 2)
      ((hhm₀_cont.pow 2).add (continuous_const.mul (hhm₀_cont.mul hTm₀_cont)))
      (hTm₀_cont.pow 2),
    wilsonExpectation_add β
      (f := fun U => (hm₀ U) ^ 2)
      (g := fun U => (-2 : ℝ) * (hm₀ U * Tm₀ U))
      (hhm₀_cont.pow 2)
      (continuous_const.mul (hhm₀_cont.mul hTm₀_cont)),
    wilsonExpectation_const_mul, hproj]
  ring

/-- **Direct 3D Spatial-Boundary-Collar Localization of `blockFoldedTransfer` (`2 ≤ ℓ`, `k + ℓ ≤ M`)**:
For every continuous globally `SU(N)` gauge-invariant observable `h` supported on
`IsPastFoldedLink M k` (in particular, any `h` supported on `IsFoldedBoundarySpatialLink M k`),
`blockFoldedTransfer M k β ℓ h` depends **exclusively** on the pure 3D spatial boundary collar
`IsFoldedBoundarySpatialLink M (k + ℓ)`, because `foldedTransfer M (k + ℓ - 1) β h` is supported
simultaneously on `IsPastFoldedLink M (k + ℓ)` and—after `crownAxialGauge` temporal-crown
elimination—on `(¬IsPastFoldedLink M (k + ℓ)) ∪ IsFoldedBoundarySpatialLink M (k + ℓ)`. -/
theorem blockFoldedTransfer_congr_spatialBoundarySlice {N : ℕ}
    {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] {M k ℓ : ℕ}
    (heven : L 0 = 2 * M) (hℓ : 2 ≤ ℓ) (hkℓ : k + ℓ ≤ M) (β : ℝ)
    {h : GaugeConfig N L → ℝ} (hh : Continuous h)
    (hhg : ∀ (γ : Site4D L → SUN N) (U : GaugeConfig N L), h (gaugeTransform γ U) = h U)
    (hsupp : ∀ U₁ U₂ : GaugeConfig N L,
      (∀ e : Link4D L, IsPastFoldedLink M k e → U₁ e = U₂ e) → h U₁ = h U₂)
    {U₁ U₂ : GaugeConfig N L}
    (heq : ∀ e : Link4D L, IsFoldedBoundarySpatialLink M (k + ℓ) e → U₁ e = U₂ e) :
    blockFoldedTransfer M k β ℓ h U₁ = blockFoldedTransfer M k β ℓ h U₂ := by
  have hcollapse := blockFoldedTransfer_eq_foldedTransfer_last
    heven (by omega : 1 ≤ ℓ) hkℓ β hh hsupp
  rw [hcollapse]
  set k₂ : ℕ := k + ℓ
  set m : ℕ := k + ℓ - 1
  have hm_lt : m < M := by omega
  have hm_succ : m + 1 = k₂ := by omega
  have hk2_ge : 2 ≤ k₂ := by omega
  have hh_supp_m : ∀ V₁ V₂ : GaugeConfig N L,
      (∀ e : Link4D L, IsPastFoldedLink M m e → V₁ e = V₂ e) → h V₁ = h V₂ :=
    fun V₁ V₂ hV => hsupp V₁ V₂ fun e he0 =>
      hV e (IsPastFoldedLink.mono (by omega : k ≤ m) he0)
  let T := foldedTransfer M m β h
  have hT_gauge : ∀ (γ : Site4D L → SUN N) (U : GaugeConfig N L),
      T (gaugeTransform γ U) = T U :=
    fun γ U => foldedTransfer_gaugeTransform heven hm_lt β hh hh_supp_m hhg γ U
  have hT_comp : ∀ V₁ V₂ : GaugeConfig N L,
      (∀ e : Link4D L, ¬IsPastFoldedLink M (k₂ - 1) e → V₁ e = V₂ e) → T V₁ = T V₂ :=
    fun _ _ hV => foldedTransfer_congr_comp M m β h hV
  let W : GaugeConfig N L := fun e => if IsPastFoldedLink M k₂ e then U₁ e else U₂ e
  have h1 : T U₁ = T W := by
    refine foldedTransfer_congr_succ heven hm_lt β h fun e he => ?_
    rw [hm_succ] at he
    dsimp only [W]
    simp [he]
  have h2 : T W = T U₂ := by
    refine gaugeInvariant_congr_comp_and_boundary_of_not_past_pred
      heven hk2_ge hkℓ hT_gauge hT_comp fun e he => ?_
    dsimp only [W]
    rcases he with hnp | hbd
    · simp [hnp]
    · simp [hbd.isPastFoldedLink, heq e hbd]
  exact h1.trans h2

/-- **Single-Collar Conditional-Fluctuation Variance-Ratio Floor Across Thickness `ℓ`**:
States that for every single continuous globally `SU(N)` gauge-invariant observable `h` supported on
the pure 3D spatial collar `IsFoldedBoundarySpatialLink M k` (depending jointly on both slices
`{x_0 = k, x_0 = 2M - k}` when `1 ≤ k < M`), conditioning across the thickness-`ℓ` slab retains at
least fraction `1 - q²` of `Var_β(h)` in the conditional fluctuation `h - blockFoldedTransfer M k β ℓ h`
(with **no** second observable `g` and **no** 4D past-bulk observables outside the 3D collar). -/
def HasSpatialCollarConditionalVarianceFloor (N : ℕ) (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)]
    (M k ℓ : ℕ) (β q : ℝ) : Prop :=
  ∀ (h : GaugeConfig N L → ℝ), Continuous h →
    (∀ (γ : Site4D L → SUN N) (U : GaugeConfig N L), h (gaugeTransform γ U) = h U) →
    (∀ U₁ U₂ : GaugeConfig N L,
      (∀ e : Link4D L, IsFoldedBoundarySpatialLink M k e → U₁ e = U₂ e) → h U₁ = h U₂) →
    (1 - q ^ 2) * wilsonVariance N L β h ≤
      wilsonExpectation N L β (fun U => (h U - blockFoldedTransfer M k β ℓ h U) ^ 2)

/-- **Block-by-Block Exact Equivalence (`↔`) Between Two-Collar Normalized Covariance Decay and
Single-Collar Conditional-Fluctuation Variance-Ratio Floor (`2 ≤ ℓ`, `k + ℓ ≤ M`)**: -/
theorem hasSpatialBoundarySliceCovarianceDecay_iff_spatialCollarVarianceFloor {N : ℕ}
    {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] {M k ℓ : ℕ}
    (heven : L 0 = 2 * M) (hℓ : 2 ≤ ℓ) (hkℓ : k + ℓ ≤ M) (β q : ℝ) :
    HasSpatialBoundarySliceCovarianceDecay N L M k (k + ℓ) β q ↔
      HasSpatialCollarConditionalVarianceFloor N L M k ℓ β q := by
  set m : ℕ := k + ℓ - 1
  have hm_lt : m < M := by omega
  constructor
  · intro hcov h hh hhg hh_bd
    have hh_past : ∀ U₁ U₂ : GaugeConfig N L,
        (∀ e : Link4D L, IsPastFoldedLink M k e → U₁ e = U₂ e) → h U₁ = h U₂ :=
      fun _ _ heq => hh_bd _ _ fun e he => heq e he.isPastFoldedLink
    have hh_supp_m : ∀ U₁ U₂ : GaugeConfig N L,
        (∀ e : Link4D L, IsPastFoldedLink M m e → U₁ e = U₂ e) → h U₁ = h U₂ :=
      fun _ _ heq => hh_past _ _ fun e he0 =>
        heq e (IsPastFoldedLink.mono (by omega : k ≤ m) he0)
    have hcollapse : blockFoldedTransfer M k β ℓ h = foldedTransfer M m β h :=
      blockFoldedTransfer_eq_foldedTransfer_last heven (by omega : 1 ≤ ℓ) hkℓ β hh hh_past
    let T := blockFoldedTransfer M k β ℓ h
    have hT_cont : Continuous T := by
      dsimp only [T]; rw [hcollapse]; exact continuous_foldedTransfer M m β hh
    have hT_gauge : ∀ (γ : Site4D L → SUN N) (U : GaugeConfig N L),
        T (gaugeTransform γ U) = T U := by
      intro γ U; dsimp only [T]; rw [hcollapse]
      exact foldedTransfer_gaugeTransform heven hm_lt β hh hh_supp_m hhg γ U
    have hT_bd : ∀ U₁ U₂ : GaugeConfig N L,
        (∀ e : Link4D L, IsFoldedBoundarySpatialLink M (k + ℓ) e → U₁ e = U₂ e) →
          T U₁ = T U₂ :=
      fun _ _ heq => blockFoldedTransfer_congr_spatialBoundarySlice
        heven hℓ hkℓ β hh hhg hh_past heq
    have hT_comp : ∀ U₁ U₂ : GaugeConfig N L,
        (∀ e : Link4D L, ¬IsPastFoldedLink M m e → U₁ e = U₂ e) → T U₁ = T U₂ := by
      intro U₁ U₂ heq; dsimp only [T]; rw [hcollapse]
      exact foldedTransfer_congr_comp M m β h heq
    have hmeanT : wilsonExpectation N L β T = wilsonExpectation N L β h := by
      dsimp only [T]; rw [hcollapse]
      exact wilsonExpectation_foldedTransfer heven hm_lt β hh hh_supp_m
    have hcov_self : wilsonCovariance N L β h T = wilsonVariance N L β T := by
      set μ : ℝ := wilsonExpectation N L β h
      let Tm₀ : GaugeConfig N L → ℝ := fun U => T U - μ
      have hTm₀_cont : Continuous Tm₀ := hT_cont.sub continuous_const
      have hTm₀_comp : ∀ U₁ U₂ : GaugeConfig N L,
          (∀ e : Link4D L, ¬IsPastFoldedLink M m e → U₁ e = U₂ e) → Tm₀ U₁ = Tm₀ U₂ :=
        fun U₁ U₂ heq => by dsimp only [Tm₀]; rw [hT_comp U₁ U₂ heq]
      have ht : wilsonExpectation N L β (fun U => T U * Tm₀ U) =
          wilsonExpectation N L β (fun U => h U * Tm₀ U) := by
        dsimp only [T]; rw [hcollapse]
        exact wilsonExpectation_foldedTransfer_mul heven hm_lt β hh hTm₀_cont hh_supp_m hTm₀_comp
      unfold wilsonCovariance wilsonVariance
      rw [hmeanT]
      change wilsonExpectation N L β (fun U => (h U - μ) * Tm₀ U) =
        wilsonExpectation N L β (fun U => (Tm₀ U) ^ 2)
      have hexp1 : (fun U : GaugeConfig N L => (h U - μ) * Tm₀ U) =
          fun U => h U * Tm₀ U + (-μ) * Tm₀ U := by funext U; ring
      have hexp2 : (fun U : GaugeConfig N L => (Tm₀ U) ^ 2) =
          fun U => T U * Tm₀ U + (-μ) * Tm₀ U := by funext U; dsimp only [Tm₀]; ring
      rw [hexp1, hexp2,
        wilsonExpectation_add β (f := fun U => h U * Tm₀ U) (g := fun U => (-μ) * Tm₀ U)
          (hh.mul hTm₀_cont) (continuous_const.mul hTm₀_cont),
        wilsonExpectation_add β (f := fun U => T U * Tm₀ U) (g := fun U => (-μ) * Tm₀ U)
          (hT_cont.mul hTm₀_cont) (continuous_const.mul hTm₀_cont),
        ht]
    have hbd := hcov h T hh hT_cont hhg hT_gauge hh_bd hT_bd
    rw [hcov_self] at hbd
    have hVT_nn : 0 ≤ wilsonVariance N L β T := by
      unfold wilsonVariance wilsonExpectation
      exact div_nonneg
        (integral_nonneg fun U => mul_nonneg (sq_nonneg _) (le_of_lt (boltzmannWeight_pos β U)))
        (le_of_lt (partitionFunction_pos N L β))
    have hVh_nn : 0 ≤ wilsonVariance N L β h := by
      unfold wilsonVariance wilsonExpectation
      exact div_nonneg
        (integral_nonneg fun U => mul_nonneg (sq_nonneg _) (le_of_lt (boltzmannWeight_pos β U)))
        (le_of_lt (partitionFunction_pos N L β))
    have hvar_le : wilsonVariance N L β T ≤ q ^ 2 * wilsonVariance N L β h := by
      by_cases hVT0 : wilsonVariance N L β T = 0
      · rw [hVT0]; exact mul_nonneg (sq_nonneg q) hVh_nn
      · have hVT_pos : 0 < wilsonVariance N L β T := lt_of_le_of_ne hVT_nn (Ne.symm hVT0)
        rw [sq] at hbd
        exact le_of_mul_le_mul_right hbd hVT_pos
    have hpyth : wilsonExpectation N L β (fun U => (h U - T U) ^ 2) +
        wilsonVariance N L β T = wilsonVariance N L β h := by
      dsimp only [T]; rw [hcollapse]
      exact wilsonVariance_foldedTransfer_pythagoras heven hm_lt β hh hh_supp_m
    linarith
  · intro hfl h g hh hg hhg hgg hh_bd hg_bd
    have hh_past : ∀ U₁ U₂ : GaugeConfig N L,
        (∀ e : Link4D L, IsPastFoldedLink M k e → U₁ e = U₂ e) → h U₁ = h U₂ :=
      fun _ _ heq => hh_bd _ _ fun e he => heq e he.isPastFoldedLink
    have hh_supp_m : ∀ U₁ U₂ : GaugeConfig N L,
        (∀ e : Link4D L, IsPastFoldedLink M m e → U₁ e = U₂ e) → h U₁ = h U₂ :=
      fun _ _ heq => hh_past _ _ fun e he0 =>
        heq e (IsPastFoldedLink.mono (by omega : k ≤ m) he0)
    have hcollapse : blockFoldedTransfer M k β ℓ h = foldedTransfer M m β h :=
      blockFoldedTransfer_eq_foldedTransfer_last heven (by omega : 1 ≤ ℓ) hkℓ β hh hh_past
    let T := blockFoldedTransfer M k β ℓ h
    have hT_cont : Continuous T := by
      dsimp only [T]; rw [hcollapse]; exact continuous_foldedTransfer M m β hh
    have hpyth : wilsonExpectation N L β (fun U => (h U - T U) ^ 2) +
        wilsonVariance N L β T = wilsonVariance N L β h := by
      dsimp only [T]; rw [hcollapse]
      exact wilsonVariance_foldedTransfer_pythagoras heven hm_lt β hh hh_supp_m
    have hfl_h := hfl h hh hhg hh_bd
    have hvarT_le : wilsonVariance N L β T ≤ q ^ 2 * wilsonVariance N L β h := by linarith
    have hg_comp : ∀ U₁ U₂ : GaugeConfig N L,
        (∀ e : Link4D L, ¬IsPastFoldedLink M m e → U₁ e = U₂ e) → g U₁ = g U₂ :=
      fun _ _ heq => hg_bd _ _ fun e he =>
        heq e (he.not_isPastFoldedLink_pred heven (by omega : 1 ≤ k + ℓ) hkℓ)
    have hmeanT : wilsonExpectation N L β T = wilsonExpectation N L β h := by
      dsimp only [T]; rw [hcollapse]
      exact wilsonExpectation_foldedTransfer heven hm_lt β hh hh_supp_m
    have hcov_eq : wilsonCovariance N L β h g = wilsonCovariance N L β T g := by
      set μh : ℝ := wilsonExpectation N L β h
      set μg : ℝ := wilsonExpectation N L β g
      let gm₀ : GaugeConfig N L → ℝ := fun U => g U - μg
      have hgm₀_cont : Continuous gm₀ := hg.sub continuous_const
      have hgm₀_comp : ∀ U₁ U₂ : GaugeConfig N L,
          (∀ e : Link4D L, ¬IsPastFoldedLink M m e → U₁ e = U₂ e) → gm₀ U₁ = gm₀ U₂ :=
        fun U₁ U₂ heq => by dsimp only [gm₀]; rw [hg_comp U₁ U₂ heq]
      have ht : wilsonExpectation N L β (fun U => T U * gm₀ U) =
          wilsonExpectation N L β (fun U => h U * gm₀ U) := by
        dsimp only [T]; rw [hcollapse]
        exact wilsonExpectation_foldedTransfer_mul heven hm_lt β hh hgm₀_cont hh_supp_m hgm₀_comp
      unfold wilsonCovariance
      rw [hmeanT]
      change wilsonExpectation N L β (fun U => (h U - μh) * gm₀ U) =
        wilsonExpectation N L β (fun U => (T U - μh) * gm₀ U)
      have hexp1 : (fun U : GaugeConfig N L => (h U - μh) * gm₀ U) =
          fun U => h U * gm₀ U + (-μh) * gm₀ U := by funext U; ring
      have hexp2 : (fun U : GaugeConfig N L => (T U - μh) * gm₀ U) =
          fun U => T U * gm₀ U + (-μh) * gm₀ U := by funext U; ring
      rw [hexp1, hexp2,
        wilsonExpectation_add β (f := fun U => h U * gm₀ U) (g := fun U => (-μh) * gm₀ U)
          (hh.mul hgm₀_cont) (continuous_const.mul hgm₀_cont),
        wilsonExpectation_add β (f := fun U => T U * gm₀ U) (g := fun U => (-μh) * gm₀ U)
          (hT_cont.mul hgm₀_cont) (continuous_const.mul hgm₀_cont),
        ht]
    have hcs : (wilsonCovariance N L β T g) ^ 2 ≤
        wilsonVariance N L β T * wilsonVariance N L β g :=
      wilsonExpectation_mul_sq_le β (hT_cont.sub continuous_const) (hg.sub continuous_const)
    have hVg_nn : 0 ≤ wilsonVariance N L β g := by
      unfold wilsonVariance wilsonExpectation
      exact div_nonneg
        (integral_nonneg fun U => mul_nonneg (sq_nonneg _) (le_of_lt (boltzmannWeight_pos β U)))
        (le_of_lt (partitionFunction_pos N L β))
    calc
      (wilsonCovariance N L β h g) ^ 2
          = (wilsonCovariance N L β T g) ^ 2 := by rw [hcov_eq]
      _ ≤ wilsonVariance N L β T * wilsonVariance N L β g := hcs
      _ ≤ (q ^ 2 * wilsonVariance N L β h) * wilsonVariance N L β g :=
            mul_le_mul_of_nonneg_right hvarT_le hVg_nn
      _ = q ^ 2 * wilsonVariance N L β h * wilsonVariance N L β g := by ring

/-- **Exact Equivalence (`↔`) Between Full 4D Centered Slab Covariance Decay and Single-Collar 3D
Conditional-Fluctuation Variance-Ratio Floor (`2 ≤ ℓ`)**: -/
theorem hasCenteredGaugeInvariantSlabCovarianceDecay_iff_spatialCollarVarianceFloor {N : ℕ}
    {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] {M ℓ : ℕ}
    (heven : L 0 = 2 * M) (hℓ : 2 ≤ ℓ) (β q : ℝ) :
    HasCenteredGaugeInvariantSlabCovarianceDecay N L M ℓ β q ↔
      (∀ s : ℕ, (s + 1) * ℓ ≤ M →
        HasSpatialCollarConditionalVarianceFloor N L M (s * ℓ) ℓ β q) := by
  rw [hasCenteredGaugeInvariantSlabCovarianceDecay_iff_spatialBoundarySlices heven hℓ β q]
  constructor
  · intro hsp s hs
    have hadd : s * ℓ + ℓ = (s + 1) * ℓ := (Nat.succ_mul s ℓ).symm
    have hle : s * ℓ + ℓ ≤ M := by omega
    refine (hasSpatialBoundarySliceCovarianceDecay_iff_spatialCollarVarianceFloor
      heven hℓ hle β q).mp ?_
    simpa only [hadd] using hsp s hs
  · intro hfl s hs
    have hadd : s * ℓ + ℓ = (s + 1) * ℓ := (Nat.succ_mul s ℓ).symm
    have hle : s * ℓ + ℓ ≤ M := by omega
    rw [← hadd]
    exact (hasSpatialBoundarySliceCovarianceDecay_iff_spatialCollarVarianceFloor
      heven hℓ hle β q).mpr (hfl s hs)

/-! ## Section 11: Two-Replica Inner Conditional Resampling and Volume-Free Single-Link Glauber Telescope -/

/-- **Two-Replica Conditional Variance Across Folded Rung `m`**:
Half the expected squared difference of `h` evaluated on two inner configurations `(uP₁, uP₂)`
independently resampled from `rungKernel M m β · (extractCompCfg U)` given the same fixed outer
configuration `extractCompCfg U`. -/
noncomputable def foldedCondVariance {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (M m : ℕ) (β : ℝ) (h : GaugeConfig N L → ℝ) (U : GaugeConfig N L) : ℝ :=
  (1 / (2 * (rungDenom M m β (extractCompCfg U)) ^ 2)) *
    ∫ uP₁, ∫ uP₂,
      (h (pastOnlyCfg uP₁) - h (pastOnlyCfg uP₂)) ^ 2 *
        rungKernel M m β uP₁ (extractCompCfg U) *
        rungKernel M m β uP₂ (extractCompCfg U)
      ∂(pastHaar M m N L) ∂(pastHaar M m N L)

theorem foldedCondVariance_nonneg {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (M m : ℕ) (β : ℝ) (h : GaugeConfig N L → ℝ) (U : GaugeConfig N L) :
    0 ≤ foldedCondVariance M m β h U := by
  unfold foldedCondVariance
  have hZ : 0 < rungDenom M m β (extractCompCfg (M := M) (k := m) U) :=
    rungDenom_pos M m β (extractCompCfg U)
  refine mul_nonneg (by positivity) (integral_nonneg fun uP₁ => integral_nonneg fun uP₂ => ?_)
  exact mul_nonneg
    (mul_nonneg (sq_nonneg _) (le_of_lt (rungKernel_pos M m β uP₁ (extractCompCfg U))))
    (le_of_lt (rungKernel_pos M m β uP₂ (extractCompCfg U)))

/-- **Exact Two-Replica Conditional Variance Identity**:
Half the expected squared difference of two independently resampled inner configurations given the
same outer configuration equals the conditional expectation of `(h - foldedTransfer M m β h U)²`. -/
theorem foldedCondVariance_eq_foldedTransfer_sub_sq {N : ℕ}
    {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] (M m : ℕ) (β : ℝ)
    {h : GaugeConfig N L → ℝ} (hh : Continuous h) (U : GaugeConfig N L) :
    foldedCondVariance M m β h U =
      foldedTransfer M m β (fun W => (h W - foldedTransfer M m β h U) ^ 2) U := by
  let uC : CompSub M m L → SUN N := extractCompCfg U
  let ν : Measure (PastSub M m L → SUN N) := pastHaar M m N L
  let Z : ℝ := rungDenom M m β uC
  have hZ : 0 < Z := rungDenom_pos M m β uC
  have hZ_ne : Z ≠ 0 := ne_of_gt hZ
  let K : (PastSub M m L → SUN N) → ℝ := fun uP => rungKernel M m β uP uC
  have hK_cont : Continuous K := continuous_rungKernel_left M m β uC
  let f : (PastSub M m L → SUN N) → ℝ := fun uP => h (pastOnlyCfg uP)
  have hf_cont : Continuous f := hh.comp (continuous_pastOnlyCfg M m N L)
  set μ : ℝ := foldedTransfer M m β h U
  let g : (PastSub M m L → SUN N) → ℝ := fun uP => f uP - μ
  have hg_cont : Continuous g := hf_cont.sub continuous_const
  have hint_K : ∫ uP, K uP ∂ν = Z := rfl
  have hint_fK : ∫ uP, f uP * K uP ∂ν = μ * Z := by
    have hμ : μ = (∫ uP, f uP * K uP ∂ν) / Z := rfl
    rw [hμ, div_mul_cancel₀ _ hZ_ne]
  have hint_gK : ∫ uP, g uP * K uP ∂ν = 0 := by
    have hexp : (fun uP => g uP * K uP) = fun uP => f uP * K uP - μ * K uP := by
      funext uP; dsimp only [g]; ring
    rw [hexp,
      integral_sub (f := fun uP => f uP * K uP) (g := fun uP => μ * K uP)
        ((hf_cont.mul hK_cont).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
        ((continuous_const.mul hK_cont).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)),
      integral_const_mul, hint_fK, hint_K, sub_self]
  set I₂ : ℝ := ∫ uP, (g uP) ^ 2 * K uP ∂ν
  have hinner : ∀ uP₁ : PastSub M m L → SUN N,
      ∫ uP₂, (f uP₁ - f uP₂) ^ 2 * K uP₁ * K uP₂ ∂ν =
        Z * ((g uP₁) ^ 2 * K uP₁) + I₂ * K uP₁ := by
    intro uP₁
    have hexp : (fun uP₂ => (f uP₁ - f uP₂) ^ 2 * K uP₁ * K uP₂) =
        fun uP₂ =>
          (((g uP₁) ^ 2 * K uP₁) * K uP₂ - (2 * g uP₁ * K uP₁) * (g uP₂ * K uP₂)) +
            K uP₁ * ((g uP₂) ^ 2 * K uP₂) := by
      funext uP₂; dsimp only [g]; ring
    rw [hexp,
      integral_add
        (f := fun uP₂ => ((g uP₁) ^ 2 * K uP₁) * K uP₂ - (2 * g uP₁ * K uP₁) * (g uP₂ * K uP₂))
        (g := fun uP₂ => K uP₁ * ((g uP₂) ^ 2 * K uP₂))
        (((continuous_const.mul hK_cont).sub
          (continuous_const.mul (hg_cont.mul hK_cont))).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _))
        ((continuous_const.mul ((hg_cont.pow 2).mul hK_cont)).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)),
      integral_sub
        (f := fun uP₂ => ((g uP₁) ^ 2 * K uP₁) * K uP₂)
        (g := fun uP₂ => (2 * g uP₁ * K uP₁) * (g uP₂ * K uP₂))
        ((continuous_const.mul hK_cont).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _))
        ((continuous_const.mul (hg_cont.mul hK_cont)).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)),
      integral_const_mul, integral_const_mul, integral_const_mul,
      hint_K, hint_gK]
    dsimp only [I₂]
    ring
  have houter :
      ∫ uP₁, (∫ uP₂, (f uP₁ - f uP₂) ^ 2 * K uP₁ * K uP₂ ∂ν) ∂ν = 2 * Z * I₂ := by
    simp_rw [hinner]
    rw [integral_add
      (f := fun uP₁ => Z * ((g uP₁) ^ 2 * K uP₁))
      (g := fun uP₁ => I₂ * K uP₁)
      ((continuous_const.mul ((hg_cont.pow 2).mul hK_cont)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _))
      ((continuous_const.mul hK_cont).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)),
      integral_const_mul, integral_const_mul, hint_K]
    dsimp only [I₂]
    ring
  change (1 / (2 * Z ^ 2)) *
      (∫ uP₁, (∫ uP₂, (f uP₁ - f uP₂) ^ 2 * K uP₁ * K uP₂ ∂ν) ∂ν) = I₂ / Z
  rw [houter]
  field_simp [hZ_ne]

/-- Second-moment expansion `foldedCondVariance M m β h U = T_m(h²)(U) - (T_m h(U))²`. -/
theorem foldedCondVariance_eq_sub_sq {N : ℕ}
    {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] (M m : ℕ) (β : ℝ)
    {h : GaugeConfig N L → ℝ} (hh : Continuous h) (U : GaugeConfig N L) :
    foldedCondVariance M m β h U =
      foldedTransfer M m β (fun W => (h W) ^ 2) U - (foldedTransfer M m β h U) ^ 2 := by
  rw [foldedCondVariance_eq_foldedTransfer_sub_sq M m β hh U]
  let uC : CompSub M m L → SUN N := extractCompCfg U
  let ν : Measure (PastSub M m L → SUN N) := pastHaar M m N L
  let Z : ℝ := rungDenom M m β uC
  have hZ_ne : Z ≠ 0 := ne_of_gt (rungDenom_pos M m β uC)
  let K : (PastSub M m L → SUN N) → ℝ := fun uP => rungKernel M m β uP uC
  have hK_cont : Continuous K := continuous_rungKernel_left M m β uC
  let f : (PastSub M m L → SUN N) → ℝ := fun uP => h (pastOnlyCfg uP)
  have hf_cont : Continuous f := hh.comp (continuous_pastOnlyCfg M m N L)
  set μ : ℝ := foldedTransfer M m β h U
  have hint_K : ∫ uP, K uP ∂ν = Z := rfl
  have hint_fK : ∫ uP, f uP * K uP ∂ν = μ * Z := by
    have hμ : μ = (∫ uP, f uP * K uP ∂ν) / Z := rfl
    rw [hμ, div_mul_cancel₀ _ hZ_ne]
  change (∫ uP, (f uP - μ) ^ 2 * K uP ∂ν) / Z =
    (∫ uP, (f uP) ^ 2 * K uP ∂ν) / Z - μ ^ 2
  have hexp : (fun uP => (f uP - μ) ^ 2 * K uP) =
      fun uP => ((f uP) ^ 2 * K uP - (2 * μ) * (f uP * K uP)) + μ ^ 2 * K uP := by
    funext uP; ring
  rw [hexp,
    integral_add
      (f := fun uP => (f uP) ^ 2 * K uP - (2 * μ) * (f uP * K uP))
      (g := fun uP => μ ^ 2 * K uP)
      ((((hf_cont.pow 2).mul hK_cont).sub
        (continuous_const.mul (hf_cont.mul hK_cont))).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _))
      ((continuous_const.mul hK_cont).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)),
    integral_sub
      (f := fun uP => (f uP) ^ 2 * K uP)
      (g := fun uP => (2 * μ) * (f uP * K uP))
      (((hf_cont.pow 2).mul hK_cont).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _))
      ((continuous_const.mul (hf_cont.mul hK_cont)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)),
    integral_const_mul, integral_const_mul, hint_fK, hint_K]
  field_simp [hZ_ne]
  ring

theorem continuous_foldedCondVariance {N : ℕ}
    {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] (M m : ℕ) (β : ℝ)
    {h : GaugeConfig N L → ℝ} (hh : Continuous h) :
    Continuous (foldedCondVariance M m β h) := by
  have hfn : foldedCondVariance M m β h =
      fun U => foldedTransfer M m β (fun W => (h W) ^ 2) U - (foldedTransfer M m β h U) ^ 2 :=
    funext (foldedCondVariance_eq_sub_sq M m β hh)
  rw [hfn]
  exact (continuous_foldedTransfer M m β (hh.pow 2)).sub
    ((continuous_foldedTransfer M m β hh).pow 2)

/-- **Outer 3D Spatial-Collar Localization of Two-Replica Conditional Variance (`2 ≤ ℓ`, `k + ℓ ≤ M`)**:
For any continuous globally `SU(N)` gauge-invariant observable `h` supported on `IsPastFoldedLink M k`,
half the expected squared difference `foldedCondVariance M (k + ℓ - 1) β h U` of two inner
configurations independently resampled given the outer configuration depends **exclusively** on the
pure 3D outer spatial boundary collar `IsFoldedBoundarySpatialLink M (k + ℓ)`. -/
theorem foldedCondVariance_congr_spatialBoundarySlice {N : ℕ}
    {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] {M k ℓ : ℕ}
    (heven : L 0 = 2 * M) (hℓ : 2 ≤ ℓ) (hkℓ : k + ℓ ≤ M) (β : ℝ)
    {h : GaugeConfig N L → ℝ} (hh : Continuous h)
    (hhg : ∀ (γ : Site4D L → SUN N) (U : GaugeConfig N L), h (gaugeTransform γ U) = h U)
    (hsupp : ∀ U₁ U₂ : GaugeConfig N L,
      (∀ e : Link4D L, IsPastFoldedLink M k e → U₁ e = U₂ e) → h U₁ = h U₂)
    {U₁ U₂ : GaugeConfig N L}
    (heq : ∀ e : Link4D L, IsFoldedBoundarySpatialLink M (k + ℓ) e → U₁ e = U₂ e) :
    foldedCondVariance M (k + ℓ - 1) β h U₁ = foldedCondVariance M (k + ℓ - 1) β h U₂ := by
  rw [foldedCondVariance_eq_sub_sq M (k + ℓ - 1) β hh U₁,
    foldedCondVariance_eq_sub_sq M (k + ℓ - 1) β hh U₂]
  have hh2_cont : Continuous (fun W : GaugeConfig N L => (h W) ^ 2) := hh.pow 2
  have hh2_g : ∀ (γ : Site4D L → SUN N) (U : GaugeConfig N L),
      (h (gaugeTransform γ U)) ^ 2 = (h U) ^ 2 :=
    fun γ U => congrArg (· ^ 2) (hhg γ U)
  have hh2_supp : ∀ V₁ V₂ : GaugeConfig N L,
      (∀ e : Link4D L, IsPastFoldedLink M k e → V₁ e = V₂ e) → (h V₁) ^ 2 = (h V₂) ^ 2 :=
    fun V₁ V₂ hV => congrArg (· ^ 2) (hsupp V₁ V₂ hV)
  have hcol1 := blockFoldedTransfer_eq_foldedTransfer_last
    heven (by omega : 1 ≤ ℓ) hkℓ β hh hsupp
  have hcol2 := blockFoldedTransfer_eq_foldedTransfer_last
    heven (by omega : 1 ≤ ℓ) hkℓ β hh2_cont hh2_supp
  rw [← hcol1, ← hcol2,
    blockFoldedTransfer_congr_spatialBoundarySlice heven hℓ hkℓ β hh hhg hsupp heq,
    blockFoldedTransfer_congr_spatialBoundarySlice heven hℓ hkℓ β hh2_cont hh2_g hh2_supp heq]

/-- **Law of Total Conditional Expectation for Two-Replica Resampling**:
`⟨foldedCondVariance M m β h⟩_β = ⟨(h - foldedTransfer M m β h)²⟩_β` for every continuous `h`
supported on `IsPastFoldedLink M m` (`m < M`, `L 0 = 2 * M`). -/
theorem wilsonExpectation_foldedCondVariance_eq {N : ℕ}
    {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] {M m : ℕ}
    (heven : L 0 = 2 * M) (hm : m < M) (β : ℝ)
    {h : GaugeConfig N L → ℝ} (hh : Continuous h)
    (hsupp : ∀ U₁ U₂ : GaugeConfig N L,
      (∀ e : Link4D L, IsPastFoldedLink M m e → U₁ e = U₂ e) → h U₁ = h U₂) :
    wilsonExpectation N L β (foldedCondVariance M m β h) =
      wilsonExpectation N L β (fun U => (h U - foldedTransfer M m β h U) ^ 2) := by
  let T := foldedTransfer M m β h
  have hT_cont : Continuous T := continuous_foldedTransfer M m β hh
  have hT_comp : ∀ U₁ U₂ : GaugeConfig N L,
      (∀ e : Link4D L, ¬IsPastFoldedLink M m e → U₁ e = U₂ e) → T U₁ = T U₂ :=
    fun _ _ heq => foldedTransfer_congr_comp M m β h heq
  have hh2_supp : ∀ U₁ U₂ : GaugeConfig N L,
      (∀ e : Link4D L, IsPastFoldedLink M m e → U₁ e = U₂ e) → (h U₁) ^ 2 = (h U₂) ^ 2 :=
    fun U₁ U₂ heq => congrArg (· ^ 2) (hsupp U₁ U₂ heq)
  have hTh2 : wilsonExpectation N L β (foldedTransfer M m β (fun W => (h W) ^ 2)) =
      wilsonExpectation N L β (fun U => (h U) ^ 2) :=
    wilsonExpectation_foldedTransfer heven hm β (hh.pow 2) hh2_supp
  have hproj : wilsonExpectation N L β (fun U => T U * T U) =
      wilsonExpectation N L β (fun U => h U * T U) :=
    wilsonExpectation_foldedTransfer_mul heven hm β hh hT_cont hsupp hT_comp
  have hlhs_fn : foldedCondVariance M m β h =
      fun U => foldedTransfer M m β (fun W => (h W) ^ 2) U + (-1 : ℝ) * (T U) ^ 2 := by
    funext U
    rw [foldedCondVariance_eq_sub_sq M m β hh U]
    dsimp only [T]
    ring
  have hrhs_fn : (fun U : GaugeConfig N L => (h U - T U) ^ 2) =
      fun U => ((h U) ^ 2 + (-2 : ℝ) * (h U * T U)) + (T U * T U) := by
    funext U; ring
  rw [hlhs_fn, hrhs_fn,
    wilsonExpectation_add β
      (f := foldedTransfer M m β (fun W => (h W) ^ 2))
      (g := fun U => (-1 : ℝ) * (T U) ^ 2)
      (continuous_foldedTransfer M m β (hh.pow 2))
      (continuous_const.mul (hT_cont.pow 2)),
    wilsonExpectation_const_mul, hTh2,
    wilsonExpectation_add β
      (f := fun U => (h U) ^ 2 + (-2 : ℝ) * (h U * T U))
      (g := fun U => T U * T U)
      ((hh.pow 2).add (continuous_const.mul (hh.mul hT_cont)))
      (hT_cont.mul hT_cont),
    wilsonExpectation_add β
      (f := fun U => (h U) ^ 2)
      (g := fun U => (-2 : ℝ) * (h U * T U))
      (hh.pow 2)
      (continuous_const.mul (hh.mul hT_cont)),
    wilsonExpectation_const_mul, ← hproj]
  have hTsq : (fun U : GaugeConfig N L => (T U) ^ 2) = fun U => T U * T U := by
    funext U; ring
  rw [hTsq]
  ring

/-- **Exact Two-Replica Reformulation of `HasSpatialCollarConditionalVarianceFloor`**:
`HasSpatialCollarConditionalVarianceFloor` holds at thickness `ℓ` (`1 ≤ ℓ`, `k + ℓ ≤ M`) if and
only if half the expected squared difference `foldedCondVariance M (k + ℓ - 1) β h` of two
independently resampled inner configurations controls `(1 - q²) Var_β(h)`. -/
theorem hasSpatialCollarConditionalVarianceFloor_iff_twoReplica {N : ℕ}
    {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] {M k ℓ : ℕ}
    (heven : L 0 = 2 * M) (hℓ : 1 ≤ ℓ) (hkℓ : k + ℓ ≤ M) (β q : ℝ) :
    HasSpatialCollarConditionalVarianceFloor N L M k ℓ β q ↔
      ∀ (h : GaugeConfig N L → ℝ), Continuous h →
        (∀ (γ : Site4D L → SUN N) (U : GaugeConfig N L), h (gaugeTransform γ U) = h U) →
        (∀ U₁ U₂ : GaugeConfig N L,
          (∀ e : Link4D L, IsFoldedBoundarySpatialLink M k e → U₁ e = U₂ e) → h U₁ = h U₂) →
        (1 - q ^ 2) * wilsonVariance N L β h ≤
          wilsonExpectation N L β (foldedCondVariance M (k + ℓ - 1) β h) := by
  set m : ℕ := k + ℓ - 1
  have hm_lt : m < M := by omega
  constructor
  · intro hfl h hh hhg hh_bd
    have hh_past : ∀ U₁ U₂ : GaugeConfig N L,
        (∀ e : Link4D L, IsPastFoldedLink M k e → U₁ e = U₂ e) → h U₁ = h U₂ :=
      fun _ _ heq => hh_bd _ _ fun e he => heq e he.isPastFoldedLink
    have hh_supp_m : ∀ U₁ U₂ : GaugeConfig N L,
        (∀ e : Link4D L, IsPastFoldedLink M m e → U₁ e = U₂ e) → h U₁ = h U₂ :=
      fun _ _ heq => hh_past _ _ fun e he0 =>
        heq e (IsPastFoldedLink.mono (by omega : k ≤ m) he0)
    rw [wilsonExpectation_foldedCondVariance_eq heven hm_lt β hh hh_supp_m,
      ← blockFoldedTransfer_eq_foldedTransfer_last heven hℓ hkℓ β hh hh_past]
    exact hfl h hh hhg hh_bd
  · intro hrep h hh hhg hh_bd
    have hh_past : ∀ U₁ U₂ : GaugeConfig N L,
        (∀ e : Link4D L, IsPastFoldedLink M k e → U₁ e = U₂ e) → h U₁ = h U₂ :=
      fun _ _ heq => hh_bd _ _ fun e he => heq e he.isPastFoldedLink
    have hh_supp_m : ∀ U₁ U₂ : GaugeConfig N L,
        (∀ e : Link4D L, IsPastFoldedLink M m e → U₁ e = U₂ e) → h U₁ = h U₂ :=
      fun _ _ heq => hh_past _ _ fun e he0 =>
        heq e (IsPastFoldedLink.mono (by omega : k ≤ m) he0)
    rw [blockFoldedTransfer_eq_foldedTransfer_last heven hℓ hkℓ β hh hh_past,
      ← wilsonExpectation_foldedCondVariance_eq heven hm_lt β hh hh_supp_m]
    exact hrep h hh hhg hh_bd

/-- **Exact Rung-Plaquette Disjointness Across Thickness `2 ≤ ℓ` (`k + ℓ ≤ M`)**:
Every link `e₀` in `IsPastFoldedLink M k` (in particular, every spatial link on the inner 3D collar
`IsFoldedBoundarySpatialLink M k`) is completely disjoint from all `6 L_1 L_2 L_3` outer rung
plaquettes `IsRungPlaquette M (k + ℓ - 1)`, so resampling `e₀` incurs **zero** outer-rung penalty
`actionRung M (k + ℓ - 1)`. -/
theorem not_mem_boundaryFinset_of_isRungPlaquette_of_isPastFoldedLink
    {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] {M k ℓ : ℕ}
    (heven : L 0 = 2 * M) (hℓ : 2 ≤ ℓ) (hkℓ : k + ℓ ≤ M)
    {e₀ : Link4D L} (he₀ : IsPastFoldedLink M k e₀)
    {p : Plaquette4D L} (hp : IsRungPlaquette M (k + ℓ - 1) p) :
    e₀ ∉ boundaryFinset p := by
  intro hmem
  set m : ℕ := k + ℓ - 1
  rcases p with ⟨⟨x, μ, ν⟩, hlt⟩
  rcases hp with ⟨hμ0, hx0⟩
  dsimp only at hlt hμ0 hx0
  have hν0 : ν ≠ 0 := ne_of_gt (lt_of_le_of_lt (Fin.zero_le μ) hlt)
  subst hμ0
  rcases Finset.mem_image.mp hmem with ⟨i, _, hi⟩
  subst hi
  have hx_lt2M : (x 0).val < 2 * M := by rw [← heven]; exact ZMod.val_lt (x 0)
  fin_cases i
  · unfold plaquetteBoundaryLinks IsPastFoldedLink at he₀
    dsimp only at he₀
    simp only [↓reduceIte] at he₀
    omega
  · unfold plaquetteBoundaryLinks IsPastFoldedLink at he₀
    dsimp only at he₀
    simp only [hν0, ↓reduceIte, shiftSite, Function.update_self] at he₀
    have hadd_lt : (x 0).val + 1 < L 0 := by omega
    have hcast : x 0 + 1 = (((x 0).val + 1 : ℕ) : ZMod (L 0)) := by
      rw [Nat.cast_add, Nat.cast_one, ZMod.natCast_zmod_val]
    rw [hcast, ZMod.val_natCast_of_lt hadd_lt] at he₀
    omega
  · unfold plaquetteBoundaryLinks IsPastFoldedLink at he₀
    dsimp only at he₀
    have hsh : shiftSite x ν 0 = x 0 := by
      unfold shiftSite; exact Function.update_of_ne hν0.symm _ x
    simp only [↓reduceIte, hsh] at he₀
    omega
  · unfold plaquetteBoundaryLinks IsPastFoldedLink at he₀
    dsimp only at he₀
    simp only [hν0, ↓reduceIte] at he₀
    omega

theorem actionRung_update_of_isPastFoldedLink {N : ℕ}
    {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] {M k ℓ : ℕ}
    (heven : L 0 = 2 * M) (hℓ : 2 ≤ ℓ) (hkℓ : k + ℓ ≤ M) (β : ℝ)
    {e₀ : Link4D L} (he₀ : IsPastFoldedLink M k e₀)
    (U : GaugeConfig N L) (V : SUN N) :
    actionRung M (k + ℓ - 1) β (Function.update U e₀ V) =
      actionRung M (k + ℓ - 1) β U := by
  unfold actionRung
  apply congrArg (β * ·)
  refine Finset.sum_congr rfl fun p hp => ?_
  have hpR : IsRungPlaquette M (k + ℓ - 1) p := (Finset.mem_filter.mp hp).2
  rw [plaquetteHolonomy_update_of_not_mem_boundaryFinset
    (not_mem_boundaryFinset_of_isRungPlaquette_of_isPastFoldedLink heven hℓ hkℓ he₀ hpR)]

/-- Single-link `SU(N)` Haar mean of `F` holding all links `≠ e₀` fixed. -/
noncomputable def linkHaarMean {N : ℕ} {L : Fin 4 → ℕ}
    (e₀ : Link4D L) (F : GaugeConfig N L → ℝ) (U : GaugeConfig N L) : ℝ :=
  ∫ V : SUN N, F (Function.update U e₀ V) ∂(sunHaar N)

/-- Single-link `SU(N)` Haar conditional variance of `F` holding all links `≠ e₀` fixed. -/
noncomputable def linkHaarVariance {N : ℕ} {L : Fin 4 → ℕ}
    (e₀ : Link4D L) (F : GaugeConfig N L → ℝ) (U : GaugeConfig N L) : ℝ :=
  ∫ V : SUN N, (F (Function.update U e₀ V) - linkHaarMean e₀ F U) ^ 2 ∂(sunHaar N)

private theorem continuous_update_pair_local {N : ℕ} {L : Fin 4 → ℕ} (e₀ : Link4D L) :
    Continuous (fun q : GaugeConfig N L × SUN N => Function.update q.1 e₀ q.2) := by
  refine continuous_pi fun e => ?_
  by_cases h : e = e₀
  · subst h
    have hfn : (fun q : GaugeConfig N L × SUN N => Function.update q.1 e q.2 e) =
        fun q => q.2 := funext fun q => Function.update_self e q.2 q.1
    rw [hfn]; exact continuous_snd
  · have hfn : (fun q : GaugeConfig N L × SUN N => Function.update q.1 e₀ q.2 e) =
        fun q => q.1 e := funext fun q => Function.update_of_ne h q.2 q.1
    rw [hfn]; exact (continuous_apply e).comp continuous_fst

private theorem continuous_update_right_local {N : ℕ} {L : Fin 4 → ℕ}
    (e₀ : Link4D L) (U : GaugeConfig N L) :
    Continuous (fun V : SUN N => Function.update U e₀ V) := by
  refine continuous_pi fun e => ?_
  by_cases h : e = e₀
  · subst h
    have hfn : (fun V : SUN N => Function.update U e V e) = id :=
      funext fun V => Function.update_self e V U
    rw [hfn]; exact continuous_id
  · have hfn : (fun V : SUN N => Function.update U e₀ V e) = fun _ => U e :=
      funext fun V => Function.update_of_ne h V U
    rw [hfn]; exact continuous_const

theorem continuous_linkHaarMean {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (e₀ : Link4D L) {F : GaugeConfig N L → ℝ} (hF : Continuous F) :
    Continuous (linkHaarMean e₀ F) := by
  have hc := continuous_parametric_integral_of_continuous
    (μ := sunHaar N)
    (f := fun (U : GaugeConfig N L) (V : SUN N) => F (Function.update U e₀ V))
    (hF.comp (continuous_update_pair_local e₀)) (s := Set.univ) isCompact_univ
  unfold linkHaarMean
  simpa only [Measure.restrict_univ] using hc

theorem continuous_linkHaarVariance {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (e₀ : Link4D L) {F : GaugeConfig N L → ℝ} (hF : Continuous F) :
    Continuous (linkHaarVariance e₀ F) := by
  have hunc : Continuous (fun q : GaugeConfig N L × SUN N =>
      (F (Function.update q.1 e₀ q.2) - linkHaarMean e₀ F q.1) ^ 2) :=
    ((hF.comp (continuous_update_pair_local e₀)).sub
      ((continuous_linkHaarMean e₀ hF).comp continuous_fst)).pow 2
  have hc := continuous_parametric_integral_of_continuous
    (μ := sunHaar N)
    (f := fun (U : GaugeConfig N L) (V : SUN N) =>
      (F (Function.update U e₀ V) - linkHaarMean e₀ F U) ^ 2)
    hunc (s := Set.univ) isCompact_univ
  unfold linkHaarVariance
  simpa only [Measure.restrict_univ] using hc

theorem linkHaarVariance_nonneg {N : ℕ} {L : Fin 4 → ℕ}
    (e₀ : Link4D L) (F : GaugeConfig N L → ℝ) (U : GaugeConfig N L) :
    0 ≤ linkHaarVariance e₀ F U :=
  integral_nonneg fun _ => sq_nonneg _

/-- Exact two-replica Haar representation
`linkHaarVariance e₀ F U = (1 / 2) ∫ V₁, ∫ V₂, (F(update U e₀ V₁) - F(update U e₀ V₂))²`. -/
theorem linkHaarVariance_eq_half_twoReplica {N : ℕ} {L : Fin 4 → ℕ}
    (e₀ : Link4D L) {F : GaugeConfig N L → ℝ} (hF : Continuous F) (U : GaugeConfig N L) :
    linkHaarVariance e₀ F U =
      (1 / 2 : ℝ) *
        ∫ V₁ : SUN N, ∫ V₂ : SUN N,
          (F (Function.update U e₀ V₁) - F (Function.update U e₀ V₂)) ^ 2
        ∂(sunHaar N) ∂(sunHaar N) := by
  let f : SUN N → ℝ := fun V => F (Function.update U e₀ V)
  have hf_cont : Continuous f := hF.comp (continuous_update_right_local e₀ U)
  set μ : ℝ := linkHaarMean e₀ F U
  let g : SUN N → ℝ := fun V => f V - μ
  have hg_cont : Continuous g := hf_cont.sub continuous_const
  have hint_g : ∫ V : SUN N, g V ∂(sunHaar N) = 0 := by
    have hexp : g = fun V => f V - μ := rfl
    rw [hexp,
      integral_sub (f := f) (g := fun _ => μ)
        (hf_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
        (integrable_const μ),
      integral_const]
    have hreal : (sunHaar N).real Set.univ = 1 := by simp [Measure.real]
    rw [hreal, one_smul]
    change linkHaarMean e₀ F U - μ = 0
    ring
  set I₂ : ℝ := ∫ V : SUN N, (g V) ^ 2 ∂(sunHaar N)
  have hinner : ∀ V₁ : SUN N,
      ∫ V₂ : SUN N, (f V₁ - f V₂) ^ 2 ∂(sunHaar N) = (g V₁) ^ 2 + I₂ := by
    intro V₁
    have hexp : (fun V₂ : SUN N => (f V₁ - f V₂) ^ 2) =
        fun V₂ => ((g V₁) ^ 2 - (2 * g V₁) * g V₂) + (g V₂) ^ 2 := by
      funext V₂; dsimp only [g]; ring
    rw [hexp,
      integral_add
        (f := fun V₂ => (g V₁) ^ 2 - (2 * g V₁) * g V₂)
        (g := fun V₂ => (g V₂) ^ 2)
        ((continuous_const.sub (continuous_const.mul hg_cont)).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _))
        ((hg_cont.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)),
      integral_sub
        (f := fun _ => (g V₁) ^ 2)
        (g := fun V₂ => (2 * g V₁) * g V₂)
        (integrable_const ((g V₁) ^ 2))
        ((continuous_const.mul hg_cont).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)),
      integral_const, integral_const_mul, hint_g]
    have hreal : (sunHaar N).real Set.univ = 1 := by simp [Measure.real]
    rw [hreal, one_smul]
    dsimp only [I₂]
    ring
  have houter :
      ∫ V₁ : SUN N, (∫ V₂ : SUN N, (f V₁ - f V₂) ^ 2 ∂(sunHaar N)) ∂(sunHaar N) = 2 * I₂ := by
    simp_rw [hinner]
    rw [integral_add
      (f := fun V₁ => (g V₁) ^ 2)
      (g := fun _ => I₂)
      ((hg_cont.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      (integrable_const I₂),
      integral_const]
    have hreal : (sunHaar N).real Set.univ = 1 := by simp [Measure.real]
    rw [hreal, one_smul]
    dsimp only [I₂]
    ring
  change I₂ = (1 / 2 : ℝ) *
    (∫ V₁ : SUN N, (∫ V₂ : SUN N, (f V₁ - f V₂) ^ 2 ∂(sunHaar N)) ∂(sunHaar N))
  rw [houter]
  ring

theorem linkHaarVariance_le_sub_const_sq {N : ℕ} {L : Fin 4 → ℕ}
    (e₀ : Link4D L) {F : GaugeConfig N L → ℝ} (hF : Continuous F)
    (U : GaugeConfig N L) (c : ℝ) :
    linkHaarVariance e₀ F U ≤
      ∫ V : SUN N, (F (Function.update U e₀ V) - c) ^ 2 ∂(sunHaar N) := by
  let f : SUN N → ℝ := fun V => F (Function.update U e₀ V)
  have hf_cont : Continuous f := hF.comp (continuous_update_right_local e₀ U)
  set μ : ℝ := linkHaarMean e₀ F U
  have hint_diff : ∫ V : SUN N, (f V - μ) ∂(sunHaar N) = 0 := by
    rw [integral_sub (f := f) (g := fun _ => μ)
      (hf_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      (integrable_const μ),
      integral_const]
    have hreal : (sunHaar N).real Set.univ = 1 := by simp [Measure.real]
    rw [hreal, one_smul]
    change linkHaarMean e₀ F U - μ = 0
    ring
  have hexp : (fun V : SUN N => (f V - c) ^ 2) =
      fun V => ((f V - μ) ^ 2 + (2 * (μ - c)) * (f V - μ)) + (μ - c) ^ 2 := by
    funext V; ring
  change ∫ V : SUN N, (f V - μ) ^ 2 ∂(sunHaar N) ≤ ∫ V : SUN N, (f V - c) ^ 2 ∂(sunHaar N)
  rw [hexp,
    integral_add
      (f := fun V => (f V - μ) ^ 2 + (2 * (μ - c)) * (f V - μ))
      (g := fun _ => (μ - c) ^ 2)
      ((((hf_cont.sub continuous_const).pow 2).add
        (continuous_const.mul (hf_cont.sub continuous_const))).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _))
      (integrable_const ((μ - c) ^ 2)),
    integral_add
      (f := fun V => (f V - μ) ^ 2)
      (g := fun V => (2 * (μ - c)) * (f V - μ))
      (((hf_cont.sub continuous_const).pow 2).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _))
      ((continuous_const.mul (hf_cont.sub continuous_const)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)),
    integral_const_mul, hint_diff, integral_const]
  have hreal : (sunHaar N).real Set.univ = 1 := by simp [Measure.real]
  rw [hreal, one_smul]
  linarith [sq_nonneg (μ - c)]

/-- **Volume-Free Single-Link 6-Plaquette Heat-Bath Conditional Variance Floor (`β ≥ 0`)**:
Because `linkLocalKernel e₀ β` depends exclusively on the `≤ 6` 4D plaquettes incident to `e₀`
(with **zero** `L_1 L_2 L_3` spatial-volume factor), the single-link conditional variance dominates
`e^{-12 β} * linkHaarVariance e₀ F U` pointwise across all 4D tori `L`. -/
theorem exp_neg_twelve_mul_linkHaarVariance_le_linkGibbsUpdate {N : ℕ} (hN : 1 ≤ N)
    {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] (e₀ : Link4D L) {β : ℝ} (hβ : 0 ≤ β)
    {F : GaugeConfig N L → ℝ} (hF : Continuous F) (U : GaugeConfig N L) :
    Real.exp (-12 * β) * linkHaarVariance e₀ F U ≤
      linkGibbsUpdate e₀ β (fun W => (F W - linkGibbsUpdate e₀ β F W) ^ 2) U := by
  have hNr_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  let Q : GaugeConfig N L → ℝ := linkGibbsUpdate e₀ β F
  have hQ_cont : Continuous Q := continuous_linkGibbsUpdate e₀ β hF
  let H : GaugeConfig N L → ℝ := fun W => (F W - Q W) ^ 2
  have hH_cont : Continuous H := (hF.sub hQ_cont).pow 2
  have hcU : Continuous (fun V : SUN N => Function.update U e₀ V) :=
    continuous_update_right_local e₀ U
  have hHU_eq : ∀ V : SUN N, H (Function.update U e₀ V) =
      (F (Function.update U e₀ V) - Q U) ^ 2 := by
    intro V
    dsimp only [H, Q]
    rw [linkGibbsUpdate_update_self]
  have hker_bounds : ∀ V : SUN N,
      Real.exp (-12 * β) ≤ linkLocalKernel e₀ β U V ∧ linkLocalKernel e₀ β U V ≤ 1 := by
    intro V
    have hsum_bounds :
        0 ≤ ∑ p ∈ incidentPlaquettes e₀,
            (1 - ((plaquetteHolonomy (Function.update U e₀ V) p).1.trace.re) / (N : ℝ)) ∧
          ∑ p ∈ incidentPlaquettes e₀,
            (1 - ((plaquetteHolonomy (Function.update U e₀ V) p).1.trace.re) / (N : ℝ)) ≤ 12 := by
      refine ⟨Finset.sum_nonneg fun p _ => ?_, ?_⟩
      · have habs := abs_re_trace_le_dim_of_mem_unitaryGroup
          ((Matrix.mem_specialUnitaryGroup_iff.mp
            (plaquetteHolonomy (Function.update U e₀ V) p).2).1)
        have hle : ((plaquetteHolonomy (Function.update U e₀ V) p).1.trace.re) / (N : ℝ) ≤ 1 :=
          (div_le_one hNr_pos).mpr (abs_le.mp habs).2
        linarith
      · calc
          ∑ p ∈ incidentPlaquettes e₀,
              (1 - ((plaquetteHolonomy (Function.update U e₀ V) p).1.trace.re) / (N : ℝ))
              ≤ ∑ _p ∈ incidentPlaquettes e₀, (2 : ℝ) := by
                refine Finset.sum_le_sum fun p _ => ?_
                have habs := abs_re_trace_le_dim_of_mem_unitaryGroup
                  ((Matrix.mem_specialUnitaryGroup_iff.mp
                    (plaquetteHolonomy (Function.update U e₀ V) p).2).1)
                have hge : (-1 : ℝ) ≤
                    ((plaquetteHolonomy (Function.update U e₀ V) p).1.trace.re) / (N : ℝ) := by
                  rw [le_div_iff₀ hNr_pos]
                  linarith [(abs_le.mp habs).1]
                linarith
          _ = ((incidentPlaquettes e₀).card : ℝ) * 2 := by simp
          _ ≤ 6 * 2 := by
              have h6 : ((incidentPlaquettes e₀).card : ℝ) ≤ 6 := by
                exact_mod_cast card_incidentPlaquettes_le_six e₀
              linarith
          _ = 12 := by norm_num
    unfold linkLocalKernel linkLocalAction
    refine ⟨Real.exp_le_exp.mpr (by nlinarith [hsum_bounds.2]),
      Real.exp_le_one_iff.mpr (by nlinarith [hsum_bounds.1])⟩
  have hden_pos : 0 < linkLocalDenom e₀ β U := linkLocalDenom_pos e₀ β U
  have hden_le1 : linkLocalDenom e₀ β U ≤ 1 := by
    unfold linkLocalDenom
    calc
      ∫ V : SUN N, linkLocalKernel e₀ β U V ∂(sunHaar N)
          ≤ ∫ _V : SUN N, (1 : ℝ) ∂(sunHaar N) :=
            integral_mono
              ((continuous_linkLocalKernel_right e₀ β U).integrable_of_hasCompactSupport
                (HasCompactSupport.of_compactSpace _))
              (integrable_const 1) fun V => (hker_bounds V).2
      _ = 1 := by simp [Measure.real]
  have hnum_ge :
      Real.exp (-12 * β) * linkHaarVariance e₀ F U ≤
        ∫ V : SUN N, H (Function.update U e₀ V) * linkLocalKernel e₀ β U V ∂(sunHaar N) := by
    calc
      Real.exp (-12 * β) * linkHaarVariance e₀ F U
          ≤ Real.exp (-12 * β) *
              ∫ V : SUN N, (F (Function.update U e₀ V) - Q U) ^ 2 ∂(sunHaar N) :=
            mul_le_mul_of_nonneg_left (linkHaarVariance_le_sub_const_sq e₀ hF U (Q U))
              (le_of_lt (Real.exp_pos _))
      _ = ∫ V : SUN N,
            Real.exp (-12 * β) * (F (Function.update U e₀ V) - Q U) ^ 2 ∂(sunHaar N) :=
            (integral_const_mul _ _).symm
      _ ≤ ∫ V : SUN N, H (Function.update U e₀ V) * linkLocalKernel e₀ β U V ∂(sunHaar N) := by
            refine integral_mono
              ((continuous_const.mul (((hF.comp hcU).sub continuous_const).pow 2)).integrable_of_hasCompactSupport
                (HasCompactSupport.of_compactSpace _))
              (((hH_cont.comp hcU).mul (continuous_linkLocalKernel_right e₀ β U)).integrable_of_hasCompactSupport
                (HasCompactSupport.of_compactSpace _)) fun V => ?_
            rw [hHU_eq V, mul_comm (Real.exp (-12 * β))]
            exact mul_le_mul_of_nonneg_left (hker_bounds V).1 (sq_nonneg _)
  have hnum_nn : 0 ≤ Real.exp (-12 * β) * linkHaarVariance e₀ F U :=
    mul_nonneg (le_of_lt (Real.exp_pos _)) (linkHaarVariance_nonneg e₀ F U)
  change Real.exp (-12 * β) * linkHaarVariance e₀ F U ≤ linkGibbsUpdate e₀ β H U
  unfold linkGibbsUpdate
  calc
    Real.exp (-12 * β) * linkHaarVariance e₀ F U
        = (Real.exp (-12 * β) * linkHaarVariance e₀ F U) / 1 := (div_one _).symm
    _ ≤ (Real.exp (-12 * β) * linkHaarVariance e₀ F U) / linkLocalDenom e₀ β U :=
        div_le_div_of_nonneg_left hnum_nn hden_pos hden_le1
    _ ≤ (∫ V : SUN N, H (Function.update U e₀ V) * linkLocalKernel e₀ β U V ∂(sunHaar N)) /
          linkLocalDenom e₀ β U :=
        div_le_div_of_nonneg_right hnum_ge (le_of_lt hden_pos)

theorem exp_neg_twelve_mul_wilsonExpectation_linkHaarVariance_le {N : ℕ} (hN : 1 ≤ N)
    {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] (e₀ : Link4D L) {β : ℝ} (hβ : 0 ≤ β)
    {F : GaugeConfig N L → ℝ} (hF : Continuous F) :
    Real.exp (-12 * β) * wilsonExpectation N L β (linkHaarVariance e₀ F) ≤
      wilsonExpectation N L β (fun U => (F U - linkGibbsUpdate e₀ β F U) ^ 2) := by
  let H : GaugeConfig N L → ℝ := fun W => (F W - linkGibbsUpdate e₀ β F W) ^ 2
  have hH_cont : Continuous H := (hF.sub (continuous_linkGibbsUpdate e₀ β hF)).pow 2
  have hHV_cont : Continuous (linkHaarVariance e₀ F) := continuous_linkHaarVariance e₀ hF
  rw [← wilsonExpectation_const_mul, ← wilsonExpectation_linkGibbsUpdate e₀ β hH_cont]
  unfold wilsonExpectation
  refine div_le_div_of_nonneg_right ?_ (le_of_lt (partitionFunction_pos N L β))
  exact integral_mono
    (((continuous_const.mul hHV_cont).mul (continuous_boltzmannWeight β)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))
    (((continuous_linkGibbsUpdate e₀ β hH_cont).mul
      (continuous_boltzmannWeight β)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))
    fun U => mul_le_mul_of_nonneg_right
      (exp_neg_twelve_mul_linkHaarVariance_le_linkGibbsUpdate hN e₀ hβ hF U)
      (le_of_lt (boltzmannWeight_pos β U))

/-- Sequential single-link Gibbs heat-bath sweep across an ordered list of links. -/
noncomputable def pastLinkGibbsSweep {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] :
    List (Link4D L) → ℝ → (GaugeConfig N L → ℝ) → GaugeConfig N L → ℝ
  | [], _, F => F
  | e :: es, β, F => pastLinkGibbsSweep es β (linkGibbsUpdate e β F)

/-- Telescoping sum of single-link `L²(μ_β)` conditional-fluctuation variances along `es`. -/
noncomputable def pastLinkGibbsFluctSum (N : ℕ) (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)] :
    List (Link4D L) → ℝ → (GaugeConfig N L → ℝ) → ℝ
  | [], _, _ => 0
  | e :: es, β, F =>
      wilsonExpectation N L β (fun U => (F U - linkGibbsUpdate e β F U) ^ 2) +
        pastLinkGibbsFluctSum N L es β (linkGibbsUpdate e β F)

/-- Telescoping sum of expected single-link `SU(N)` Haar conditional variances along `es`. -/
noncomputable def pastLinkHaarVarSum (N : ℕ) (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)] :
    List (Link4D L) → ℝ → (GaugeConfig N L → ℝ) → ℝ
  | [], _, _ => 0
  | e :: es, β, F =>
      wilsonExpectation N L β (linkHaarVariance e F) +
        pastLinkHaarVarSum N L es β (linkGibbsUpdate e β F)

theorem continuous_pastLinkGibbsSweep {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (es : List (Link4D L)) (β : ℝ) {F : GaugeConfig N L → ℝ} (hF : Continuous F) :
    Continuous (pastLinkGibbsSweep es β F) := by
  induction es generalizing F with
  | nil => exact hF
  | cons e es ih => exact ih (continuous_linkGibbsUpdate e β hF)

private theorem wilsonExpectation_sub_sq_eq_pastLinkGibbsFluctSum_add {N : ℕ}
    {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] {M m : ℕ}
    (es : List (Link4D L)) (hes : ∀ e ∈ es, IsPastFoldedLink M m e) (β : ℝ)
    {F T : GaugeConfig N L → ℝ} (hF : Continuous F) (hT : Continuous T)
    (hT_comp : ∀ U₁ U₂ : GaugeConfig N L,
      (∀ e : Link4D L, ¬IsPastFoldedLink M m e → U₁ e = U₂ e) → T U₁ = T U₂) :
    wilsonExpectation N L β (fun U => (F U - T U) ^ 2) =
      pastLinkGibbsFluctSum N L es β F +
        wilsonExpectation N L β (fun U => (pastLinkGibbsSweep es β F U - T U) ^ 2) := by
  induction es generalizing F with
  | nil =>
      dsimp only [pastLinkGibbsFluctSum, pastLinkGibbsSweep]
      ring
  | cons e es ih =>
      have he_past : IsPastFoldedLink M m e := hes e List.mem_cons_self
      have hes_rest : ∀ e' ∈ es, IsPastFoldedLink M m e' :=
        fun e' he' => hes e' (List.mem_cons_of_mem e he')
      let F' : GaugeConfig N L → ℝ := linkGibbsUpdate e β F
      have hF' : Continuous F' := continuous_linkGibbsUpdate e β hF
      have hT_indep : ∀ (U : GaugeConfig N L) (V : SUN N), T (Function.update U e V) = T U := by
        intro U V
        refine hT_comp _ _ fun e' he'_np => ?_
        have hne : e' ≠ e := fun h => he'_np (h ▸ he_past)
        exact Function.update_of_ne hne V U
      have hcross :
          wilsonExpectation N L β (fun U => F' U * (F' U - T U)) =
            wilsonExpectation N L β (fun U => F U * (F' U - T U)) :=
        wilsonExpectation_linkGibbsUpdate_mul e β hF (hF'.sub hT) fun U V => by
          dsimp only [F']
          rw [linkGibbsUpdate_update_self, hT_indep]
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
      rw [hstep, ih hes_rest hF']
      ring

/-- **Exact Multi-Link Glauber Orthogonal Decomposition of Two-Replica Conditional Variance**:
For any list `es` of links in `IsPastFoldedLink M m` (in particular, any ordering of links on the
inner 3D collar `IsFoldedBoundarySpatialLink M k` when `m = k + ℓ - 1`, `1 ≤ ℓ`, `k + ℓ ≤ M`),
`⟨foldedCondVariance M m β h⟩_β` decomposes exactly into the telescoping sum of single-link
conditional-fluctuation variances `pastLinkGibbsFluctSum N L es β h` plus the non-negative
residual variance after sweeping `es`. -/
theorem wilsonExpectation_foldedCondVariance_eq_pastLinkGibbsFluctSum {N : ℕ}
    {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] {M m : ℕ}
    (heven : L 0 = 2 * M) (hm : m < M)
    (es : List (Link4D L)) (hes : ∀ e ∈ es, IsPastFoldedLink M m e) (β : ℝ)
    {h : GaugeConfig N L → ℝ} (hh : Continuous h)
    (hsupp : ∀ U₁ U₂ : GaugeConfig N L,
      (∀ e : Link4D L, IsPastFoldedLink M m e → U₁ e = U₂ e) → h U₁ = h U₂) :
    wilsonExpectation N L β (foldedCondVariance M m β h) =
      pastLinkGibbsFluctSum N L es β h +
        wilsonExpectation N L β
          (fun U => (pastLinkGibbsSweep es β h U - foldedTransfer M m β h U) ^ 2) := by
  rw [wilsonExpectation_foldedCondVariance_eq heven hm β hh hsupp]
  exact wilsonExpectation_sub_sq_eq_pastLinkGibbsFluctSum_add es hes β hh
    (continuous_foldedTransfer M m β hh)
    (fun _ _ heq => foldedTransfer_congr_comp M m β h heq)

theorem exp_neg_twelve_mul_pastLinkHaarVarSum_le_pastLinkGibbsFluctSum {N : ℕ} (hN : 1 ≤ N)
    {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] (es : List (Link4D L)) {β : ℝ} (hβ : 0 ≤ β)
    {F : GaugeConfig N L → ℝ} (hF : Continuous F) :
    Real.exp (-12 * β) * pastLinkHaarVarSum N L es β F ≤
      pastLinkGibbsFluctSum N L es β F := by
  induction es generalizing F with
  | nil =>
      dsimp only [pastLinkHaarVarSum, pastLinkGibbsFluctSum]
      simp
  | cons e es ih =>
      dsimp only [pastLinkHaarVarSum, pastLinkGibbsFluctSum]
      have h1 := exp_neg_twelve_mul_wilsonExpectation_linkHaarVariance_le hN e hβ hF
      have h2 := ih (continuous_linkGibbsUpdate e β hF)
      linarith

/-- **Volume-Free Multi-Link Haar Variance Lower Bound on Two-Replica Conditional Variance**:
Eliminates the full-slice Doeblin exponential loss `exp(-12 * β * L_1 * L_2 * L_3)` by lower-bounding
`⟨foldedCondVariance M m β h⟩_β` directly by `exp(-12 * β) * pastLinkHaarVarSum N L es β h`
across any list `es` of links in `IsPastFoldedLink M m` (`β ≥ 0`). -/
theorem exp_neg_twelve_mul_pastLinkHaarVarSum_le_foldedCondVariance {N : ℕ} (hN : 1 ≤ N)
    {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] {M m : ℕ}
    (heven : L 0 = 2 * M) (hm : m < M)
    (es : List (Link4D L)) (hes : ∀ e ∈ es, IsPastFoldedLink M m e) {β : ℝ} (hβ : 0 ≤ β)
    {h : GaugeConfig N L → ℝ} (hh : Continuous h)
    (hsupp : ∀ U₁ U₂ : GaugeConfig N L,
      (∀ e : Link4D L, IsPastFoldedLink M m e → U₁ e = U₂ e) → h U₁ = h U₂) :
    Real.exp (-12 * β) * pastLinkHaarVarSum N L es β h ≤
      wilsonExpectation N L β (foldedCondVariance M m β h) := by
  rw [wilsonExpectation_foldedCondVariance_eq_pastLinkGibbsFluctSum heven hm es hes β hh hsupp]
  have hrem_nn : 0 ≤ wilsonExpectation N L β
      (fun U => (pastLinkGibbsSweep es β h U - foldedTransfer M m β h U) ^ 2) := by
    unfold wilsonExpectation
    exact div_nonneg
      (integral_nonneg fun U => mul_nonneg (sq_nonneg _) (le_of_lt (boltzmannWeight_pos β U)))
      (le_of_lt (partitionFunction_pos N L β))
  linarith [exp_neg_twelve_mul_pastLinkHaarVarSum_le_pastLinkGibbsFluctSum hN es hβ hh]

/-- **Volume-Free Single-Link Haar Variance Lower Bound on Block Conditional Fluctuation
(`1 ≤ ℓ`, `k + ℓ ≤ M`, `β ≥ 0`)**:
For every link `e₀ ∈ IsPastFoldedLink M (k + ℓ - 1)` (in particular, any spatial link `e₀` on the
inner 3D collar `IsFoldedBoundarySpatialLink M k`),
`e^{-12 β} ⟨linkHaarVariance e₀ h⟩_β ≤ ⟨(h - blockFoldedTransfer M k β ℓ h)²⟩_β`, completely
free of `L_0, L_1, L_2, L_3`. -/
theorem exp_neg_twelve_mul_linkHaarVariance_le_blockFoldedTransfer_fluct {N : ℕ} (hN : 1 ≤ N)
    {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] {M k ℓ : ℕ}
    (heven : L 0 = 2 * M) (hℓ : 1 ≤ ℓ) (hkℓ : k + ℓ ≤ M) {β : ℝ} (hβ : 0 ≤ β)
    {e₀ : Link4D L} (he₀ : IsPastFoldedLink M (k + ℓ - 1) e₀)
    {h : GaugeConfig N L → ℝ} (hh : Continuous h)
    (hsupp : ∀ U₁ U₂ : GaugeConfig N L,
      (∀ e : Link4D L, IsPastFoldedLink M k e → U₁ e = U₂ e) → h U₁ = h U₂) :
    Real.exp (-12 * β) * wilsonExpectation N L β (linkHaarVariance e₀ h) ≤
      wilsonExpectation N L β (fun U => (h U - blockFoldedTransfer M k β ℓ h U) ^ 2) := by
  set m : ℕ := k + ℓ - 1
  have hm_lt : m < M := by omega
  have hh_supp_m : ∀ U₁ U₂ : GaugeConfig N L,
      (∀ e : Link4D L, IsPastFoldedLink M m e → U₁ e = U₂ e) → h U₁ = h U₂ :=
    fun _ _ heq => hsupp _ _ fun e he =>
      heq e (IsPastFoldedLink.mono (by omega : k ≤ m) he)
  have h1 := exp_neg_twelve_mul_pastLinkHaarVarSum_le_foldedCondVariance
    hN heven hm_lt [e₀] (by intro e he; simp only [List.mem_singleton] at he; subst he; exact he₀)
    hβ hh hh_supp_m
  dsimp only [pastLinkHaarVarSum] at h1
  rw [add_zero] at h1
  rw [blockFoldedTransfer_eq_foldedTransfer_last heven hℓ hkℓ β hh hsupp,
    ← wilsonExpectation_foldedCondVariance_eq heven hm_lt β hh hh_supp_m]
  exact h1

/-! ## Section 11: Two-Sided Haar-Variance Sandwich, Exhaustive Multi-Sweep Residual Decay Across All Collar Observables, and Plaquette-Disjoint Multi-Link Collapse -/

/-- Explicit `es = []` empty-sweep identity: `pastLinkGibbsFluctSum N L [] β h = 0`, and the
residual term in `wilsonExpectation_foldedCondVariance_eq_pastLinkGibbsFluctSum` carries the entire
two-replica conditional variance `⟨foldedCondVariance M m β h⟩_β`. -/
theorem wilsonExpectation_foldedCondVariance_nil_residual {N : ℕ}
    {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] {M m : ℕ}
    (heven : L 0 = 2 * M) (hm : m < M) (β : ℝ)
    {h : GaugeConfig N L → ℝ} (hh : Continuous h)
    (hsupp : ∀ U₁ U₂ : GaugeConfig N L,
      (∀ e : Link4D L, IsPastFoldedLink M m e → U₁ e = U₂ e) → h U₁ = h U₂) :
    pastLinkGibbsFluctSum N L ([] : List (Link4D L)) β h = 0 ∧
      wilsonExpectation N L β
          (fun U => (pastLinkGibbsSweep ([] : List (Link4D L)) β h U -
            foldedTransfer M m β h U) ^ 2) =
        wilsonExpectation N L β (foldedCondVariance M m β h) := by
  refine ⟨rfl, ?_⟩
  have h0 := wilsonExpectation_foldedCondVariance_eq_pastLinkGibbsFluctSum
    heven hm ([] : List (Link4D L)) (by intro _ hmem; cases hmem) β hh hsupp
  dsimp only [pastLinkGibbsFluctSum] at h0
  linarith

private theorem linkHaarMean_update_self_local {N : ℕ} {L : Fin 4 → ℕ}
    (e₀ : Link4D L) (F : GaugeConfig N L → ℝ) (U : GaugeConfig N L) (W : SUN N) :
    linkHaarMean e₀ F (Function.update U e₀ W) = linkHaarMean e₀ F U := by
  unfold linkHaarMean
  refine integral_congr_ae (Filter.Eventually.of_forall fun V => ?_)
  simp [Function.update_idem]

/-- Symmetric 6-plaquette upper bound `linkGibbsUpdate e₀ β ((F - linkHaarMean e₀ F)²) U ≤
e^{12 β} * linkHaarVariance e₀ F U` (`β ≥ 0`). -/
theorem linkGibbsUpdate_sub_linkHaarMean_sq_le_exp_twelve_mul_linkHaarVariance {N : ℕ}
    (hN : 1 ≤ N) {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] (e₀ : Link4D L)
    {β : ℝ} (hβ : 0 ≤ β) {F : GaugeConfig N L → ℝ} (hF : Continuous F)
    (U : GaugeConfig N L) :
    linkGibbsUpdate e₀ β (fun W => (F W - linkHaarMean e₀ F W) ^ 2) U ≤
      Real.exp (12 * β) * linkHaarVariance e₀ F U := by
  have hNr_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  let M : GaugeConfig N L → ℝ := linkHaarMean e₀ F
  have hM_cont : Continuous M := continuous_linkHaarMean e₀ hF
  let H : GaugeConfig N L → ℝ := fun W => (F W - M W) ^ 2
  have hH_cont : Continuous H := (hF.sub hM_cont).pow 2
  have hcU : Continuous (fun V : SUN N => Function.update U e₀ V) :=
    continuous_update_right_local e₀ U
  have hHU_eq : ∀ V : SUN N, H (Function.update U e₀ V) =
      (F (Function.update U e₀ V) - M U) ^ 2 := by
    intro V
    dsimp only [H, M]
    rw [linkHaarMean_update_self_local]
  have hker_bounds : ∀ V : SUN N,
      Real.exp (-12 * β) ≤ linkLocalKernel e₀ β U V ∧ linkLocalKernel e₀ β U V ≤ 1 := by
    intro V
    have hsum_bounds :
        0 ≤ ∑ p ∈ incidentPlaquettes e₀,
            (1 - ((plaquetteHolonomy (Function.update U e₀ V) p).1.trace.re) / (N : ℝ)) ∧
          ∑ p ∈ incidentPlaquettes e₀,
            (1 - ((plaquetteHolonomy (Function.update U e₀ V) p).1.trace.re) / (N : ℝ)) ≤ 12 := by
      refine ⟨Finset.sum_nonneg fun p _ => ?_, ?_⟩
      · have habs := abs_re_trace_le_dim_of_mem_unitaryGroup
          ((Matrix.mem_specialUnitaryGroup_iff.mp
            (plaquetteHolonomy (Function.update U e₀ V) p).2).1)
        have hle : ((plaquetteHolonomy (Function.update U e₀ V) p).1.trace.re) / (N : ℝ) ≤ 1 :=
          (div_le_one hNr_pos).mpr (abs_le.mp habs).2
        linarith
      · calc
          ∑ p ∈ incidentPlaquettes e₀,
              (1 - ((plaquetteHolonomy (Function.update U e₀ V) p).1.trace.re) / (N : ℝ))
              ≤ ∑ _p ∈ incidentPlaquettes e₀, (2 : ℝ) := by
                refine Finset.sum_le_sum fun p _ => ?_
                have habs := abs_re_trace_le_dim_of_mem_unitaryGroup
                  ((Matrix.mem_specialUnitaryGroup_iff.mp
                    (plaquetteHolonomy (Function.update U e₀ V) p).2).1)
                have hge : (-1 : ℝ) ≤
                    ((plaquetteHolonomy (Function.update U e₀ V) p).1.trace.re) / (N : ℝ) := by
                  rw [le_div_iff₀ hNr_pos]
                  linarith [(abs_le.mp habs).1]
                linarith
          _ = ((incidentPlaquettes e₀).card : ℝ) * 2 := by simp
          _ ≤ 6 * 2 := by
              have h6 : ((incidentPlaquettes e₀).card : ℝ) ≤ 6 := by
                exact_mod_cast card_incidentPlaquettes_le_six e₀
              linarith
          _ = 12 := by norm_num
    unfold linkLocalKernel linkLocalAction
    refine ⟨Real.exp_le_exp.mpr (by nlinarith [hsum_bounds.2]),
      Real.exp_le_one_iff.mpr (by nlinarith [hsum_bounds.1])⟩
  have hden_ge : Real.exp (-12 * β) ≤ linkLocalDenom e₀ β U := by
    unfold linkLocalDenom
    calc
      Real.exp (-12 * β)
          = ∫ _V : SUN N, Real.exp (-12 * β) ∂(sunHaar N) := by simp [Measure.real]
      _ ≤ ∫ V : SUN N, linkLocalKernel e₀ β U V ∂(sunHaar N) :=
          integral_mono (integrable_const _)
            ((continuous_linkLocalKernel_right e₀ β U).integrable_of_hasCompactSupport
              (HasCompactSupport.of_compactSpace _))
            fun V => (hker_bounds V).1
  have hnum_le :
      ∫ V : SUN N, H (Function.update U e₀ V) * linkLocalKernel e₀ β U V ∂(sunHaar N) ≤
        linkHaarVariance e₀ F U := by
    unfold linkHaarVariance
    refine integral_mono
      (((hH_cont.comp hcU).mul (continuous_linkLocalKernel_right e₀ β U)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _))
      ((((hF.comp hcU).sub continuous_const).pow 2).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _))
      fun V => ?_
    rw [hHU_eq V]
    exact le_trans (mul_le_mul_of_nonneg_left (hker_bounds V).2 (sq_nonneg _)) (by ring_nf; rfl)
  have hnum_nn : 0 ≤
      ∫ V : SUN N, H (Function.update U e₀ V) * linkLocalKernel e₀ β U V ∂(sunHaar N) :=
    integral_nonneg fun V => mul_nonneg (by rw [hHU_eq V]; exact sq_nonneg _)
      (le_of_lt (Real.exp_pos _))
  unfold linkGibbsUpdate
  calc
    (∫ V : SUN N, H (Function.update U e₀ V) * linkLocalKernel e₀ β U V ∂(sunHaar N)) /
        linkLocalDenom e₀ β U
        ≤ (∫ V : SUN N, H (Function.update U e₀ V) * linkLocalKernel e₀ β U V ∂(sunHaar N)) /
            Real.exp (-12 * β) :=
          div_le_div_of_nonneg_left hnum_nn (Real.exp_pos _) hden_ge
    _ ≤ linkHaarVariance e₀ F U / Real.exp (-12 * β) :=
          div_le_div_of_nonneg_right hnum_le (le_of_lt (Real.exp_pos _))
    _ = Real.exp (12 * β) * linkHaarVariance e₀ F U := by
          rw [div_eq_mul_inv, ← Real.exp_neg, neg_mul, neg_neg, mul_comm]

/-- Single-link heat-bath fluctuation upper bound
`⟨(F - linkGibbsUpdate e₀ β F)²⟩_β ≤ e^{12 β} ⟨linkHaarVariance e₀ F⟩_β` (`β ≥ 0`). -/
theorem wilsonExpectation_linkGibbsUpdate_sub_sq_le_exp_twelve_mul_linkHaarVariance
    {N : ℕ} (hN : 1 ≤ N) {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (e₀ : Link4D L) {β : ℝ} (hβ : 0 ≤ β) {F : GaugeConfig N L → ℝ} (hF : Continuous F) :
    wilsonExpectation N L β (fun U => (F U - linkGibbsUpdate e₀ β F U) ^ 2) ≤
      Real.exp (12 * β) * wilsonExpectation N L β (linkHaarVariance e₀ F) := by
  let Q : GaugeConfig N L → ℝ := linkGibbsUpdate e₀ β F
  let M : GaugeConfig N L → ℝ := linkHaarMean e₀ F
  have hQ_cont : Continuous Q := continuous_linkGibbsUpdate e₀ β hF
  have hM_cont : Continuous M := continuous_linkHaarMean e₀ hF
  have hcross :
      wilsonExpectation N L β (fun U => Q U * (Q U - M U)) =
        wilsonExpectation N L β (fun U => F U * (Q U - M U)) :=
    wilsonExpectation_linkGibbsUpdate_mul e₀ β hF (hQ_cont.sub hM_cont) fun U V => by
      dsimp only [Q, M]
      rw [linkGibbsUpdate_update_self, linkHaarMean_update_self_local]
  have hpyth :
      wilsonExpectation N L β (fun U => (F U - M U) ^ 2) =
        wilsonExpectation N L β (fun U => (F U - Q U) ^ 2) +
          wilsonExpectation N L β (fun U => (Q U - M U) ^ 2) := by
    have hexp : (fun U : GaugeConfig N L => (F U - M U) ^ 2) =
        fun U => ((F U - Q U) ^ 2 + (Q U - M U) ^ 2) +
          (2 * (F U * (Q U - M U)) + (-2 : ℝ) * (Q U * (Q U - M U))) := by
      funext U; ring
    rw [hexp,
      wilsonExpectation_add β
        (f := fun U => (F U - Q U) ^ 2 + (Q U - M U) ^ 2)
        (g := fun U => 2 * (F U * (Q U - M U)) + (-2 : ℝ) * (Q U * (Q U - M U)))
        (((hF.sub hQ_cont).pow 2).add ((hQ_cont.sub hM_cont).pow 2))
        ((continuous_const.mul (hF.mul (hQ_cont.sub hM_cont))).add
          (continuous_const.mul (hQ_cont.mul (hQ_cont.sub hM_cont)))),
      wilsonExpectation_add β
        (f := fun U => (F U - Q U) ^ 2) (g := fun U => (Q U - M U) ^ 2)
        ((hF.sub hQ_cont).pow 2) ((hQ_cont.sub hM_cont).pow 2),
      wilsonExpectation_add β
        (f := fun U => 2 * (F U * (Q U - M U)))
        (g := fun U => (-2 : ℝ) * (Q U * (Q U - M U)))
        (continuous_const.mul (hF.mul (hQ_cont.sub hM_cont)))
        (continuous_const.mul (hQ_cont.mul (hQ_cont.sub hM_cont))),
      wilsonExpectation_const_mul, wilsonExpectation_const_mul, hcross]
    ring
  have hqm_nn : 0 ≤ wilsonExpectation N L β (fun U => (Q U - M U) ^ 2) := by
    unfold wilsonExpectation
    exact div_nonneg
      (integral_nonneg fun U => mul_nonneg (sq_nonneg _) (le_of_lt (boltzmannWeight_pos β U)))
      (le_of_lt (partitionFunction_pos N L β))
  have hle_M :
      wilsonExpectation N L β (fun U => (F U - Q U) ^ 2) ≤
        wilsonExpectation N L β (fun U => (F U - M U) ^ 2) := by linarith
  let H : GaugeConfig N L → ℝ := fun W => (F W - M W) ^ 2
  have hH_cont : Continuous H := (hF.sub hM_cont).pow 2
  have hHV_cont : Continuous (linkHaarVariance e₀ F) := continuous_linkHaarVariance e₀ hF
  have hM_le :
      wilsonExpectation N L β H ≤
        Real.exp (12 * β) * wilsonExpectation N L β (linkHaarVariance e₀ F) := by
    rw [← wilsonExpectation_const_mul, ← wilsonExpectation_linkGibbsUpdate e₀ β hH_cont]
    unfold wilsonExpectation
    refine div_le_div_of_nonneg_right ?_ (le_of_lt (partitionFunction_pos N L β))
    exact integral_mono
      (((continuous_linkGibbsUpdate e₀ β hH_cont).mul
        (continuous_boltzmannWeight β)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _))
      (((continuous_const.mul hHV_cont).mul
        (continuous_boltzmannWeight β)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _))
      fun U => mul_le_mul_of_nonneg_right
        (linkGibbsUpdate_sub_linkHaarMean_sq_le_exp_twelve_mul_linkHaarVariance hN e₀ hβ hF U)
        (le_of_lt (boltzmannWeight_pos β U))
  exact le_trans hle_M hM_le

/-- Symmetric volume-free upper bound `pastLinkGibbsFluctSum ≤ e^{12 β} * pastLinkHaarVarSum`
(`β ≥ 0`), forming a two-sided `e^{±12 β}` sandwich with
`exp_neg_twelve_mul_pastLinkHaarVarSum_le_pastLinkGibbsFluctSum`. -/
theorem pastLinkGibbsFluctSum_le_exp_twelve_mul_pastLinkHaarVarSum {N : ℕ} (hN : 1 ≤ N)
    {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] (es : List (Link4D L)) {β : ℝ} (hβ : 0 ≤ β)
    {F : GaugeConfig N L → ℝ} (hF : Continuous F) :
    pastLinkGibbsFluctSum N L es β F ≤
      Real.exp (12 * β) * pastLinkHaarVarSum N L es β F := by
  induction es generalizing F with
  | nil =>
      dsimp only [pastLinkGibbsFluctSum, pastLinkHaarVarSum]
      simp
  | cons e es ih =>
      dsimp only [pastLinkGibbsFluctSum, pastLinkHaarVarSum]
      have h1 := wilsonExpectation_linkGibbsUpdate_sub_sq_le_exp_twelve_mul_linkHaarVariance
        hN e hβ hF
      have h2 := ih (continuous_linkGibbsUpdate e β hF)
      linarith

theorem pastLinkGibbsSweep_append {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (es₁ es₂ : List (Link4D L)) (β : ℝ) (F : GaugeConfig N L → ℝ) :
    pastLinkGibbsSweep (es₁ ++ es₂) β F =
      pastLinkGibbsSweep es₂ β (pastLinkGibbsSweep es₁ β F) := by
  induction es₁ generalizing F with
  | nil => rfl
  | cons e es ih => exact ih (linkGibbsUpdate e β F)

theorem pastLinkGibbsFluctSum_append {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (es₁ es₂ : List (Link4D L)) (β : ℝ) (F : GaugeConfig N L → ℝ) :
    pastLinkGibbsFluctSum N L (es₁ ++ es₂) β F =
      pastLinkGibbsFluctSum N L es₁ β F +
        pastLinkGibbsFluctSum N L es₂ β (pastLinkGibbsSweep es₁ β F) := by
  induction es₁ generalizing F with
  | nil =>
      dsimp only [List.nil_append, pastLinkGibbsFluctSum, pastLinkGibbsSweep]
      ring
  | cons e es ih =>
      dsimp only [List.cons_append, pastLinkGibbsFluctSum, pastLinkGibbsSweep]
      rw [ih (linkGibbsUpdate e β F)]
      ring

theorem pastLinkHaarVarSum_append {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (es₁ es₂ : List (Link4D L)) (β : ℝ) (F : GaugeConfig N L → ℝ) :
    pastLinkHaarVarSum N L (es₁ ++ es₂) β F =
      pastLinkHaarVarSum N L es₁ β F +
        pastLinkHaarVarSum N L es₂ β (pastLinkGibbsSweep es₁ β F) := by
  induction es₁ generalizing F with
  | nil =>
      dsimp only [List.nil_append, pastLinkHaarVarSum, pastLinkGibbsSweep]
      ring
  | cons e es ih =>
      dsimp only [List.cons_append, pastLinkHaarVarSum, pastLinkGibbsSweep]
      rw [ih (linkGibbsUpdate e β F)]
      ring

theorem pastLinkGibbsFluctSum_nonneg {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (es : List (Link4D L)) (β : ℝ) (F : GaugeConfig N L → ℝ) :
    0 ≤ pastLinkGibbsFluctSum N L es β F := by
  induction es generalizing F with
  | nil => simp [pastLinkGibbsFluctSum]
  | cons e es ih =>
      dsimp only [pastLinkGibbsFluctSum]
      have h1 : 0 ≤ wilsonExpectation N L β (fun U => (F U - linkGibbsUpdate e β F U) ^ 2) := by
        unfold wilsonExpectation
        exact div_nonneg
          (integral_nonneg fun U => mul_nonneg (sq_nonneg _) (le_of_lt (boltzmannWeight_pos β U)))
          (le_of_lt (partitionFunction_pos N L β))
      linarith [ih (linkGibbsUpdate e β F)]

theorem pastLinkHaarVarSum_nonneg {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (es : List (Link4D L)) (β : ℝ) (F : GaugeConfig N L → ℝ) :
    0 ≤ pastLinkHaarVarSum N L es β F := by
  induction es generalizing F with
  | nil => simp [pastLinkHaarVarSum]
  | cons e es ih =>
      dsimp only [pastLinkHaarVarSum]
      have h1 : 0 ≤ wilsonExpectation N L β (linkHaarVariance e F) := by
        unfold wilsonExpectation
        exact div_nonneg
          (integral_nonneg fun U => mul_nonneg (linkHaarVariance_nonneg e F U)
            (le_of_lt (boltzmannWeight_pos β U)))
          (le_of_lt (partitionFunction_pos N L β))
      linarith [ih (linkGibbsUpdate e β F)]

/-- Finite set of all 3D spatial collar links `IsFoldedBoundarySpatialLink M k`. -/
def spatialCollarLinkFinset (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)] (M k : ℕ) :
    Finset (Link4D L) :=
  Finset.univ.filter (IsFoldedBoundarySpatialLink M k)

/-- Finite set of all inner past folded links `IsPastFoldedLink M m`. -/
def pastFoldedLinkFinset (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)] (M m : ℕ) :
    Finset (Link4D L) :=
  Finset.univ.filter (IsPastFoldedLink M m)

/-- Canonical duplicate-free full single-sweep update list across `IsPastFoldedLink M m`. -/
noncomputable def pastFoldedLinkList (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)] (M m : ℕ) :
    List (Link4D L) :=
  (pastFoldedLinkFinset L M m).toList

/-- Canonical `K`-fold iterated sweep across `IsPastFoldedLink M m`. -/
noncomputable def iteratedPastFoldedLinkList (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)]
    (M m K : ℕ) : List (Link4D L) :=
  (List.replicate K (pastFoldedLinkList L M m)).flatten

theorem mem_iteratedPastFoldedLinkList {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    {M m K : ℕ} {e : Link4D L} (he : e ∈ iteratedPastFoldedLinkList L M m K) :
    IsPastFoldedLink M m e := by
  unfold iteratedPastFoldedLinkList at he
  rcases List.mem_flatten.mp he with ⟨l, hl_rep, hel⟩
  have hl_eq : l = pastFoldedLinkList L M m := (List.mem_replicate.mp hl_rep).2
  subst hl_eq
  unfold pastFoldedLinkList pastFoldedLinkFinset at hel
  exact (Finset.mem_filter.mp (Finset.mem_toList.mp hel)).2

theorem iteratedPastFoldedLinkList_succ (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)]
    (M m K : ℕ) :
    iteratedPastFoldedLinkList L M m (K + 1) =
      iteratedPastFoldedLinkList L M m K ++ pastFoldedLinkList L M m := by
  unfold iteratedPastFoldedLinkList
  rw [List.replicate_succ', List.flatten_concat]

private theorem abs_sub_le_sum_linkOsc_of_eq_compl {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (A : Finset (Link4D L)) {F : GaugeConfig N L → ℝ} (hF : Continuous F)
    {U W : GaugeConfig N L} (heq : ∀ e : Link4D L, e ∉ A → U e = W e) :
    |F U - F W| ≤ ∑ e ∈ A, linkOsc e F := by
  let patch : Finset (Link4D L) → GaugeConfig N L :=
    fun s e => if e ∈ s then U e else W e
  have hstep : ∀ s : Finset (Link4D L),
      |F (patch s) - F W| ≤ ∑ e ∈ s, linkOsc e F := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
        have hp0 : patch ∅ = W := by funext e; simp [patch]
        rw [hp0, sub_self, abs_zero, Finset.sum_empty]
    | @insert a t hat ih =>
        have hp_ins : patch (insert a t) = Function.update (patch t) a (U a) := by
          funext e
          by_cases he : e = a
          · subst he; simp [patch]
          · simp [patch, he]
        have hp_t : patch t = Function.update (patch t) a (W a) := by
          funext e
          by_cases he : e = a
          · subst he; simp [patch, hat]
          · simp [patch, he]
        have hdiff : |F (patch (insert a t)) - F (patch t)| ≤ linkOsc a F := by
          rw [congrArg F hp_ins, congrArg F hp_t]
          exact abs_sub_update_le_linkOsc a hF (patch t) (U a) (W a)
        calc
          |F (patch (insert a t)) - F W|
              = |(F (patch (insert a t)) - F (patch t)) + (F (patch t) - F W)| := by ring_nf
          _ ≤ |F (patch (insert a t)) - F (patch t)| + |F (patch t) - F W| := abs_add_le _ _
          _ ≤ linkOsc a F + ∑ e ∈ t, linkOsc e F := add_le_add hdiff ih
          _ = ∑ e ∈ insert a t, linkOsc e F :=
              (Finset.sum_insert (f := fun e => linkOsc e F) hat).symm
  have hpA : patch A = U := by
    funext e
    by_cases he : e ∈ A
    · simp [patch, he]
    · simp [patch, he, heq e he]
  simpa only [hpA] using hstep A

private theorem wilsonExpectation_pastLinkGibbsSweep_mul_of_comp {N : ℕ}
    {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] {M m : ℕ}
    (es : List (Link4D L)) (hes : ∀ e ∈ es, IsPastFoldedLink M m e) (β : ℝ)
    {F G : GaugeConfig N L → ℝ} (hF : Continuous F) (hG : Continuous G)
    (hG_comp : ∀ U₁ U₂ : GaugeConfig N L,
      (∀ e : Link4D L, ¬IsPastFoldedLink M m e → U₁ e = U₂ e) → G U₁ = G U₂) :
    wilsonExpectation N L β (fun U => pastLinkGibbsSweep es β F U * G U) =
      wilsonExpectation N L β (fun U => F U * G U) := by
  induction es generalizing F with
  | nil => rfl
  | cons e es ih =>
      have he : IsPastFoldedLink M m e := hes e List.mem_cons_self
      have hes_rest : ∀ e' ∈ es, IsPastFoldedLink M m e' :=
        fun e' he' => hes e' (List.mem_cons_of_mem e he')
      dsimp only [pastLinkGibbsSweep]
      rw [ih hes_rest (continuous_linkGibbsUpdate e β hF)]
      exact wilsonExpectation_linkGibbsUpdate_mul e β hF hG fun U V =>
        hG_comp _ _ fun e' he' => by
          have hne : e' ≠ e := fun h => he' (h ▸ he)
          exact Function.update_of_ne hne V U

/-- **`L²(μ_β)` Orthogonal Projection Residual Bound**:
For any sweep `es` of links in `IsPastFoldedLink M m`, the residual variance
`⟨(pastLinkGibbsSweep es β h - foldedTransfer M m β h)²⟩_β` is bounded above by the squared
inner-slab total oscillation `(∑ e ∈ pastFoldedLinkFinset L M m, linkOsc e (pastLinkGibbsSweep es β h))²`. -/
theorem wilsonExpectation_pastLinkGibbsSweep_sub_foldedTransfer_sq_le {N : ℕ}
    {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] {M m : ℕ}
    (heven : L 0 = 2 * M) (hm : m < M)
    (es : List (Link4D L)) (hes : ∀ e ∈ es, IsPastFoldedLink M m e) (β : ℝ)
    {h : GaugeConfig N L → ℝ} (hh : Continuous h)
    (hsupp : ∀ U₁ U₂ : GaugeConfig N L,
      (∀ e : Link4D L, IsPastFoldedLink M m e → U₁ e = U₂ e) → h U₁ = h U₂) :
    wilsonExpectation N L β
        (fun U => (pastLinkGibbsSweep es β h U - foldedTransfer M m β h U) ^ 2) ≤
      (∑ e ∈ pastFoldedLinkFinset L M m, linkOsc e (pastLinkGibbsSweep es β h)) ^ 2 := by
  let F : GaugeConfig N L → ℝ := pastLinkGibbsSweep es β h
  let T : GaugeConfig N L → ℝ := foldedTransfer M m β h
  have hF_cont : Continuous F := continuous_pastLinkGibbsSweep es β hh
  have hT_cont : Continuous T := continuous_foldedTransfer M m β hh
  let freeze : GaugeConfig N L → GaugeConfig N L :=
    fun U => mergeFoldedCfg (fun _ : PastSub M m L => (1 : SUN N)) (extractCompCfg U)
  have hfreeze_cont : Continuous freeze :=
    (continuous_mergeFoldedCfg M m N L).comp
      (Continuous.prodMk continuous_const (continuous_extractCompCfg M m N L))
  let G : GaugeConfig N L → ℝ := fun U => F (freeze U)
  have hG_cont : Continuous G := hF_cont.comp hfreeze_cont
  have hG_comp : ∀ U₁ U₂ : GaugeConfig N L,
      (∀ e : Link4D L, ¬IsPastFoldedLink M m e → U₁ e = U₂ e) → G U₁ = G U₂ := by
    intro U₁ U₂ heq
    dsimp only [G, freeze]
    have hcomp : extractCompCfg (M := M) (k := m) U₁ = extractCompCfg (M := M) (k := m) U₂ := by
      funext ec; exact heq ec.1 ec.2
    rw [hcomp]
  have hTG_comp : ∀ U₁ U₂ : GaugeConfig N L,
      (∀ e : Link4D L, ¬IsPastFoldedLink M m e → U₁ e = U₂ e) →
        T U₁ - G U₁ = T U₂ - G U₂ :=
    fun U₁ U₂ heq => by
      dsimp only [T]
      rw [foldedTransfer_congr_comp M m β h heq, hG_comp U₁ U₂ heq]
  have hF_orth :
      wilsonExpectation N L β (fun U => F U * (T U - G U)) =
        wilsonExpectation N L β (fun U => T U * (T U - G U)) := by
    dsimp only [F, T]
    rw [wilsonExpectation_pastLinkGibbsSweep_mul_of_comp (M := M) (m := m) es hes β hh
      (G := fun U => foldedTransfer M m β h U - G U) (hT_cont.sub hG_cont) hTG_comp]
    exact (wilsonExpectation_foldedTransfer_mul heven hm β hh
      (ψ := fun U => foldedTransfer M m β h U - G U) (hT_cont.sub hG_cont) hsupp hTG_comp).symm
  have hpyth :
      wilsonExpectation N L β (fun U => (F U - G U) ^ 2) =
        wilsonExpectation N L β (fun U => (F U - T U) ^ 2) +
          wilsonExpectation N L β (fun U => (T U - G U) ^ 2) := by
    have hexp : (fun U : GaugeConfig N L => (F U - G U) ^ 2) =
        fun U => ((F U - T U) ^ 2 + (T U - G U) ^ 2) +
          (2 * (F U * (T U - G U)) + (-2 : ℝ) * (T U * (T U - G U))) := by
      funext U; ring
    rw [hexp,
      wilsonExpectation_add β
        (f := fun U => (F U - T U) ^ 2 + (T U - G U) ^ 2)
        (g := fun U => 2 * (F U * (T U - G U)) + (-2 : ℝ) * (T U * (T U - G U)))
        (((hF_cont.sub hT_cont).pow 2).add ((hT_cont.sub hG_cont).pow 2))
        ((continuous_const.mul (hF_cont.mul (hT_cont.sub hG_cont))).add
          (continuous_const.mul (hT_cont.mul (hT_cont.sub hG_cont)))),
      wilsonExpectation_add β
        (f := fun U => (F U - T U) ^ 2) (g := fun U => (T U - G U) ^ 2)
        ((hF_cont.sub hT_cont).pow 2) ((hT_cont.sub hG_cont).pow 2),
      wilsonExpectation_add β
        (f := fun U => 2 * (F U * (T U - G U)))
        (g := fun U => (-2 : ℝ) * (T U * (T U - G U)))
        (continuous_const.mul (hF_cont.mul (hT_cont.sub hG_cont)))
        (continuous_const.mul (hT_cont.mul (hT_cont.sub hG_cont))),
      wilsonExpectation_const_mul, wilsonExpectation_const_mul, hF_orth]
    ring
  have htg_nn : 0 ≤ wilsonExpectation N L β (fun U => (T U - G U) ^ 2) := by
    unfold wilsonExpectation
    exact div_nonneg
      (integral_nonneg fun U => mul_nonneg (sq_nonneg _) (le_of_lt (boltzmannWeight_pos β U)))
      (le_of_lt (partitionFunction_pos N L β))
  have hle_FG :
      wilsonExpectation N L β (fun U => (F U - T U) ^ 2) ≤
        wilsonExpectation N L β (fun U => (F U - G U) ^ 2) := by linarith
  set B : ℝ := ∑ e ∈ pastFoldedLinkFinset L M m, linkOsc e F
  have hB_nn : 0 ≤ B := Finset.sum_nonneg fun e _ => linkOsc_nonneg e hF_cont
  have hpt : ∀ U : GaugeConfig N L, (F U - G U) ^ 2 ≤ B ^ 2 := by
    intro U
    have habs : |F U - G U| ≤ B := by
      refine abs_sub_le_sum_linkOsc_of_eq_compl (pastFoldedLinkFinset L M m) hF_cont ?_
      intro e he_not
      have hnp : ¬IsPastFoldedLink M m e := fun hp =>
        he_not (Finset.mem_filter.mpr ⟨Finset.mem_univ e, hp⟩)
      dsimp only [freeze]
      exact (mergeFoldedCfg_apply_comp
        (fun _ : PastSub M m L => (1 : SUN N)) (extractCompCfg U) hnp).symm
    nlinarith [abs_le.mp habs, neg_le_abs (F U - G U), le_abs_self (F U - G U)]
  have hFG_le :
      wilsonExpectation N L β (fun U => (F U - G U) ^ 2) ≤ B ^ 2 := by
    rw [← wilsonExpectation_const (N := N) (L := L) β (B ^ 2)]
    unfold wilsonExpectation
    refine div_le_div_of_nonneg_right ?_ (le_of_lt (partitionFunction_pos N L β))
    exact integral_mono
      ((((hF_cont.sub hG_cont).pow 2).mul (continuous_boltzmannWeight β)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _))
      ((continuous_const.mul (continuous_boltzmannWeight β)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _))
      fun U => mul_le_mul_of_nonneg_right (hpt U) (le_of_lt (boltzmannWeight_pos β U))
  exact le_trans hle_FG hFG_le

private theorem unweighted_dobrushin_row_sum_le {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (e₀ : Link4D L) {β : ℝ} (hβ : 0 ≤ β) :
    ∑ e' ∈ (Finset.univ : Finset (Link4D L)).erase e₀,
      (1 - Real.exp (-4 * β * ((sharedIncidentPlaquettes e₀ e').card : ℝ))) ≤
      72 * β := by
  have h := weighted_dobrushin_row_sum_le e₀ (0 : ZMod (L 0)) hβ le_rfl
  simpa only [neg_zero, zero_mul, Real.exp_zero, div_one, one_mul, mul_one] using h

private theorem sum_linkOsc_pastLinkGibbsSweep_le_lyapunov {N : ℕ} (hN : 1 ≤ N)
    {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] (A : Finset (Link4D L))
    (l : List (Link4D L)) (hl : l.Nodup) (hlA : ∀ e ∈ l, e ∈ A)
    {β : ℝ} (hβ : 0 ≤ β) (hβ72 : 72 * β ≤ 1)
    {F : GaugeConfig N L → ℝ} (hF : Continuous F) :
    ∑ e ∈ A, linkOsc e (pastLinkGibbsSweep l β F) ≤
      (∑ e ∈ A \ l.toFinset, linkOsc e F) +
        (72 * β) * (∑ e ∈ l.toFinset, linkOsc e F) := by
  induction l generalizing F with
  | nil =>
      simp [pastLinkGibbsSweep]
  | cons e₀ es ih =>
      rcases List.nodup_cons.mp hl with ⟨he₀_not_es, hes_nd⟩
      have he₀A : e₀ ∈ A := hlA e₀ List.mem_cons_self
      have hesA : ∀ e ∈ es, e ∈ A := fun e he => hlA e (List.mem_cons_of_mem e₀ he)
      let F' : GaugeConfig N L → ℝ := linkGibbsUpdate e₀ β F
      have hF' : Continuous F' := continuous_linkGibbsUpdate e₀ β hF
      have he₀_not_tf : e₀ ∉ es.toFinset := by simpa using he₀_not_es
      have htf_cons : (e₀ :: es).toFinset = insert e₀ es.toFinset := by simp
      have hstep := ih hes_nd hesA hF'
      set α : Link4D L → ℝ := fun e =>
        1 - Real.exp (-4 * β * ((sharedIncidentPlaquettes e₀ e).card : ℝ))
      have hα_nn : ∀ e : Link4D L, 0 ≤ α e := fun e => by
        dsimp only [α]
        have : Real.exp (-4 * β * ((sharedIncidentPlaquettes e₀ e).card : ℝ)) ≤ 1 :=
          Real.exp_le_one_iff.mpr (by
            have : 0 ≤ 4 * β * ((sharedIncidentPlaquettes e₀ e).card : ℝ) := by positivity
            linarith)
        linarith
      have he₀_in_diff : e₀ ∈ A \ es.toFinset :=
        Finset.mem_sdiff.mpr ⟨he₀A, he₀_not_tf⟩
      have hdiff_eq : (A \ es.toFinset).erase e₀ = A \ insert e₀ es.toFinset := by
        ext e
        simp only [Finset.mem_erase, Finset.mem_sdiff, Finset.mem_insert]
        tauto
      have hdone_split :
          ∑ e ∈ A \ es.toFinset, linkOsc e F' =
            ∑ e ∈ A \ insert e₀ es.toFinset, linkOsc e F' := by
        rw [← Finset.add_sum_erase _ _ he₀_in_diff, hdiff_eq,
          linkOsc_linkGibbsUpdate_self e₀ β hF, zero_add]
      let D : Finset (Link4D L) := A \ insert e₀ es.toFinset
      let S : Finset (Link4D L) := es.toFinset
      have hDS_disj : Disjoint D S := by
        rw [Finset.disjoint_left]
        intro e heD heS
        exact (Finset.mem_sdiff.mp heD).2 (Finset.mem_insert_of_mem heS)
      have hDS_sub : D ∪ S ⊆ (Finset.univ : Finset (Link4D L)).erase e₀ := by
        intro e he
        rw [Finset.mem_erase]
        refine ⟨?_, Finset.mem_univ e⟩
        rcases Finset.mem_union.mp he with heD | heS
        · intro h; subst h; exact (Finset.mem_sdiff.mp heD).2 (Finset.mem_insert_self _ _)
        · intro h; subst h; exact he₀_not_tf heS
      have hD_le :
          ∑ e ∈ D, linkOsc e F' ≤
            (∑ e ∈ D, linkOsc e F) + (∑ e ∈ D, α e) * linkOsc e₀ F := by
        rw [Finset.sum_mul, ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun e heD => ?_
        have hne : e ≠ e₀ := fun h => by
          subst h; exact (Finset.mem_sdiff.mp heD).2 (Finset.mem_insert_self _ _)
        exact linkOsc_linkGibbsUpdate_ne_le hN e₀ hne hβ hF
      have hS_le :
          ∑ e ∈ S, linkOsc e F' ≤
            (∑ e ∈ S, linkOsc e F) + (∑ e ∈ S, α e) * linkOsc e₀ F := by
        rw [Finset.sum_mul, ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun e heS => ?_
        have hne : e ≠ e₀ := fun h => by subst h; exact he₀_not_tf heS
        exact linkOsc_linkGibbsUpdate_ne_le hN e₀ hne hβ hF
      have hα_union :
          (∑ e ∈ D, α e) + (72 * β) * (∑ e ∈ S, α e) ≤ 72 * β := by
        have hS_α_nn : 0 ≤ ∑ e ∈ S, α e := Finset.sum_nonneg fun e _ => hα_nn e
        calc
          (∑ e ∈ D, α e) + (72 * β) * (∑ e ∈ S, α e)
              ≤ (∑ e ∈ D, α e) + 1 * (∑ e ∈ S, α e) :=
                add_le_add_right (mul_le_mul_of_nonneg_right hβ72 hS_α_nn) _
          _ = ∑ e ∈ D ∪ S, α e := by rw [one_mul, ← Finset.sum_union hDS_disj]
          _ ≤ ∑ e ∈ (Finset.univ : Finset (Link4D L)).erase e₀, α e :=
                Finset.sum_le_sum_of_subset_of_nonneg hDS_sub (fun e _ _ => hα_nn e)
          _ ≤ 72 * β := unweighted_dobrushin_row_sum_le e₀ hβ
      have hosc_e₀_nn : 0 ≤ linkOsc e₀ F := linkOsc_nonneg e₀ hF
      have hcomb :
          (∑ e ∈ D, linkOsc e F') + (72 * β) * (∑ e ∈ S, linkOsc e F') ≤
            (∑ e ∈ D, linkOsc e F) + (72 * β) * (∑ e ∈ insert e₀ S, linkOsc e F) := by
        rw [Finset.sum_insert he₀_not_tf]
        have h72_nn : 0 ≤ 72 * β := by positivity
        have hmulS := mul_le_mul_of_nonneg_left hS_le h72_nn
        have hmulα := mul_le_mul_of_nonneg_right hα_union hosc_e₀_nn
        nlinarith
      dsimp only [pastLinkGibbsSweep]
      rw [htf_cons]
      rw [hdone_split] at hstep
      exact le_trans hstep hcomb

/-- **Gauss–Seidel Single-Sweep Dobrushin Contraction Across `pastFoldedLinkList`**:
Whenever `0 ≤ β` and `72 * β ≤ 1`, one full duplicate-free sweep across `pastFoldedLinkList L M m`
contracts the inner-slab oscillation sum `∑ e ∈ pastFoldedLinkFinset L M m, linkOsc e F` by `72 * β`. -/
theorem sum_linkOsc_pastFoldedLinkList_le {N : ℕ} (hN : 1 ≤ N)
    {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] (M m : ℕ)
    {β : ℝ} (hβ : 0 ≤ β) (hβ72 : 72 * β ≤ 1)
    {F : GaugeConfig N L → ℝ} (hF : Continuous F) :
    ∑ e ∈ pastFoldedLinkFinset L M m,
        linkOsc e (pastLinkGibbsSweep (pastFoldedLinkList L M m) β F) ≤
      (72 * β) * (∑ e ∈ pastFoldedLinkFinset L M m, linkOsc e F) := by
  have h := sum_linkOsc_pastLinkGibbsSweep_le_lyapunov hN (pastFoldedLinkFinset L M m)
    (pastFoldedLinkList L M m) (Finset.nodup_toList _)
    (fun e he => Finset.mem_toList.mp he) hβ hβ72 hF
  unfold pastFoldedLinkList at h ⊢
  rw [Finset.toList_toFinset, Finset.sdiff_self, Finset.sum_empty, zero_add] at h
  exact h

/-- `K` full sweeps across `pastFoldedLinkList L M m` contract the inner-slab oscillation sum by
`(72 * β) ^ K` (`0 ≤ β`, `72 * β ≤ 1`). -/
theorem sum_linkOsc_iteratedPastFoldedLinkList_le {N : ℕ} (hN : 1 ≤ N)
    {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] (M m K : ℕ)
    {β : ℝ} (hβ : 0 ≤ β) (hβ72 : 72 * β ≤ 1)
    {F : GaugeConfig N L → ℝ} (hF : Continuous F) :
    ∑ e ∈ pastFoldedLinkFinset L M m,
        linkOsc e (pastLinkGibbsSweep (iteratedPastFoldedLinkList L M m K) β F) ≤
      (72 * β) ^ K * (∑ e ∈ pastFoldedLinkFinset L M m, linkOsc e F) := by
  induction K with
  | zero =>
      simp [iteratedPastFoldedLinkList, pastLinkGibbsSweep]
  | succ K ih =>
      rw [iteratedPastFoldedLinkList_succ, pastLinkGibbsSweep_append]
      have hK_cont : Continuous (pastLinkGibbsSweep (iteratedPastFoldedLinkList L M m K) β F) :=
        continuous_pastLinkGibbsSweep _ β hF
      calc
        ∑ e ∈ pastFoldedLinkFinset L M m,
            linkOsc e (pastLinkGibbsSweep (pastFoldedLinkList L M m) β
              (pastLinkGibbsSweep (iteratedPastFoldedLinkList L M m K) β F))
            ≤ (72 * β) *
                (∑ e ∈ pastFoldedLinkFinset L M m,
                  linkOsc e (pastLinkGibbsSweep (iteratedPastFoldedLinkList L M m K) β F)) :=
              sum_linkOsc_pastFoldedLinkList_le hN M m hβ hβ72 hK_cont
        _ ≤ (72 * β) * ((72 * β) ^ K * (∑ e ∈ pastFoldedLinkFinset L M m, linkOsc e F)) :=
              mul_le_mul_of_nonneg_left ih (by positivity)
        _ = (72 * β) ^ (K + 1) * (∑ e ∈ pastFoldedLinkFinset L M m, linkOsc e F) := by
              rw [pow_succ']; ring

theorem sum_linkOsc_pastFoldedLinkFinset_eq_spatialCollar {N : ℕ}
    {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] {M k m : ℕ} (hkm : k ≤ m)
    {h : GaugeConfig N L → ℝ} (hh : Continuous h)
    (hh_bd : ∀ U₁ U₂ : GaugeConfig N L,
      (∀ e : Link4D L, IsFoldedBoundarySpatialLink M k e → U₁ e = U₂ e) → h U₁ = h U₂) :
    ∑ e ∈ pastFoldedLinkFinset L M m, linkOsc e h =
      ∑ e ∈ spatialCollarLinkFinset L M k, linkOsc e h := by
  symm
  refine Finset.sum_subset (fun e he => ?_) (fun e _ he_not => ?_)
  · unfold spatialCollarLinkFinset at he
    unfold pastFoldedLinkFinset
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ e,
      IsPastFoldedLink.mono hkm (Finset.mem_filter.mp he).2.isPastFoldedLink⟩
  · refine linkOsc_eq_zero_of_indep e hh fun U V₁ V₂ => hh_bd _ _ fun e' he'_bd => ?_
    have hne : e' ≠ e := fun hEq =>
      he_not (by subst hEq; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, he'_bd⟩)
    rw [Function.update_of_ne hne, Function.update_of_ne hne]

/-- **Quantitative Update-Sequence Selection, Residual Decay, and Two-Sided Haar-Variance-Sum
Bounds Across All Spatial-Collar Observables (`1 ≤ ℓ`, `k + ℓ ≤ M`, `0 ≤ β`, `72 * β ≤ 1`)**:
For **every** continuous observable `h` supported on `IsFoldedBoundarySpatialLink M k` (covering
the entire target class of `HasSpatialCollarConditionalVarianceFloor`), choosing the `K`-sweep
update sequence `es_K := iteratedPastFoldedLinkList L M (k + ℓ - 1) K` establishes:
1. Non-decreasing monotonicity of both `pastLinkGibbsFluctSum` and `pastLinkHaarVarSum` in `K`;
2. Exponential residual decay
   `⟨(pastLinkGibbsSweep es_K β h - foldedTransfer M (k + ℓ - 1) β h)²⟩_β ≤
    (72 β)^{2 K} (∑_{e ∈ collar} δ_e(h))²`;
3. Two-sided `e^{±12 β}` comparison between `pastLinkHaarVarSum N L es_K β h` and the full block
   conditional fluctuation `⟨(h - blockFoldedTransfer M k β ℓ h)²⟩_β`; and
4. Exact convergence `pastLinkGibbsFluctSum N L es_K β h → ⟨(h - blockFoldedTransfer M k β ℓ h)²⟩_β`
   as `K → ∞` whenever `72 * β < 1`. -/
theorem iteratedPastFoldedLinkList_residual_and_haarVarSum_bounds_of_spatialCollar
    {N : ℕ} (hN : 1 ≤ N) {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    {M k ℓ : ℕ} (heven : L 0 = 2 * M) (hℓ : 1 ≤ ℓ) (hkℓ : k + ℓ ≤ M)
    {β : ℝ} (hβ : 0 ≤ β) (hβ72 : 72 * β ≤ 1)
    {h : GaugeConfig N L → ℝ} (hh : Continuous h)
    (hh_bd : ∀ U₁ U₂ : GaugeConfig N L,
      (∀ e : Link4D L, IsFoldedBoundarySpatialLink M k e → U₁ e = U₂ e) → h U₁ = h U₂) :
    let m := k + ℓ - 1
    let O_collar := ∑ e ∈ spatialCollarLinkFinset L M k, linkOsc e h
    Monotone (fun K => pastLinkGibbsFluctSum N L (iteratedPastFoldedLinkList L M m K) β h) ∧
      Monotone (fun K => pastLinkHaarVarSum N L (iteratedPastFoldedLinkList L M m K) β h) ∧
      (∀ K : ℕ,
        wilsonExpectation N L β
            (fun U =>
              (pastLinkGibbsSweep (iteratedPastFoldedLinkList L M m K) β h U -
                foldedTransfer M m β h U) ^ 2) ≤
          (72 * β) ^ (2 * K) * O_collar ^ 2 ∧
        Real.exp (-12 * β) *
            pastLinkHaarVarSum N L (iteratedPastFoldedLinkList L M m K) β h ≤
          wilsonExpectation N L β
            (fun U => (h U - blockFoldedTransfer M k β ℓ h U) ^ 2) ∧
        wilsonExpectation N L β
            (fun U => (h U - blockFoldedTransfer M k β ℓ h U) ^ 2) ≤
          Real.exp (12 * β) *
              pastLinkHaarVarSum N L (iteratedPastFoldedLinkList L M m K) β h +
            (72 * β) ^ (2 * K) * O_collar ^ 2) ∧
      (72 * β < 1 →
        Filter.Tendsto
          (fun K => pastLinkGibbsFluctSum N L (iteratedPastFoldedLinkList L M m K) β h)
          Filter.atTop
          (nhds (wilsonExpectation N L β
            (fun U => (h U - blockFoldedTransfer M k β ℓ h U) ^ 2)))) := by
  set m : ℕ := k + ℓ - 1
  have hm_lt : m < M := by omega
  have hkm : k ≤ m := by omega
  let O_collar : ℝ := ∑ e ∈ spatialCollarLinkFinset L M k, linkOsc e h
  have hh_past_k : ∀ U₁ U₂ : GaugeConfig N L,
      (∀ e : Link4D L, IsPastFoldedLink M k e → U₁ e = U₂ e) → h U₁ = h U₂ :=
    fun _ _ heq => hh_bd _ _ fun e he => heq e he.isPastFoldedLink
  have hh_past_m : ∀ U₁ U₂ : GaugeConfig N L,
      (∀ e : Link4D L, IsPastFoldedLink M m e → U₁ e = U₂ e) → h U₁ = h U₂ :=
    fun _ _ heq => hh_past_k _ _ fun e he => heq e (IsPastFoldedLink.mono hkm he)
  have hblk_eq :
      wilsonExpectation N L β (foldedCondVariance M m β h) =
        wilsonExpectation N L β (fun U => (h U - blockFoldedTransfer M k β ℓ h U) ^ 2) := by
    rw [wilsonExpectation_foldedCondVariance_eq heven hm_lt β hh hh_past_m,
      blockFoldedTransfer_eq_foldedTransfer_last heven hℓ hkℓ β hh hh_past_k]
  have hmono_fluct :
      Monotone (fun K => pastLinkGibbsFluctSum N L (iteratedPastFoldedLinkList L M m K) β h) :=
    monotone_nat_of_le_succ fun K => by
      rw [iteratedPastFoldedLinkList_succ, pastLinkGibbsFluctSum_append]
      linarith [pastLinkGibbsFluctSum_nonneg (N := N) (L := L)
        (pastFoldedLinkList L M m) β
        (pastLinkGibbsSweep (iteratedPastFoldedLinkList L M m K) β h)]
  have hmono_haar :
      Monotone (fun K => pastLinkHaarVarSum N L (iteratedPastFoldedLinkList L M m K) β h) :=
    monotone_nat_of_le_succ fun K => by
      rw [iteratedPastFoldedLinkList_succ, pastLinkHaarVarSum_append]
      linarith [pastLinkHaarVarSum_nonneg (N := N) (L := L)
        (pastFoldedLinkList L M m) β
        (pastLinkGibbsSweep (iteratedPastFoldedLinkList L M m K) β h)]
  have hosc_eq : ∑ e ∈ pastFoldedLinkFinset L M m, linkOsc e h = O_collar :=
    sum_linkOsc_pastFoldedLinkFinset_eq_spatialCollar hkm hh hh_bd
  have hO_nn : 0 ≤ O_collar :=
    Finset.sum_nonneg fun e _ => linkOsc_nonneg e hh
  have hK_bounds : ∀ K : ℕ,
      wilsonExpectation N L β
          (fun U =>
            (pastLinkGibbsSweep (iteratedPastFoldedLinkList L M m K) β h U -
              foldedTransfer M m β h U) ^ 2) ≤
        (72 * β) ^ (2 * K) * O_collar ^ 2 ∧
      Real.exp (-12 * β) *
          pastLinkHaarVarSum N L (iteratedPastFoldedLinkList L M m K) β h ≤
        wilsonExpectation N L β
          (fun U => (h U - blockFoldedTransfer M k β ℓ h U) ^ 2) ∧
      wilsonExpectation N L β
          (fun U => (h U - blockFoldedTransfer M k β ℓ h U) ^ 2) ≤
        Real.exp (12 * β) *
            pastLinkHaarVarSum N L (iteratedPastFoldedLinkList L M m K) β h +
          (72 * β) ^ (2 * K) * O_collar ^ 2 := by
    intro K
    let esK := iteratedPastFoldedLinkList L M m K
    have hesK : ∀ e ∈ esK, IsPastFoldedLink M m e := fun _ he =>
      mem_iteratedPastFoldedLinkList he
    have hres1 := wilsonExpectation_pastLinkGibbsSweep_sub_foldedTransfer_sq_le
      heven hm_lt esK hesK β hh hh_past_m
    have hoscK := sum_linkOsc_iteratedPastFoldedLinkList_le hN M m K hβ hβ72 hh
    rw [hosc_eq] at hoscK
    have hoscK_nn :
        0 ≤ ∑ e ∈ pastFoldedLinkFinset L M m, linkOsc e (pastLinkGibbsSweep esK β h) :=
      Finset.sum_nonneg fun e _ => linkOsc_nonneg e (continuous_pastLinkGibbsSweep esK β hh)
    have hsq_le :
        (∑ e ∈ pastFoldedLinkFinset L M m, linkOsc e (pastLinkGibbsSweep esK β h)) ^ 2 ≤
          ((72 * β) ^ K * O_collar) ^ 2 :=
      pow_le_pow_left₀ hoscK_nn hoscK 2
    have hpow_eq : ((72 * β) ^ K * O_collar) ^ 2 = (72 * β) ^ (2 * K) * O_collar ^ 2 := by
      rw [mul_pow, ← pow_mul, mul_comm K 2]
    have hres_le :
        wilsonExpectation N L β
            (fun U => (pastLinkGibbsSweep esK β h U - foldedTransfer M m β h U) ^ 2) ≤
          (72 * β) ^ (2 * K) * O_collar ^ 2 :=
      le_trans hres1 (hpow_eq ▸ hsq_le)
    have hlow := exp_neg_twelve_mul_pastLinkHaarVarSum_le_foldedCondVariance
      hN heven hm_lt esK hesK hβ hh hh_past_m
    rw [hblk_eq] at hlow
    have hdecomp := wilsonExpectation_foldedCondVariance_eq_pastLinkGibbsFluctSum
      heven hm_lt esK hesK β hh hh_past_m
    rw [hblk_eq] at hdecomp
    have hup := pastLinkGibbsFluctSum_le_exp_twelve_mul_pastLinkHaarVarSum hN esK hβ hh
    refine ⟨hres_le, hlow, by linarith⟩
  refine ⟨hmono_fluct, hmono_haar, hK_bounds, fun hlt1 => ?_⟩
  set target : ℝ :=
    wilsonExpectation N L β (fun U => (h U - blockFoldedTransfer M k β ℓ h U) ^ 2)
  have hrho_nn : 0 ≤ (72 * β) ^ 2 := sq_nonneg _
  have hrho_lt1 : (72 * β) ^ 2 < 1 := by nlinarith
  have hlim_zero :
      Filter.Tendsto (fun K : ℕ => ((72 * β) ^ 2) ^ K * O_collar ^ 2)
        Filter.atTop (nhds 0) := by
    simpa only [zero_mul] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one hrho_nn hrho_lt1).mul_const (O_collar ^ 2)
  have hlow_lim :
      Filter.Tendsto (fun K : ℕ => target - ((72 * β) ^ 2) ^ K * O_collar ^ 2)
        Filter.atTop (nhds target) := by
    simpa only [sub_zero] using tendsto_const_nhds.sub hlim_zero
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlow_lim tendsto_const_nhds
    (fun K => ?_) (fun K => ?_)
  · let esK := iteratedPastFoldedLinkList L M m K
    have hesK : ∀ e ∈ esK, IsPastFoldedLink M m e := fun _ he =>
      mem_iteratedPastFoldedLinkList he
    have hdecomp := wilsonExpectation_foldedCondVariance_eq_pastLinkGibbsFluctSum
      heven hm_lt esK hesK β hh hh_past_m
    rw [hblk_eq] at hdecomp
    have hres := (hK_bounds K).1
    have hpow : ((72 * β) ^ 2) ^ K = (72 * β) ^ (2 * K) := (pow_mul (72 * β) 2 K).symm
    rw [hpow]
    linarith
  · let esK := iteratedPastFoldedLinkList L M m K
    have hesK : ∀ e ∈ esK, IsPastFoldedLink M m e := fun _ he =>
      mem_iteratedPastFoldedLinkList he
    have hdecomp := wilsonExpectation_foldedCondVariance_eq_pastLinkGibbsFluctSum
      heven hm_lt esK hesK β hh hh_past_m
    rw [hblk_eq] at hdecomp
    have hrem_nn : 0 ≤ wilsonExpectation N L β
        (fun U => (pastLinkGibbsSweep esK β h U - foldedTransfer M m β h U) ^ 2) := by
      unfold wilsonExpectation
      exact div_nonneg
        (integral_nonneg fun U => mul_nonneg (sq_nonneg _) (le_of_lt (boltzmannWeight_pos β U)))
        (le_of_lt (partitionFunction_pos N L β))
    linarith

/-! ### All-Coupling (`β ≥ 0`) Plaquette-Disjoint Multi-Link Undistorted Haar-Variance Sum -/

theorem linkGibbsUpdate_of_indep {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (e₀ : Link4D L) (β : ℝ) {F : GaugeConfig N L → ℝ}
    (hind : ∀ (U : GaugeConfig N L) (V : SUN N), F (Function.update U e₀ V) = F U)
    (U : GaugeConfig N L) :
    linkGibbsUpdate e₀ β F U = F U := by
  unfold linkGibbsUpdate
  have hpt : (fun V : SUN N => F (Function.update U e₀ V) * linkLocalKernel e₀ β U V) =
      fun V => F U * linkLocalKernel e₀ β U V := by
    funext V; rw [hind U V]
  rw [hpt, integral_const_mul]
  change (F U * linkLocalDenom e₀ β U) / linkLocalDenom e₀ β U = F U
  exact mul_div_cancel_right₀ (F U) (ne_of_gt (linkLocalDenom_pos e₀ β U))

theorem linkGibbsUpdate_add {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (e₀ : Link4D L) (β : ℝ) {F G : GaugeConfig N L → ℝ}
    (hF : Continuous F) (hG : Continuous G) (U : GaugeConfig N L) :
    linkGibbsUpdate e₀ β (fun W => F W + G W) U =
      linkGibbsUpdate e₀ β F U + linkGibbsUpdate e₀ β G U := by
  have hcU : Continuous (fun V : SUN N => Function.update U e₀ V) :=
    continuous_update_right_local e₀ U
  unfold linkGibbsUpdate
  have hpt : (fun V : SUN N =>
      (F (Function.update U e₀ V) + G (Function.update U e₀ V)) * linkLocalKernel e₀ β U V) =
      fun V => F (Function.update U e₀ V) * linkLocalKernel e₀ β U V +
        G (Function.update U e₀ V) * linkLocalKernel e₀ β U V := by
    funext V; ring
  rw [hpt,
    integral_add
      (f := fun V => F (Function.update U e₀ V) * linkLocalKernel e₀ β U V)
      (g := fun V => G (Function.update U e₀ V) * linkLocalKernel e₀ β U V)
      (((hF.comp hcU).mul (continuous_linkLocalKernel_right e₀ β U)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _))
      (((hG.comp hcU).mul (continuous_linkLocalKernel_right e₀ β U)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)),
    add_div]

/-- When `e₀ ≠ e'` share **no** 4D plaquette (`sharedIncidentPlaquettes e₀ e' = ∅`), applying
`linkGibbsUpdate e₀ β` to an `e'`-independent observable preserves `e'`-independence identically
at every coupling `β`. -/
theorem linkGibbsUpdate_indep_of_sharedIncidentPlaquettes_empty {N : ℕ}
    {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    {e₀ e' : Link4D L} (hne : e₀ ≠ e') (hdisj : sharedIncidentPlaquettes e₀ e' = ∅)
    (β : ℝ) {F : GaugeConfig N L → ℝ}
    (hind : ∀ (U : GaugeConfig N L) (V : SUN N), F (Function.update U e' V) = F U)
    (U : GaugeConfig N L) (W : SUN N) :
    linkGibbsUpdate e₀ β F (Function.update U e' W) = linkGibbsUpdate e₀ β F U := by
  have hcomm : ∀ V : SUN N,
      Function.update (Function.update U e' W) e₀ V =
        Function.update (Function.update U e₀ V) e' W :=
    fun V => Function.update_comm hne.symm W V U
  have hF_eq : ∀ V : SUN N,
      F (Function.update (Function.update U e' W) e₀ V) = F (Function.update U e₀ V) := by
    intro V
    rw [hcomm V, hind]
  have hnot_bd_all : ∀ p ∈ incidentPlaquettes e₀, e' ∉ boundaryFinset p := by
    unfold sharedIncidentPlaquettes at hdisj
    exact Finset.filter_eq_empty_iff.mp hdisj
  have hker_eq : ∀ V : SUN N,
      linkLocalKernel e₀ β (Function.update U e' W) V = linkLocalKernel e₀ β U V := by
    intro V
    have hsum_eq :
        (∑ p ∈ incidentPlaquettes e₀,
          (1 - ((plaquetteHolonomy (Function.update (Function.update U e' W) e₀ V) p).1.trace.re) /
            (N : ℝ))) =
        ∑ p ∈ incidentPlaquettes e₀,
          (1 - ((plaquetteHolonomy (Function.update U e₀ V) p).1.trace.re) / (N : ℝ)) := by
      refine Finset.sum_congr rfl fun p hp => ?_
      have hhol :
          plaquetteHolonomy (Function.update (Function.update U e' W) e₀ V) p =
            plaquetteHolonomy (Function.update U e₀ V) p := by
        rw [hcomm V, plaquetteHolonomy_update_of_not_mem_boundaryFinset (hnot_bd_all p hp)]
      rw [hhol]
    unfold linkLocalKernel linkLocalAction
    rw [hsum_eq]
  have hden_eq :
      linkLocalDenom e₀ β (Function.update U e' W) = linkLocalDenom e₀ β U := by
    unfold linkLocalDenom
    exact integral_congr_ae (Filter.Eventually.of_forall hker_eq)
  have hnum_eq :
      (∫ V : SUN N,
        F (Function.update (Function.update U e' W) e₀ V) *
          linkLocalKernel e₀ β (Function.update U e' W) V ∂(sunHaar N)) =
      ∫ V : SUN N, F (Function.update U e₀ V) * linkLocalKernel e₀ β U V ∂(sunHaar N) :=
    integral_congr_ae (Filter.Eventually.of_forall fun V => by dsimp only; rw [hF_eq V, hker_eq V])
  unfold linkGibbsUpdate
  rw [hnum_eq, hden_eq]

theorem linkHaarVariance_add_indep {N : ℕ} {L : Fin 4 → ℕ}
    (e₀ : Link4D L) {F G : GaugeConfig N L → ℝ} (hF : Continuous F)
    (hind : ∀ (U : GaugeConfig N L) (V : SUN N), G (Function.update U e₀ V) = G U)
    (U : GaugeConfig N L) :
    linkHaarVariance e₀ (fun W => F W + G W) U = linkHaarVariance e₀ F U := by
  have hcU : Continuous (fun V : SUN N => Function.update U e₀ V) :=
    continuous_update_right_local e₀ U
  have hmean : linkHaarMean e₀ (fun W => F W + G W) U = linkHaarMean e₀ F U + G U := by
    unfold linkHaarMean
    have hpt : (fun V : SUN N => F (Function.update U e₀ V) + G (Function.update U e₀ V)) =
        fun V => F (Function.update U e₀ V) + G U := by
      funext V; rw [hind U V]
    rw [hpt,
      integral_add (f := fun V => F (Function.update U e₀ V)) (g := fun _ => G U)
        ((hF.comp hcU).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
        (integrable_const (G U)),
      integral_const]
    have hreal : (sunHaar N).real Set.univ = 1 := by simp [Measure.real]
    rw [hreal, one_smul]
  unfold linkHaarVariance
  refine integral_congr_ae (Filter.Eventually.of_forall fun V => ?_)
  dsimp only
  rw [hind U V, hmean]
  ring

private def pairListSumObs {N : ℕ} {L : Fin 4 → ℕ}
    (items : List (Link4D L × (GaugeConfig N L → ℝ)))
    (f₀ : GaugeConfig N L → ℝ) (U : GaugeConfig N L) : ℝ :=
  (items.map (fun p => p.2 U)).sum + f₀ U

private theorem continuous_pairListSumObs {N : ℕ} {L : Fin 4 → ℕ}
    (items : List (Link4D L × (GaugeConfig N L → ℝ)))
    {f₀ : GaugeConfig N L → ℝ}
    (hcont : ∀ p ∈ items, Continuous p.2) (hf₀ : Continuous f₀) :
    Continuous (pairListSumObs items f₀) := by
  induction items with
  | nil =>
      have heq : pairListSumObs ([] : List (Link4D L × (GaugeConfig N L → ℝ))) f₀ = f₀ := by
        funext U; simp [pairListSumObs]
      rw [heq]
      exact hf₀
  | cons p rest ih =>
      have hp : Continuous p.2 := hcont p List.mem_cons_self
      have hrest : Continuous (pairListSumObs rest f₀) :=
        ih (fun q hq => hcont q (List.mem_cons_of_mem p hq))
      have heq : pairListSumObs (p :: rest) f₀ = fun U => p.2 U + pairListSumObs rest f₀ U := by
        funext U; simp [pairListSumObs, add_assoc]
      rw [heq]
      exact hp.add hrest

private theorem pairListSumObs_indep {N : ℕ} {L : Fin 4 → ℕ}
    (items : List (Link4D L × (GaugeConfig N L → ℝ)))
    (f₀ : GaugeConfig N L → ℝ) (e : Link4D L)
    (hitems : ∀ p ∈ items, ∀ (U : GaugeConfig N L) (V : SUN N),
      p.2 (Function.update U e V) = p.2 U)
    (hf₀ : ∀ (U : GaugeConfig N L) (V : SUN N), f₀ (Function.update U e V) = f₀ U)
    (U : GaugeConfig N L) (V : SUN N) :
    pairListSumObs items f₀ (Function.update U e V) = pairListSumObs items f₀ U := by
  induction items with
  | nil => simp [pairListSumObs, hf₀ U V]
  | cons p rest ih =>
      have hp := hitems p List.mem_cons_self U V
      have hr := ih (fun q hq => hitems q (List.mem_cons_of_mem p hq))
      simp only [pairListSumObs, List.map_cons, List.sum_cons] at hr ⊢
      linarith

private theorem pastLinkHaarVarSum_pairListSumObs_eq {N : ℕ}
    {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (items : List (Link4D L × (GaugeConfig N L → ℝ)))
    (β : ℝ) {f₀ : GaugeConfig N L → ℝ}
    (hcont : ∀ p ∈ items, Continuous p.2) (hf₀ : Continuous f₀)
    (hpair : items.Pairwise (fun p q =>
      p.1 ≠ q.1 ∧ sharedIncidentPlaquettes p.1 q.1 = ∅ ∧
        (∀ (U : GaugeConfig N L) (V : SUN N), p.2 (Function.update U q.1 V) = p.2 U) ∧
        (∀ (U : GaugeConfig N L) (V : SUN N), q.2 (Function.update U p.1 V) = q.2 U)))
    (hf₀_indep : ∀ p ∈ items, ∀ (U : GaugeConfig N L) (V : SUN N),
      f₀ (Function.update U p.1 V) = f₀ U) :
    pastLinkHaarVarSum N L (items.map Prod.fst) β (pairListSumObs items f₀) =
      (items.map (fun p => wilsonExpectation N L β (linkHaarVariance p.1 p.2))).sum := by
  induction items generalizing f₀ with
  | nil =>
      simp [pastLinkHaarVarSum]
  | cons p rest ih =>
      rcases List.pairwise_cons.mp hpair with ⟨hp_rest, hrest_pair⟩
      have hp_cont : Continuous p.2 := hcont p List.mem_cons_self
      have hrest_cont : ∀ q ∈ rest, Continuous q.2 :=
        fun q hq => hcont q (List.mem_cons_of_mem p hq)
      have hrest_obs_cont : Continuous (pairListSumObs rest f₀) :=
        continuous_pairListSumObs rest hrest_cont hf₀
      have hrest_indep_p : ∀ (U : GaugeConfig N L) (V : SUN N),
          pairListSumObs rest f₀ (Function.update U p.1 V) = pairListSumObs rest f₀ U :=
        pairListSumObs_indep rest f₀ p.1
          (fun q hq => (hp_rest q hq).2.2.2)
          (hf₀_indep p List.mem_cons_self)
      have hsum_split : pairListSumObs (p :: rest) f₀ =
          fun U => p.2 U + pairListSumObs rest f₀ U := by
        funext U; simp [pairListSumObs, add_assoc]
      have hvar_eq :
          linkHaarVariance p.1 (pairListSumObs (p :: rest) f₀) = linkHaarVariance p.1 p.2 := by
        funext U
        rw [hsum_split]
        exact linkHaarVariance_add_indep p.1 hp_cont hrest_indep_p U
      let f₀' : GaugeConfig N L → ℝ := fun U => f₀ U + linkGibbsUpdate p.1 β p.2 U
      have hf₀'_cont : Continuous f₀' := hf₀.add (continuous_linkGibbsUpdate p.1 β hp_cont)
      have hupd_eq :
          linkGibbsUpdate p.1 β (pairListSumObs (p :: rest) f₀) =
            pairListSumObs rest f₀' := by
        funext U
        rw [hsum_split, linkGibbsUpdate_add p.1 β hp_cont hrest_obs_cont U,
          linkGibbsUpdate_of_indep p.1 β hrest_indep_p U]
        dsimp only [pairListSumObs, f₀']
        ring
      have hf₀'_indep : ∀ q ∈ rest, ∀ (U : GaugeConfig N L) (V : SUN N),
          f₀' (Function.update U q.1 V) = f₀' U := by
        intro q hq U V
        rcases hp_rest q hq with ⟨hne, hdisj, hp_ind_q, _⟩
        dsimp only [f₀']
        rw [hf₀_indep q (List.mem_cons_of_mem p hq) U V,
          linkGibbsUpdate_indep_of_sharedIncidentPlaquettes_empty hne hdisj β hp_ind_q U V]
      simp only [List.map_cons, pastLinkHaarVarSum, List.sum_cons]
      rw [hvar_eq, hupd_eq, ih hrest_cont hf₀'_cont hrest_pair hf₀'_indep]

/-- **All-Coupling Plaquette-Disjoint Multi-Link Undistorted Haar-Variance Collapse**:
For any finite family of pairwise distinct, plaquette-disjoint links `links : Fin r → Link4D L`
and additive observable `h U = (∑ i, fs i U) + f₀ U` where `fs i` does not depend on `links j`
for `j ≠ i` and `f₀` does not depend on any `links i`, intermediate heat-bath distortion along
`List.ofFn links` vanishes identically at **every** coupling `β`:
`pastLinkHaarVarSum N L (List.ofFn links) β h = ∑ i, ⟨linkHaarVariance (links i) (fs i)⟩_β`. -/
theorem pastLinkHaarVarSum_eq_sum_of_plaquetteDisjoint {N : ℕ}
    {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] {r : ℕ}
    (links : Fin r → Link4D L) (fs : Fin r → GaugeConfig N L → ℝ)
    (f₀ : GaugeConfig N L → ℝ) (β : ℝ)
    (hfs_cont : ∀ i : Fin r, Continuous (fs i)) (hf₀_cont : Continuous f₀)
    (hdisj : ∀ i j : Fin r, i ≠ j →
      links i ≠ links j ∧ sharedIncidentPlaquettes (links i) (links j) = ∅)
    (hfs_indep : ∀ i j : Fin r, i ≠ j →
      ∀ (U : GaugeConfig N L) (V : SUN N), fs i (Function.update U (links j) V) = fs i U)
    (hf₀_indep : ∀ i : Fin r,
      ∀ (U : GaugeConfig N L) (V : SUN N), f₀ (Function.update U (links i) V) = f₀ U) :
    pastLinkHaarVarSum N L (List.ofFn links) β (fun U => (∑ i : Fin r, fs i U) + f₀ U) =
      ∑ i : Fin r, wilsonExpectation N L β (linkHaarVariance (links i) (fs i)) := by
  let items : List (Link4D L × (GaugeConfig N L → ℝ)) :=
    List.ofFn (fun i : Fin r => (links i, fs i))
  have hfst : items.map Prod.fst = List.ofFn links := by
    simp [items, Function.comp_def]
  have hobs : (fun U : GaugeConfig N L => (∑ i : Fin r, fs i U) + f₀ U) =
      pairListSumObs items f₀ := by
    funext U
    unfold pairListSumObs
    have hmap : items.map (fun p => p.2 U) = List.ofFn (fun i : Fin r => fs i U) := by
      simp [items, Function.comp_def]
    rw [hmap, List.sum_ofFn]
  have hcont_items : ∀ p ∈ items, Continuous p.2 := by
    intro p hp
    rcases List.mem_ofFn.mp hp with ⟨i, rfl⟩
    exact hfs_cont i
  have hpair_items : items.Pairwise (fun p q =>
      p.1 ≠ q.1 ∧ sharedIncidentPlaquettes p.1 q.1 = ∅ ∧
        (∀ (U : GaugeConfig N L) (V : SUN N), p.2 (Function.update U q.1 V) = p.2 U) ∧
        (∀ (U : GaugeConfig N L) (V : SUN N), q.2 (Function.update U p.1 V) = q.2 U)) := by
    rw [List.pairwise_ofFn]
    intro i j hij
    have hne : i ≠ j := ne_of_lt hij
    exact ⟨(hdisj i j hne).1, (hdisj i j hne).2, hfs_indep i j hne, hfs_indep j i hne.symm⟩
  have hf₀_items : ∀ p ∈ items, ∀ (U : GaugeConfig N L) (V : SUN N),
      f₀ (Function.update U p.1 V) = f₀ U := by
    intro p hp
    rcases List.mem_ofFn.mp hp with ⟨i, rfl⟩
    exact hf₀_indep i
  have hres := pastLinkHaarVarSum_pairListSumObs_eq items β
    hcont_items hf₀_cont hpair_items hf₀_items
  rw [hfst, ← hobs] at hres
  rw [hres]
  have hmap2 : items.map (fun p => wilsonExpectation N L β (linkHaarVariance p.1 p.2)) =
      List.ofFn (fun i : Fin r => wilsonExpectation N L β (linkHaarVariance (links i) (fs i))) := by
    simp [items, Function.comp_def]
  rw [hmap2, List.sum_ofFn]

/-- **All-Coupling (`β ≥ 0`) Volume-Free Extensive Multi-Link Haar-Variance Lower Bound on Block
Conditional Fluctuation (`1 ≤ ℓ`, `k + ℓ ≤ M`)**:
Combines `exp_neg_twelve_mul_pastLinkHaarVarSum_le_foldedCondVariance` with
`pastLinkHaarVarSum_eq_sum_of_plaquetteDisjoint` to eliminate both full-slice Doeblin spatial-volume
loss and intermediate heat-bath distortion across separated multi-site observables. -/
theorem exp_neg_twelve_mul_sum_linkHaarVariance_le_blockFoldedTransfer_fluct
    {N : ℕ} (hN : 1 ≤ N) {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    {M k ℓ r : ℕ} (heven : L 0 = 2 * M) (hℓ : 1 ≤ ℓ) (hkℓ : k + ℓ ≤ M)
    {β : ℝ} (hβ : 0 ≤ β)
    (links : Fin r → Link4D L) (fs : Fin r → GaugeConfig N L → ℝ)
    (f₀ : GaugeConfig N L → ℝ)
    (hlinks_past : ∀ i : Fin r, IsPastFoldedLink M (k + ℓ - 1) (links i))
    (hfs_cont : ∀ i : Fin r, Continuous (fs i)) (hf₀_cont : Continuous f₀)
    (hdisj : ∀ i j : Fin r, i ≠ j →
      links i ≠ links j ∧ sharedIncidentPlaquettes (links i) (links j) = ∅)
    (hfs_indep : ∀ i j : Fin r, i ≠ j →
      ∀ (U : GaugeConfig N L) (V : SUN N), fs i (Function.update U (links j) V) = fs i U)
    (hf₀_indep : ∀ i : Fin r,
      ∀ (U : GaugeConfig N L) (V : SUN N), f₀ (Function.update U (links i) V) = f₀ U)
    (hsupp : ∀ U₁ U₂ : GaugeConfig N L,
      (∀ e : Link4D L, IsPastFoldedLink M k e → U₁ e = U₂ e) →
        (∑ i : Fin r, fs i U₁) + f₀ U₁ = (∑ i : Fin r, fs i U₂) + f₀ U₂) :
    let h := fun U : GaugeConfig N L => (∑ i : Fin r, fs i U) + f₀ U
    Real.exp (-12 * β) *
        (∑ i : Fin r, wilsonExpectation N L β (linkHaarVariance (links i) (fs i))) ≤
      wilsonExpectation N L β (fun U => (h U - blockFoldedTransfer M k β ℓ h U) ^ 2) := by
  let h : GaugeConfig N L → ℝ := fun U => (∑ i : Fin r, fs i U) + f₀ U
  have hh_cont : Continuous h :=
    (continuous_finsetSum Finset.univ fun i _ => hfs_cont i).add hf₀_cont
  set m : ℕ := k + ℓ - 1
  have hm_lt : m < M := by omega
  have hh_supp_m : ∀ U₁ U₂ : GaugeConfig N L,
      (∀ e : Link4D L, IsPastFoldedLink M m e → U₁ e = U₂ e) → h U₁ = h U₂ :=
    fun _ _ heq => hsupp _ _ fun e he =>
      heq e (IsPastFoldedLink.mono (by omega : k ≤ m) he)
  have hmem : ∀ e ∈ List.ofFn links, IsPastFoldedLink M m e := by
    intro e he
    rcases List.mem_ofFn.mp he with ⟨i, rfl⟩
    exact hlinks_past i
  have hlow := exp_neg_twelve_mul_pastLinkHaarVarSum_le_foldedCondVariance
    hN heven hm_lt (List.ofFn links) hmem hβ hh_cont hh_supp_m
  rw [pastLinkHaarVarSum_eq_sum_of_plaquetteDisjoint links fs f₀ β
    hfs_cont hf₀_cont hdisj hfs_indep hf₀_indep,
    wilsonExpectation_foldedCondVariance_eq heven hm_lt β hh_cont hh_supp_m,
    ← blockFoldedTransfer_eq_foldedTransfer_last heven hℓ hkℓ β hh_cont hsupp] at hlow
  exact hlow

/-! ## Section 12: Two-Replica Unconditional Variance Normalization, `e^{-12 β}`-Free
Gibbs-Dirichlet Sufficient Criterion for `HasSpatialCollarConditionalVarianceFloor`, and
Exact Plaquette Disjointness of Folded Two-Slice Collars `{x_0 = k, x_0 = 2M - k}` -/

/-- **Exact Two-Replica Unconditional Wilson Variance Identity**:
Matches `foldedCondVariance` line-for-line by writing the denominator `wilsonVariance N L β f`
of `HasSpatialCollarConditionalVarianceFloor` as half the expected squared difference of two
independent unconditional Wilson replicas `(U, U')`. -/
theorem wilsonVariance_eq_half_twoReplica {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (β : ℝ) {f : GaugeConfig N L → ℝ} (hf : Continuous f) :
    wilsonVariance N L β f =
      wilsonExpectation N L β
        (fun U => wilsonExpectation N L β (fun U' => (1 / 2 : ℝ) * (f U - f U') ^ 2)) := by
  set μ : ℝ := wilsonExpectation N L β f
  set μ2 : ℝ := wilsonExpectation N L β (fun U => (f U) ^ 2)
  have hf2 : Continuous (fun U : GaugeConfig N L => (f U) ^ 2) := hf.pow 2
  have hinner : ∀ U : GaugeConfig N L,
      wilsonExpectation N L β (fun U' => (1 / 2 : ℝ) * (f U - f U') ^ 2) =
        (1 / 2 : ℝ) * ((f U) ^ 2 + (-2 * f U) * μ + μ2) := by
    intro U
    have hexp : (fun U' : GaugeConfig N L => (1 / 2 : ℝ) * (f U - f U') ^ 2) =
        fun U' => (1 / 2 : ℝ) * ((f U) ^ 2 + ((-2 * f U) * f U' + (f U') ^ 2)) := by
      funext U'; ring
    rw [hexp, wilsonExpectation_const_mul,
      wilsonExpectation_add β (f := fun _ => (f U) ^ 2)
        (g := fun U' => (-2 * f U) * f U' + (f U') ^ 2)
        continuous_const ((continuous_const.mul hf).add hf2),
      wilsonExpectation_const,
      wilsonExpectation_add β (f := fun U' => (-2 * f U) * f U') (g := fun U' => (f U') ^ 2)
        (continuous_const.mul hf) hf2,
      wilsonExpectation_const_mul]
    dsimp only [μ, μ2]; ring
  have hfn : (fun U : GaugeConfig N L =>
      wilsonExpectation N L β (fun U' => (1 / 2 : ℝ) * (f U - f U') ^ 2)) =
      fun U => (1 / 2 : ℝ) * ((f U) ^ 2 + ((-2 * μ) * f U + μ2)) := by
    funext U; rw [hinner U]; ring
  rw [hfn, wilsonExpectation_const_mul,
    wilsonExpectation_add β (f := fun U => (f U) ^ 2) (g := fun U => (-2 * μ) * f U + μ2)
      hf2 ((continuous_const.mul hf).add continuous_const),
    wilsonExpectation_add β (f := fun U => (-2 * μ) * f U) (g := fun _ => μ2)
      (continuous_const.mul hf) continuous_const,
    wilsonExpectation_const_mul, wilsonExpectation_const]
  unfold wilsonVariance
  have hexp_v : (fun U : GaugeConfig N L => (f U - μ) ^ 2) =
      fun U => (f U) ^ 2 + ((-2 * μ) * f U + μ ^ 2) := by
    funext U; ring
  dsimp only [μ, μ2] at hexp_v ⊢
  rw [hexp_v,
    wilsonExpectation_add β (f := fun U => (f U) ^ 2) (g := fun U => (-2 * μ) * f U + μ ^ 2)
      hf2 ((continuous_const.mul hf).add continuous_const),
    wilsonExpectation_add β (f := fun U => (-2 * μ) * f U) (g := fun _ => μ ^ 2)
      (continuous_const.mul hf) continuous_const,
    wilsonExpectation_const_mul, wilsonExpectation_const]
  ring

/-- **Unit-Prefactor (`e^{-12 β}`-Free) Multi-Link Gibbs Fluctuation Lower Bound on Block Transfer**:
Across **all** couplings `β : ℝ`, `1 ≤ ℓ`, `k + ℓ ≤ M`, and every past-link list `es` in
`IsPastFoldedLink M (k + ℓ - 1)`, `pastLinkGibbsFluctSum N L es β h` bounds
`⟨(h - blockFoldedTransfer M k β ℓ h)²⟩_β` from below with prefactor `1`—showing that the
`e^{-12 β}` factor in `exp_neg_twelve_mul_pastLinkHaarVarSum_le_foldedCondVariance` arises solely
from replacing true `β`-Gibbs single-link conditional variances by `β = 0` uniform Haar variances. -/
theorem pastLinkGibbsFluctSum_le_blockFoldedTransfer_fluct {N : ℕ}
    {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] {M k ℓ : ℕ}
    (heven : L 0 = 2 * M) (hℓ : 1 ≤ ℓ) (hkℓ : k + ℓ ≤ M)
    (es : List (Link4D L)) (hes : ∀ e ∈ es, IsPastFoldedLink M (k + ℓ - 1) e)
    (β : ℝ) {h : GaugeConfig N L → ℝ} (hh : Continuous h)
    (hh_past : ∀ U₁ U₂ : GaugeConfig N L,
      (∀ e : Link4D L, IsPastFoldedLink M k e → U₁ e = U₂ e) → h U₁ = h U₂) :
    pastLinkGibbsFluctSum N L es β h ≤
      wilsonExpectation N L β (fun U => (h U - blockFoldedTransfer M k β ℓ h U) ^ 2) := by
  set m : ℕ := k + ℓ - 1
  rw [blockFoldedTransfer_eq_foldedTransfer_last heven hℓ hkℓ β hh hh_past,
    wilsonExpectation_sub_sq_eq_pastLinkGibbsFluctSum_add es hes β hh
      (continuous_foldedTransfer M m β hh) (fun _ _ heq => foldedTransfer_congr_comp M m β h heq)]
  have hres_nn : 0 ≤ wilsonExpectation N L β
      (fun U => (pastLinkGibbsSweep es β h U - foldedTransfer M m β h U) ^ 2) := by
    unfold wilsonExpectation
    exact div_nonneg
      (integral_nonneg fun U => mul_nonneg (sq_nonneg _) (le_of_lt (boltzmannWeight_pos β U)))
      (le_of_lt (partitionFunction_pos N L β))
  linarith

/-- **`e^{-12 β}`-Free Variance-Normalized Gibbs-Dirichlet Sufficient Criterion for
`HasSpatialCollarConditionalVarianceFloor`**:
If along every continuous gauge-invariant two-slice collar observable `h` on
`IsFoldedBoundarySpatialLink M k`, some past-link heat-bath sequence `es` in
`IsPastFoldedLink M (k + ℓ - 1)` captures fraction `1 - q²` of `wilsonVariance N L β h` in the
true `β`-Gibbs fluctuation sum `pastLinkGibbsFluctSum N L es β h`, then
`HasSpatialCollarConditionalVarianceFloor N L M k ℓ β q` holds with **zero `e^{-12 β}` loss**. -/
theorem hasSpatialCollarConditionalVarianceFloor_of_pastLinkGibbsFluctSum_ratio {N : ℕ}
    {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] {M k ℓ : ℕ}
    (heven : L 0 = 2 * M) (hℓ : 1 ≤ ℓ) (hkℓ : k + ℓ ≤ M) (β q : ℝ)
    (hdir : ∀ (h : GaugeConfig N L → ℝ), Continuous h →
      (∀ (γ : Site4D L → SUN N) (U : GaugeConfig N L), h (gaugeTransform γ U) = h U) →
      (∀ U₁ U₂ : GaugeConfig N L,
        (∀ e : Link4D L, IsFoldedBoundarySpatialLink M k e → U₁ e = U₂ e) → h U₁ = h U₂) →
      ∃ es : List (Link4D L),
        (∀ e ∈ es, IsPastFoldedLink M (k + ℓ - 1) e) ∧
        (1 - q ^ 2) * wilsonVariance N L β h ≤ pastLinkGibbsFluctSum N L es β h) :
    HasSpatialCollarConditionalVarianceFloor N L M k ℓ β q := by
  intro h hh hhg hh_bd
  rcases hdir h hh hhg hh_bd with ⟨es, hes, hle⟩
  have hh_past : ∀ U₁ U₂ : GaugeConfig N L,
      (∀ e : Link4D L, IsPastFoldedLink M k e → U₁ e = U₂ e) → h U₁ = h U₂ :=
    fun _ _ heq => hh_bd _ _ fun e he => heq e he.isPastFoldedLink
  exact le_trans hle
    (pastLinkGibbsFluctSum_le_blockFoldedTransfer_fluct heven hℓ hkℓ es hes β hh hh_past)

/-- Any link `e` lying on the boundary of plaquette `p` has temporal coordinate
`e.1 0 = p.1.1 0` or `e.1 0 = p.1.1 0 + 1`. -/
theorem link_mem_boundaryFinset_coord0 {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    {p : Plaquette4D L} {e : Link4D L} (hp : e ∈ boundaryFinset p) :
    e.1 0 = p.1.1 0 ∨ e.1 0 = p.1.1 0 + 1 := by
  rcases Finset.mem_image.mp hp with ⟨idx, _, hidx⟩
  rcases p with ⟨⟨x, μ, ν⟩, hlt⟩
  dsimp only at hlt
  have hν0 : ν ≠ 0 := by omega
  fin_cases idx
  · dsimp only [plaquetteBoundaryLinks] at hidx
    rw [← hidx]; left; rfl
  · dsimp only [plaquetteBoundaryLinks] at hidx
    rw [← hidx]
    by_cases hμ0 : μ = 0
    · right; subst hμ0; simp [shiftSite]
    · left; simp [shiftSite, Ne.symm hμ0]
  · dsimp only [plaquetteBoundaryLinks] at hidx
    rw [← hidx]; left; simp [shiftSite, Ne.symm hν0]
  · dsimp only [plaquetteBoundaryLinks] at hidx
    rw [← hidx]; left; rfl

/-- **Exact Plaquette Disjointness Between the Two Folded Spatial Slices `{x_0 = k}` and
`{x_0 = 2M - k}` of `IsFoldedBoundarySpatialLink M k` Across All Interior Block Positions
`1 ≤ k < M`**:
On an even-time 4D torus `L 0 = 2 * M`, for every `1 ≤ k < M`, plaquettes incident to links at
`x_0 = k` have base time in `{k - 1, k} ⊆ [0, M - 1]` whereas plaquettes incident to links at
`x_0 = 2M - k` have base time in `{2M - k - 1, 2M - k} ⊆ [M, 2M - 1]`. Consequently, every link
`e_+` at `x_0 = k` and every link `e_-` at `x_0 = 2M - k` satisfy `e_+ ≠ e_-` and
`sharedIncidentPlaquettes e_+ e_- = ∅`. -/
theorem sharedIncidentPlaquettes_empty_of_foldedBoundarySlices
    {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] {M k : ℕ}
    (heven : L 0 = 2 * M) (hk1 : 1 ≤ k) (hkM : k < M)
    {e₁ e₂ : Link4D L}
    (ht₁ : (e₁.1 0).val = k) (ht₂ : (e₂.1 0).val + k = 2 * M) :
    e₁ ≠ e₂ ∧ sharedIncidentPlaquettes e₁ e₂ = ∅ := by
  refine ⟨fun h => ?_, Finset.eq_empty_iff_forall_notMem.mpr fun p hp => ?_⟩
  · rw [h] at ht₁
    omega
  · rw [sharedIncidentPlaquettes, Finset.mem_filter, incidentPlaquettes, Finset.mem_filter] at hp
    rcases hp with ⟨⟨_, hp₁⟩, hp₂⟩
    have hlt_p : (p.1.1 0).val < 2 * M := by
      rw [← heven]; exact ZMod.val_lt (p.1.1 0)
    have hsucc := zmod_val_add_one_boundary (p.1.1 0)
    have hc₁ : (p.1.1 0).val = k ∨ (p.1.1 0).val + 1 = k := by
      rcases link_mem_boundaryFinset_coord0 hp₁ with h0 | h1
      · left; rw [← h0, ht₁]
      · right
        have hv : (e₁.1 0).val = (p.1.1 0 + 1).val := congrArg ZMod.val h1
        rw [ht₁, hsucc] at hv
        split_ifs at hv with hlt1
        · exact hv.symm
        · omega
    have hc₂ : (p.1.1 0).val + k = 2 * M ∨ (p.1.1 0).val + 1 + k = 2 * M := by
      rcases link_mem_boundaryFinset_coord0 hp₂ with h0 | h1
      · left; rw [← h0, ht₂]
      · right
        have hv : (e₂.1 0).val = (p.1.1 0 + 1).val := congrArg ZMod.val h1
        rw [hsucc] at hv
        split_ifs at hv with hlt1
        · omega
        · omega
    omega

end TruthMines.YangMills4DMassGap
