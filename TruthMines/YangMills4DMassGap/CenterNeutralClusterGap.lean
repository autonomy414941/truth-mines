module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Integral.Prod
public import TruthMines.YangMills4DMassGap.FoldedSliceDecomposition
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

private noncomputable def compOnlyCfg {M k N : ℕ} {L : Fin 4 → ℕ}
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

private noncomputable def compHaar (M k N : ℕ) (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)] :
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

end TruthMines.YangMills4DMassGap
