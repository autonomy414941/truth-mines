module

public import TruthMines.YangMills4DMassGap.MultiscaleRGSemigroupAndCylinderWallSmoothness

/-!
# Constructive Intermediate-Scale Coarse Temporal Dirichlet Smoothness, Fine-Collar Amplification, `β`-Free Conditional-Variance Ratio Coercivity, and Static-Variance Continuum Mass-Gap Bridge

Builds directly upon `MultiscaleRGSemigroupAndCylinderWallSmoothness` (Module #51),
`PhysicalScaleRGCollarContractionAndDimensionalTransmutation` (Module #50),
`CoarseEffectiveRGSusceptibilityAndOSQuotientBridge` (Module #49),
`OctahedralRGSymmetryAndMultiscaleContinuumBridge` (Module #48),
`CoarseZeroMomentumGlueballSusceptibilityAndCollarCoercivity` (Module #47),
`QuadraticRGVarianceAndEffectiveOSCorrelator` (Module #46), and
`CenterNeutralClusterGap` (Module #17) to constructively discharge intermediate-scale Euclidean
temporal Dirichlet smoothness bounds and amplify intermediate-scale fine-lattice 3D spatial-collar
coercivity to the physical block scale without any dynamic or time-shifted observable hypotheses:

1. **Multi-Step `L²(μ_β)` Temporal Telescoping, Constructive `4^m`-Sharpened Intermediate-Scale
   Coarse Temporal Dirichlet Ceiling (`O_N(64^m · 256^r / β²)`), Unconditional Two-Sided
   `Ω_N(2^r / β²)` Dirichlet Sandwich, and Color-Free `384 / β → 0` Sub-Horizon Evaluation**
   (`constructiveIntermediateScale_dirichletSmoothness_and_subHorizon_sandwich`):
   - Proves exact translation-invariant multi-step `L²(μ_β)` Euclidean temporal telescoping
     `𝔼_β[(F(U) - F(timeShiftConfig T U))²] ≤ T² · 𝔼_β[(F(U) - F(timeShiftConfig 1 U))²]` for every
     continuous observable `F` and `T : ℕ`, together with exact `(m, r)`-scale pullback of
     `coarseUnitStepDirichletEnergy w_r (O ∘ pureRGDecimate m)` to a `2^r`-step fine shift on
     `rgScaleLattice (m + r) M`;
   - Combines `4^r`-telescoping with Module #51's non-Abelian 3D cylinder-wall `64^{m+r} / β²`
     bound (`4^r · 64^{m+r} = 64^m · 256^r`) to prove the constructive `4^m`-sharpened (`64^m` vs.
     naive static-variance `256^m`) intermediate-scale coarse Dirichlet energy ceiling
     `coarseUnitStepDirichletEnergy w_r (O ∘ pureRGDecimate m) ≤ (4608 · 64^m · 256^r · exp(c₁(N)/6)) / β²`
     across all `(m, r : ℕ)` for `zeroSliceSpatialPlaquette y`, `zeroSliceCubicScalarPlaquette y`,
     and `zeroSliceOctahedralScalarPlaquette y` (plus `V_{3,c}`-scaled bound for
     `sliceZeroMomentumOctahedralClover 0`);
   - Establishes unconditional two-sided `Ω_N(2^r / β²) ≤ coarseUnitStepDirichletEnergy w_r O ≤ O_N(256^r / β²)`
     bounds across all four canonical `0^{++}` observables, and evaluates at
     `r_half = halfUVPerturbativeRGScale N β` to cancel `exp(c₁(N) / 6)` completely, yielding the
     **color-free (`N`-independent)** `384 / β → 0` (`(384 · 64^m) / β`) Dirichlet ceiling alongside
     simultaneous `Ω_N(β^{-15/8})` Dirichlet floors.

2. **Exact `w_0` Boundary-Covariance Equivalence, Zero-Loss Intermediate-Scale Fine-Collar
   Amplification (`2^r → 2^k`, `1 ≤ r ≤ k`), and Unconditional `β`-Independent (`β^{-2}`-Cancelled)
   `blockFoldedTransfer` Conditional-Variance Ratio Coercivity Across All Collar Thicknesses `ℓ ≥ 1`**
   (`intermediateScale_fineCollar_amplification_and_betaFree_varianceRatio_coercivity`):
   - Identifies `HasCoarseSpatialBoundaryCovarianceDecay` at `w_0 = boltzmannWeight β` with fine
     Wilson `HasSpatialBoundarySliceCovarianceDecay`, and proves upward `q`-monotonicity of
     `HasSpatialCollarConditionalVarianceFloor`;
   - Amplifies **fine-lattice** `HasSpatialCollarConditionalVarianceFloor` at any intermediate
     dyadic thickness `2^r` (`1 ≤ r ≤ k`) by `q_r ↦ q_r^{2^{k - r}}` to physical-scale (`2^k`)
     `HasBlockTransferContraction`, `HasSpatialCollarConditionalVarianceFloor`, step-by-step and
     antipodal `HasCoarseSpatialBoundaryCovarianceDecay` on `w_k`, and **factor-2-free, `d_RG`-free**
     physical-rate `γ_phys` exponential clustering on both coarse `(M, w_k)` observables and
     microscopic `1 × 1` fine-lattice `(rgScaleLattice k M, β)` observables;
   - Proves Pythagorean `ℓ`-monotonicity
     `𝔼_β[(F - foldedTransfer M 0 β F)²] ≤ 𝔼_β[(F - blockFoldedTransfer M 0 β ℓ F)²]` across all
     collar thicknesses `1 ≤ ℓ ≤ M` and combines `Ω_N(2^k / β²)` folded-transfer fluctuation floors
     with `O_N(256^k / β²)` variance ceilings (`β^{-2}` cancelling identically) to establish
     **unconditional, `β`-independent, `e^{-12β}`-free, 4D-volume-uniform** variance-ratio floors
     `(1 - q(N, k)²) Var_β(F) ≤ 𝔼_β[(F - blockFoldedTransfer (2^k M_half 0) 0 β ℓ F)²]`
     (`0 < q(N, k) < 1`) across all `1 ≤ ℓ ≤ 2^k M_half 0` for pulled-back `P_sp`, `O_cub`, and
     `O_oct`.

3. **Dynamic-Hypothesis-Free Continuum Mass-Gap Bridge from Intermediate-Scale Fine-Collar
   Coercivity and Purely Static Equal-Time (`t = 0`) Coarse `0^{++}` Variance Scaling**
   (`staticVarianceAndIntermediateFineCollar_continuum_massGap_bridge`):
   - Automatically discharges weak-coupling threshold, macroscopic coarse half-extent (`M0_seq, Ms_seq → +∞`),
     and spatial log-lattice (`ln β_n ≤ L_{k_n, i}`) side-conditions along `(βseq → +∞, M0_seq, Ms_seq)`,
     and uses Section 1's `4^{k_n}` cylinder-wall sharpening to eliminate all dynamic/time-shifted
     correlator hypotheses (`coarseUnitStepDirichletEnergy`, `c_RG`, `hsingle_step`), proving that
     the resulting static equal-time variance threshold `staticGlueballVarianceDirichletFloor` sits
     exponentially (`O(128^{k_n} / β_n²) ≪ O(256^{k_n} / β_n²)`, headroom `Ω_N(2^{k_n}) → +∞`)
     inside the constructive `0^{++}` variance envelope;
   - Closes the 96-element `O_h × ℤ_2^C`-invariant continuous-time `H_cont` + multi-channel
     `OSQuotientSpace hΓ` limit (`osChannelClass hΓ none ≠ 0`) and unified **factor-2-free,
     `d_RG`-free, `δ_RG`-free** physical continuum mass-gap sandwich
     `0 < γ_phys ≤ osQuotientSpectralGap hΓ hbd δ_RG ≤ m_gap ≤ K_phys` purely from intermediate-scale
     fine-lattice `HasSpatialCollarConditionalVarianceFloor` (`1 ≤ r_n ≤ k_n`) and static equal-time
     (`t = 0`) coarse `0^{++}` variance scaling.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.YangMills4DMassGap

open MeasureTheory Complex Matrix Filter Topology
open scoped BigOperators

/-! ## Public Contraction & Static-Variance Threshold Definitions -/

/-- Explicit `(M, β, ℓ)`-independent (`e^{-12β}`-free, `β^{-2}`-cancelled) conditional-transfer
contraction factor `0 < q_sp(N, k) < 1` for the `k`-scale pulled-back spatial plaquette observable
`zeroSliceSpatialPlaquette y ∘ pureRGDecimate k` across every folded spatial-collar thickness
`1 ≤ ℓ ≤ 2^k · M_half 0`. -/
noncomputable def spatialPlaquetteCollarContractionFactor (N k : ℕ) : ℝ :=
  Real.sqrt
    (1 -
      (((2 ^ k + (2 ^ k - 1) : ℕ) : ℝ) * ((N : ℝ) ^ 2 - 1)) /
        (82944 * (N : ℝ) ^ 2 * ((256 : ℝ) ^ k) * Real.exp (stage1CancelRate N / 6)))

/-- Explicit `(M, β, ℓ)`-independent (`e^{-12β}`-free, `β^{-2}`-cancelled) conditional-transfer
contraction factor `0 < q_cub(N, k) < 1` for the `k`-scale pulled-back 3-plane cubic scalar
plaquette `zeroSliceCubicScalarPlaquette y ∘ pureRGDecimate k` across every folded spatial-collar
thickness `1 ≤ ℓ ≤ 2^k · M_half 0`. -/
noncomputable def cubicGlueballCollarContractionFactor (N k : ℕ) : ℝ :=
  Real.sqrt
    (1 -
      (((2 : ℝ) ^ k) * ((N : ℝ) ^ 2 - 1)) /
        (5184 * (N : ℝ) ^ 2 * ((256 : ℝ) ^ k) * Real.exp (stage1CancelRate N)))

/-- Explicit `(M, β, ℓ)`-independent (`e^{-12β}`-free, `β^{-2}`-cancelled) conditional-transfer
contraction factor `0 < q_oct(N, k) < 1` for the `k`-scale pulled-back 96-element `O_h × ℤ_2^C`
octahedral scalar glueball observable `zeroSliceOctahedralScalarPlaquette y ∘ pureRGDecimate k`
across every folded spatial-collar thickness `1 ≤ ℓ ≤ 2^k · M_half 0`. -/
noncomputable def octahedralGlueballCollarContractionFactor (N k : ℕ) : ℝ :=
  Real.sqrt
    (1 -
      (((2 : ℝ) ^ k) * ((N : ℝ) ^ 2 - 1)) /
        (20736 * (N : ℝ) ^ 2 * ((256 : ℝ) ^ k) * Real.exp (stage1CancelRate N)))

/-- Purely static equal-time (`t = 0`) coarse `0^{++}` variance threshold
`(2304 · 64^k · 2^{r'} · exp(c₁(N) / 6)) / (K_phys · a · β²)` sufficient—via constructive
`4^{k - r'}` cylinder-wall temporal Dirichlet smoothness—to certify continuum `0^{++}` non-triviality
and physical mass-gap upper bound `m_gap ≤ K_phys` with zero dynamic or time-shifted observable
hypotheses (minimized at `r' = 0`, where it scales as `O_N(128^k / (d_RG · β²)) ≪ O_N(256^k / β²)`). -/
noncomputable def staticGlueballVarianceDirichletFloor
    (N k r' : ℕ) (K_phys a β : ℝ) : ℝ :=
  (2304 * ((64 : ℝ) ^ k) * ((2 : ℝ) ^ r') * Real.exp (stage1CancelRate N / 6)) /
    (K_phys * a * β ^ 2)

/-! ## Section 1: Multi-Step `L²(μ_β)` Temporal Telescoping, Constructive `4^m`-Sharpened
Intermediate-Scale Coarse Dirichlet Smoothness (`64^m · 256^r / β²`), Two-Sided `Ω_N(2^r / β²)`
Sandwich, and Color-Free `384 / β → 0` Sub-Horizon Evaluation -/

private theorem sq_sum_finset_le_card_mul_sum_sq_m52
    {ι : Type*} (s : Finset ι) (a : ι → ℝ) :
    (∑ i ∈ s, a i) ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, (a i) ^ 2 := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq s a (fun _ => (1 : ℝ))
  simp only [mul_one, one_pow, Finset.sum_const, nsmul_eq_mul] at h
  linarith only [h]

private theorem wilsonExpectation_zero_m52
    {N : ℕ} {L : Fin 4 → ℕ} [∀ α, NeZero (L α)] (β : ℝ) :
    wilsonExpectation N L β (fun _ => (0 : ℝ)) = 0 := by
  have hfn : (fun _ : GaugeConfig N L => (0 : ℝ)) = fun U => (0 : ℝ) * (1 : ℝ) := by
    funext _; ring
  rw [hfn, wilsonExpectation_const_mul, zero_mul]

private theorem wilsonExpectation_mono_cont_m52
    {N : ℕ} {L : Fin 4 → ℕ} [∀ α, NeZero (L α)] (β : ℝ)
    {f g : GaugeConfig N L → ℝ} (hf : Continuous f) (hg : Continuous g)
    (hle : ∀ U : GaugeConfig N L, f U ≤ g U) :
    wilsonExpectation N L β f ≤ wilsonExpectation N L β g := by
  have hnn : 0 ≤ wilsonExpectation N L β (fun U => g U - f U) := by
    unfold wilsonExpectation
    exact div_nonneg
      (integral_nonneg fun U =>
        mul_nonneg (sub_nonneg.mpr (hle U)) (le_of_lt (boltzmannWeight_pos β U)))
      (le_of_lt (partitionFunction_pos N L β))
  have hrew : g = fun U => f U + (g U - f U) := by
    funext U; ring
  have hsum :
      wilsonExpectation N L β g =
        wilsonExpectation N L β f + wilsonExpectation N L β (fun U => g U - f U) := by
    conv_lhs => rw [hrew]
    exact wilsonExpectation_add β hf (hg.sub hf)
  linarith only [hnn, hsum]

private theorem wilsonExpectation_sum_finset_m52
    {N : ℕ} {L : Fin 4 → ℕ} [∀ α, NeZero (L α)] (β : ℝ)
    {ι : Type*} (s : Finset ι) (f : ι → GaugeConfig N L → ℝ)
    (hf : ∀ i ∈ s, Continuous (f i)) :
    wilsonExpectation N L β (fun U => ∑ i ∈ s, f i U) =
      ∑ i ∈ s, wilsonExpectation N L β (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simp only [Finset.sum_empty]
      exact wilsonExpectation_zero_m52 β
  | @insert a s ha ih =>
      have hfa : Continuous (f a) := hf a (Finset.mem_insert_self a s)
      have hfs_each : ∀ i ∈ s, Continuous (f i) :=
        fun i hi => hf i (Finset.mem_insert_of_mem hi)
      have hfs_cont : Continuous (fun U => ∑ i ∈ s, f i U) :=
        continuous_finsetSum s fun i hi => hfs_each i hi
      have hfn :
          (fun U : GaugeConfig N L => ∑ i ∈ insert a s, f i U) =
            fun U => f a U + ∑ i ∈ s, f i U := by
        funext U
        exact Finset.sum_insert ha
      rw [hfn, wilsonExpectation_add β hfa hfs_cont, ih hfs_each, Finset.sum_insert ha]

private theorem multiStep_timeShift_telescope_pointwise_m52
    {N : ℕ} {L : Fin 4 → ℕ} (F : GaugeConfig N L → ℝ) (T : ℕ) (U : GaugeConfig N L) :
    F U - F (timeShiftConfig ((T : ℕ) : ZMod (L 0)) U) =
      ∑ s ∈ Finset.range T,
        (F (timeShiftConfig ((s : ℕ) : ZMod (L 0)) U) -
          F (timeShiftConfig (((s + 1 : ℕ) : ZMod (L 0))) U)) := by
  induction T with
  | zero =>
      simp only [Nat.cast_zero, timeShiftConfig_zero, sub_self, Finset.range_zero,
        Finset.sum_empty]
  | succ m ih =>
      rw [Finset.sum_range_succ, ← ih]
      ring

private theorem wilsonExpectation_multiStep_timeShift_sq_le_m52
    {N : ℕ} {L : Fin 4 → ℕ} [∀ α, NeZero (L α)] (β : ℝ) (T : ℕ)
    {F : GaugeConfig N L → ℝ} (hF : Continuous F) :
    wilsonExpectation N L β
        (fun U => (F U - F (timeShiftConfig ((T : ℕ) : ZMod (L 0)) U)) ^ 2) ≤
      ((T : ℝ) ^ 2) *
        wilsonExpectation N L β
          (fun U => (F U - F (timeShiftConfig (1 : ZMod (L 0)) U)) ^ 2) := by
  let D₁ : GaugeConfig N L → ℝ :=
    fun U => (F U - F (timeShiftConfig (1 : ZMod (L 0)) U)) ^ 2
  have hD₁_cont : Continuous D₁ :=
    (hF.sub (hF.comp (continuous_timeShiftConfig _))).pow 2
  let G : GaugeConfig N L → ℝ :=
    fun U => (T : ℝ) * ∑ s ∈ Finset.range T, D₁ (timeShiftConfig ((s : ℕ) : ZMod (L 0)) U)
  have hG_cont : Continuous G :=
    continuous_const.mul
      (continuous_finsetSum (Finset.range T) fun s _ =>
        hD₁_cont.comp (continuous_timeShiftConfig _))
  have hFT_cont :
      Continuous (fun U : GaugeConfig N L =>
        (F U - F (timeShiftConfig ((T : ℕ) : ZMod (L 0)) U)) ^ 2) :=
    (hF.sub (hF.comp (continuous_timeShiftConfig _))).pow 2
  have hpt : ∀ U : GaugeConfig N L,
      (F U - F (timeShiftConfig ((T : ℕ) : ZMod (L 0)) U)) ^ 2 ≤ G U := by
    intro U
    rw [multiStep_timeShift_telescope_pointwise_m52 F T U]
    have hcs := sq_sum_finset_le_card_mul_sum_sq_m52 (Finset.range T)
      (fun s =>
        F (timeShiftConfig ((s : ℕ) : ZMod (L 0)) U) -
          F (timeShiftConfig (((s + 1 : ℕ) : ZMod (L 0))) U))
    rw [Finset.card_range] at hcs
    have hterm : ∀ s : ℕ,
        (F (timeShiftConfig ((s : ℕ) : ZMod (L 0)) U) -
          F (timeShiftConfig (((s + 1 : ℕ) : ZMod (L 0))) U)) ^ 2 =
        D₁ (timeShiftConfig ((s : ℕ) : ZMod (L 0)) U) := by
      intro s
      dsimp only [D₁]
      rw [timeShiftConfig_add, Nat.cast_add, Nat.cast_one]
    simp_rw [hterm] at hcs
    exact hcs
  have hmono := wilsonExpectation_mono_cont_m52 β hFT_cont hG_cont hpt
  have hG_exp :
      wilsonExpectation N L β G = ((T : ℝ) ^ 2) * wilsonExpectation N L β D₁ := by
    dsimp only [G]
    rw [wilsonExpectation_const_mul,
      wilsonExpectation_sum_finset_m52 β (Finset.range T)
        (fun s U => D₁ (timeShiftConfig ((s : ℕ) : ZMod (L 0)) U))
        (fun s _ => hD₁_cont.comp (continuous_timeShiftConfig _))]
    have hshift : ∀ s : ℕ,
        wilsonExpectation N L β (fun U => D₁ (timeShiftConfig ((s : ℕ) : ZMod (L 0)) U)) =
          wilsonExpectation N L β D₁ :=
      fun s => wilsonExpectation_timeShiftConfig β ((s : ℕ) : ZMod (L 0)) D₁
    simp_rw [hshift]
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    ring
  rwa [hG_exp] at hmono

private theorem reindexGaugeConfig_refl_m52
    {N : ℕ} {L : Fin 4 → ℕ} [∀ α, NeZero (L α)]
    (hL : ∀ α : Fin 4, L α = L α) (U : GaugeConfig N L) :
    reindexGaugeConfig hL U = U := by
  funext ⟨x, μ⟩
  unfold reindexGaugeConfig reindexSite
  congr 1
  apply Prod.ext
  · ext α
    exact ZMod.natCast_zmod_val (x α)
  · rfl

private theorem wilsonExpectation_reindexGaugeConfig_m52
    {N : ℕ} {L₁ L₂ : Fin 4 → ℕ} [inst₁ : ∀ α, NeZero (L₁ α)] [inst₂ : ∀ α, NeZero (L₂ α)]
    (hL : ∀ α : Fin 4, L₁ α = L₂ α) (β : ℝ) (f : GaugeConfig N L₂ → ℝ) :
    wilsonExpectation N L₁ β (fun U => f (reindexGaugeConfig hL U)) =
      wilsonExpectation N L₂ β f := by
  have heq : L₁ = L₂ := funext hL
  subst heq
  have hinst : inst₁ = inst₂ := Subsingleton.elim _ _
  subst hinst
  have hfn : (fun U : GaugeConfig N L₁ => f (reindexGaugeConfig hL U)) = f := by
    funext U
    rw [reindexGaugeConfig_refl_m52 hL U]
  rw [hfn]

private theorem reindexGaugeConfig_timeShiftConfig_m52
    {N : ℕ} {L₁ L₂ : Fin 4 → ℕ} [∀ α, NeZero (L₁ α)] [∀ α, NeZero (L₂ α)]
    (hL : ∀ α : Fin 4, L₁ α = L₂ α) (t : ℕ) (U : GaugeConfig N L₁) :
    reindexGaugeConfig hL (timeShiftConfig ((t : ℕ) : ZMod (L₁ 0)) U) =
      timeShiftConfig ((t : ℕ) : ZMod (L₂ 0)) (reindexGaugeConfig hL U) := by
  have heq : L₁ = L₂ := funext hL
  subst heq
  rw [reindexGaugeConfig_refl_m52 hL, reindexGaugeConfig_refl_m52 hL]

private theorem coarseUnitStepDirichletEnergy_pullback_and_telescope_m52
    {N : ℕ} (m r : ℕ) {M : Fin 4 → ℕ} [∀ α, NeZero (M α)] (β : ℝ)
    {O : GaugeConfig N M → ℝ} (hO_cont : Continuous O) :
    let M_m := rgScaleLattice m M
    let w_r := iteratedPushWeight r (boltzmannWeight (N := N) (L := rgScaleLattice r M_m) β)
    let O_m : GaugeConfig N M_m → ℝ := O ∘ pureRGDecimate m
    let L_k := rgScaleLattice (m + r) M
    coarseUnitStepDirichletEnergy w_r O_m =
      wilsonExpectation N L_k β
        (fun U =>
          (O (pureRGDecimate (m + r) U) -
            O (pureRGDecimate (m + r)
                (timeShiftConfig (((2 ^ r : ℕ) : ZMod (L_k 0))) U))) ^ 2) ∧
    coarseUnitStepDirichletEnergy w_r O_m ≤
      ((4 : ℝ) ^ r) *
        wilsonExpectation N L_k β
          (fun U =>
            (O (pureRGDecimate (m + r) U) -
              O (pureRGDecimate (m + r)
                  (timeShiftConfig (1 : ZMod (L_k 0)) U))) ^ 2) := by
  intro M_m w_r O_m L_k
  let L_mr := rgScaleLattice r M_m
  let w0 := boltzmannWeight (N := N) (L := L_mr) β
  have hm44_m := multiscaleEffectiveRG_martingale_variance_and_correlator_cascade
    (N := N) m (M := M)
  have hm44_r := multiscaleEffectiveRG_martingale_variance_and_correlator_cascade
    (N := N) r (M := M_m)
  have hOm_cont : Continuous O_m := hO_cont.comp hm44_m.1.2.1
  have hw0_cont : Continuous w0 := continuous_boltzmannWeight β
  have hw0_pos : ∀ U : GaugeConfig N L_mr, 0 < w0 U := boltzmannWeight_pos β
  have hw0_gauge : ∀ (Γ : Site4D L_mr → SUN N) (U : GaugeConfig N L_mr),
      w0 (gaugeTransform Γ U) = w0 U := by
    intro Γ U; dsimp only [w0]; unfold boltzmannWeight; rw [wilsonAction_gaugeTransform]
  have hcore_r := hm44_r.2.1 hw0_cont hw0_pos hw0_gauge
  let D_m : GaugeConfig N M_m → ℝ :=
    fun V => (O_m V - O_m (timeShiftConfig (1 : ZMod (M_m 0)) V)) ^ 2
  have hDm_cont : Continuous D_m :=
    (hOm_cont.sub (hOm_cont.comp (continuous_timeShiftConfig _))).pow 2
  have hpull_r :
      coarseUnitStepDirichletEnergy w_r O_m =
        wilsonExpectation N L_mr β
          (fun U =>
            (O_m (pureRGDecimate r U) -
              O_m (pureRGDecimate r
                    (timeShiftConfig (((2 ^ r : ℕ) : ZMod (L_mr 0))) U))) ^ 2) := by
    change weightedExpectation w_r D_m = _
    rw [← (hcore_r.2.2.2.2.1 hDm_cont).1]
    change wilsonExpectation N L_mr β (D_m ∘ pureRGDecimate r) = _
    congr 1
    funext U
    dsimp only [D_m, Function.comp_apply]
    have hts := hm44_r.1.2.2.2.2.2 1 U
    rw [Nat.mul_one] at hts
    rw [hts, Nat.cast_one]
  have hsemi := (multiscaleRG_semigroup_composition_and_subHorizon_uv_convergence
    (N := N)).1 m r (M := M)
  have hreidx :
      wilsonExpectation N L_k β
        (fun U =>
          (O (pureRGDecimate (m + r) U) -
            O (pureRGDecimate (m + r)
                (timeShiftConfig (((2 ^ r : ℕ) : ZMod (L_k 0))) U))) ^ 2) =
      wilsonExpectation N L_mr β
        (fun U =>
          (O_m (pureRGDecimate r U) -
            O_m (pureRGDecimate r
                  (timeShiftConfig (((2 ^ r : ℕ) : ZMod (L_mr 0))) U))) ^ 2) := by
    have hfn :
        (fun U : GaugeConfig N L_k =>
          (O (pureRGDecimate (m + r) U) -
            O (pureRGDecimate (m + r)
                (timeShiftConfig (((2 ^ r : ℕ) : ZMod (L_k 0))) U))) ^ 2) =
        fun U =>
          (fun W : GaugeConfig N L_mr =>
            (O_m (pureRGDecimate r W) -
              O_m (pureRGDecimate r
                    (timeShiftConfig (((2 ^ r : ℕ) : ZMod (L_mr 0))) W))) ^ 2)
          (reindexGaugeConfig (rgScaleLattice_add m r M) U) := by
      funext U
      dsimp only [O_m, Function.comp_apply]
      rw [hsemi.1 U, hsemi.1 (timeShiftConfig (((2 ^ r : ℕ) : ZMod (L_k 0))) U),
        reindexGaugeConfig_timeShiftConfig_m52 (rgScaleLattice_add m r M) (2 ^ r) U]
    rw [hfn]
    dsimp only [L_k, L_mr, M_m]
    exact wilsonExpectation_reindexGaugeConfig_m52 (N := N) (rgScaleLattice_add m r M) β
      (fun W =>
        ((O ∘ pureRGDecimate m) (pureRGDecimate r W) -
          (O ∘ pureRGDecimate m) (pureRGDecimate r
            (timeShiftConfig (((2 ^ r : ℕ) : ZMod (rgScaleLattice r (rgScaleLattice m M) 0))) W))) ^ 2)
  have hid : coarseUnitStepDirichletEnergy w_r O_m =
      wilsonExpectation N L_k β
        (fun U =>
          (O (pureRGDecimate (m + r) U) -
            O (pureRGDecimate (m + r)
                (timeShiftConfig (((2 ^ r : ℕ) : ZMod (L_k 0))) U))) ^ 2) :=
    hpull_r.trans hreidx.symm
  refine ⟨hid, ?_⟩
  rw [hid]
  have hm44_k := multiscaleEffectiveRG_martingale_variance_and_correlator_cascade
    (N := N) (m + r) (M := M)
  have hF_cont : Continuous (O ∘ pureRGDecimate (m + r)) := hO_cont.comp hm44_k.1.2.1
  have htel := wilsonExpectation_multiStep_timeShift_sq_le_m52 β (2 ^ r) hF_cont
  have hpow4 : (((2 ^ r : ℕ) : ℝ) ^ 2) = (4 : ℝ) ^ r := by
    push_cast
    calc ((2 : ℝ) ^ r) ^ 2 = (2 : ℝ) ^ (r * 2) := (pow_mul (2 : ℝ) r 2).symm
      _ = (2 : ℝ) ^ (2 * r) := by rw [Nat.mul_comm]
      _ = ((2 : ℝ) ^ 2) ^ r := pow_mul (2 : ℝ) 2 r
      _ = (4 : ℝ) ^ r := by norm_num
  rw [hpow4] at htel
  exact htel

private theorem sliceZeroMomentumOctahedralClover_zero_eq_sum_m52
    {N : ℕ} {M : Fin 4 → ℕ} [∀ α, NeZero (M α)] (V : GaugeConfig N M) :
    sliceZeroMomentumOctahedralClover (N := N) (L := M) (0 : ZMod (M 0)) V =
      (1 / Real.sqrt ((M 1 * M 2 * M 3 : ℕ) : ℝ)) *
        ∑ z : ZMod (M 1) × ZMod (M 2) × ZMod (M 3),
          zeroSliceOctahedralScalarPlaquette (embedZeroSliceSite z) V := by
  unfold sliceZeroMomentumOctahedralClover sliceOctahedralScalarPlaquette
  simp only [timeShiftConfig_zero]

private theorem sliceZeroMomentumOctahedralClover_zero_props_m52
    {N : ℕ} {M : Fin 4 → ℕ} [∀ α, NeZero (M α)] :
    IsZeroSliceSpatialObservable
      (sliceZeroMomentumOctahedralClover (N := N) (L := M) (0 : ZMod (M 0))) ∧
    (∀ (γ : Site4D M → SUN N) (V : GaugeConfig N M),
      sliceZeroMomentumOctahedralClover (N := N) (L := M) (0 : ZMod (M 0)) (gaugeTransform γ V) =
        sliceZeroMomentumOctahedralClover (N := N) (L := M) (0 : ZMod (M 0)) V) ∧
    Continuous (sliceZeroMomentumOctahedralClover (N := N) (L := M) (0 : ZMod (M 0))) := by
  refine ⟨?_, ?_, ?_⟩
  · intro V₁ V₂ hagree
    rw [sliceZeroMomentumOctahedralClover_zero_eq_sum_m52 V₁,
      sliceZeroMomentumOctahedralClover_zero_eq_sum_m52 V₂]
    apply congrArg ((1 / Real.sqrt ((M 1 * M 2 * M 3 : ℕ) : ℝ)) * ·)
    refine Finset.sum_congr rfl fun z _ => ?_
    exact isZeroSliceSpatialObservable_zeroSliceOctahedralScalarPlaquette
      (embedZeroSliceSite z) V₁ V₂ hagree
  · intro γ V
    rw [sliceZeroMomentumOctahedralClover_zero_eq_sum_m52,
      sliceZeroMomentumOctahedralClover_zero_eq_sum_m52]
    apply congrArg ((1 / Real.sqrt ((M 1 * M 2 * M 3 : ℕ) : ℝ)) * ·)
    refine Finset.sum_congr rfl fun z _ => ?_
    exact zeroSliceOctahedralScalarPlaquette_gaugeTransform (embedZeroSliceSite z) γ V
  · refine (continuous_const.mul
        (continuous_finsetSum Finset.univ fun z _ =>
          continuous_zeroSliceOctahedralScalarPlaquette (N := N) (embedZeroSliceSite z))).congr
      fun V => (sliceZeroMomentumOctahedralClover_zero_eq_sum_m52 V).symm

private theorem pow_four_mul_pow_64_add_eq_m52 (m r : ℕ) :
    ((4 : ℝ) ^ r) * ((64 : ℝ) ^ (m + r)) = ((64 : ℝ) ^ m) * ((256 : ℝ) ^ r) := by
  rw [pow_add (64 : ℝ) m r]
  calc ((4 : ℝ) ^ r) * (((64 : ℝ) ^ m) * ((64 : ℝ) ^ r))
      = ((64 : ℝ) ^ m) * (((4 : ℝ) ^ r) * ((64 : ℝ) ^ r)) := by ring
    _ = ((64 : ℝ) ^ m) * ((4 * 64 : ℝ) ^ r) := by rw [← mul_pow]
    _ = ((64 : ℝ) ^ m) * ((256 : ℝ) ^ r) := by norm_num

private theorem intermediateScale_canonical_dirichlet_le_m52
    {N : ℕ} (hN : 2 ≤ N) (m r : ℕ)
    {M M_half : Fin 4 → ℕ} [∀ α, NeZero (M α)]
    (heven : ∀ α : Fin 4, M α = 2 * M_half α)
    (hM2 : ∀ α : Fin 4, 2 ≤ M_half α)
    {β : ℝ} (hβ1 : 1 ≤ β)
    (hlog : ∀ i : Fin 3, Real.log β ≤ ((rgScaleLattice (m + r) M i.succ : ℕ) : ℝ)) :
    let M_m := rgScaleLattice m M
    let w_r := iteratedPushWeight r (boltzmannWeight (N := N) (L := rgScaleLattice r M_m) β)
    let V3_c : ℝ := ((M 1 * M 2 * M 3 : ℕ) : ℝ)
    let B_mr : ℝ :=
      (4608 * ((64 : ℝ) ^ m) * ((256 : ℝ) ^ r) * Real.exp (stage1CancelRate N / 6)) / β ^ 2
    (∀ y : Site4D M,
      coarseUnitStepDirichletEnergy w_r (zeroSliceSpatialPlaquette y ∘ pureRGDecimate m) ≤ B_mr ∧
      coarseUnitStepDirichletEnergy w_r (zeroSliceCubicScalarPlaquette y ∘ pureRGDecimate m) ≤
        B_mr ∧
      coarseUnitStepDirichletEnergy w_r
        (zeroSliceOctahedralScalarPlaquette y ∘ pureRGDecimate m) ≤ B_mr) ∧
    coarseUnitStepDirichletEnergy w_r
      (sliceZeroMomentumOctahedralClover (N := N) (L := M) (0 : ZMod (M 0)) ∘ pureRGDecimate m) ≤
      V3_c * B_mr := by
  classical
  intro M_m w_r V3_c B_mr
  let L_k := rgScaleLattice (m + r) M
  let B64 : ℝ := (4608 * ((64 : ℝ) ^ (m + r)) * Real.exp (stage1CancelRate N / 6)) / β ^ 2
  have hB_eq : ((4 : ℝ) ^ r) * B64 = B_mr := by
    dsimp only [B64, B_mr]
    have hp := pow_four_mul_pow_64_add_eq_m52 m r
    calc ((4 : ℝ) ^ r) *
            ((4608 * ((64 : ℝ) ^ (m + r)) * Real.exp (stage1CancelRate N / 6)) / β ^ 2)
        = (4608 * (((4 : ℝ) ^ r) * ((64 : ℝ) ^ (m + r))) *
            Real.exp (stage1CancelRate N / 6)) / β ^ 2 := by ring
      _ = (4608 * (((64 : ℝ) ^ m) * ((256 : ℝ) ^ r)) *
            Real.exp (stage1CancelRate N / 6)) / β ^ 2 := by rw [hp]
      _ = (4608 * ((64 : ℝ) ^ m) * ((256 : ℝ) ^ r) *
            Real.exp (stage1CancelRate N / 6)) / β ^ 2 := by ring
  have hm51_smooth :=
    (cylinderWall_loopSmoothness_and_dyadicSubdivision_survival_sandwich (N := N)).2.1.2
      hN (m + r) heven hM2 hβ1 hlog
  have hlocal :
      ∀ y : Site4D M,
        coarseUnitStepDirichletEnergy w_r (zeroSliceSpatialPlaquette y ∘ pureRGDecimate m) ≤
          B_mr ∧
        coarseUnitStepDirichletEnergy w_r (zeroSliceCubicScalarPlaquette y ∘ pureRGDecimate m) ≤
          B_mr ∧
        coarseUnitStepDirichletEnergy w_r
          (zeroSliceOctahedralScalarPlaquette y ∘ pureRGDecimate m) ≤ B_mr := by
    intro y
    rcases hm51_smooth y with ⟨hsp1, hcub1, hoct1⟩
    have ht_sp := (coarseUnitStepDirichletEnergy_pullback_and_telescope_m52 m r β
      (continuous_zeroSliceSpatialPlaquette (N := N) y)).2
    have ht_cub := (coarseUnitStepDirichletEnergy_pullback_and_telescope_m52 m r β
      (continuous_zeroSliceCubicScalarPlaquette (N := N) y)).2
    have ht_oct := (coarseUnitStepDirichletEnergy_pullback_and_telescope_m52 m r β
      (continuous_zeroSliceOctahedralScalarPlaquette (N := N) y)).2
    have h4_nn : (0 : ℝ) ≤ (4 : ℝ) ^ r := by positivity
    refine ⟨?_, ?_, ?_⟩
    · exact ht_sp.trans ((mul_le_mul_of_nonneg_left hsp1 h4_nn).trans_eq hB_eq)
    · exact ht_cub.trans ((mul_le_mul_of_nonneg_left hcub1 h4_nn).trans_eq hB_eq)
    · exact ht_oct.trans ((mul_le_mul_of_nonneg_left hoct1 h4_nn).trans_eq hB_eq)
  refine ⟨hlocal, ?_⟩
  -- Zero-momentum spatial average via Cauchy-Schwarz across `M 1 * M 2 * M 3` coarse sites:
  let O_zm := sliceZeroMomentumOctahedralClover (N := N) (L := M) (0 : ZMod (M 0))
  rcases sliceZeroMomentumOctahedralClover_zero_props_m52 (N := N) (M := M) with
    ⟨_, _, hOzm_cont⟩
  have ht_zm := (coarseUnitStepDirichletEnergy_pullback_and_telescope_m52 m r β hOzm_cont).2
  have hM2_c : ∀ α : Fin 4, 2 ≤ M α := fun α => by have := heven α; have := hM2 α; omega
  have hV3_pos : 0 < V3_c := by
    dsimp only [V3_c]
    exact Nat.cast_pos.mpr (Nat.mul_pos (Nat.mul_pos (by have := hM2_c 1; omega)
      (by have := hM2_c 2; omega)) (by have := hM2_c 3; omega))
  have hV3_ne : V3_c ≠ 0 := ne_of_gt hV3_pos
  have hsq_sqrt : (Real.sqrt V3_c) ^ 2 = V3_c := Real.sq_sqrt (le_of_lt hV3_pos)
  let S3 := ZMod (M 1) × ZMod (M 2) × ZMod (M 3)
  have hcard_S3 : ((Finset.univ : Finset S3).card : ℝ) = V3_c := by
    dsimp only [S3, V3_c]
    simp only [Finset.card_univ, Fintype.card_prod, ZMod.card]
    push_cast; ring
  have hpure_cont :=
    (multiscaleEffectiveRG_martingale_variance_and_correlator_cascade
      (N := N) (m + r) (M := M)).1.2.1
  let d_z : S3 → GaugeConfig N L_k → ℝ := fun z U =>
    (zeroSliceOctahedralScalarPlaquette (N := N) (embedZeroSliceSite z)
        (pureRGDecimate (m + r) U) -
      zeroSliceOctahedralScalarPlaquette (N := N) (embedZeroSliceSite z)
        (pureRGDecimate (m + r) (timeShiftConfig (1 : ZMod (L_k 0)) U))) ^ 2
  have hdz_cont : ∀ z : S3, Continuous (d_z z) := fun z =>
    (((continuous_zeroSliceOctahedralScalarPlaquette (embedZeroSliceSite z)).comp hpure_cont).sub
      (((continuous_zeroSliceOctahedralScalarPlaquette (embedZeroSliceSite z)).comp
        hpure_cont).comp (continuous_timeShiftConfig _))).pow 2
  have hzm_diff_cont :
      Continuous (fun U : GaugeConfig N L_k =>
        (O_zm (pureRGDecimate (m + r) U) -
          O_zm (pureRGDecimate (m + r) (timeShiftConfig (1 : ZMod (L_k 0)) U))) ^ 2) :=
    ((hOzm_cont.comp hpure_cont).sub
      ((hOzm_cont.comp hpure_cont).comp (continuous_timeShiftConfig _))).pow 2
  have hsum_cont : Continuous (fun U : GaugeConfig N L_k => ∑ z ∈ (Finset.univ : Finset S3), d_z z U) :=
    continuous_finsetSum Finset.univ fun z _ => hdz_cont z
  have hpt_zm : ∀ U : GaugeConfig N L_k,
      (O_zm (pureRGDecimate (m + r) U) -
        O_zm (pureRGDecimate (m + r) (timeShiftConfig (1 : ZMod (L_k 0)) U))) ^ 2 ≤
      ∑ z ∈ (Finset.univ : Finset S3), d_z z U := by
    intro U
    dsimp only [O_zm]
    rw [sliceZeroMomentumOctahedralClover_zero_eq_sum_m52,
      sliceZeroMomentumOctahedralClover_zero_eq_sum_m52]
    have hpull_fac :
        ((1 / Real.sqrt V3_c) *
            ∑ z : S3, zeroSliceOctahedralScalarPlaquette (embedZeroSliceSite z)
              (pureRGDecimate (m + r) U) -
          (1 / Real.sqrt V3_c) *
            ∑ z : S3, zeroSliceOctahedralScalarPlaquette (embedZeroSliceSite z)
              (pureRGDecimate (m + r) (timeShiftConfig (1 : ZMod (L_k 0)) U))) ^ 2 =
        (1 / V3_c) *
          (∑ z ∈ (Finset.univ : Finset S3),
            (zeroSliceOctahedralScalarPlaquette (embedZeroSliceSite z)
                (pureRGDecimate (m + r) U) -
              zeroSliceOctahedralScalarPlaquette (embedZeroSliceSite z)
                (pureRGDecimate (m + r) (timeShiftConfig (1 : ZMod (L_k 0)) U)))) ^ 2 := by
      rw [← mul_sub, ← Finset.sum_sub_distrib, mul_pow, one_div, inv_pow, hsq_sqrt, ← one_div]
    rw [hpull_fac]
    have hcs := sq_sum_finset_le_card_mul_sum_sq_m52 (Finset.univ : Finset S3)
      (fun z =>
        zeroSliceOctahedralScalarPlaquette (embedZeroSliceSite z) (pureRGDecimate (m + r) U) -
          zeroSliceOctahedralScalarPlaquette (embedZeroSliceSite z)
            (pureRGDecimate (m + r) (timeShiftConfig (1 : ZMod (L_k 0)) U)))
    rw [hcard_S3] at hcs
    have hm := mul_le_mul_of_nonneg_left hcs (by positivity : 0 ≤ 1 / V3_c)
    have hcancel : (1 / V3_c) * (V3_c * ∑ z ∈ (Finset.univ : Finset S3), d_z z U) =
        ∑ z ∈ (Finset.univ : Finset S3), d_z z U := by
      field_simp [hV3_ne]
    dsimp only [d_z] at hcancel ⊢
    linarith only [hm, hcancel]
  have hexp_zm :
      wilsonExpectation N L_k β
        (fun U =>
          (O_zm (pureRGDecimate (m + r) U) -
            O_zm (pureRGDecimate (m + r) (timeShiftConfig (1 : ZMod (L_k 0)) U))) ^ 2) ≤
      V3_c * B64 := by
    have h1 := wilsonExpectation_mono_cont_m52 β hzm_diff_cont hsum_cont hpt_zm
    rw [wilsonExpectation_sum_finset_m52 β Finset.univ d_z (fun z _ => hdz_cont z)] at h1
    have h2 : ∑ z ∈ (Finset.univ : Finset S3), wilsonExpectation N L_k β (d_z z) ≤
        ∑ _z ∈ (Finset.univ : Finset S3), B64 :=
      Finset.sum_le_sum fun z _ => (hm51_smooth (embedZeroSliceSite z)).2.2
    rw [Finset.sum_const, nsmul_eq_mul, hcard_S3] at h2
    exact h1.trans h2
  have h4_nn : (0 : ℝ) ≤ (4 : ℝ) ^ r := by positivity
  calc coarseUnitStepDirichletEnergy w_r (O_zm ∘ pureRGDecimate m)
      ≤ ((4 : ℝ) ^ r) * (V3_c * B64) :=
          ht_zm.trans (mul_le_mul_of_nonneg_left hexp_zm h4_nn)
    _ = V3_c * (((4 : ℝ) ^ r) * B64) := by ring
    _ = V3_c * B_mr := by rw [hB_eq]

private theorem coarseDirichlet_eq_two_mul_drop1_and_le_four_var_m52
    {N : ℕ} (r : ℕ) {M : Fin 4 → ℕ} [∀ α, NeZero (M α)] {M₀ : ℕ}
    (heven0 : M 0 = 2 * M₀) (hM₀ : 2 ≤ M₀) {β : ℝ} (hβ0 : 0 ≤ β)
    {O : GaugeConfig N M → ℝ}
    (hO_zs : IsZeroSliceSpatialObservable O)
    (hO_gauge : ∀ (γ : Site4D M → SUN N) (V : GaugeConfig N M), O (gaugeTransform γ V) = O V)
    (hO_cont : Continuous O) :
    let w_r := iteratedPushWeight r (boltzmannWeight (N := N) (L := rgScaleLattice r M) β)
    coarseUnitStepDirichletEnergy w_r O =
      2 * (weightedConnectedCorrelator w_r O 0 - weightedConnectedCorrelator w_r O 1) ∧
    coarseUnitStepDirichletEnergy w_r O ≤ 2 * weightedVariance w_r O := by
  intro w_r
  have hdir :=
    (cylinderWall_loopSmoothness_and_dyadicSubdivision_survival_sandwich (N := N)).2.2.1
      r β hO_cont
  have hos :=
    (multiscaleEffectiveRG_zeroSlice_osPositivity_logConvexity_and_perimeter_variance_growth
      (N := N) (M := M)).2.1 r heven0 hM₀ hβ0 hO_zs hO_gauge hO_cont
  have hC0 : weightedConnectedCorrelator w_r O 0 = weightedVariance w_r O := by
    rw [hos.1.2.1, hos.1.2.2 0, Nat.mul_zero]
    unfold sliceConnectedCorrelator wilsonVariance
    simp only [Nat.cast_zero, timeShiftConfig_zero, sq]
  have hC1_nn : 0 ≤ weightedConnectedCorrelator w_r O 1 := hos.2.1 1
  dsimp only [w_r] at hdir hC0 hC1_nn ⊢
  refine ⟨by linarith only [hdir, hC0], by linarith only [hdir, hC1_nn]⟩

private theorem twoSided_coarseDirichlet_sandwich_m52
    {N : ℕ} (hN : 2 ≤ N) (r : ℕ)
    {M M_half : Fin 4 → ℕ} [∀ α, NeZero (M α)]
    (heven : ∀ α : Fin 4, M α = 2 * M_half α)
    (hM2 : ∀ α : Fin 4, 2 ≤ M_half α)
    {β : ℝ} (hβ_thr : constructiveMultiscaleThreshold N r ≤ β)
    (hlog : ∀ i : Fin 3, Real.log β ≤ ((rgScaleLattice r M i.succ : ℕ) : ℝ)) :
    let w_r := iteratedPushWeight r (boltzmannWeight (N := N) (L := rgScaleLattice r M) β)
    let O_zm := sliceZeroMomentumOctahedralClover (N := N) (L := M) (0 : ZMod (M 0))
    let V3_c : ℝ := ((M 1 * M 2 * M 3 : ℕ) : ℝ)
    (∀ {y : Site4D M}, y 0 = 0 →
      (((2 ^ r + (2 ^ r - 1) : ℕ) : ℝ) *
          (((N : ℝ) ^ 2 - 1) / (1152 * (N : ℝ) ^ 2 * β ^ 2)) ≤
        coarseUnitStepDirichletEnergy w_r (zeroSliceSpatialPlaquette (N := N) y) ∧
        coarseUnitStepDirichletEnergy w_r (zeroSliceSpatialPlaquette (N := N) y) ≤
          (144 * ((256 : ℝ) ^ r) * Real.exp (stage1CancelRate N / 6)) / β ^ 2) ∧
      (((2 : ℝ) ^ r) * (((N : ℝ) ^ 2 - 1) / (2592 * (N : ℝ) ^ 2 * β ^ 2)) ≤
        coarseUnitStepDirichletEnergy w_r (zeroSliceCubicScalarPlaquette (N := N) y) ∧
        coarseUnitStepDirichletEnergy w_r (zeroSliceCubicScalarPlaquette (N := N) y) ≤
          (4 * ((256 : ℝ) ^ r) * Real.exp (stage1CancelRate N)) / β ^ 2) ∧
      ((∀ i : Fin 3, 3 ≤ M_half i.succ) →
        ((2 : ℝ) ^ r) * (((N : ℝ) ^ 2 - 1) / (10368 * (N : ℝ) ^ 2 * β ^ 2)) ≤
          coarseUnitStepDirichletEnergy w_r (zeroSliceOctahedralScalarPlaquette (N := N) y) ∧
        coarseUnitStepDirichletEnergy w_r (zeroSliceOctahedralScalarPlaquette (N := N) y) ≤
          (4 * ((256 : ℝ) ^ r) * Real.exp (stage1CancelRate N)) / β ^ 2)) ∧
    (((2 : ℝ) ^ r) * (((N : ℝ) ^ 2 - 1) / (2592 * (N : ℝ) ^ 2 * β ^ 2)) ≤
      coarseUnitStepDirichletEnergy w_r O_zm ∧
      coarseUnitStepDirichletEnergy w_r O_zm ≤
        (4 * V3_c * ((256 : ℝ) ^ r) * Real.exp (stage1CancelRate N)) / β ^ 2) := by
  intro w_r O_zm V3_c
  have hβ_pos : 0 < β := by
    have hwc : constructiveWeakCouplingThreshold N ≤ β := le_trans (le_max_left _ _) hβ_thr
    have h2 : (2 : ℝ) ≤ constructiveWeakCouplingThreshold N := le_max_left _ _
    linarith
  have hβ0 : 0 ≤ β := le_of_lt hβ_pos
  have hM0_sub1 : 1 ≤ M 0 - 1 := by
    have := heven 0; have := hM2 0; omega
  refine ⟨fun {y} hy0 => ?_, ?_⟩
  · -- 1. Single spatial plaquette `P_y`:
    have hm46 :=
      (multiscaleEffectiveRG_zeroSlice_osPositivity_logConvexity_and_perimeter_variance_growth
        (N := N) (M := M)).2.2 hN r heven hM2 hβ_thr hlog hy0
    rcases coarseDirichlet_eq_two_mul_drop1_and_le_four_var_m52 r (heven 0) (hM2 0) hβ0
      (isZeroSliceSpatialObservable_zeroSliceSpatialPlaquette y)
      (zeroSliceSpatialPlaquette_gaugeTransform y)
      (continuous_zeroSliceSpatialPlaquette y) with ⟨heq_sp, hle_sp⟩
    have hdrop_sp := hm46.2.1 (τ := 1) le_rfl hM0_sub1
    have hvar_sp := hm46.2.2.2
    have hsp_lo :
        ((2 ^ r + (2 ^ r - 1) : ℕ) : ℝ) *
            (((N : ℝ) ^ 2 - 1) / (1152 * (N : ℝ) ^ 2 * β ^ 2)) ≤
          coarseUnitStepDirichletEnergy w_r (zeroSliceSpatialPlaquette (N := N) y) := by
      have hm := mul_le_mul_of_nonneg_left hdrop_sp (by norm_num : (0 : ℝ) ≤ 2)
      have halg :
          2 * (((2 ^ r + (2 ^ r - 1) : ℕ) : ℝ) *
              (((N : ℝ) ^ 2 - 1) / (2304 * (N : ℝ) ^ 2 * β ^ 2))) =
            ((2 ^ r + (2 ^ r - 1) : ℕ) : ℝ) *
              (((N : ℝ) ^ 2 - 1) / (1152 * (N : ℝ) ^ 2 * β ^ 2)) := by ring
      dsimp only [w_r] at heq_sp ⊢
      linarith only [heq_sp, hm, halg]
    have hsp_hi :
        coarseUnitStepDirichletEnergy w_r (zeroSliceSpatialPlaquette (N := N) y) ≤
          (144 * ((256 : ℝ) ^ r) * Real.exp (stage1CancelRate N / 6)) / β ^ 2 := by
      have hm := mul_le_mul_of_nonneg_left hvar_sp (by norm_num : (0 : ℝ) ≤ 2)
      have halg :
          2 * ((72 * ((256 : ℝ) ^ r) * Real.exp (stage1CancelRate N / 6)) / β ^ 2) =
            (144 * ((256 : ℝ) ^ r) * Real.exp (stage1CancelRate N / 6)) / β ^ 2 := by ring
      dsimp only [w_r] at hle_sp ⊢
      linarith only [hle_sp, hm, halg]
    -- 2. Cubic scalar plaquette `O_cub`:
    have hm48_cub :=
      (coarseCubicAndOctahedralGlueball_2pow_coercivity_and_allTime_poly_survival hN r).2.1
        heven hM2 hβ_thr hlog hy0
    rcases coarseDirichlet_eq_two_mul_drop1_and_le_four_var_m52 r (heven 0) (hM2 0) hβ0
      (isZeroSliceSpatialObservable_zeroSliceCubicScalarPlaquette y)
      (zeroSliceCubicScalarPlaquette_gaugeTransform y)
      (continuous_zeroSliceCubicScalarPlaquette y) with ⟨heq_cub, hle_cub⟩
    have hdrop_cub := hm48_cub.2.1.2.2.1 (τ := 1) le_rfl hM0_sub1
    have hvar_cub := hm48_cub.2.1.2.2.2.2
    have hcub_lo :
        ((2 : ℝ) ^ r) * (((N : ℝ) ^ 2 - 1) / (2592 * (N : ℝ) ^ 2 * β ^ 2)) ≤
          coarseUnitStepDirichletEnergy w_r (zeroSliceCubicScalarPlaquette (N := N) y) := by
      have hm := mul_le_mul_of_nonneg_left hdrop_cub (by norm_num : (0 : ℝ) ≤ 2)
      have halg :
          2 * (coarseCubicGlueballVarianceConst N r / β ^ 2) =
            ((2 : ℝ) ^ r) * (((N : ℝ) ^ 2 - 1) / (2592 * (N : ℝ) ^ 2 * β ^ 2)) := by
        unfold coarseCubicGlueballVarianceConst; ring
      dsimp only [w_r] at heq_cub ⊢
      linarith only [heq_cub, hm, halg]
    have hcub_hi :
        coarseUnitStepDirichletEnergy w_r (zeroSliceCubicScalarPlaquette (N := N) y) ≤
          (4 * ((256 : ℝ) ^ r) * Real.exp (stage1CancelRate N)) / β ^ 2 := by
      have hm := mul_le_mul_of_nonneg_left hvar_cub (by norm_num : (0 : ℝ) ≤ 2)
      have halg :
          2 * ((2 * ((256 : ℝ) ^ r) * Real.exp (stage1CancelRate N)) / β ^ 2) =
            (4 * ((256 : ℝ) ^ r) * Real.exp (stage1CancelRate N)) / β ^ 2 := by ring
      dsimp only [w_r] at hle_cub ⊢
      linarith only [hle_cub, hm, halg]
    -- 3. Octahedral scalar plaquette `O_oct`:
    refine ⟨⟨hsp_lo, hsp_hi⟩, ⟨hcub_lo, hcub_hi⟩, fun hM3s => ?_⟩
    have hm48_oct :=
      (coarseCubicAndOctahedralGlueball_2pow_coercivity_and_allTime_poly_survival hN r).2.2
        heven (hM2 0) hM3s hβ_thr hlog hy0
    rcases coarseDirichlet_eq_two_mul_drop1_and_le_four_var_m52 r (heven 0) (hM2 0) hβ0
      (isZeroSliceSpatialObservable_zeroSliceOctahedralScalarPlaquette y)
      (zeroSliceOctahedralScalarPlaquette_gaugeTransform y)
      (continuous_zeroSliceOctahedralScalarPlaquette y) with ⟨heq_oct, hle_oct⟩
    have hdrop_oct := hm48_oct.2.1.2.2.1 (τ := 1) le_rfl hM0_sub1
    have hvar_oct := hm48_oct.2.1.2.2.2.2
    have hoct_lo :
        ((2 : ℝ) ^ r) * (((N : ℝ) ^ 2 - 1) / (10368 * (N : ℝ) ^ 2 * β ^ 2)) ≤
          coarseUnitStepDirichletEnergy w_r (zeroSliceOctahedralScalarPlaquette (N := N) y) := by
      have hm := mul_le_mul_of_nonneg_left hdrop_oct (by norm_num : (0 : ℝ) ≤ 2)
      have halg :
          2 * (coarseOctahedralGlueballVarianceConst N r / β ^ 2) =
            ((2 : ℝ) ^ r) * (((N : ℝ) ^ 2 - 1) / (10368 * (N : ℝ) ^ 2 * β ^ 2)) := by
        unfold coarseOctahedralGlueballVarianceConst; ring
      dsimp only [w_r] at heq_oct ⊢
      linarith only [heq_oct, hm, halg]
    have hoct_hi :
        coarseUnitStepDirichletEnergy w_r (zeroSliceOctahedralScalarPlaquette (N := N) y) ≤
          (4 * ((256 : ℝ) ^ r) * Real.exp (stage1CancelRate N)) / β ^ 2 := by
      have hm := mul_le_mul_of_nonneg_left hvar_oct (by norm_num : (0 : ℝ) ≤ 2)
      have halg :
          2 * ((2 * ((256 : ℝ) ^ r) * Real.exp (stage1CancelRate N)) / β ^ 2) =
            (4 * ((256 : ℝ) ^ r) * Real.exp (stage1CancelRate N)) / β ^ 2 := by ring
      dsimp only [w_r] at hle_oct ⊢
      linarith only [hle_oct, hm, halg]
    exact ⟨hoct_lo, hoct_hi⟩
  · -- 4. Zero-momentum `O_zm`:
    have hm47 :=
      (coarseZeroMomentumGlueball_2pow_susceptibility_and_collarCoercivity (N := N)).2.1
        hN r heven hM2 hβ_thr hlog
    rcases sliceZeroMomentumOctahedralClover_zero_props_m52 (N := N) (M := M) with
      ⟨hOzm_zs, hOzm_g, hOzm_c⟩
    rcases coarseDirichlet_eq_two_mul_drop1_and_le_four_var_m52 r (heven 0) (hM2 0) hβ0
      hOzm_zs hOzm_g hOzm_c with ⟨heq_zm, hle_zm⟩
    have hdrop_zm := hm47.2.2.2.1 (τ := 1) le_rfl hM0_sub1
    have hvar_zm := hm47.2.1
    have hzm_lo :
        ((2 : ℝ) ^ r) * (((N : ℝ) ^ 2 - 1) / (2592 * (N : ℝ) ^ 2 * β ^ 2)) ≤
          coarseUnitStepDirichletEnergy w_r O_zm := by
      have hm := mul_le_mul_of_nonneg_left hdrop_zm (by norm_num : (0 : ℝ) ≤ 2)
      have halg :
          2 * (((2 : ℝ) ^ r) * (((N : ℝ) ^ 2 - 1) / (5184 * (N : ℝ) ^ 2 * β ^ 2))) =
            ((2 : ℝ) ^ r) * (((N : ℝ) ^ 2 - 1) / (2592 * (N : ℝ) ^ 2 * β ^ 2)) := by ring
      dsimp only [w_r, O_zm] at heq_zm hm ⊢
      linarith only [heq_zm, hm, halg]
    have hzm_hi :
        coarseUnitStepDirichletEnergy w_r O_zm ≤
          (4 * V3_c * ((256 : ℝ) ^ r) * Real.exp (stage1CancelRate N)) / β ^ 2 := by
      have hm := mul_le_mul_of_nonneg_left hvar_zm (by norm_num : (0 : ℝ) ≤ 2)
      have halg :
          2 * ((2 * V3_c * ((256 : ℝ) ^ r) * Real.exp (stage1CancelRate N)) / β ^ 2) =
            (4 * V3_c * ((256 : ℝ) ^ r) * Real.exp (stage1CancelRate N)) / β ^ 2 := by ring
      dsimp only [w_r, O_zm, V3_c] at hle_zm hm ⊢
      linarith only [hle_zm, hm, halg]
    exact ⟨hzm_lo, hzm_hi⟩

private theorem subHorizon_coarseDirichlet_colorFree_and_floor_m52
    {N : ℕ} (hN : 2 ≤ N) :
    let K_uv : ℝ := 12 * Real.exp (stage1CancelRate N / 6)
    let c_oct_dir : ℝ :=
      ((N : ℝ) ^ 2 - 1) / (20736 * (N : ℝ) ^ 2 * K_uv ^ ((1 : ℝ) / 8))
    let c_zm_dir : ℝ :=
      ((N : ℝ) ^ 2 - 1) / (1296 * (N : ℝ) ^ 2 * K_uv ^ ((1 : ℝ) / 8))
    0 < c_oct_dir ∧
    0 < c_zm_dir ∧
    (∀ (m : ℕ) {M M_half : Fin 4 → ℕ} [∀ α, NeZero (M α)],
      (∀ α : Fin 4, M α = 2 * M_half α) →
      (∀ α : Fin 4, 2 ≤ M_half α) →
      ∀ {β : ℝ}, K_uv ≤ β →
      (∀ i : Fin 3,
        Real.log β ≤
          ((rgScaleLattice (m + halfUVPerturbativeRGScale N β) M i.succ : ℕ) : ℝ)) →
        let r_half : ℕ := halfUVPerturbativeRGScale N β
        let M_m := rgScaleLattice m M
        let w_rh :=
          iteratedPushWeight r_half (boltzmannWeight (N := N) (L := rgScaleLattice r_half M_m) β)
        let V3_c : ℝ := ((M 1 * M 2 * M 3 : ℕ) : ℝ)
        (∀ y : Site4D M,
          coarseUnitStepDirichletEnergy w_rh
            (zeroSliceSpatialPlaquette y ∘ pureRGDecimate m) ≤
              (384 * ((64 : ℝ) ^ m)) / β ∧
          coarseUnitStepDirichletEnergy w_rh
            (zeroSliceCubicScalarPlaquette y ∘ pureRGDecimate m) ≤
              (384 * ((64 : ℝ) ^ m)) / β ∧
          coarseUnitStepDirichletEnergy w_rh
            (zeroSliceOctahedralScalarPlaquette y ∘ pureRGDecimate m) ≤
              (384 * ((64 : ℝ) ^ m)) / β) ∧
        coarseUnitStepDirichletEnergy w_rh
          (sliceZeroMomentumOctahedralClover (N := N) (L := M) (0 : ZMod (M 0)) ∘
            pureRGDecimate m) ≤
          (384 * V3_c * ((64 : ℝ) ^ m)) / β) ∧
    (∀ {β : ℝ},
      max (constructiveWeakCouplingThreshold N) (256 * K_uv) ≤ β →
      let r_half : ℕ := halfUVPerturbativeRGScale N β
      1 ≤ r_half ∧
      ∀ {M M_half : Fin 4 → ℕ} [∀ α, NeZero (M α)],
        (∀ α : Fin 4, M α = 2 * M_half α) →
        2 ≤ M_half 0 →
        (∀ i : Fin 3, 3 ≤ M_half i.succ) →
        (∀ i : Fin 3, Real.log β ≤ ((rgScaleLattice r_half M i.succ : ℕ) : ℝ)) →
        let wk :=
          iteratedPushWeight r_half (boltzmannWeight (N := N) (L := rgScaleLattice r_half M) β)
        let O_zm := sliceZeroMomentumOctahedralClover (N := N) (L := M) (0 : ZMod (M 0))
        (∀ {y : Site4D M}, y 0 = 0 →
          c_oct_dir * β ^ (-(15 : ℝ) / 8) ≤
            coarseUnitStepDirichletEnergy wk (zeroSliceOctahedralScalarPlaquette (N := N) y) ∧
          coarseUnitStepDirichletEnergy wk (zeroSliceOctahedralScalarPlaquette (N := N) y) ≤
            384 / β) ∧
        c_zm_dir * β ^ (-(15 : ℝ) / 8) ≤ coarseUnitStepDirichletEnergy wk O_zm ∧
        coarseUnitStepDirichletEnergy wk O_zm ≤
          (384 * ((M 1 * M 2 * M 3 : ℕ) : ℝ)) / β) := by
  intro K_uv c_oct_dir c_zm_dir
  have hNr2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hN21_pos : (0 : ℝ) < (N : ℝ) ^ 2 - 1 := by linarith [sq_le_sq' (by linarith) hNr2]
  have hNr_pos : (0 : ℝ) < (N : ℝ) := by linarith
  have hexp_pos : 0 < Real.exp (stage1CancelRate N / 6) := Real.exp_pos _
  have hK_ge12 : (12 : ℝ) ≤ K_uv := by
    dsimp only [K_uv]
    have hc1_pos : 0 < stage1CancelRate N := stage1CancelRate_pos hN
    have h1 : (1 : ℝ) ≤ Real.exp (stage1CancelRate N / 6) :=
      Real.one_le_exp (by linarith)
    linarith
  have hK_pos : 0 < K_uv := by linarith
  have hK8_pos : 0 < K_uv ^ ((1 : ℝ) / 8) := Real.rpow_pos_of_pos hK_pos _
  have hcoct_pos : 0 < c_oct_dir := div_pos hN21_pos (by positivity)
  have hczm_pos : 0 < c_zm_dir := div_pos hN21_pos (by positivity)
  have hcf_bound :
      ∀ (m : ℕ) {β : ℝ}, K_uv ≤ β →
        (4608 * ((64 : ℝ) ^ m) * ((256 : ℝ) ^ (halfUVPerturbativeRGScale N β)) *
            Real.exp (stage1CancelRate N / 6)) / β ^ 2 ≤
          (384 * ((64 : ℝ) ^ m)) / β := by
    intro m β hβK
    have hβ_pos : 0 < β := lt_of_lt_of_le hK_pos hβK
    rcases (multiscaleRG_semigroup_composition_and_subHorizon_uv_convergence
      (N := N)).2.1.1 hβK with ⟨_, h256_le, _, _⟩
    have h256_cast :
        ((256 : ℝ) ^ (halfUVPerturbativeRGScale N β)) =
          ((256 ^ (halfUVPerturbativeRGScale N β) : ℕ) : ℝ) := by
      push_cast; rfl
    rw [h256_cast]
    have hnum :
        4608 * ((64 : ℝ) ^ m) *
            ((256 ^ (halfUVPerturbativeRGScale N β) : ℕ) : ℝ) *
            Real.exp (stage1CancelRate N / 6) ≤
          384 * ((64 : ℝ) ^ m) * β := by
      calc 4608 * ((64 : ℝ) ^ m) *
              ((256 ^ (halfUVPerturbativeRGScale N β) : ℕ) : ℝ) *
              Real.exp (stage1CancelRate N / 6)
          ≤ 4608 * ((64 : ℝ) ^ m) * (β / K_uv) * Real.exp (stage1CancelRate N / 6) := by
              have hm := mul_le_mul_of_nonneg_left h256_le (by positivity : (0 : ℝ) ≤ 4608 * (64 : ℝ) ^ m)
              exact mul_le_mul_of_nonneg_right hm (le_of_lt hexp_pos)
        _ = 384 * ((64 : ℝ) ^ m) * β := by
              dsimp only [K_uv]
              field_simp [ne_of_gt hexp_pos]
              ring
    calc (4608 * ((64 : ℝ) ^ m) *
            ((256 ^ (halfUVPerturbativeRGScale N β) : ℕ) : ℝ) *
            Real.exp (stage1CancelRate N / 6)) / β ^ 2
        ≤ (384 * ((64 : ℝ) ^ m) * β) / β ^ 2 :=
            div_le_div_of_nonneg_right hnum (sq_nonneg β)
      _ = (384 * ((64 : ℝ) ^ m)) / β := by
            field_simp [ne_of_gt hβ_pos]
  refine ⟨hcoct_pos, hczm_pos, ?_, ?_⟩
  · intro m M M_half _ heven hM2 β hβK hlog r_half M_m w_rh V3_c
    have hβ1 : 1 ≤ β := by linarith
    rcases intermediateScale_canonical_dirichlet_le_m52 hN m r_half heven hM2 hβ1 hlog with
      ⟨hloc, hzm⟩
    have hcf := hcf_bound m hβK
    have hV3_nn : 0 ≤ V3_c := Nat.cast_nonneg _
    refine ⟨fun y => ?_, ?_⟩
    · rcases hloc y with ⟨h1, h2, h3⟩
      exact ⟨h1.trans hcf, h2.trans hcf, h3.trans hcf⟩
    · calc coarseUnitStepDirichletEnergy w_rh
              (sliceZeroMomentumOctahedralClover (N := N) (L := M) (0 : ZMod (M 0)) ∘
                pureRGDecimate m)
          ≤ V3_c * ((384 * ((64 : ℝ) ^ m)) / β) :=
              hzm.trans (mul_le_mul_of_nonneg_left hcf hV3_nn)
        _ = (384 * V3_c * ((64 : ℝ) ^ m)) / β := by ring
  · intro β hβ_max r_half
    have hβ_wc : constructiveWeakCouplingThreshold N ≤ β := le_trans (le_max_left _ _) hβ_max
    have hβ_256K : 256 * K_uv ≤ β := le_trans (le_max_right _ _) hβ_max
    have hβK : K_uv ≤ β := by linarith
    have hβ_pos : 0 < β := lt_of_lt_of_le hK_pos hβK
    have hβ0 : 0 ≤ β := le_of_lt hβ_pos
    rcases (multiscaleRG_semigroup_composition_and_subHorizon_uv_convergence (N := N)).2.2 hN with
      ⟨_, _, hsub_fn⟩
    rcases hsub_fn hβ_max with ⟨hr_ge1, hsub_body⟩
    refine ⟨hr_ge1, fun {M M_half} _ heven hM0 hMs hlog => ?_⟩
    intro wk O_zm
    have hM2 : ∀ α : Fin 4, 2 ≤ M_half α := by
      intro α; fin_cases α
      · exact hM0
      · exact le_trans (by decide : 2 ≤ 3) (hMs 0)
      · exact le_trans (by decide : 2 ≤ 3) (hMs 1)
      · exact le_trans (by decide : 2 ≤ 3) (hMs 2)
    have hlog0 :
        ∀ i : Fin 3, Real.log β ≤ ((rgScaleLattice (0 + r_half) M i.succ : ℕ) : ℝ) := by
      simpa only [Nat.zero_add] using hlog
    have hβ1 : 1 ≤ β := by linarith
    rcases intermediateScale_canonical_dirichlet_le_m52 hN 0 r_half heven hM2 hβ1 hlog0 with
      ⟨hloc0, hzm0⟩
    have hcf0 :
        (4608 * ((64 : ℝ) ^ 0) * ((256 : ℝ) ^ r_half) * Real.exp (stage1CancelRate N / 6)) /
            β ^ 2 ≤
          384 / β := by
      have h0 := hcf_bound 0 hβK
      have hrhs : (384 * ((64 : ℝ) ^ 0)) / β = 384 / β := by norm_num
      rw [hrhs] at h0
      exact h0
    have hM0_sub1 : 1 ≤ M 0 - 1 := by have := heven 0; omega
    have hsub_inst := hsub_body heven hM0 hMs hlog
    refine ⟨fun {y} hy0 => ?_, ?_, ?_⟩
    · rcases coarseDirichlet_eq_two_mul_drop1_and_le_four_var_m52 r_half (heven 0) hM0 hβ0
        (isZeroSliceSpatialObservable_zeroSliceOctahedralScalarPlaquette y)
        (zeroSliceOctahedralScalarPlaquette_gaugeTransform y)
        (continuous_zeroSliceOctahedralScalarPlaquette y) with ⟨heq_oct, _⟩
      have hdrop1 := (hsub_inst.2.1 hy0).2.2 (τ := 1) le_rfl hM0_sub1
      have hm := mul_le_mul_of_nonneg_left hdrop1 (by norm_num : (0 : ℝ) ≤ 2)
      have halg :
          2 * ((((N : ℝ) ^ 2 - 1) / (41472 * (N : ℝ) ^ 2 * K_uv ^ ((1 : ℝ) / 8))) *
              β ^ (-(15 : ℝ) / 8)) =
            c_oct_dir * β ^ (-(15 : ℝ) / 8) := by
        dsimp only [c_oct_dir]; ring
      have hhi :
          coarseUnitStepDirichletEnergy wk (zeroSliceOctahedralScalarPlaquette (N := N) y) ≤
            384 / β := by
        have h3 := (hloc0 y).2.2
        change coarseUnitStepDirichletEnergy wk
            (zeroSliceOctahedralScalarPlaquette (N := N) y) ≤ _ at h3
        exact h3.trans hcf0
      dsimp only [wk] at heq_oct ⊢
      exact ⟨by linarith only [heq_oct, hm, halg], hhi⟩
    · -- `c_zm_dir * β^{-15/8} ≤ coarseUnitStepDirichletEnergy wk O_zm`:
      rcases (multiscaleRG_semigroup_composition_and_subHorizon_uv_convergence
        (N := N)).2.1.1 hβK with ⟨_, _, h2rh_gt, hthresh_all⟩
      have hthresh_rh : constructiveMultiscaleThreshold N r_half ≤ β :=
        hthresh_all hβ_wc r_half le_rfl
      have hm47 :=
        (coarseZeroMomentumGlueball_2pow_susceptibility_and_collarCoercivity (N := N)).2.1
          hN r_half heven hM2 hthresh_rh hlog
      have hdrop_zm1 := (hm47.2.2.2.2.2.2.2 hr_ge1).2.1 (τ := 1) le_rfl hM0_sub1
      rcases sliceZeroMomentumOctahedralClover_zero_props_m52 (N := N) (M := M) with
        ⟨hOzm_zs, hOzm_g, hOzm_c⟩
      rcases coarseDirichlet_eq_two_mul_drop1_and_le_four_var_m52 r_half (heven 0) hM0 hβ0
        hOzm_zs hOzm_g hOzm_c with ⟨heq_zm, _⟩
      have hpow_158 : β ^ ((1 : ℝ) / 8) / β ^ 2 = β ^ (-(15 : ℝ) / 8) := by
        have hsq : β ^ 2 = β ^ ((2 : ℝ)) := (Real.rpow_ofNat β 2).symm
        rw [hsq, ← Real.rpow_sub hβ_pos]
        norm_num
      have h2r_cast : ((2 : ℝ) ^ r_half) = ((2 ^ r_half : ℕ) : ℝ) := by push_cast; rfl
      have hlo_zm :
          c_zm_dir * β ^ (-(15 : ℝ) / 8) ≤
            2 * (((2 : ℝ) ^ r_half) * (((N : ℝ) ^ 2 - 1) / (1296 * (N : ℝ) ^ 2 * β ^ 2))) := by
        rw [h2r_cast]
        have hfac_nn : 0 ≤ ((N : ℝ) ^ 2 - 1) / (648 * (N : ℝ) ^ 2 * β ^ 2) :=
          div_nonneg (le_of_lt hN21_pos) (by positivity)
        calc c_zm_dir * β ^ (-(15 : ℝ) / 8)
            = c_zm_dir * (β ^ ((1 : ℝ) / 8) / β ^ 2) := by rw [hpow_158]
          _ = ((1 / (2 * K_uv ^ ((1 : ℝ) / 8))) * β ^ ((1 : ℝ) / 8)) *
                (((N : ℝ) ^ 2 - 1) / (648 * (N : ℝ) ^ 2 * β ^ 2)) := by
                dsimp only [c_zm_dir]
                field_simp [ne_of_gt hNr_pos, ne_of_gt hK8_pos, ne_of_gt hβ_pos]
                ring
          _ ≤ ((2 ^ r_half : ℕ) : ℝ) *
                (((N : ℝ) ^ 2 - 1) / (648 * (N : ℝ) ^ 2 * β ^ 2)) :=
                mul_le_mul_of_nonneg_right (le_of_lt h2rh_gt) hfac_nn
          _ = 2 * (((2 ^ r_half : ℕ) : ℝ) *
                (((N : ℝ) ^ 2 - 1) / (1296 * (N : ℝ) ^ 2 * β ^ 2))) := by ring
      have hm2 := mul_le_mul_of_nonneg_left hdrop_zm1 (by norm_num : (0 : ℝ) ≤ 2)
      dsimp only [wk, O_zm] at heq_zm hdrop_zm1 hm2 ⊢
      linarith only [hlo_zm, hm2, heq_zm]
    · -- `coarseUnitStepDirichletEnergy wk O_zm ≤ (384 * V3_c) / β`:
      change coarseUnitStepDirichletEnergy wk O_zm ≤ _ at hzm0
      have hV3_nn : (0 : ℝ) ≤ ((M 1 * M 2 * M 3 : ℕ) : ℝ) := Nat.cast_nonneg _
      calc coarseUnitStepDirichletEnergy wk O_zm
          ≤ ((M 1 * M 2 * M 3 : ℕ) : ℝ) * (384 / β) :=
              hzm0.trans (mul_le_mul_of_nonneg_left hcf0 hV3_nn)
        _ = (384 * ((M 1 * M 2 * M 3 : ℕ) : ℝ)) / β := by ring

/-- **Section 1 Public Theorem — Multi-Step `L²(μ_β)` Temporal Telescoping, Constructive
`4^m`-Sharpened Intermediate-Scale Coarse Dirichlet Smoothness (`64^m · 256^r / β²`), Unconditional
Two-Sided `Ω_N(2^r / β²)` Sandwich, and Color-Free `384 / β → 0` Sub-Horizon Evaluation**:
1. **Multi-Step `L²(μ_β)` Temporal Telescoping & `(m, r)`-Scale Fine-Shift Pullback**:
   - For every 4D periodic torus `L`, `β : ℝ`, `T : ℕ`, and continuous `F : GaugeConfig N L → ℝ`,
     `𝔼_β[(F(U) - F(timeShiftConfig T U))²] ≤ T² · 𝔼_β[(F(U) - F(timeShiftConfig 1 U))²]`;
   - Across any dyadic RG scale split `(m, r : ℕ)` on `M` and continuous `O : GaugeConfig N M → ℝ`,
     `coarseUnitStepDirichletEnergy w_r (O ∘ pureRGDecimate m)` equals the `2^r`-step fine-shift
     `L²(μ_β)` energy of `O ∘ pureRGDecimate (m + r)` on `rgScaleLattice (m + r) M` and is bounded
     above by `4^r` times its `1`-step fine-shift `L²(μ_β)` energy.
2. **Constructive `4^m`-Sharpened (`64^m · 256^r` vs. Naive `256^{m+r}`) Intermediate-Scale Coarse
   Dirichlet Ceiling & Unconditional Two-Sided `Ω_N(2^r / β²)` Sandwich**:
   - For `2 ≤ N`, `(m, r : ℕ)`, even coarse torus `M α = 2 M_half α` (`2 ≤ M_half α`), `1 ≤ β`, and
     `ln β ≤ rgScaleLattice (m + r) M i.succ`,
     `coarseUnitStepDirichletEnergy w_r (O ∘ pureRGDecimate m) ≤ (4608 · 64^m · 256^r · exp(c₁(N)/6)) / β²`
     for `O ∈ {zeroSliceSpatialPlaquette y, zeroSliceCubicScalarPlaquette y, zeroSliceOctahedralScalarPlaquette y}`
     and `≤ V_{3,c} · (4608 · 64^m · 256^r · exp(c₁(N)/6)) / β²` for `sliceZeroMomentumOctahedralClover 0`;
   - At `m = 0` and `β ≥ constructiveMultiscaleThreshold N r`, all four canonical `0^{++}`
     observables satisfy unconditional two-sided
     `Ω_N(2^r / β²) ≤ coarseUnitStepDirichletEnergy w_r O ≤ O_N(256^r / β²)` bounds.
3. **Color-Free (`N`-Independent) `384 / β → 0` (`(384 · 64^m) / β`) Sub-Horizon Dirichlet Ceiling +
   Simultaneous `Ω_N(β^{-15/8})` Floor at `halfUVPerturbativeRGScale N β`**:
   Evaluating at `r_half = halfUVPerturbativeRGScale N β` cancels `exp(c₁(N) / 6)` identically to
   give `(384 · 64^m) / β` (`384 / β` at `m = 0`) alongside simultaneous `Ω_N(β^{-15/8})` lower
   bounds on `coarseUnitStepDirichletEnergy w_{r_half} O` for `O_oct` and `O_zm`. -/
theorem constructiveIntermediateScale_dirichletSmoothness_and_subHorizon_sandwich
    {N : ℕ} :
    ((∀ {L : Fin 4 → ℕ} [∀ α, NeZero (L α)] (β : ℝ) (T : ℕ)
        {F : GaugeConfig N L → ℝ}, Continuous F →
        wilsonExpectation N L β
          (fun U => (F U - F (timeShiftConfig ((T : ℕ) : ZMod (L 0)) U)) ^ 2) ≤
        ((T : ℝ) ^ 2) *
          wilsonExpectation N L β
            (fun U => (F U - F (timeShiftConfig (1 : ZMod (L 0)) U)) ^ 2)) ∧
      (∀ (m r : ℕ) {M : Fin 4 → ℕ} [∀ α, NeZero (M α)] (β : ℝ)
        {O : GaugeConfig N M → ℝ}, Continuous O →
        let M_m := rgScaleLattice m M
        let w_r := iteratedPushWeight r (boltzmannWeight (N := N) (L := rgScaleLattice r M_m) β)
        let O_m : GaugeConfig N M_m → ℝ := O ∘ pureRGDecimate m
        let L_k := rgScaleLattice (m + r) M
        coarseUnitStepDirichletEnergy w_r O_m =
          wilsonExpectation N L_k β
            (fun U =>
              (O (pureRGDecimate (m + r) U) -
                O (pureRGDecimate (m + r)
                    (timeShiftConfig (((2 ^ r : ℕ) : ZMod (L_k 0))) U))) ^ 2) ∧
        coarseUnitStepDirichletEnergy w_r O_m ≤
          ((4 : ℝ) ^ r) *
            wilsonExpectation N L_k β
              (fun U =>
                (O (pureRGDecimate (m + r) U) -
                  O (pureRGDecimate (m + r)
                      (timeShiftConfig (1 : ZMod (L_k 0)) U))) ^ 2))) ∧
    ((2 ≤ N →
        ∀ (m r : ℕ) {M M_half : Fin 4 → ℕ} [∀ α, NeZero (M α)],
          (∀ α : Fin 4, M α = 2 * M_half α) →
          (∀ α : Fin 4, 2 ≤ M_half α) →
          ∀ {β : ℝ}, 1 ≤ β →
          (∀ i : Fin 3, Real.log β ≤ ((rgScaleLattice (m + r) M i.succ : ℕ) : ℝ)) →
            let M_m := rgScaleLattice m M
            let w_r :=
              iteratedPushWeight r (boltzmannWeight (N := N) (L := rgScaleLattice r M_m) β)
            let V3_c : ℝ := ((M 1 * M 2 * M 3 : ℕ) : ℝ)
            let B_mr : ℝ :=
              (4608 * ((64 : ℝ) ^ m) * ((256 : ℝ) ^ r) *
                Real.exp (stage1CancelRate N / 6)) / β ^ 2
            (∀ y : Site4D M,
              coarseUnitStepDirichletEnergy w_r
                (zeroSliceSpatialPlaquette y ∘ pureRGDecimate m) ≤ B_mr ∧
              coarseUnitStepDirichletEnergy w_r
                (zeroSliceCubicScalarPlaquette y ∘ pureRGDecimate m) ≤ B_mr ∧
              coarseUnitStepDirichletEnergy w_r
                (zeroSliceOctahedralScalarPlaquette y ∘ pureRGDecimate m) ≤ B_mr) ∧
            coarseUnitStepDirichletEnergy w_r
              (sliceZeroMomentumOctahedralClover (N := N) (L := M) (0 : ZMod (M 0)) ∘
                pureRGDecimate m) ≤
              V3_c * B_mr) ∧
      (2 ≤ N →
        ∀ (r : ℕ) {M M_half : Fin 4 → ℕ} [∀ α, NeZero (M α)],
          (∀ α : Fin 4, M α = 2 * M_half α) →
          (∀ α : Fin 4, 2 ≤ M_half α) →
          ∀ {β : ℝ}, constructiveMultiscaleThreshold N r ≤ β →
          (∀ i : Fin 3, Real.log β ≤ ((rgScaleLattice r M i.succ : ℕ) : ℝ)) →
            let w_r :=
              iteratedPushWeight r (boltzmannWeight (N := N) (L := rgScaleLattice r M) β)
            let O_zm := sliceZeroMomentumOctahedralClover (N := N) (L := M) (0 : ZMod (M 0))
            let V3_c : ℝ := ((M 1 * M 2 * M 3 : ℕ) : ℝ)
            (∀ {y : Site4D M}, y 0 = 0 →
              (((2 ^ r + (2 ^ r - 1) : ℕ) : ℝ) *
                  (((N : ℝ) ^ 2 - 1) / (1152 * (N : ℝ) ^ 2 * β ^ 2)) ≤
                coarseUnitStepDirichletEnergy w_r (zeroSliceSpatialPlaquette (N := N) y) ∧
                coarseUnitStepDirichletEnergy w_r (zeroSliceSpatialPlaquette (N := N) y) ≤
                  (144 * ((256 : ℝ) ^ r) * Real.exp (stage1CancelRate N / 6)) / β ^ 2) ∧
              (((2 : ℝ) ^ r) * (((N : ℝ) ^ 2 - 1) / (2592 * (N : ℝ) ^ 2 * β ^ 2)) ≤
                coarseUnitStepDirichletEnergy w_r (zeroSliceCubicScalarPlaquette (N := N) y) ∧
                coarseUnitStepDirichletEnergy w_r (zeroSliceCubicScalarPlaquette (N := N) y) ≤
                  (4 * ((256 : ℝ) ^ r) * Real.exp (stage1CancelRate N)) / β ^ 2) ∧
              ((∀ i : Fin 3, 3 ≤ M_half i.succ) →
                ((2 : ℝ) ^ r) * (((N : ℝ) ^ 2 - 1) / (10368 * (N : ℝ) ^ 2 * β ^ 2)) ≤
                  coarseUnitStepDirichletEnergy w_r
                    (zeroSliceOctahedralScalarPlaquette (N := N) y) ∧
                coarseUnitStepDirichletEnergy w_r
                    (zeroSliceOctahedralScalarPlaquette (N := N) y) ≤
                  (4 * ((256 : ℝ) ^ r) * Real.exp (stage1CancelRate N)) / β ^ 2)) ∧
            (((2 : ℝ) ^ r) * (((N : ℝ) ^ 2 - 1) / (2592 * (N : ℝ) ^ 2 * β ^ 2)) ≤
              coarseUnitStepDirichletEnergy w_r O_zm ∧
              coarseUnitStepDirichletEnergy w_r O_zm ≤
                (4 * V3_c * ((256 : ℝ) ^ r) * Real.exp (stage1CancelRate N)) / β ^ 2))) ∧
    (2 ≤ N →
      let K_uv : ℝ := 12 * Real.exp (stage1CancelRate N / 6)
      let c_oct_dir : ℝ :=
        ((N : ℝ) ^ 2 - 1) / (20736 * (N : ℝ) ^ 2 * K_uv ^ ((1 : ℝ) / 8))
      let c_zm_dir : ℝ :=
        ((N : ℝ) ^ 2 - 1) / (1296 * (N : ℝ) ^ 2 * K_uv ^ ((1 : ℝ) / 8))
      0 < c_oct_dir ∧
      0 < c_zm_dir ∧
      (∀ (m : ℕ) {M M_half : Fin 4 → ℕ} [∀ α, NeZero (M α)],
        (∀ α : Fin 4, M α = 2 * M_half α) →
        (∀ α : Fin 4, 2 ≤ M_half α) →
        ∀ {β : ℝ}, K_uv ≤ β →
        (∀ i : Fin 3,
          Real.log β ≤
            ((rgScaleLattice (m + halfUVPerturbativeRGScale N β) M i.succ : ℕ) : ℝ)) →
          let r_half : ℕ := halfUVPerturbativeRGScale N β
          let M_m := rgScaleLattice m M
          let w_rh :=
            iteratedPushWeight r_half
              (boltzmannWeight (N := N) (L := rgScaleLattice r_half M_m) β)
          let V3_c : ℝ := ((M 1 * M 2 * M 3 : ℕ) : ℝ)
          (∀ y : Site4D M,
            coarseUnitStepDirichletEnergy w_rh
              (zeroSliceSpatialPlaquette y ∘ pureRGDecimate m) ≤
                (384 * ((64 : ℝ) ^ m)) / β ∧
            coarseUnitStepDirichletEnergy w_rh
              (zeroSliceCubicScalarPlaquette y ∘ pureRGDecimate m) ≤
                (384 * ((64 : ℝ) ^ m)) / β ∧
            coarseUnitStepDirichletEnergy w_rh
              (zeroSliceOctahedralScalarPlaquette y ∘ pureRGDecimate m) ≤
                (384 * ((64 : ℝ) ^ m)) / β) ∧
          coarseUnitStepDirichletEnergy w_rh
            (sliceZeroMomentumOctahedralClover (N := N) (L := M) (0 : ZMod (M 0)) ∘
              pureRGDecimate m) ≤
            (384 * V3_c * ((64 : ℝ) ^ m)) / β) ∧
      (∀ {β : ℝ},
        max (constructiveWeakCouplingThreshold N) (256 * K_uv) ≤ β →
        let r_half : ℕ := halfUVPerturbativeRGScale N β
        1 ≤ r_half ∧
        ∀ {M M_half : Fin 4 → ℕ} [∀ α, NeZero (M α)],
          (∀ α : Fin 4, M α = 2 * M_half α) →
          2 ≤ M_half 0 →
          (∀ i : Fin 3, 3 ≤ M_half i.succ) →
          (∀ i : Fin 3, Real.log β ≤ ((rgScaleLattice r_half M i.succ : ℕ) : ℝ)) →
          let wk :=
            iteratedPushWeight r_half (boltzmannWeight (N := N) (L := rgScaleLattice r_half M) β)
          let O_zm := sliceZeroMomentumOctahedralClover (N := N) (L := M) (0 : ZMod (M 0))
          (∀ {y : Site4D M}, y 0 = 0 →
            c_oct_dir * β ^ (-(15 : ℝ) / 8) ≤
              coarseUnitStepDirichletEnergy wk (zeroSliceOctahedralScalarPlaquette (N := N) y) ∧
            coarseUnitStepDirichletEnergy wk (zeroSliceOctahedralScalarPlaquette (N := N) y) ≤
              384 / β) ∧
          c_zm_dir * β ^ (-(15 : ℝ) / 8) ≤ coarseUnitStepDirichletEnergy wk O_zm ∧
          coarseUnitStepDirichletEnergy wk O_zm ≤
            (384 * ((M 1 * M 2 * M 3 : ℕ) : ℝ)) / β)) :=
  ⟨⟨fun {_L} _ β T {_F} hF => wilsonExpectation_multiStep_timeShift_sq_le_m52 β T hF,
    fun m r {_M} _ β {_O} hO => coarseUnitStepDirichletEnergy_pullback_and_telescope_m52 m r β hO⟩,
   ⟨fun hN m r {_M _Mh} _ hev hM2 {_β} hβ1 hlog =>
      intermediateScale_canonical_dirichlet_le_m52 hN m r hev hM2 hβ1 hlog,
    fun hN r {_M _Mh} _ hev hM2 {_β} hβ hlog =>
      twoSided_coarseDirichlet_sandwich_m52 hN r hev hM2 hβ hlog⟩,
   fun hN => subHorizon_coarseDirichlet_colorFree_and_floor_m52 hN⟩

/-! ## Section 2: Exact `w_0` Boundary-Covariance Equivalence, Zero-Loss Intermediate-Scale
Fine-Collar Amplification (`2^r → 2^k`, `1 ≤ r ≤ k`), and Unconditional `β`-Independent
(`β^{-2}`-Cancelled) `blockFoldedTransfer` Conditional-Variance Ratio Coercivity Across All Collar
Thicknesses `ℓ ≥ 1` -/

private theorem hasCoarseSpatialBoundaryCovarianceDecay_boltzmannWeight_iff_m52
    {N : ℕ} {L : Fin 4 → ℕ} [∀ α, NeZero (L α)]
    (M₀ s₁ s₂ : ℕ) (β q : ℝ) :
    HasCoarseSpatialBoundaryCovarianceDecay N L M₀ s₁ s₂
        (boltzmannWeight (N := N) (L := L) β) q ↔
      HasSpatialBoundarySliceCovarianceDecay N L M₀ s₁ s₂ β q :=
  Iff.rfl

private theorem wilsonVariance_nonneg_m52
    {N : ℕ} {L : Fin 4 → ℕ} [∀ α, NeZero (L α)] (β : ℝ) (h : GaugeConfig N L → ℝ) :
    0 ≤ wilsonVariance N L β h := by
  unfold wilsonVariance wilsonExpectation
  exact div_nonneg
    (integral_nonneg fun U =>
      mul_nonneg (sq_nonneg _) (le_of_lt (boltzmannWeight_pos β U)))
    (le_of_lt (partitionFunction_pos N L β))

private theorem wilsonExpectation_sq_nonneg_m52
    {N : ℕ} {L : Fin 4 → ℕ} [∀ α, NeZero (L α)] (β : ℝ) (h : GaugeConfig N L → ℝ) :
    0 ≤ wilsonExpectation N L β (fun U => (h U) ^ 2) := by
  unfold wilsonExpectation
  exact div_nonneg
    (integral_nonneg fun U =>
      mul_nonneg (sq_nonneg _) (le_of_lt (boltzmannWeight_pos β U)))
    (le_of_lt (partitionFunction_pos N L β))

private theorem hasSpatialCollarConditionalVarianceFloor_mono_m52
    {N : ℕ} {L : Fin 4 → ℕ} [∀ α, NeZero (L α)]
    {M k ℓ : ℕ} {β q₁ q₂ : ℝ}
    (hq₁_nn : 0 ≤ q₁) (hq₁₂ : q₁ ≤ q₂)
    (hcol : HasSpatialCollarConditionalVarianceFloor N L M k ℓ β q₁) :
    HasSpatialCollarConditionalVarianceFloor N L M k ℓ β q₂ := by
  intro h hh hhg hh_bd
  have hV_nn : 0 ≤ wilsonVariance N L β h := wilsonVariance_nonneg_m52 β h
  have hq_sq : q₁ ^ 2 ≤ q₂ ^ 2 := pow_le_pow_left₀ hq₁_nn hq₁₂ 2
  have h1m : 1 - q₂ ^ 2 ≤ 1 - q₁ ^ 2 := by linarith only [hq_sq]
  exact (mul_le_mul_of_nonneg_right h1m hV_nn).trans (hcol h hh hhg hh_bd)

private theorem rgScaleLattice_apply_pow_m52
    (k : ℕ) (M : Fin 4 → ℕ) (α : Fin 4) :
    rgScaleLattice k M α = 2 ^ k * M α := by
  induction k with
  | zero => simp [rgScaleLattice]
  | succ k ih =>
      change 2 * rgScaleLattice k M α = 2 ^ (k + 1) * M α
      rw [ih, pow_succ']
      ring

private theorem intermediateScale_fineCollar_amplification_m52
    {N : ℕ} {r k : ℕ} (hr1 : 1 ≤ r) (hrk : r ≤ k)
    {M : Fin 4 → ℕ} [∀ α, NeZero (M α)] {M₀ : ℕ}
    (heven_M0 : M 0 = 2 * M₀) (hM₀ : 2 ≤ M₀)
    {β q_r : ℝ} (hqr_pos : 0 < q_r) (hqr_lt1 : q_r < 1)
    (hcol_r : ∀ s : ℕ, s < 2 ^ (k - r) * M₀ →
      HasSpatialCollarConditionalVarianceFloor N (rgScaleLattice k M)
        (2 ^ k * M₀) (s * 2 ^ r) (2 ^ r) β q_r) :
    let Lk := rgScaleLattice k M
    let wk := iteratedPushWeight k (boltzmannWeight (N := N) (L := Lk) β)
    let q_RG : ℝ := q_r ^ (2 ^ (k - r))
    (0 < q_RG ∧ q_RG < 1 ∧
      HasBlockTransferContraction N Lk (2 ^ k * M₀) (2 ^ r) β q_r ∧
      HasBlockTransferContraction N Lk (2 ^ k * M₀) (2 ^ k) β q_RG ∧
      (∀ s : ℕ, s < M₀ →
        HasSpatialCollarConditionalVarianceFloor N Lk (2 ^ k * M₀) (s * 2 ^ k) (2 ^ k) β q_RG) ∧
      (∀ s : ℕ, s < M₀ →
        HasCoarseSpatialBoundaryCovarianceDecay N M M₀ s (s + 1) wk q_RG) ∧
      (∀ m : ℕ, 1 ≤ m → m ≤ M₀ →
        HasCoarseSpatialBoundaryCovarianceDecay N M M₀ 0 m wk (q_RG ^ m))) ∧
    (∀ {O : GaugeConfig N M → ℝ},
      IsZeroSliceSpatialObservable O →
      Continuous O →
      (∀ {τ : ℕ}, τ ≤ M₀ →
        0 ≤ weightedConnectedCorrelator wk O τ ∧
        weightedConnectedCorrelator wk O τ ≤ q_RG ^ τ * weightedVariance wk O) ∧
      (0 ≤ β →
        (∀ (γ : Site4D M → SUN N) (V : GaugeConfig N M), O (gaugeTransform γ V) = O V) →
        coarseTemporalSusceptibility wk O ≤
          ((1 + q_RG) / (1 - q_RG)) * weightedVariance wk O ∧
        ∀ {μ_RG : ℝ}, 0 ≤ μ_RG → μ_RG < -Real.log q_RG →
          coarseMassTiltedSusceptibility wk μ_RG O ≤
            ((1 + Real.exp μ_RG * q_RG) / (1 - Real.exp μ_RG * q_RG)) *
              weightedVariance wk O)) ∧
    (∀ {F : GaugeConfig N Lk → ℝ},
      IsZeroSliceSpatialObservable F →
      Continuous F →
      ∀ {t : ℕ}, t ≤ 2 ^ (k - 1) * M₀ →
        0 ≤ sliceConnectedCorrelator N Lk β F (2 * t) ∧
        sliceConnectedCorrelator N Lk β F (2 * t) ≤
          sliceConnectedCorrelator N Lk β F 0 *
            Real.exp (-((-Real.log q_r) / ((2 ^ r : ℕ) : ℝ)) * ((2 * t : ℕ) : ℝ))) ∧
    (∀ {γ_phys a : ℝ}, 0 ≤ a →
      q_r ≤ Real.exp (-γ_phys * (((2 ^ r : ℕ) : ℝ) * a)) →
      (∀ {O : GaugeConfig N M → ℝ},
        IsZeroSliceSpatialObservable O →
        Continuous O →
        ∀ {τ : ℕ}, τ ≤ M₀ →
          weightedConnectedCorrelator wk O τ ≤
            Real.exp (-γ_phys * (((2 ^ k * τ : ℕ) : ℝ) * a)) * weightedVariance wk O) ∧
      (∀ {F : GaugeConfig N Lk → ℝ},
        IsZeroSliceSpatialObservable F →
        Continuous F →
        ∀ {t : ℕ}, t ≤ 2 ^ (k - 1) * M₀ →
          sliceConnectedCorrelator N Lk β F (2 * t) ≤
            sliceConnectedCorrelator N Lk β F 0 *
              Real.exp (-γ_phys * (((2 * t : ℕ) : ℝ) * a)))) := by
  intro Lk wk q_RG
  have hk1 : 1 ≤ k := le_trans hr1 hrk
  have heven_Lk0 : Lk 0 = 2 * (2 ^ k * M₀) := by
    dsimp only [Lk]
    rw [rgScaleLattice_apply_pow_m52 k M 0, heven_M0]
    ring
  have h2r_ge2 : 2 ≤ 2 ^ r := by
    calc 2 = 2 ^ 1 := rfl
      _ ≤ 2 ^ r := Nat.pow_le_pow_right (by decide) hr1
  have h2r_pos : 0 < 2 ^ r := by omega
  have h2k_ge2 : 2 ≤ 2 ^ k := le_trans h2r_ge2 (Nat.pow_le_pow_right (by decide) hrk)
  have hpow_split : 2 ^ (k - r) * 2 ^ r = 2 ^ k := by
    rw [← pow_add, Nat.sub_add_cancel hrk]
  have h2kr_ne : 2 ^ (k - r) ≠ 0 :=
    Nat.ne_of_gt (Nat.one_le_pow (k - r) 2 (by decide))
  have hqRG_pos : 0 < q_RG := pow_pos hqr_pos _
  have hqRG_lt1 : q_RG < 1 := pow_lt_one₀ (le_of_lt hqr_pos) hqr_lt1 h2kr_ne
  -- 1. Equivalence at intermediate thickness `2^r`:
  have hcent_r : HasCenteredGaugeInvariantSlabCovarianceDecay N Lk (2 ^ k * M₀) (2 ^ r) β q_r := by
    refine (hasCenteredGaugeInvariantSlabCovarianceDecay_iff_spatialCollarVarianceFloor
      heven_Lk0 h2r_ge2 β q_r).mpr ?_
    intro s hs
    have h1 : (s + 1) * 2 ^ r ≤ (2 ^ (k - r) * M₀) * 2 ^ r := by
      have hrhs : (2 ^ (k - r) * M₀) * 2 ^ r = 2 ^ k * M₀ := by
        calc (2 ^ (k - r) * M₀) * 2 ^ r
            = (2 ^ (k - r) * 2 ^ r) * M₀ := by ring
          _ = 2 ^ k * M₀ := by rw [hpow_split]
      rwa [hrhs]
    have h2 : s + 1 ≤ 2 ^ (k - r) * M₀ := Nat.le_of_mul_le_mul_right h1 h2r_pos
    exact hcol_r s (by omega)
  have hblk_r : HasBlockTransferContraction N Lk (2 ^ k * M₀) (2 ^ r) β q_r :=
    (hasBlockTransferContraction_iff_centeredGaugeInvariantSlabCovariance
      heven_Lk0 h2r_ge2 β q_r).mpr hcent_r
  -- 2. Submultiplicative amplification across `2^{k - r}` slabs (`2^{k - r} * 2^r = 2^k`):
  have hblk_k : HasBlockTransferContraction N Lk (2 ^ k * M₀) (2 ^ k) β q_RG := by
    have hm := hasBlockTransferContraction_mul heven_Lk0
      (le_trans (by decide : 1 ≤ 2) h2r_ge2) β q_r hblk_r (2 ^ (k - r))
    rwa [hpow_split] at hm
  have hcent_k : HasCenteredGaugeInvariantSlabCovarianceDecay N Lk (2 ^ k * M₀) (2 ^ k) β q_RG :=
    (hasBlockTransferContraction_iff_centeredGaugeInvariantSlabCovariance
      heven_Lk0 h2k_ge2 β q_RG).mp hblk_k
  have hcol_k : ∀ s : ℕ, s < M₀ →
      HasSpatialCollarConditionalVarianceFloor N Lk (2 ^ k * M₀) (s * 2 ^ k) (2 ^ k) β q_RG := by
    have hall := (hasCenteredGaugeInvariantSlabCovarianceDecay_iff_spatialCollarVarianceFloor
      heven_Lk0 h2k_ge2 β q_RG).mp hcent_k
    intro s hs_lt
    have hle : (s + 1) * 2 ^ k ≤ 2 ^ k * M₀ := by
      rw [Nat.mul_comm (2 ^ k) M₀]
      exact Nat.mul_le_mul_right (2 ^ k) (by omega : s + 1 ≤ M₀)
    exact hall s hle
  -- 3. Invoke Module #50 physical-block collar reduction at `(k, q_RG)`:
  have hm50 :=
    (coarseEffectiveRG_physicalBlockCollar_and_transverseIsotropy_reduction (N := N)).1.1
      hk1 heven_M0 hM₀ hqRG_pos hqRG_lt1 hcol_k
  -- Exact cancellation `(-Real.log q_RG) / 2^k = (-Real.log q_r) / 2^r`:
  have hlog_cancel :
      (-Real.log q_RG) / ((2 ^ k : ℕ) : ℝ) = (-Real.log q_r) / ((2 ^ r : ℕ) : ℝ) := by
    dsimp only [q_RG]
    rw [Real.log_pow, ← hpow_split]
    have h1 : ((2 ^ (k - r) : ℕ) : ℝ) ≠ 0 := by positivity
    have h2 : ((2 ^ r : ℕ) : ℝ) ≠ 0 := by positivity
    push_cast
    field_simp [h1, h2]
  have hfine_r :
      ∀ {F : GaugeConfig N Lk → ℝ},
        IsZeroSliceSpatialObservable F →
        Continuous F →
        ∀ {t : ℕ}, t ≤ 2 ^ (k - 1) * M₀ →
          0 ≤ sliceConnectedCorrelator N Lk β F (2 * t) ∧
          sliceConnectedCorrelator N Lk β F (2 * t) ≤
            sliceConnectedCorrelator N Lk β F 0 *
              Real.exp (-((-Real.log q_r) / ((2 ^ r : ℕ) : ℝ)) * ((2 * t : ℕ) : ℝ)) := by
    intro F hF_zs hF_cont t ht
    rcases hm50.2.2 hF_zs hF_cont ht with ⟨hnn, hbd⟩
    rw [hlog_cancel] at hbd
    exact ⟨hnn, hbd⟩
  refine ⟨⟨hqRG_pos, hqRG_lt1, hblk_r, hblk_k, hcol_k, hm50.1.2.1, hm50.1.2.2⟩,
    hm50.2.1, hfine_r, ?_⟩
  -- 4. Physical inverse-length rate `γ_phys` bounds on both coarse `(M, wk)` and fine `(Lk, β)`:
  intro γ_phys a _ha_nn hqr_exp
  refine ⟨?_, ?_⟩
  · intro O hO_zs hO_cont τ hτ
    rcases (hm50.2.1 hO_zs hO_cont).1 hτ with ⟨_, hbd_O⟩
    have hVk_nn : 0 ≤ weightedVariance wk O := by
      unfold weightedVariance weightedExpectation
      have hm44 := multiscaleEffectiveRG_martingale_variance_and_correlator_cascade
        (N := N) k (M := M)
      have hw0_pos : ∀ U : GaugeConfig N Lk, 0 < boltzmannWeight (N := N) (L := Lk) β U :=
        boltzmannWeight_pos β
      have hw0_gauge : ∀ (Γ : Site4D Lk → SUN N) U,
          boltzmannWeight (N := N) (L := Lk) β (gaugeTransform Γ U) =
            boltzmannWeight (N := N) (L := Lk) β U := by
        intro Γ U; unfold boltzmannWeight; rw [wilsonAction_gaugeTransform]
      have hwk_pos : ∀ V : GaugeConfig N M, 0 < wk V :=
        (hm44.2.1 (continuous_boltzmannWeight β) hw0_pos hw0_gauge).2.1
      have hwk_cont : Continuous wk :=
        (hm44.2.1 (continuous_boltzmannWeight β) hw0_pos hw0_gauge).1
      have hZ_pos : 0 < ∫ V : GaugeConfig N M, wk V ∂(configHaar N M) := by
        have hV0 : Nonempty (GaugeConfig N M) := ⟨fun _ => 1⟩
        exact hwk_cont.integral_pos_of_hasCompactSupport_nonneg_nonzero
          (HasCompactSupport.of_compactSpace wk)
          (fun V => le_of_lt (hwk_pos V))
          (ne_of_gt (hwk_pos (fun _ => 1)))
      exact div_nonneg
        (integral_nonneg fun V => mul_nonneg (sq_nonneg _) (le_of_lt (hwk_pos V)))
        (le_of_lt hZ_pos)
    have hq_pow_le :
        q_RG ^ τ ≤ Real.exp (-γ_phys * (((2 ^ k * τ : ℕ) : ℝ) * a)) := by
      dsimp only [q_RG]
      rw [← pow_mul]
      have hexp_pow :
          (Real.exp (-γ_phys * (((2 ^ r : ℕ) : ℝ) * a))) ^ (2 ^ (k - r) * τ) =
            Real.exp (-γ_phys * (((2 ^ k * τ : ℕ) : ℝ) * a)) := by
        rw [← Real.exp_nat_mul, ← hpow_split]
        congr 1
        push_cast
        ring
      rw [← hexp_pow]
      exact pow_le_pow_left₀ (le_of_lt hqr_pos) hqr_exp _
    exact hbd_O.trans (mul_le_mul_of_nonneg_right hq_pow_le hVk_nn)
  · intro F hF_zs hF_cont t ht
    rcases hfine_r hF_zs hF_cont ht with ⟨_, hbd_F⟩
    have hC0_nn : 0 ≤ sliceConnectedCorrelator N Lk β F 0 := by
      have h0 : sliceConnectedCorrelator N Lk β F 0 = wilsonVariance N Lk β F := by
        unfold sliceConnectedCorrelator wilsonVariance
        simp only [Nat.cast_zero, timeShiftConfig_zero, sq]
      rw [h0]
      exact wilsonVariance_nonneg_m52 β F
    have hlog_le : Real.log q_r ≤ -γ_phys * (((2 ^ r : ℕ) : ℝ) * a) := by
      have h := Real.log_le_log hqr_pos hqr_exp
      rwa [Real.log_exp] at h
    have h2r_rpos : (0 : ℝ) < ((2 ^ r : ℕ) : ℝ) := by positivity
    have hrate_ge : γ_phys * a ≤ (-Real.log q_r) / ((2 ^ r : ℕ) : ℝ) := by
      rw [le_div_iff₀ h2r_rpos]
      have h1 : (γ_phys * a) * ((2 ^ r : ℕ) : ℝ) = γ_phys * (((2 ^ r : ℕ) : ℝ) * a) := by ring
      linarith only [hlog_le, h1]
    have hexp_le :
        Real.exp (-((-Real.log q_r) / ((2 ^ r : ℕ) : ℝ)) * ((2 * t : ℕ) : ℝ)) ≤
          Real.exp (-γ_phys * (((2 * t : ℕ) : ℝ) * a)) := by
      refine Real.exp_le_exp.mpr ?_
      have hm := mul_le_mul_of_nonneg_right hrate_ge (Nat.cast_nonneg (2 * t))
      have h1 : (γ_phys * a) * ((2 * t : ℕ) : ℝ) = γ_phys * (((2 * t : ℕ) : ℝ) * a) := by ring
      linarith only [hm, h1]
    exact hbd_F.trans (mul_le_mul_of_nonneg_left hexp_le hC0_nn)

private theorem wilsonExpectation_blockFoldedTransfer_sq_le_first_m52
    {N : ℕ} {L : Fin 4 → ℕ} [∀ α, NeZero (L α)]
    {Mfine k₀ : ℕ} (heven : L 0 = 2 * Mfine) (β : ℝ)
    {h : GaugeConfig N L → ℝ} (hh : Continuous h)
    (hsupp : ∀ U₁ U₂ : GaugeConfig N L,
      (∀ e : Link4D L, IsPastFoldedLink Mfine k₀ e → U₁ e = U₂ e) → h U₁ = h U₂) :
    ∀ d : ℕ, k₀ + (d + 1) ≤ Mfine →
      wilsonExpectation N L β
        (fun U => (blockFoldedTransfer Mfine k₀ β (d + 1) h U) ^ 2) ≤
      wilsonExpectation N L β
        (fun U => (foldedTransfer Mfine k₀ β h U) ^ 2) := by
  intro d
  induction d with
  | zero =>
      intro _
      simp [blockFoldedTransfer]
  | succ j ih =>
      intro hk_le
      have hkj1_le : k₀ + (j + 1) ≤ Mfine := by omega
      have hkj1_lt : k₀ + (j + 1) < Mfine := by omega
      have hkj_lt : k₀ + j < Mfine := by omega
      let G : GaugeConfig N L → ℝ := blockFoldedTransfer Mfine k₀ β (j + 1) h
      have hG_eq : G = foldedTransfer Mfine (k₀ + j) β h := by
        have hc := blockFoldedTransfer_eq_foldedTransfer_last heven
          (Nat.succ_le_succ (Nat.zero_le j)) hkj1_le β hh hsupp
        have hidx : k₀ + (j + 1) - 1 = k₀ + j := by omega
        rw [hidx] at hc
        exact hc
      have hG_cont : Continuous G :=
        (continuous_foldedTransfer Mfine (k₀ + j) β hh).congr
          fun U => (congrFun hG_eq U).symm
      have hG_supp :
          ∀ U₁ U₂ : GaugeConfig N L,
            (∀ e : Link4D L, IsPastFoldedLink Mfine (k₀ + (j + 1)) e → U₁ e = U₂ e) →
            G U₁ = G U₂ := by
        intro U₁ U₂ heq
        rw [congrFun hG_eq U₁, congrFun hG_eq U₂]
        exact foldedTransfer_congr_succ heven hkj_lt β h
          (by simpa only [Nat.add_assoc] using heq)
      have hpyth := wilsonExpectation_foldedTransfer_pythagoras heven hkj1_lt β hG_cont hG_supp
      have hfl_nn :
          0 ≤ wilsonExpectation N L β
            (fun U => (G U - foldedTransfer Mfine (k₀ + (j + 1)) β G U) ^ 2) :=
        wilsonExpectation_sq_nonneg_m52 β _
      have hstep :
          wilsonExpectation N L β
            (fun U => (blockFoldedTransfer Mfine k₀ β (j + 2) h U) ^ 2) ≤
          wilsonExpectation N L β (fun U => (G U) ^ 2) := by
        change wilsonExpectation N L β
          (fun U => (foldedTransfer Mfine (k₀ + (j + 1)) β G U) ^ 2) ≤ _
        linarith only [hpyth, hfl_nn]
      exact hstep.trans (ih hkj1_le)

private theorem wilsonExpectation_foldedTransfer_le_blockFoldedTransfer_m52
    {N : ℕ} {L : Fin 4 → ℕ} [∀ α, NeZero (L α)]
    {Mfine k₀ ℓ : ℕ} (heven : L 0 = 2 * Mfine) (hℓ1 : 1 ≤ ℓ) (hkℓ : k₀ + ℓ ≤ Mfine)
    (β : ℝ) {h : GaugeConfig N L → ℝ} (hh : Continuous h)
    (hsupp : ∀ U₁ U₂ : GaugeConfig N L,
      (∀ e : Link4D L, IsPastFoldedLink Mfine k₀ e → U₁ e = U₂ e) → h U₁ = h U₂) :
    wilsonExpectation N L β (fun U => (h U - foldedTransfer Mfine k₀ β h U) ^ 2) ≤
      wilsonExpectation N L β (fun U => (h U - blockFoldedTransfer Mfine k₀ β ℓ h U) ^ 2) := by
  rcases Nat.exists_eq_add_of_le' hℓ1 with ⟨d, rfl⟩
  have hk₀_lt : k₀ < Mfine := by omega
  have hkd_lt : k₀ + d < Mfine := by omega
  have hpyth₀ := wilsonExpectation_foldedTransfer_pythagoras heven hk₀_lt β hh hsupp
  have hcol :
      blockFoldedTransfer Mfine k₀ β (d + 1) h = foldedTransfer Mfine (k₀ + d) β h := by
    have hc := blockFoldedTransfer_eq_foldedTransfer_last heven hℓ1 hkℓ β hh hsupp
    have hidx : k₀ + (d + 1) - 1 = k₀ + d := by omega
    rwa [hidx] at hc
  have hsupp_kd :
      ∀ U₁ U₂ : GaugeConfig N L,
        (∀ e : Link4D L, IsPastFoldedLink Mfine (k₀ + d) e → U₁ e = U₂ e) → h U₁ = h U₂ :=
    fun U₁ U₂ heq => hsupp U₁ U₂ fun e he0 =>
      heq e (IsPastFoldedLink.mono (by omega : k₀ ≤ k₀ + d) he0)
  have hpyth_d := wilsonExpectation_foldedTransfer_pythagoras heven hkd_lt β hh hsupp_kd
  have hT_le := wilsonExpectation_blockFoldedTransfer_sq_le_first_m52
    heven β hh hsupp d hkℓ
  rw [hcol] at hT_le ⊢
  linarith only [hpyth₀, hpyth_d, hT_le]

private theorem isPastFoldedLink_zero_of_isZeroSliceSpatialObservable_m52
    {N : ℕ} {L : Fin 4 → ℕ} (Mfine : ℕ) {F : GaugeConfig N L → ℝ}
    (hF : IsZeroSliceSpatialObservable F) :
    ∀ U₁ U₂ : GaugeConfig N L,
      (∀ e : Link4D L, IsPastFoldedLink Mfine 0 e → U₁ e = U₂ e) → F U₁ = F U₂ := by
  intro U₁ U₂ heq
  refine hF U₁ U₂ fun e he2 he0 => heq e ?_
  unfold IsPastFoldedLink
  simp [he2, he0]

private theorem embedRGScaleSite_zero_coord_m52
    (k : ℕ) {M : Fin 4 → ℕ} {y : Site4D M} (hy0 : y 0 = 0) :
    embedRGScaleSite k y 0 = 0 := by
  induction k with
  | zero => exact hy0
  | succ k ih =>
      change embedEvenSite (embedRGScaleSite k y) 0 = 0
      unfold embedEvenSite
      rw [ih, ZMod.val_zero, Nat.mul_zero, Nat.cast_zero]

private theorem sqrt_one_sub_scaled_ratio_bounds_m52
    {a b D v f : ℝ}
    (ha : 0 < a) (hab : a < b) (hD : 0 < D)
    (hv_le : v ≤ b / D) (hf_ge : a / D ≤ f) :
    0 < Real.sqrt (1 - a / b) ∧
    Real.sqrt (1 - a / b) < 1 ∧
    (1 - (Real.sqrt (1 - a / b)) ^ 2) * v ≤ f := by
  have hb : 0 < b := lt_trans ha hab
  have hrat_pos : 0 < a / b := div_pos ha hb
  have hrat_lt1 : a / b < 1 := (div_lt_one hb).mpr hab
  have h1m_pos : 0 < 1 - a / b := by linarith only [hrat_lt1]
  have h1m_lt1 : 1 - a / b < 1 := by linarith only [hrat_pos]
  have hq_pos : 0 < Real.sqrt (1 - a / b) := Real.sqrt_pos.mpr h1m_pos
  have hq_lt1 : Real.sqrt (1 - a / b) < 1 := by
    calc Real.sqrt (1 - a / b)
        < Real.sqrt 1 := Real.sqrt_lt_sqrt (le_of_lt h1m_pos) h1m_lt1
      _ = 1 := Real.sqrt_one
  have h1msq : 1 - (Real.sqrt (1 - a / b)) ^ 2 = a / b := by
    rw [Real.sq_sqrt (le_of_lt h1m_pos)]
    ring
  refine ⟨hq_pos, hq_lt1, ?_⟩
  rw [h1msq]
  have hcancel : (a / b) * (b / D) = a / D := by
    field_simp [ne_of_gt hb, ne_of_gt hD]
  calc (a / b) * v
      ≤ (a / b) * (b / D) := mul_le_mul_of_nonneg_left hv_le (le_of_lt hrat_pos)
    _ = a / D := hcancel
    _ ≤ f := hf_ge

private theorem canonicalGlueballs_betaFree_collarVarianceRatio_m52
    {N : ℕ} (hN : 2 ≤ N) (k : ℕ) :
    0 < spatialPlaquetteCollarContractionFactor N k ∧
    spatialPlaquetteCollarContractionFactor N k < 1 ∧
    0 < cubicGlueballCollarContractionFactor N k ∧
    cubicGlueballCollarContractionFactor N k < 1 ∧
    0 < octahedralGlueballCollarContractionFactor N k ∧
    octahedralGlueballCollarContractionFactor N k < 1 ∧
    ∀ {M M_half : Fin 4 → ℕ} [∀ α, NeZero (M α)],
      (∀ α : Fin 4, M α = 2 * M_half α) →
      (∀ α : Fin 4, 2 ≤ M_half α) →
      ∀ {β : ℝ}, constructiveMultiscaleThreshold N k ≤ β →
      (∀ i : Fin 3, Real.log β ≤ ((rgScaleLattice k M i.succ : ℕ) : ℝ)) →
      ∀ {y : Site4D M}, y 0 = 0 →
      ∀ {ℓ : ℕ}, 1 ≤ ℓ → ℓ ≤ 2 ^ k * M_half 0 →
        let Lk := rgScaleLattice k M
        let Mfine := 2 ^ k * M_half 0
        let F_sp : GaugeConfig N Lk → ℝ := zeroSliceSpatialPlaquette (N := N) y ∘ pureRGDecimate k
        let F_cub : GaugeConfig N Lk → ℝ :=
          zeroSliceCubicScalarPlaquette (N := N) y ∘ pureRGDecimate k
        let F_oct : GaugeConfig N Lk → ℝ :=
          zeroSliceOctahedralScalarPlaquette (N := N) y ∘ pureRGDecimate k
        (1 - (spatialPlaquetteCollarContractionFactor N k) ^ 2) * wilsonVariance N Lk β F_sp ≤
          wilsonExpectation N Lk β (fun U => (F_sp U - blockFoldedTransfer Mfine 0 β ℓ F_sp U) ^ 2) ∧
        (1 - (cubicGlueballCollarContractionFactor N k) ^ 2) * wilsonVariance N Lk β F_cub ≤
          wilsonExpectation N Lk β
            (fun U => (F_cub U - blockFoldedTransfer Mfine 0 β ℓ F_cub U) ^ 2) ∧
        ((∀ i : Fin 3, 3 ≤ M_half i.succ) →
          (1 - (octahedralGlueballCollarContractionFactor N k) ^ 2) *
              wilsonVariance N Lk β F_oct ≤
            wilsonExpectation N Lk β
              (fun U => (F_oct U - blockFoldedTransfer Mfine 0 β ℓ F_oct U) ^ 2)) := by
  have hNr2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hNr_pos : (0 : ℝ) < (N : ℝ) := by linarith
  have hN2_pos : (0 : ℝ) < (N : ℝ) ^ 2 := sq_pos_of_pos hNr_pos
  have hN21_pos : (0 : ℝ) < (N : ℝ) ^ 2 - 1 := by linarith [sq_le_sq' (by linarith) hNr2]
  have hN21_le : (N : ℝ) ^ 2 - 1 ≤ (N : ℝ) ^ 2 := by linarith
  have hc1_pos : 0 < stage1CancelRate N := stage1CancelRate_pos hN
  have hexp6_ge1 : (1 : ℝ) ≤ Real.exp (stage1CancelRate N / 6) :=
    Real.one_le_exp (by linarith)
  have hexp_ge1 : (1 : ℝ) ≤ Real.exp (stage1CancelRate N) :=
    Real.one_le_exp (le_of_lt hc1_pos)
  have h2pow_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have h256pow_pos : (0 : ℝ) < (256 : ℝ) ^ k := by positivity
  have h2_le_256 : ((2 : ℝ) ^ k) ≤ ((256 : ℝ) ^ k) :=
    pow_le_pow_left₀ (by norm_num) (by norm_num) k
  have hperim_pos : (0 : ℝ) < ((2 ^ k + (2 ^ k - 1) : ℕ) : ℝ) := by
    have hp1 : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
    exact Nat.cast_pos.mpr (by omega)
  have hperim_le : ((2 ^ k + (2 ^ k - 1) : ℕ) : ℝ) ≤ 2 * ((256 : ℝ) ^ k) := by
    have hnat : 2 ^ k + (2 ^ k - 1) ≤ 2 * (2 ^ k) := by omega
    have hcast : ((2 ^ k + (2 ^ k - 1) : ℕ) : ℝ) ≤ 2 * ((2 : ℝ) ^ k) := by
      calc ((2 ^ k + (2 ^ k - 1) : ℕ) : ℝ)
          ≤ ((2 * (2 ^ k) : ℕ) : ℝ) := Nat.cast_le.mpr hnat
        _ = 2 * ((2 : ℝ) ^ k) := by push_cast; rfl
    linarith only [hcast, h2_le_256]
  -- Numerators & denominators for the three `β`-free contraction factors:
  let a_sp : ℝ := ((2 ^ k + (2 ^ k - 1) : ℕ) : ℝ) * ((N : ℝ) ^ 2 - 1)
  let b_sp : ℝ := 82944 * (N : ℝ) ^ 2 * ((256 : ℝ) ^ k) * Real.exp (stage1CancelRate N / 6)
  let a_2k : ℝ := ((2 : ℝ) ^ k) * ((N : ℝ) ^ 2 - 1)
  let b_cub : ℝ := 5184 * (N : ℝ) ^ 2 * ((256 : ℝ) ^ k) * Real.exp (stage1CancelRate N)
  let b_oct : ℝ := 20736 * (N : ℝ) ^ 2 * ((256 : ℝ) ^ k) * Real.exp (stage1CancelRate N)
  have ha_sp_pos : 0 < a_sp := mul_pos hperim_pos hN21_pos
  have ha_2k_pos : 0 < a_2k := mul_pos h2pow_pos hN21_pos
  have hab_sp : a_sp < b_sp := by
    have h1 : a_sp ≤ (2 * ((256 : ℝ) ^ k)) * (N : ℝ) ^ 2 :=
      mul_le_mul hperim_le hN21_le (le_of_lt hN21_pos) (by positivity)
    have h2 : (2 * ((256 : ℝ) ^ k)) * (N : ℝ) ^ 2 <
        82944 * (N : ℝ) ^ 2 * ((256 : ℝ) ^ k) * 1 := by
      have hp : 0 < (N : ℝ) ^ 2 * ((256 : ℝ) ^ k) := mul_pos hN2_pos h256pow_pos
      linarith only [hp]
    have h3 : 82944 * (N : ℝ) ^ 2 * ((256 : ℝ) ^ k) * 1 ≤ b_sp :=
      mul_le_mul_of_nonneg_left hexp6_ge1 (by positivity)
    exact lt_of_le_of_lt h1 (lt_of_lt_of_le h2 h3)
  have hab_cub : a_2k < b_cub := by
    have h1 : a_2k ≤ ((256 : ℝ) ^ k) * (N : ℝ) ^ 2 :=
      mul_le_mul h2_le_256 hN21_le (le_of_lt hN21_pos) (le_of_lt h256pow_pos)
    have h2 : ((256 : ℝ) ^ k) * (N : ℝ) ^ 2 <
        5184 * (N : ℝ) ^ 2 * ((256 : ℝ) ^ k) * 1 := by
      have hp : 0 < (N : ℝ) ^ 2 * ((256 : ℝ) ^ k) := mul_pos hN2_pos h256pow_pos
      linarith only [hp]
    have h3 : 5184 * (N : ℝ) ^ 2 * ((256 : ℝ) ^ k) * 1 ≤ b_cub :=
      mul_le_mul_of_nonneg_left hexp_ge1 (by positivity)
    exact lt_of_le_of_lt h1 (lt_of_lt_of_le h2 h3)
  have hab_oct : a_2k < b_oct := by
    have h1 : b_cub ≤ b_oct := by
      dsimp only [b_cub, b_oct]
      have hp : 0 ≤ (N : ℝ) ^ 2 * ((256 : ℝ) ^ k) * Real.exp (stage1CancelRate N) := by positivity
      linarith only [hp]
    exact lt_of_lt_of_le hab_cub h1
  rcases sqrt_one_sub_scaled_ratio_bounds_m52 ha_sp_pos hab_sp zero_lt_one
    (le_refl (b_sp / 1)) (le_refl (a_sp / 1)) with ⟨hqsp_pos, hqsp_lt1, _⟩
  rcases sqrt_one_sub_scaled_ratio_bounds_m52 ha_2k_pos hab_cub zero_lt_one
    (le_refl (b_cub / 1)) (le_refl (a_2k / 1)) with ⟨hqcub_pos, hqcub_lt1, _⟩
  rcases sqrt_one_sub_scaled_ratio_bounds_m52 ha_2k_pos hab_oct zero_lt_one
    (le_refl (b_oct / 1)) (le_refl (a_2k / 1)) with ⟨hqoct_pos, hqoct_lt1, _⟩
  refine ⟨hqsp_pos, hqsp_lt1, hqcub_pos, hqcub_lt1, hqoct_pos, hqoct_lt1, ?_⟩
  intro M M_half _ heven hM2 β hβ_thr hlog y hy0 ℓ hℓ1 hℓ_le Lk Mfine F_sp F_cub F_oct
  have hβ_pos : 0 < β := by
    have hwc : constructiveWeakCouplingThreshold N ≤ β := le_trans (le_max_left _ _) hβ_thr
    have h2 : (2 : ℝ) ≤ constructiveWeakCouplingThreshold N := le_max_left _ _
    linarith
  have hβ0 : 0 ≤ β := le_of_lt hβ_pos
  have heven_Lk0 : Lk 0 = 2 * Mfine := by
    dsimp only [Lk, Mfine]
    rw [rgScaleLattice_apply_pow_m52 k M 0, heven 0]
    ring
  have hk0_add : 0 + ℓ ≤ Mfine := by simpa only [Nat.zero_add] using hℓ_le
  have hm44 := multiscaleEffectiveRG_martingale_variance_and_correlator_cascade
    (N := N) k (M := M)
  have hm46_1 :=
    (multiscaleEffectiveRG_zeroSlice_osPositivity_logConvexity_and_perimeter_variance_growth
      (N := N) (M := M)).1 k
  -- 1. Spatial plaquette `F_sp`:
  have hsp_bound :
      (1 - (spatialPlaquetteCollarContractionFactor N k) ^ 2) * wilsonVariance N Lk β F_sp ≤
        wilsonExpectation N Lk β
          (fun U => (F_sp U - blockFoldedTransfer Mfine 0 β ℓ F_sp U) ^ 2) := by
    have hFsp_zs : IsZeroSliceSpatialObservable F_sp :=
      hm46_1.1 (isZeroSliceSpatialObservable_zeroSliceSpatialPlaquette y)
    have hFsp_cont : Continuous F_sp :=
      (continuous_zeroSliceSpatialPlaquette y).comp hm44.1.2.1
    have hFsp_supp := isPastFoldedLink_zero_of_isZeroSliceSpatialObservable_m52 Mfine hFsp_zs
    have hmono_sp := wilsonExpectation_foldedTransfer_le_blockFoldedTransfer_m52
      heven_Lk0 hℓ1 hk0_add β hFsp_cont hFsp_supp
    have hm46_os :=
      (multiscaleEffectiveRG_zeroSlice_osPositivity_logConvexity_and_perimeter_variance_growth
        (N := N) (M := M)).2.1 k (heven 0) (hM2 0) hβ0
        (isZeroSliceSpatialObservable_zeroSliceSpatialPlaquette y)
        (zeroSliceSpatialPlaquette_gaugeTransform y)
        (continuous_zeroSliceSpatialPlaquette y)
    have hm46_per :=
      (multiscaleEffectiveRG_zeroSlice_osPositivity_logConvexity_and_perimeter_variance_growth
        (N := N) (M := M)).2.2 hN k heven hM2 hβ_thr hlog hy0
    have hpow1 : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
    have hLk2 : ∀ α : Fin 4, 2 ≤ Lk α := by
      intro α; dsimp only [Lk]; rw [rgScaleLattice_apply_pow_m52 k M α, heven α]
      have := hM2 α
      have hm := Nat.mul_le_mul hpow1 (show 4 ≤ 2 * M_half α by omega)
      omega
    have hMf2 : 2 ≤ Mfine := by
      dsimp only [Mfine]
      have := hM2 0
      simpa only [Nat.one_mul] using Nat.mul_le_mul hpow1 this
    have hRL1 : 2 ^ k < Lk 1 := by
      dsimp only [Lk]; rw [rgScaleLattice_apply_pow_m52 k M 1, heven 1]
      have := hM2 1
      calc 2 ^ k = 2 ^ k * 1 := (Nat.mul_one _).symm
        _ < 2 ^ k * (2 * M_half 1) := Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
    have hRL2 : 2 ^ k < Lk 2 := by
      dsimp only [Lk]; rw [rgScaleLattice_apply_pow_m52 k M 2, heven 2]
      have := hM2 2
      calc 2 ^ k = 2 ^ k * 1 := (Nat.mul_one _).symm
        _ < 2 ^ k * (2 * M_half 2) := Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
    have hrect := spatialPlanarRectWilsonLoopRe_positiveTime_correlator_drop_ge_inv_beta_sq
      (N := N) (L := Lk) hN hLk2 hMf2 heven_Lk0 hβ_pos
      (embedRGScaleSite k y) (embedRGScaleSite_zero_coord_m52 k hy0)
      (by decide : (1 : Fin 4) ≠ 0) (by decide : (2 : Fin 4) ≠ 0) (by decide : (1 : Fin 4) ≠ 2)
      hpow1 hRL1 hpow1 hRL2
    have hFsp_eq_W : F_sp = planarRectWilsonLoopRe (embedRGScaleSite k y) 1 2 (2 ^ k) (2 ^ k) :=
      funext (hm46_1.2.2.2 hy0)
    have hmean_sp : (1 / 2 : ℝ) ≤ wilsonExpectation N Lk β F_sp := by
      have h := hm46_per.1
      rwa [hm46_os.1.1] at h
    have hsq_mean_sp : (1 / 4 : ℝ) ≤ (wilsonExpectation N Lk β F_sp) ^ 2 := by
      have hsub : 0 ≤ wilsonExpectation N Lk β F_sp - 1 / 2 := by linarith only [hmean_sp]
      have hsum : 0 ≤ wilsonExpectation N Lk β F_sp + 1 / 2 := by linarith only [hmean_sp]
      have hmul : 0 ≤ (wilsonExpectation N Lk β F_sp - 1 / 2) *
          (wilsonExpectation N Lk β F_sp + 1 / 2) := mul_nonneg hsub hsum
      have hexp :
          (wilsonExpectation N Lk β F_sp - 1 / 2) *
              (wilsonExpectation N Lk β F_sp + 1 / 2) =
            (wilsonExpectation N Lk β F_sp) ^ 2 - 1 / 4 := by ring
      linarith only [hmul, hexp]
    have hfl1_sp :
        a_sp / (1152 * (N : ℝ) ^ 2 * β ^ 2) ≤
          wilsonExpectation N Lk β (fun U => (F_sp U - foldedTransfer Mfine 0 β F_sp U) ^ 2) := by
      have hr := hrect.2.1
      rw [← hFsp_eq_W] at hr
      have hfac_nn :
          0 ≤ ((2 ^ k + (2 ^ k - 1) : ℕ) : ℝ) *
            (((N : ℝ) ^ 2 - 1) / (288 * (N : ℝ) ^ 2 * β ^ 2)) :=
        mul_nonneg (le_of_lt hperim_pos) (div_nonneg (le_of_lt hN21_pos) (by positivity))
      calc a_sp / (1152 * (N : ℝ) ^ 2 * β ^ 2)
          = (((2 ^ k + (2 ^ k - 1) : ℕ) : ℝ) *
              (((N : ℝ) ^ 2 - 1) / (288 * (N : ℝ) ^ 2 * β ^ 2))) * (1 / 4 : ℝ) := by
              dsimp only [a_sp]
              field_simp [ne_of_gt hNr_pos, ne_of_gt hβ_pos]
              ring
        _ ≤ (((2 ^ k + (2 ^ k - 1) : ℕ) : ℝ) *
              (((N : ℝ) ^ 2 - 1) / (288 * (N : ℝ) ^ 2 * β ^ 2))) *
              (wilsonExpectation N Lk β F_sp) ^ 2 :=
              mul_le_mul_of_nonneg_left hsq_mean_sp hfac_nn
        _ = ((2 ^ k + (2 ^ k - 1) : ℕ) : ℝ) *
              ((((N : ℝ) ^ 2 - 1) / (288 * (N : ℝ) ^ 2 * β ^ 2)) *
                (wilsonExpectation N Lk β F_sp) ^ 2) := by ring
        _ ≤ wilsonExpectation N Lk β
              (fun U => (F_sp U - foldedTransfer Mfine 0 β F_sp U) ^ 2) := hr
    have hvar_sp : wilsonVariance N Lk β F_sp ≤ b_sp / (1152 * (N : ℝ) ^ 2 * β ^ 2) := by
      have hv := hm46_per.2.2.2
      rw [hm46_os.1.2.1] at hv
      have hrhs :
          (72 * ((256 : ℝ) ^ k) * Real.exp (stage1CancelRate N / 6)) / β ^ 2 =
            b_sp / (1152 * (N : ℝ) ^ 2 * β ^ 2) := by
        dsimp only [b_sp]
        field_simp [ne_of_gt hNr_pos, ne_of_gt hβ_pos]
        ring
      rwa [hrhs] at hv
    exact (sqrt_one_sub_scaled_ratio_bounds_m52 ha_sp_pos hab_sp
      (by positivity : 0 < 1152 * (N : ℝ) ^ 2 * β ^ 2)
      hvar_sp (hfl1_sp.trans hmono_sp)).2.2
  -- 2. Cubic scalar plaquette `F_cub`:
  have hcub_bound :
      (1 - (cubicGlueballCollarContractionFactor N k) ^ 2) * wilsonVariance N Lk β F_cub ≤
        wilsonExpectation N Lk β
          (fun U => (F_cub U - blockFoldedTransfer Mfine 0 β ℓ F_cub U) ^ 2) := by
    have hFcub_zs : IsZeroSliceSpatialObservable F_cub :=
      hm46_1.1 (isZeroSliceSpatialObservable_zeroSliceCubicScalarPlaquette y)
    have hFcub_cont : Continuous F_cub :=
      (continuous_zeroSliceCubicScalarPlaquette y).comp hm44.1.2.1
    have hFcub_supp := isPastFoldedLink_zero_of_isZeroSliceSpatialObservable_m52 Mfine hFcub_zs
    have hmono_cub := wilsonExpectation_foldedTransfer_le_blockFoldedTransfer_m52
      heven_Lk0 hℓ1 hk0_add β hFcub_cont hFcub_supp
    have hm46_os :=
      (multiscaleEffectiveRG_zeroSlice_osPositivity_logConvexity_and_perimeter_variance_growth
        (N := N) (M := M)).2.1 k (heven 0) (hM2 0) hβ0
        (isZeroSliceSpatialObservable_zeroSliceCubicScalarPlaquette y)
        (zeroSliceCubicScalarPlaquette_gaugeTransform y)
        (continuous_zeroSliceCubicScalarPlaquette y)
    have hm48_cub :=
      (coarseCubicAndOctahedralGlueball_2pow_coercivity_and_allTime_poly_survival hN k).2.1
        heven hM2 hβ_thr hlog hy0
    have hfl1_cub :
        a_2k / (2592 * (N : ℝ) ^ 2 * β ^ 2) ≤
          wilsonExpectation N Lk β
            (fun U => (F_cub U - foldedTransfer Mfine 0 β F_cub U) ^ 2) := by
      have hf := hm48_cub.2.1.2.1
      have hlhs :
          ((2 : ℝ) ^ k) * (((N : ℝ) ^ 2 - 1) / (2592 * (N : ℝ) ^ 2 * β ^ 2)) =
            a_2k / (2592 * (N : ℝ) ^ 2 * β ^ 2) := by
        dsimp only [a_2k]; ring
      rwa [hlhs] at hf
    have hvar_cub : wilsonVariance N Lk β F_cub ≤ b_cub / (2592 * (N : ℝ) ^ 2 * β ^ 2) := by
      have hv := hm48_cub.2.1.2.2.2.2
      rw [hm46_os.1.2.1] at hv
      have hrhs :
          (2 * ((256 : ℝ) ^ k) * Real.exp (stage1CancelRate N)) / β ^ 2 =
            b_cub / (2592 * (N : ℝ) ^ 2 * β ^ 2) := by
        dsimp only [b_cub]
        field_simp [ne_of_gt hNr_pos, ne_of_gt hβ_pos]
        ring
      rwa [hrhs] at hv
    exact (sqrt_one_sub_scaled_ratio_bounds_m52 ha_2k_pos hab_cub
      (by positivity : 0 < 2592 * (N : ℝ) ^ 2 * β ^ 2)
      hvar_cub (hfl1_cub.trans hmono_cub)).2.2
  -- 3. Octahedral scalar plaquette `F_oct`:
  refine ⟨hsp_bound, hcub_bound, fun hM3s => ?_⟩
  have hFoct_zs : IsZeroSliceSpatialObservable F_oct :=
    hm46_1.1 (isZeroSliceSpatialObservable_zeroSliceOctahedralScalarPlaquette y)
  have hFoct_cont : Continuous F_oct :=
    (continuous_zeroSliceOctahedralScalarPlaquette y).comp hm44.1.2.1
  have hFoct_supp := isPastFoldedLink_zero_of_isZeroSliceSpatialObservable_m52 Mfine hFoct_zs
  have hmono_oct := wilsonExpectation_foldedTransfer_le_blockFoldedTransfer_m52
    heven_Lk0 hℓ1 hk0_add β hFoct_cont hFoct_supp
  have hm46_os :=
    (multiscaleEffectiveRG_zeroSlice_osPositivity_logConvexity_and_perimeter_variance_growth
      (N := N) (M := M)).2.1 k (heven 0) (hM2 0) hβ0
      (isZeroSliceSpatialObservable_zeroSliceOctahedralScalarPlaquette y)
      (zeroSliceOctahedralScalarPlaquette_gaugeTransform y)
      (continuous_zeroSliceOctahedralScalarPlaquette y)
  have hm48_oct :=
    (coarseCubicAndOctahedralGlueball_2pow_coercivity_and_allTime_poly_survival hN k).2.2
      heven (hM2 0) hM3s hβ_thr hlog hy0
  have hfl1_oct :
      a_2k / (10368 * (N : ℝ) ^ 2 * β ^ 2) ≤
        wilsonExpectation N Lk β
          (fun U => (F_oct U - foldedTransfer Mfine 0 β F_oct U) ^ 2) := by
    have hf := hm48_oct.2.1.2.1
    have hlhs :
        ((2 : ℝ) ^ k) * (((N : ℝ) ^ 2 - 1) / (10368 * (N : ℝ) ^ 2 * β ^ 2)) =
          a_2k / (10368 * (N : ℝ) ^ 2 * β ^ 2) := by
      dsimp only [a_2k]; ring
    rwa [hlhs] at hf
  have hvar_oct : wilsonVariance N Lk β F_oct ≤ b_oct / (10368 * (N : ℝ) ^ 2 * β ^ 2) := by
    have hv := hm48_oct.2.1.2.2.2.2
    rw [hm46_os.1.2.1] at hv
    have hrhs :
        (2 * ((256 : ℝ) ^ k) * Real.exp (stage1CancelRate N)) / β ^ 2 =
          b_oct / (10368 * (N : ℝ) ^ 2 * β ^ 2) := by
      dsimp only [b_oct]
      field_simp [ne_of_gt hNr_pos, ne_of_gt hβ_pos]
      ring
    rwa [hrhs] at hv
  exact (sqrt_one_sub_scaled_ratio_bounds_m52 ha_2k_pos hab_oct
    (by positivity : 0 < 10368 * (N : ℝ) ^ 2 * β ^ 2)
    hvar_oct (hfl1_oct.trans hmono_oct)).2.2

/-- **Section 2 Public Theorem — Exact `w_0` Boundary-Covariance Equivalence, Zero-Loss
Intermediate-Scale Fine-Collar Amplification (`2^r → 2^k`, `1 ≤ r ≤ k`), and Unconditional
`β`-Independent (`β^{-2}`-Cancelled) `blockFoldedTransfer` Conditional-Variance Ratio Coercivity
Across All Collar Thicknesses `ℓ ≥ 1`**:
1. **Exact `w_0 = boltzmannWeight β` Equivalence & Upward `q`-Monotonicity**:
   - `HasCoarseSpatialBoundaryCovarianceDecay N L M₀ s₁ s₂ (boltzmannWeight β) q ↔ HasSpatialBoundarySliceCovarianceDecay N L M₀ s₁ s₂ β q`;
   - `0 ≤ q₁ → q₁ ≤ q₂ → HasSpatialCollarConditionalVarianceFloor N L M k ℓ β q₁ → HasSpatialCollarConditionalVarianceFloor N L M k ℓ β q₂`.
2. **Zero-Loss Amplification of Fine-Lattice `HasSpatialCollarConditionalVarianceFloor` from
   Intermediate Dyadic Thickness `2^r` (`1 ≤ r ≤ k`) to Physical Thickness `2^k`**:
   If `HasSpatialCollarConditionalVarianceFloor` holds at dyadic thickness `2^r` (`1 ≤ r ≤ k`) on
   `(rgScaleLattice k M, β)` with factor `0 < q_r < 1`, then letting `q_RG := q_r^{2^{k - r}}`:
   - `HasBlockTransferContraction`, `HasSpatialCollarConditionalVarianceFloor` at thickness `2^k`,
     and step-by-step + antipodal `HasCoarseSpatialBoundaryCovarianceDecay` on `w_k` hold with
     `0 < q_RG < 1`;
   - Coarse zero-slice observables decay as `C^{w_k}_O(τ) ≤ q_RG^τ Var_{w_k}(O)` (`τ ≤ M₀`) with
     bounded 4D temporal & mass-tilted susceptibilities, while **microscopic `1 × 1` fine-lattice**
     observables decay as
     `C_F(2 t) ≤ C_F(0) · exp(-((-ln q_r) / 2^r) · (2 t))` (`t ≤ 2^{k - 1} M₀`), so
     `q_r ≤ exp(-γ_phys · (2^r a))` yields **factor-2-free, `d_RG`-free** physical-rate `γ_phys`
     clustering simultaneously on both coarse `(M, w_k)` and microscopic `(rgScaleLattice k M, β)`.
3. **Pythagorean `ℓ`-Monotonicity & Unconditional `β`-Independent (`e^{-12β}`-Free, `β^{-2}`-Cancelled),
   4D-Volume-Uniform Conditional-Variance Ratio Coercivity Across All `1 ≤ ℓ ≤ 2^k M_half 0`**:
   - Every continuous `h` supported on `IsPastFoldedLink Mfine k₀` (`1 ≤ ℓ`, `k₀ + ℓ ≤ Mfine`)
     satisfies `𝔼_β[(h - foldedTransfer Mfine k₀ β h)²] ≤ 𝔼_β[(h - blockFoldedTransfer Mfine k₀ β ℓ h)²]`;
   - For `2 ≤ N` and every `k : ℕ`, `0 < q_sp(N, k) < 1`, `0 < q_cub(N, k) < 1`, and
     `0 < q_oct(N, k) < 1`, and across all `β ≥ constructiveMultiscaleThreshold N k`,
     `ln β ≤ rgScaleLattice k M i.succ`, `y 0 = 0`, and **all** collar thicknesses
     `1 ≤ ℓ ≤ 2^k · M_half 0`, pulled-back `F_sp`, `F_cub`, and `F_oct` satisfy
     `(1 - q(N, k)²) Var_β(F) ≤ 𝔼_β[(F - blockFoldedTransfer (2^k M_half 0) 0 β ℓ F)²]`. -/
theorem intermediateScale_fineCollar_amplification_and_betaFree_varianceRatio_coercivity
    {N : ℕ} :
    ((∀ {L : Fin 4 → ℕ} [∀ α, NeZero (L α)] (M₀ s₁ s₂ : ℕ) (β q : ℝ),
        HasCoarseSpatialBoundaryCovarianceDecay N L M₀ s₁ s₂
            (boltzmannWeight (N := N) (L := L) β) q ↔
          HasSpatialBoundarySliceCovarianceDecay N L M₀ s₁ s₂ β q) ∧
      (∀ {L : Fin 4 → ℕ} [∀ α, NeZero (L α)] {M k ℓ : ℕ} {β q₁ q₂ : ℝ},
        0 ≤ q₁ → q₁ ≤ q₂ →
          HasSpatialCollarConditionalVarianceFloor N L M k ℓ β q₁ →
          HasSpatialCollarConditionalVarianceFloor N L M k ℓ β q₂)) ∧
    (∀ {r k : ℕ}, 1 ≤ r → r ≤ k →
      ∀ {M : Fin 4 → ℕ} [∀ α, NeZero (M α)] {M₀ : ℕ},
        M 0 = 2 * M₀ → 2 ≤ M₀ →
        ∀ {β q_r : ℝ}, 0 < q_r → q_r < 1 →
          (∀ s : ℕ, s < 2 ^ (k - r) * M₀ →
            HasSpatialCollarConditionalVarianceFloor N (rgScaleLattice k M)
              (2 ^ k * M₀) (s * 2 ^ r) (2 ^ r) β q_r) →
          let Lk := rgScaleLattice k M
          let wk := iteratedPushWeight k (boltzmannWeight (N := N) (L := Lk) β)
          let q_RG : ℝ := q_r ^ (2 ^ (k - r))
          (0 < q_RG ∧ q_RG < 1 ∧
            HasBlockTransferContraction N Lk (2 ^ k * M₀) (2 ^ r) β q_r ∧
            HasBlockTransferContraction N Lk (2 ^ k * M₀) (2 ^ k) β q_RG ∧
            (∀ s : ℕ, s < M₀ →
              HasSpatialCollarConditionalVarianceFloor N Lk
                (2 ^ k * M₀) (s * 2 ^ k) (2 ^ k) β q_RG) ∧
            (∀ s : ℕ, s < M₀ →
              HasCoarseSpatialBoundaryCovarianceDecay N M M₀ s (s + 1) wk q_RG) ∧
            (∀ m : ℕ, 1 ≤ m → m ≤ M₀ →
              HasCoarseSpatialBoundaryCovarianceDecay N M M₀ 0 m wk (q_RG ^ m))) ∧
          (∀ {O : GaugeConfig N M → ℝ},
            IsZeroSliceSpatialObservable O →
            Continuous O →
            (∀ {τ : ℕ}, τ ≤ M₀ →
              0 ≤ weightedConnectedCorrelator wk O τ ∧
              weightedConnectedCorrelator wk O τ ≤ q_RG ^ τ * weightedVariance wk O) ∧
            (0 ≤ β →
              (∀ (γ : Site4D M → SUN N) (V : GaugeConfig N M), O (gaugeTransform γ V) = O V) →
              coarseTemporalSusceptibility wk O ≤
                ((1 + q_RG) / (1 - q_RG)) * weightedVariance wk O ∧
              ∀ {μ_RG : ℝ}, 0 ≤ μ_RG → μ_RG < -Real.log q_RG →
                coarseMassTiltedSusceptibility wk μ_RG O ≤
                  ((1 + Real.exp μ_RG * q_RG) / (1 - Real.exp μ_RG * q_RG)) *
                    weightedVariance wk O)) ∧
          (∀ {F : GaugeConfig N Lk → ℝ},
            IsZeroSliceSpatialObservable F →
            Continuous F →
            ∀ {t : ℕ}, t ≤ 2 ^ (k - 1) * M₀ →
              0 ≤ sliceConnectedCorrelator N Lk β F (2 * t) ∧
              sliceConnectedCorrelator N Lk β F (2 * t) ≤
                sliceConnectedCorrelator N Lk β F 0 *
                  Real.exp (-((-Real.log q_r) / ((2 ^ r : ℕ) : ℝ)) * ((2 * t : ℕ) : ℝ))) ∧
          (∀ {γ_phys a : ℝ}, 0 ≤ a →
            q_r ≤ Real.exp (-γ_phys * (((2 ^ r : ℕ) : ℝ) * a)) →
            (∀ {O : GaugeConfig N M → ℝ},
              IsZeroSliceSpatialObservable O →
              Continuous O →
              ∀ {τ : ℕ}, τ ≤ M₀ →
                weightedConnectedCorrelator wk O τ ≤
                  Real.exp (-γ_phys * (((2 ^ k * τ : ℕ) : ℝ) * a)) * weightedVariance wk O) ∧
            (∀ {F : GaugeConfig N Lk → ℝ},
              IsZeroSliceSpatialObservable F →
              Continuous F →
              ∀ {t : ℕ}, t ≤ 2 ^ (k - 1) * M₀ →
                sliceConnectedCorrelator N Lk β F (2 * t) ≤
                  sliceConnectedCorrelator N Lk β F 0 *
                    Real.exp (-γ_phys * (((2 * t : ℕ) : ℝ) * a))))) ∧
    ((∀ {L : Fin 4 → ℕ} [∀ α, NeZero (L α)] {Mfine k₀ ℓ : ℕ},
        L 0 = 2 * Mfine → 1 ≤ ℓ → k₀ + ℓ ≤ Mfine →
        ∀ (β : ℝ) {h : GaugeConfig N L → ℝ}, Continuous h →
          (∀ U₁ U₂ : GaugeConfig N L,
            (∀ e : Link4D L, IsPastFoldedLink Mfine k₀ e → U₁ e = U₂ e) → h U₁ = h U₂) →
          wilsonExpectation N L β (fun U => (h U - foldedTransfer Mfine k₀ β h U) ^ 2) ≤
            wilsonExpectation N L β
              (fun U => (h U - blockFoldedTransfer Mfine k₀ β ℓ h U) ^ 2)) ∧
      (2 ≤ N → ∀ (k : ℕ),
        0 < spatialPlaquetteCollarContractionFactor N k ∧
        spatialPlaquetteCollarContractionFactor N k < 1 ∧
        0 < cubicGlueballCollarContractionFactor N k ∧
        cubicGlueballCollarContractionFactor N k < 1 ∧
        0 < octahedralGlueballCollarContractionFactor N k ∧
        octahedralGlueballCollarContractionFactor N k < 1 ∧
        ∀ {M M_half : Fin 4 → ℕ} [∀ α, NeZero (M α)],
          (∀ α : Fin 4, M α = 2 * M_half α) →
          (∀ α : Fin 4, 2 ≤ M_half α) →
          ∀ {β : ℝ}, constructiveMultiscaleThreshold N k ≤ β →
          (∀ i : Fin 3, Real.log β ≤ ((rgScaleLattice k M i.succ : ℕ) : ℝ)) →
          ∀ {y : Site4D M}, y 0 = 0 →
          ∀ {ℓ : ℕ}, 1 ≤ ℓ → ℓ ≤ 2 ^ k * M_half 0 →
            let Lk := rgScaleLattice k M
            let Mfine := 2 ^ k * M_half 0
            let F_sp : GaugeConfig N Lk → ℝ :=
              zeroSliceSpatialPlaquette (N := N) y ∘ pureRGDecimate k
            let F_cub : GaugeConfig N Lk → ℝ :=
              zeroSliceCubicScalarPlaquette (N := N) y ∘ pureRGDecimate k
            let F_oct : GaugeConfig N Lk → ℝ :=
              zeroSliceOctahedralScalarPlaquette (N := N) y ∘ pureRGDecimate k
            (1 - (spatialPlaquetteCollarContractionFactor N k) ^ 2) * wilsonVariance N Lk β F_sp ≤
              wilsonExpectation N Lk β
                (fun U => (F_sp U - blockFoldedTransfer Mfine 0 β ℓ F_sp U) ^ 2) ∧
            (1 - (cubicGlueballCollarContractionFactor N k) ^ 2) * wilsonVariance N Lk β F_cub ≤
              wilsonExpectation N Lk β
                (fun U => (F_cub U - blockFoldedTransfer Mfine 0 β ℓ F_cub U) ^ 2) ∧
            ((∀ i : Fin 3, 3 ≤ M_half i.succ) →
              (1 - (octahedralGlueballCollarContractionFactor N k) ^ 2) *
                  wilsonVariance N Lk β F_oct ≤
                wilsonExpectation N Lk β
                  (fun U => (F_oct U - blockFoldedTransfer Mfine 0 β ℓ F_oct U) ^ 2)))) :=
  ⟨⟨fun {_L} _ M₀ s₁ s₂ β q =>
      hasCoarseSpatialBoundaryCovarianceDecay_boltzmannWeight_iff_m52 M₀ s₁ s₂ β q,
    fun {_L} _ {_M _k _ℓ _β _q₁ _q₂} hq₁ hq₁₂ hcol =>
      hasSpatialCollarConditionalVarianceFloor_mono_m52 hq₁ hq₁₂ hcol⟩,
   fun {_r _k} hr1 hrk {_M} _ {_M₀} hev hM₀ {_β _qr} hpos hlt1 hcol =>
      intermediateScale_fineCollar_amplification_m52 hr1 hrk hev hM₀ hpos hlt1 hcol,
   ⟨fun {_L} _ {_Mf _k₀ _ℓ} hev hℓ1 hkℓ β {_h} hh hs =>
      wilsonExpectation_foldedTransfer_le_blockFoldedTransfer_m52 hev hℓ1 hkℓ β hh hs,
    fun hN k => canonicalGlueballs_betaFree_collarVarianceRatio_m52 hN k⟩⟩

/-! ## Section 3: Dynamic-Hypothesis-Free Continuum Mass-Gap Bridge from Intermediate-Scale
Fine-Collar Coercivity and Purely Static Equal-Time (`t = 0`) Coarse `0^{++}` Variance Scaling -/

private theorem nat_le_two_pow_mul_m52 (k m : ℕ) (hm1 : 1 ≤ m) :
    k ≤ 2 ^ k * m := by
  have hk_pow : k ≤ 2 ^ k := by
    induction k with
    | zero => decide
    | succ j ih =>
        have hp1 : 1 ≤ 2 ^ j := Nat.one_le_pow j 2 (by decide)
        rw [pow_succ']
        omega
  calc k ≤ 2 ^ k := hk_pow
    _ = 2 ^ k * 1 := (Nat.mul_one _).symm
    _ ≤ 2 ^ k * m := Nat.mul_le_mul_left (2 ^ k) hm1

private theorem spIsoTorus_two_mul_m52 (M₀ M_s : ℕ) (α : Fin 4) :
    spIsoTorus (2 * M₀) (2 * M_s) α = 2 * spIsoTorus M₀ M_s α := by
  rcases α with ⟨m, hm⟩
  cases m <;> simp [spIsoTorus]

private theorem spIsoTorus_succ_m52 (M₀ M_s : ℕ) (i : Fin 3) :
    spIsoTorus M₀ M_s i.succ = M_s := by
  rcases i with ⟨m, hm⟩
  cases m <;> simp [spIsoTorus]

private theorem real_log_le_self_of_pos_m52 {y : ℝ} (hy : 0 < y) :
    Real.log y ≤ y := by
  have h1 : y ≤ Real.exp y :=
    le_trans (by linarith : y ≤ y + 1) (Real.add_one_le_exp y)
  have h2 := Real.log_le_log hy h1
  rwa [Real.log_exp] at h2

private theorem continuumTrajectory_autoGeometry_and_logLattice_m52
    {N : ℕ} (hN : 2 ≤ N) {Λ_L d_RG : ℝ} (hΛ : 0 < Λ_L) (hd_RG : 0 < d_RG)
    {βseq : ℕ → ℝ} (hβ_top : Tendsto βseq atTop atTop)
    (M0_seq Ms_seq : ℕ → ℕ) [∀ n, NeZero (M0_seq n)] [∀ n, NeZero (Ms_seq n)]
    (hphys_time :
      Tendsto
        (fun n =>
          ((2 ^ (dyadicPhysicalRGScale d_RG (twoLoopLatticeSpacing N Λ_L (βseq n))) *
              (2 * M0_seq n) : ℕ) : ℝ) *
            twoLoopLatticeSpacing N Λ_L (βseq n))
        atTop atTop)
    (hphys_space :
      Tendsto
        (fun n =>
          ((2 ^ (dyadicPhysicalRGScale d_RG (twoLoopLatticeSpacing N Λ_L (βseq n))) *
              (2 * Ms_seq n) : ℕ) : ℝ) *
            twoLoopLatticeSpacing N Λ_L (βseq n))
        atTop atTop) :
    let aseq : ℕ → ℝ := fun n => twoLoopLatticeSpacing N Λ_L (βseq n)
    let kseq : ℕ → ℕ := fun n => dyadicPhysicalRGScale d_RG (aseq n)
    let Mseq_c : ℕ → Fin 4 → ℕ := fun n => spIsoTorus (2 * M0_seq n) (2 * Ms_seq n)
    let Lk_seq : ℕ → Fin 4 → ℕ := fun n => rgScaleLattice (kseq n) (Mseq_c n)
    Tendsto kseq atTop atTop ∧
    Tendsto M0_seq atTop atTop ∧
    Tendsto Ms_seq atTop atTop ∧
    (∀ᶠ n in atTop,
      1 ≤ βseq n ∧
      0 < aseq n ∧
      d_RG / 2 < ((2 ^ (kseq n) : ℕ) : ℝ) * aseq n ∧
      ((2 ^ (kseq n) : ℕ) : ℝ) * aseq n ≤ d_RG ∧
      2 ≤ M0_seq n ∧
      3 ≤ Ms_seq n ∧
      ∀ i : Fin 3, Real.log (βseq n) ≤ ((Lk_seq n i.succ : ℕ) : ℝ)) := by
  intro aseq kseq Mseq_c Lk_seq
  have hN1 : 1 ≤ N := by omega
  have hk_top : Tendsto kseq atTop atTop :=
    (dyadicPhysicalRGScale_A1ppCertified_continuum_massGap_bridge (N := N)).1.2.2.1
      hN1 hΛ hd_RG hβ_top
  have ha0 : Tendsto aseq atTop (nhds 0) :=
    (tendsto_twoLoopLatticeSpacing_zero hN1 hΛ).comp hβ_top
  have ha_pos_ev : ∀ᶠ n in atTop, 0 < aseq n :=
    (hβ_top.eventually_gt_atTop 0).mono fun n hβn => twoLoopLatticeSpacing_pos hN1 hΛ hβn
  have hwin_ev : ∀ᶠ n in atTop,
      d_RG / 2 < ((2 ^ (kseq n) : ℕ) : ℝ) * aseq n ∧
        ((2 ^ (kseq n) : ℕ) : ℝ) * aseq n ≤ d_RG :=
    (ha_pos_ev.and ((ha0.eventually (gt_mem_nhds hd_RG)).mono fun _ h => le_of_lt h)).mono
      fun _ ⟨hp, hle⟩ =>
        (dyadicPhysicalRGScale_A1ppCertified_continuum_massGap_bridge (N := N)).1.2.1 hp hle
  have hM0_top : Tendsto M0_seq atTop atTop := by
    rw [Filter.tendsto_atTop]
    intro R
    filter_upwards [hphys_time.eventually_ge_atTop (2 * ((R : ℝ) + 1) * d_RG), hwin_ev]
      with n hpt hwn
    have hprod : ((2 ^ (kseq n) * (2 * M0_seq n) : ℕ) : ℝ) * aseq n =
        (2 * (M0_seq n : ℝ)) * (((2 ^ (kseq n) : ℕ) : ℝ) * aseq n) := by
      push_cast; ring
    have hle_d :
        (2 * (M0_seq n : ℝ)) * (((2 ^ (kseq n) : ℕ) : ℝ) * aseq n) ≤
          (2 * (M0_seq n : ℝ)) * d_RG :=
      mul_le_mul_of_nonneg_left hwn.2 (by positivity)
    have h1 : 2 * ((R : ℝ) + 1) ≤ 2 * (M0_seq n : ℝ) :=
      le_of_mul_le_mul_right (by linarith only [hpt, hprod, hle_d]) hd_RG
    exact_mod_cast (show (R : ℝ) ≤ (M0_seq n : ℝ) by linarith only [h1])
  have hMs_top : Tendsto Ms_seq atTop atTop := by
    rw [Filter.tendsto_atTop]
    intro R
    filter_upwards [hphys_space.eventually_ge_atTop (2 * ((R : ℝ) + 1) * d_RG), hwin_ev]
      with n hps hwn
    have hprod : ((2 ^ (kseq n) * (2 * Ms_seq n) : ℕ) : ℝ) * aseq n =
        (2 * (Ms_seq n : ℝ)) * (((2 ^ (kseq n) : ℕ) : ℝ) * aseq n) := by
      push_cast; ring
    have hle_d :
        (2 * (Ms_seq n : ℝ)) * (((2 ^ (kseq n) : ℕ) : ℝ) * aseq n) ≤
          (2 * (Ms_seq n : ℝ)) * d_RG :=
      mul_le_mul_of_nonneg_left hwn.2 (by positivity)
    have h1 : 2 * ((R : ℝ) + 1) ≤ 2 * (Ms_seq n : ℝ) :=
      le_of_mul_le_mul_right (by linarith only [hps, hprod, hle_d]) hd_RG
    exact_mod_cast (show (R : ℝ) ≤ (Ms_seq n : ℝ) by linarith only [h1])
  -- Automatic `Real.log (βseq n) ≤ ((Lk_seq n i.succ : ℕ) : ℝ)` from 2-loop asymptotic freedom:
  let c_slope : ℝ := (12 * Real.pi ^ 2) / (11 * (N : ℝ) ^ 2 * Real.log 2)
  have hc_slope_pos : 0 < c_slope := by
    dsimp only [c_slope]
    have hNr_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hpi_pos : 0 < Real.pi := Real.pi_pos
    positivity
  let c4 : ℝ := c_slope / 4
  have hc4_pos : 0 < c4 := by dsimp only [c4]; positivity
  have hslope_lim :
      Tendsto (fun n => ((kseq n : ℕ) : ℝ) / βseq n) atTop (nhds c_slope) :=
    ((asymptoticFreedom_dyadicPhysicalRGScale_and_uvPerturbative_antiScreening
      (N := N)).1.2.2.2 hN1 hΛ hd_RG).comp hβ_top
  have hslope_ev :
      ∀ᶠ n in atTop, c_slope / 2 < ((kseq n : ℕ) : ℝ) / βseq n :=
    hslope_lim.eventually (lt_mem_nhds (by linarith only [hc_slope_pos]))
  have hlog_ev :
      ∀ᶠ n in atTop,
        1 ≤ βseq n ∧
        ∀ i : Fin 3, Real.log (βseq n) ≤ ((Lk_seq n i.succ : ℕ) : ℝ) := by
    filter_upwards [hβ_top.eventually_ge_atTop (max 1 ((-Real.log c4) / c4)), hslope_ev]
      with n hβ_max hsl
    have hβ1 : 1 ≤ βseq n := le_trans (le_max_left _ _) hβ_max
    have hβ_pos : 0 < βseq n := lt_of_lt_of_le zero_lt_one hβ1
    have hβ_c4 : (-Real.log c4) / c4 ≤ βseq n := le_trans (le_max_right _ _) hβ_max
    have hneg_log_le : -Real.log c4 ≤ c4 * βseq n := by
      have hm := mul_le_mul_of_nonneg_left hβ_c4 (le_of_lt hc4_pos)
      have hcancel : c4 * ((-Real.log c4) / c4) = -Real.log c4 :=
        mul_div_cancel₀ (-Real.log c4) (ne_of_gt hc4_pos)
      rwa [hcancel] at hm
    have hlog_prod :
        Real.log (c4 * βseq n) = Real.log c4 + Real.log (βseq n) :=
      Real.log_mul (ne_of_gt hc4_pos) (ne_of_gt hβ_pos)
    have hlog_c4β_le : Real.log (c4 * βseq n) ≤ c4 * βseq n :=
      real_log_le_self_of_pos_m52 (mul_pos hc4_pos hβ_pos)
    have hlog_le_c2 : Real.log (βseq n) ≤ (c_slope / 2) * βseq n := by
      have h2c4 : c4 * βseq n + c4 * βseq n = (c_slope / 2) * βseq n := by
        dsimp only [c4]; ring
      linarith only [hlog_prod, hlog_c4β_le, hneg_log_le, h2c4]
    have hc2_lt_k : (c_slope / 2) * βseq n < ((kseq n : ℕ) : ℝ) :=
      (lt_div_iff₀ hβ_pos).mp hsl
    have hlog_le_k : Real.log (βseq n) ≤ ((kseq n : ℕ) : ℝ) :=
      le_trans hlog_le_c2 (le_of_lt hc2_lt_k)
    refine ⟨hβ1, fun i => ?_⟩
    have hMs_pos : 1 ≤ 2 * Ms_seq n := by
      have := NeZero.pos (Ms_seq n)
      omega
    have hk_le_Lk : kseq n ≤ Lk_seq n i.succ := by
      dsimp only [Lk_seq, Mseq_c]
      rw [rgScaleLattice_apply_pow_m52, spIsoTorus_succ_m52]
      exact nat_le_two_pow_mul_m52 (kseq n) (2 * Ms_seq n) hMs_pos
    exact hlog_le_k.trans (Nat.cast_le.mpr hk_le_Lk)
  refine ⟨hk_top, hM0_top, hMs_top, ?_⟩
  filter_upwards [hlog_ev, ha_pos_ev, hwin_ev,
    hM0_top.eventually_ge_atTop 2, hMs_top.eventually_ge_atTop 3]
    with n ⟨hβ1, hlogi⟩ hap ⟨hw1, hw2⟩ hM02 hMs3
  exact ⟨hβ1, hap, hw1, hw2, hM02, hMs3, hlogi⟩

private theorem pow_64_sub_mul_256_eq_m52 {r' k : ℕ} (hr'k : r' ≤ k) :
    4608 * ((64 : ℝ) ^ (k - r')) * ((256 : ℝ) ^ r') =
      2 * (((2 ^ r' : ℕ) : ℝ)) * (2304 * ((64 : ℝ) ^ k) * ((2 : ℝ) ^ r')) := by
  have hk_split : (k - r') + r' = k := Nat.sub_add_cancel hr'k
  have h64 : ((64 : ℝ) ^ k) = ((64 : ℝ) ^ (k - r')) * ((64 : ℝ) ^ r') := by
    conv_lhs => rw [← hk_split, pow_add]
  have h256 : ((256 : ℝ) ^ r') = ((64 : ℝ) ^ r') * ((2 : ℝ) ^ r') * ((2 : ℝ) ^ r') := by
    calc ((256 : ℝ) ^ r')
        = ((64 * 2 * 2 : ℝ) ^ r') := by norm_num
      _ = (((64 * 2 : ℝ) ^ r') * ((2 : ℝ) ^ r')) := mul_pow (64 * 2 : ℝ) 2 r'
      _ = ((64 : ℝ) ^ r') * ((2 : ℝ) ^ r') * ((2 : ℝ) ^ r') := by rw [mul_pow]
  have h2cast : (((2 ^ r' : ℕ) : ℝ)) = ((2 : ℝ) ^ r') := by push_cast; rfl
  rw [h64, h256, h2cast]
  ring

private theorem staticVariance_implies_dirichlet_and_headroom_m52
    {N : ℕ} (hN : 2 ≤ N)
    {Λ_L d_RG K_phys : ℝ} (hΛ : 0 < Λ_L) (hd_RG : 0 < d_RG) (hK : 0 < K_phys)
    {βseq : ℕ → ℝ} (hβ_top : Tendsto βseq atTop atTop)
    (M0_seq Ms_seq : ℕ → ℕ) [∀ n, NeZero (M0_seq n)] [∀ n, NeZero (Ms_seq n)]
    (hphys_time :
      Tendsto
        (fun n =>
          ((2 ^ (dyadicPhysicalRGScale d_RG (twoLoopLatticeSpacing N Λ_L (βseq n))) *
              (2 * M0_seq n) : ℕ) : ℝ) *
            twoLoopLatticeSpacing N Λ_L (βseq n))
        atTop atTop)
    (hphys_space :
      Tendsto
        (fun n =>
          ((2 ^ (dyadicPhysicalRGScale d_RG (twoLoopLatticeSpacing N Λ_L (βseq n))) *
              (2 * Ms_seq n) : ℕ) : ℝ) *
            twoLoopLatticeSpacing N Λ_L (βseq n))
        atTop atTop) :
    let aseq : ℕ → ℝ := fun n => twoLoopLatticeSpacing N Λ_L (βseq n)
    let kseq : ℕ → ℕ := fun n => dyadicPhysicalRGScale d_RG (aseq n)
    let Mseq_c : ℕ → Fin 4 → ℕ := fun n => spIsoTorus (2 * M0_seq n) (2 * Ms_seq n)
    let Lk_seq : ℕ → Fin 4 → ℕ := fun n => rgScaleLattice (kseq n) (Mseq_c n)
    let wk_seq : ∀ n, GaugeConfig N (Mseq_c n) → ℝ := fun n =>
      iteratedPushWeight (kseq n) (boltzmannWeight (N := N) (L := Lk_seq n) (βseq n))
    let O_oct : ∀ n, GaugeConfig N (Mseq_c n) → ℝ := fun n =>
      zeroSliceOctahedralScalarPlaquette (0 : Site4D (Mseq_c n))
    let V_ceil : ℕ → ℝ := fun n =>
      (2 * ((256 : ℝ) ^ (kseq n)) * Real.exp (stage1CancelRate N)) / (βseq n) ^ 2
    let V_dRG_floor : ℕ → ℝ := fun n =>
      (4608 * ((128 : ℝ) ^ (kseq n)) * Real.exp (stage1CancelRate N / 6)) /
        (K_phys * d_RG * (βseq n) ^ 2)
    (∀ (r'_seq : ℕ → ℕ),
      (∀ᶠ n in atTop, r'_seq n ≤ kseq n) →
      (∀ᶠ n in atTop,
        staticGlueballVarianceDirichletFloor N (kseq n) (r'_seq n) K_phys (aseq n) (βseq n) ≤
          weightedVariance (wk_seq n) (O_oct n)) →
      ∀ᶠ n in atTop,
        coarseUnitStepDirichletEnergy
          (iteratedPushWeight (r'_seq n)
            (boltzmannWeight (N := N)
              (L := rgScaleLattice (r'_seq n)
                (rgScaleLattice (kseq n - r'_seq n) (Mseq_c n)))
              (βseq n)))
          (O_oct n ∘ pureRGDecimate (kseq n - r'_seq n)) ≤
        2 * (K_phys * (((2 ^ (r'_seq n) : ℕ) : ℝ) * aseq n)) *
          weightedVariance (wk_seq n) (O_oct n)) ∧
    (∀ᶠ n in atTop,
      staticGlueballVarianceDirichletFloor N (kseq n) 0 K_phys (aseq n) (βseq n) ≤
        V_dRG_floor n) ∧
    (∀ᶠ n in atTop,
      V_ceil n / V_dRG_floor n =
        ((K_phys * d_RG * Real.exp ((5 / 6 : ℝ) * stage1CancelRate N)) / 2304) *
          ((2 : ℝ) ^ (kseq n))) ∧
    Tendsto (fun n => V_ceil n / V_dRG_floor n) atTop atTop ∧
    (∀ᶠ n in atTop,
      staticGlueballVarianceDirichletFloor N (kseq n) 0 K_phys (aseq n) (βseq n) < V_ceil n) := by
  intro aseq kseq Mseq_c Lk_seq wk_seq O_oct V_ceil V_dRG_floor
  rcases continuumTrajectory_autoGeometry_and_logLattice_m52 hN hΛ hd_RG hβ_top M0_seq Ms_seq
    hphys_time hphys_space with ⟨hk_top, _, _, hauto_ev⟩
  -- 1. Static variance bound at `r'_seq n ≤ kseq n` implies dynamic intermediate Dirichlet bound:
  have hdir_of_static :
      ∀ (r'_seq : ℕ → ℕ),
        (∀ᶠ n in atTop, r'_seq n ≤ kseq n) →
        (∀ᶠ n in atTop,
          staticGlueballVarianceDirichletFloor N (kseq n) (r'_seq n) K_phys (aseq n) (βseq n) ≤
            weightedVariance (wk_seq n) (O_oct n)) →
        ∀ᶠ n in atTop,
          coarseUnitStepDirichletEnergy
            (iteratedPushWeight (r'_seq n)
              (boltzmannWeight (N := N)
                (L := rgScaleLattice (r'_seq n)
                  (rgScaleLattice (kseq n - r'_seq n) (Mseq_c n)))
                (βseq n)))
            (O_oct n ∘ pureRGDecimate (kseq n - r'_seq n)) ≤
          2 * (K_phys * (((2 ^ (r'_seq n) : ℕ) : ℝ) * aseq n)) *
            weightedVariance (wk_seq n) (O_oct n) := by
    intro r'_seq hr'_ev hstat_ev
    filter_upwards [hauto_ev, hr'_ev, hstat_ev] with n hauto hr'k hstat
    rcases hauto with ⟨hβ1, ha_pos, _, _, hM02, hMs3, hlogi⟩
    have hβ_pos : 0 < βseq n := lt_of_lt_of_le zero_lt_one hβ1
    let M_half_n : Fin 4 → ℕ := spIsoTorus (M0_seq n) (Ms_seq n)
    have heven_n : ∀ α : Fin 4, Mseq_c n α = 2 * M_half_n α :=
      fun α => spIsoTorus_two_mul_m52 (M0_seq n) (Ms_seq n) α
    have hMh2_n : ∀ α : Fin 4, 2 ≤ M_half_n α := by
      intro α; dsimp only [M_half_n]; fin_cases α
      · exact hM02
      · change 2 ≤ Ms_seq n; omega
      · change 2 ≤ Ms_seq n; omega
      · change 2 ≤ Ms_seq n; omega
    have hk_add : (kseq n - r'_seq n) + r'_seq n = kseq n := Nat.sub_add_cancel hr'k
    have hlog_add :
        ∀ i : Fin 3,
          Real.log (βseq n) ≤
            ((rgScaleLattice ((kseq n - r'_seq n) + r'_seq n) (Mseq_c n) i.succ : ℕ) : ℝ) := by
      intro i
      rw [hk_add]
      exact hlogi i
    have hsec1 :=
      ((intermediateScale_canonical_dirichlet_le_m52 hN (kseq n - r'_seq n) (r'_seq n)
        heven_n hMh2_n hβ1 hlog_add).1 (0 : Site4D (Mseq_c n))).2.2
    have ha_pos' : 0 < aseq n := ha_pos
    have hfac_pos : 0 ≤ 2 * (K_phys * (((2 ^ (r'_seq n) : ℕ) : ℝ) * aseq n)) := by
      positivity
    have hmul_stat := mul_le_mul_of_nonneg_left hstat hfac_pos
    have halg :
        2 * (K_phys * (((2 ^ (r'_seq n) : ℕ) : ℝ) * aseq n)) *
            staticGlueballVarianceDirichletFloor N (kseq n) (r'_seq n) K_phys (aseq n) (βseq n) =
          (4608 * ((64 : ℝ) ^ (kseq n - r'_seq n)) * ((256 : ℝ) ^ (r'_seq n)) *
            Real.exp (stage1CancelRate N / 6)) / (βseq n) ^ 2 := by
      unfold staticGlueballVarianceDirichletFloor
      rw [pow_64_sub_mul_256_eq_m52 hr'k]
      field_simp [ne_of_gt hK, ne_of_gt ha_pos', ne_of_gt hβ_pos]
    rw [halg] at hmul_stat
    exact hsec1.trans hmul_stat
  -- 2. `staticGlueballVarianceDirichletFloor N (kseq n) 0 K_phys (aseq n) (βseq n) ≤ V_dRG_floor n`:
  have hfloor_le_dRG :
      ∀ᶠ n in atTop,
        staticGlueballVarianceDirichletFloor N (kseq n) 0 K_phys (aseq n) (βseq n) ≤
          V_dRG_floor n := by
    filter_upwards [hauto_ev] with n ⟨hβ1, ha_pos, hwin_lo, _, _, _, _⟩
    have hβ_pos : 0 < βseq n := lt_of_lt_of_le zero_lt_one hβ1
    have h2k_cast : (((2 ^ (kseq n) : ℕ) : ℝ)) = ((2 : ℝ) ^ (kseq n)) := by push_cast; rfl
    have h128 : ((128 : ℝ) ^ (kseq n)) = ((64 : ℝ) ^ (kseq n)) * ((2 : ℝ) ^ (kseq n)) := by
      calc ((128 : ℝ) ^ (kseq n)) = ((64 * 2 : ℝ) ^ (kseq n)) := by norm_num
        _ = ((64 : ℝ) ^ (kseq n)) * ((2 : ℝ) ^ (kseq n)) := mul_pow 64 2 (kseq n)
    have hd_le : d_RG ≤ 2 * ((2 : ℝ) ^ (kseq n)) * aseq n := by
      rw [h2k_cast] at hwin_lo
      linarith only [hwin_lo]
    have hdenom_le :
        K_phys * d_RG * (βseq n) ^ 2 ≤
          2 * ((2 : ℝ) ^ (kseq n)) * (K_phys * aseq n * (βseq n) ^ 2) := by
      have hm := mul_le_mul_of_nonneg_left hd_le (le_of_lt hK)
      have hm2 := mul_le_mul_of_nonneg_right hm (sq_nonneg (βseq n))
      linarith only [hm2,
        (by ring : (K_phys * (2 * ((2 : ℝ) ^ (kseq n)) * aseq n)) * (βseq n) ^ 2 =
          2 * ((2 : ℝ) ^ (kseq n)) * (K_phys * aseq n * (βseq n) ^ 2))]
    unfold staticGlueballVarianceDirichletFloor
    dsimp only [V_dRG_floor]
    have ha_pos' : 0 < aseq n := ha_pos
    have h2k_ne : ((2 : ℝ) ^ (kseq n)) ≠ 0 := by positivity
    have hlhs_eq :
        (2304 * ((64 : ℝ) ^ (kseq n)) * ((2 : ℝ) ^ 0) * Real.exp (stage1CancelRate N / 6)) /
            (K_phys * aseq n * (βseq n) ^ 2) =
          (4608 * ((128 : ℝ) ^ (kseq n)) * Real.exp (stage1CancelRate N / 6)) /
            (2 * ((2 : ℝ) ^ (kseq n)) * (K_phys * aseq n * (βseq n) ^ 2)) := by
      rw [pow_zero, h128]
      field_simp [h2k_ne, ne_of_gt hK, ne_of_gt ha_pos', ne_of_gt hβ_pos]
      ring
    rw [hlhs_eq]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) hdenom_le
  -- 3. Exact `2^{k_n}` exponential headroom ratio `V_ceil n / V_dRG_floor n`:
  have hratio_eq :
      ∀ᶠ n in atTop,
        V_ceil n / V_dRG_floor n =
          ((K_phys * d_RG * Real.exp ((5 / 6 : ℝ) * stage1CancelRate N)) / 2304) *
            ((2 : ℝ) ^ (kseq n)) := by
    filter_upwards [hauto_ev] with n ⟨hβ1, _, _, _, _, _, _⟩
    have hβ_pos : 0 < βseq n := lt_of_lt_of_le zero_lt_one hβ1
    have h256 : ((256 : ℝ) ^ (kseq n)) = ((2 : ℝ) ^ (kseq n)) * ((128 : ℝ) ^ (kseq n)) := by
      calc ((256 : ℝ) ^ (kseq n)) = ((2 * 128 : ℝ) ^ (kseq n)) := by norm_num
        _ = ((2 : ℝ) ^ (kseq n)) * ((128 : ℝ) ^ (kseq n)) := mul_pow 2 128 (kseq n)
    have hexp_split :
        Real.exp (stage1CancelRate N) =
          Real.exp ((5 / 6 : ℝ) * stage1CancelRate N) * Real.exp (stage1CancelRate N / 6) := by
      rw [← Real.exp_add]
      congr 1
      ring
    have h128_ne : ((128 : ℝ) ^ (kseq n)) ≠ 0 := by positivity
    have hexp6_ne : Real.exp (stage1CancelRate N / 6) ≠ 0 := ne_of_gt (Real.exp_pos _)
    dsimp only [V_ceil, V_dRG_floor]
    rw [h256, hexp_split]
    field_simp [h128_ne, hexp6_ne, ne_of_gt hK, ne_of_gt hd_RG, ne_of_gt hβ_pos]
    ring
  have hratio_top : Tendsto (fun n => V_ceil n / V_dRG_floor n) atTop atTop := by
    let C_hd : ℝ := (K_phys * d_RG * Real.exp ((5 / 6 : ℝ) * stage1CancelRate N)) / 2304
    have hChd_pos : 0 < C_hd := by dsimp only [C_hd]; positivity
    rw [Filter.tendsto_atTop]
    intro R
    have hN_nat : ∃ K0 : ℕ, (max R 0) / C_hd ≤ (K0 : ℝ) := exists_nat_ge ((max R 0) / C_hd)
    rcases hN_nat with ⟨K0, hK0⟩
    filter_upwards [hratio_eq, hk_top.eventually_ge_atTop K0] with n hreq hk_ge
    rw [hreq]
    change R ≤ C_hd * ((2 : ℝ) ^ (kseq n))
    have hk_pow : (K0 : ℝ) ≤ ((2 : ℝ) ^ (kseq n)) := by
      have h1 : K0 ≤ 2 ^ (kseq n) :=
        le_trans hk_ge (by simpa only [Nat.mul_one] using
          nat_le_two_pow_mul_m52 (kseq n) 1 le_rfl)
      have h2 : (K0 : ℝ) ≤ ((2 ^ (kseq n) : ℕ) : ℝ) := Nat.cast_le.mpr h1
      push_cast at h2
      exact h2
    have hm := mul_le_mul_of_nonneg_left (le_trans hK0 hk_pow) (le_of_lt hChd_pos)
    have hcancel : C_hd * ((max R 0) / C_hd) = max R 0 :=
      mul_div_cancel₀ (max R 0) (ne_of_gt hChd_pos)
    rw [hcancel] at hm
    exact le_trans (le_max_left R 0) hm
  have hstrict_lt :
      ∀ᶠ n in atTop,
        staticGlueballVarianceDirichletFloor N (kseq n) 0 K_phys (aseq n) (βseq n) < V_ceil n := by
    filter_upwards [hauto_ev, hfloor_le_dRG, hratio_top.eventually_gt_atTop 1]
      with n ⟨hβ1, _, _, _, _, _, _⟩ hfl hgt1
    have hβ_pos : 0 < βseq n := lt_of_lt_of_le zero_lt_one hβ1
    have hVd_pos : 0 < V_dRG_floor n := by
      dsimp only [V_dRG_floor]; positivity
    have hVd_lt : V_dRG_floor n < V_ceil n := by
      have hm := (lt_div_iff₀ hVd_pos).mp hgt1
      linarith only [hm]
    exact lt_of_le_of_lt hfl hVd_lt
  exact ⟨hdir_of_static, hfloor_le_dRG, hratio_eq, hratio_top, hstrict_lt⟩

private theorem fineCollar_to_physicalCoarseAntipodal_ev_m52
    {N : ℕ} (hN : 2 ≤ N)
    {Λ_L d_RG γ_phys : ℝ} (hΛ : 0 < Λ_L) (hd_RG : 0 < d_RG) (hγ : 0 < γ_phys)
    {βseq : ℕ → ℝ} (hβ_top : Tendsto βseq atTop atTop)
    (M0_seq Ms_seq : ℕ → ℕ) [∀ n, NeZero (M0_seq n)] [∀ n, NeZero (Ms_seq n)]
    (r_seq : ℕ → ℕ) (q_seq : ℕ → ℝ)
    (hphys_time :
      Tendsto
        (fun n =>
          ((2 ^ (dyadicPhysicalRGScale d_RG (twoLoopLatticeSpacing N Λ_L (βseq n))) *
              (2 * M0_seq n) : ℕ) : ℝ) *
            twoLoopLatticeSpacing N Λ_L (βseq n))
        atTop atTop)
    (hphys_space :
      Tendsto
        (fun n =>
          ((2 ^ (dyadicPhysicalRGScale d_RG (twoLoopLatticeSpacing N Λ_L (βseq n))) *
              (2 * Ms_seq n) : ℕ) : ℝ) *
            twoLoopLatticeSpacing N Λ_L (βseq n))
        atTop atTop)
    (hfine_collar :
      ∀ᶠ n in atTop,
        1 ≤ r_seq n ∧
        r_seq n ≤ dyadicPhysicalRGScale d_RG (twoLoopLatticeSpacing N Λ_L (βseq n)) ∧
        0 ≤ q_seq n ∧
        q_seq n ≤
          Real.exp (-γ_phys * (((2 ^ (r_seq n) : ℕ) : ℝ) *
            twoLoopLatticeSpacing N Λ_L (βseq n))) ∧
        ∀ s : ℕ,
          s < 2 ^ (dyadicPhysicalRGScale d_RG (twoLoopLatticeSpacing N Λ_L (βseq n)) - r_seq n) *
              M0_seq n →
            HasSpatialCollarConditionalVarianceFloor N
              (rgScaleLattice
                (dyadicPhysicalRGScale d_RG (twoLoopLatticeSpacing N Λ_L (βseq n)))
                (spIsoTorus (2 * M0_seq n) (2 * Ms_seq n)))
              (2 ^ (dyadicPhysicalRGScale d_RG (twoLoopLatticeSpacing N Λ_L (βseq n))) *
                M0_seq n)
              (s * 2 ^ (r_seq n)) (2 ^ (r_seq n)) (βseq n) (q_seq n)) :
    let aseq : ℕ → ℝ := fun n => twoLoopLatticeSpacing N Λ_L (βseq n)
    let kseq : ℕ → ℕ := fun n => dyadicPhysicalRGScale d_RG (aseq n)
    let Mseq_c : ℕ → Fin 4 → ℕ := fun n => spIsoTorus (2 * M0_seq n) (2 * Ms_seq n)
    let η_k : ℕ → ℝ := fun n => γ_phys * (((2 ^ (kseq n) : ℕ) : ℝ) * aseq n)
    ∀ᶠ n in atTop,
      kseq n ≤ kseq n ∧
      γ_phys * (((2 ^ (kseq n) : ℕ) : ℝ) * aseq n) ≤ η_k n ∧
      HasCoarseSpatialBoundaryCovarianceDecay N
        (rgScaleLattice (kseq n - kseq n) (Mseq_c n))
        (2 ^ (kseq n - kseq n) * M0_seq n) 0 (2 ^ (kseq n - kseq n) * M0_seq n)
        (iteratedPushWeight (kseq n)
          (boltzmannWeight (N := N)
            (L := rgScaleLattice (kseq n)
              (rgScaleLattice (kseq n - kseq n) (Mseq_c n)))
            (βseq n)))
        ((Real.exp (-η_k n)) ^ (2 ^ (kseq n - kseq n) * M0_seq n)) := by
  intro aseq kseq Mseq_c η_k
  rcases continuumTrajectory_autoGeometry_and_logLattice_m52 hN hΛ hd_RG hβ_top M0_seq Ms_seq
    hphys_time hphys_space with ⟨_, _, _, hauto_ev⟩
  filter_upwards [hauto_ev, hfine_collar] with n hauto hfc
  rcases hauto with ⟨_, ha_pos, _, _, hM02, _, _⟩
  rcases hfc with ⟨hr1, hrk, hq_nn, hq_le, hcol_s⟩
  refine ⟨le_rfl, le_rfl, ?_⟩
  let q_exp : ℝ := Real.exp (-γ_phys * (((2 ^ (r_seq n) : ℕ) : ℝ) * aseq n))
  have hq_exp_pos : 0 < q_exp := Real.exp_pos _
  have hq_exp_lt1 : q_exp < 1 := by
    dsimp only [q_exp]
    rw [Real.exp_lt_one_iff]
    have hp : 0 < γ_phys * (((2 ^ (r_seq n) : ℕ) : ℝ) * aseq n) := by positivity
    linarith only [hp]
  have hcol_exp :
      ∀ s : ℕ, s < 2 ^ (kseq n - r_seq n) * M0_seq n →
        HasSpatialCollarConditionalVarianceFloor N
          (rgScaleLattice (kseq n) (Mseq_c n))
          (2 ^ (kseq n) * M0_seq n) (s * 2 ^ (r_seq n)) (2 ^ (r_seq n)) (βseq n) q_exp :=
    fun s hs => hasSpatialCollarConditionalVarianceFloor_mono_m52 hq_nn hq_le (hcol_s s hs)
  have hamp :=
    (intermediateScale_fineCollar_amplification_m52 hr1 hrk
      (rfl : Mseq_c n 0 = 2 * M0_seq n) hM02 hq_exp_pos hq_exp_lt1 hcol_exp).1.2.2.2.2.2.2
      (M0_seq n) (by omega : 1 ≤ M0_seq n) le_rfl
  have hpow_split : 2 ^ (kseq n - r_seq n) * 2 ^ (r_seq n) = 2 ^ (kseq n) := by
    rw [← pow_add, Nat.sub_add_cancel hrk]
  have hqRG_eq : q_exp ^ (2 ^ (kseq n - r_seq n)) = Real.exp (-η_k n) := by
    dsimp only [q_exp, η_k]
    rw [← Real.exp_nat_mul, ← hpow_split]
    congr 1
    push_cast
    ring
  rw [hqRG_eq] at hamp
  have hgoal :
      ∀ z : ℕ, z = 0 →
        HasCoarseSpatialBoundaryCovarianceDecay N
          (rgScaleLattice z (Mseq_c n))
          (2 ^ z * M0_seq n) 0 (2 ^ z * M0_seq n)
          (iteratedPushWeight (kseq n)
            (boltzmannWeight (N := N)
              (L := rgScaleLattice (kseq n) (rgScaleLattice z (Mseq_c n)))
              (βseq n)))
          ((Real.exp (-η_k n)) ^ (2 ^ z * M0_seq n)) := by
    rintro _ rfl
    change HasCoarseSpatialBoundaryCovarianceDecay N (Mseq_c n)
      (1 * M0_seq n) 0 (1 * M0_seq n)
      (iteratedPushWeight (kseq n)
        (boltzmannWeight (N := N) (L := rgScaleLattice (kseq n) (Mseq_c n)) (βseq n)))
      ((Real.exp (-η_k n)) ^ (1 * M0_seq n))
    rw [Nat.one_mul]
    exact hamp
  exact hgoal (kseq n - kseq n) (Nat.sub_self (kseq n))

private theorem fineCollar_varianceNormalized_osQuotient_m52.{u}
    {N : ℕ} (hN : 2 ≤ N)
    {Λ_L d_RG γ_phys : ℝ} (hΛ : 0 < Λ_L) (hd_RG : 0 < d_RG) (hγ : 0 < γ_phys)
    {ι : Type u} [Fintype ι]
    (βseq : ℕ → ℝ) (hβ_top : Tendsto βseq atTop atTop)
    (M0_seq Ms_seq : ℕ → ℕ) [∀ n, NeZero (M0_seq n)] [∀ n, NeZero (Ms_seq n)]
    (r_seq : ℕ → ℕ) (q_seq : ℕ → ℝ)
    (O_ch : ∀ n, ι → GaugeConfig N (spIsoTorus (2 * M0_seq n) (2 * Ms_seq n)) → ℝ)
    (hOch_zs : ∀ n α, IsZeroSliceSpatialObservable (O_ch n α))
    (hOch_gauge : ∀ n α (γ : Site4D (spIsoTorus (2 * M0_seq n) (2 * Ms_seq n)) → SUN N) V,
      O_ch n α (gaugeTransform γ V) = O_ch n α V)
    (hOch_cont : ∀ n α, Continuous (O_ch n α))
    (hphys_time :
      Tendsto
        (fun n =>
          ((2 ^ (dyadicPhysicalRGScale d_RG (twoLoopLatticeSpacing N Λ_L (βseq n))) *
              (2 * M0_seq n) : ℕ) : ℝ) *
            twoLoopLatticeSpacing N Λ_L (βseq n))
        atTop atTop)
    (hphys_space :
      Tendsto
        (fun n =>
          ((2 ^ (dyadicPhysicalRGScale d_RG (twoLoopLatticeSpacing N Λ_L (βseq n))) *
              (2 * Ms_seq n) : ℕ) : ℝ) *
            twoLoopLatticeSpacing N Λ_L (βseq n))
        atTop atTop)
    (hfine_collar :
      ∀ᶠ n in atTop,
        1 ≤ r_seq n ∧
        r_seq n ≤ dyadicPhysicalRGScale d_RG (twoLoopLatticeSpacing N Λ_L (βseq n)) ∧
        0 ≤ q_seq n ∧
        q_seq n ≤
          Real.exp (-γ_phys * (((2 ^ (r_seq n) : ℕ) : ℝ) *
            twoLoopLatticeSpacing N Λ_L (βseq n))) ∧
        ∀ s : ℕ,
          s < 2 ^ (dyadicPhysicalRGScale d_RG (twoLoopLatticeSpacing N Λ_L (βseq n)) - r_seq n) *
              M0_seq n →
            HasSpatialCollarConditionalVarianceFloor N
              (rgScaleLattice
                (dyadicPhysicalRGScale d_RG (twoLoopLatticeSpacing N Λ_L (βseq n)))
                (spIsoTorus (2 * M0_seq n) (2 * Ms_seq n)))
              (2 ^ (dyadicPhysicalRGScale d_RG (twoLoopLatticeSpacing N Λ_L (βseq n))) *
                M0_seq n)
              (s * 2 ^ (r_seq n)) (2 ^ (r_seq n)) (βseq n) (q_seq n)) :
    let aseq : ℕ → ℝ := fun n => twoLoopLatticeSpacing N Λ_L (βseq n)
    let kseq : ℕ → ℕ := fun n => dyadicPhysicalRGScale d_RG (aseq n)
    let Mseq_c : ℕ → Fin 4 → ℕ := fun n => spIsoTorus (2 * M0_seq n) (2 * Ms_seq n)
    let Lk_seq : ℕ → Fin 4 → ℕ := fun n => rgScaleLattice (kseq n) (Mseq_c n)
    let wk_seq : ∀ n, GaugeConfig N (Mseq_c n) → ℝ := fun n =>
      iteratedPushWeight (kseq n) (boltzmannWeight (N := N) (L := Lk_seq n) (βseq n))
    let O_oct : ∀ n, GaugeConfig N (Mseq_c n) → ℝ := fun n =>
      zeroSliceOctahedralScalarPlaquette (0 : Site4D (Mseq_c n))
    let O_ext : ∀ n, Option ι → GaugeConfig N (Mseq_c n) → ℝ :=
      fun n o => Option.elim o (O_oct n) (O_ch n)
    let F_ext : ∀ n, Option ι → GaugeConfig N (Lk_seq n) → ℝ :=
      fun n o U =>
        O_ext n o
          (pureRGDecimate (kseq n)
            (timeShiftConfig ((2 ^ (kseq n - 1) : ℕ) : ZMod (Lk_seq n 0)) U))
    let Z_var : ℕ → Option ι → ℝ :=
      fun n o => (Real.sqrt (weightedVariance (wk_seq n) (O_ext n o)))⁻¹
    (∀ᶠ n in atTop,
      ∀ {O : GaugeConfig N (Mseq_c n) → ℝ},
        IsZeroSliceSpatialObservable O →
        (∀ (γ : Site4D (Mseq_c n) → SUN N) (V : GaugeConfig N (Mseq_c n)),
          O (gaugeTransform γ V) = O V) →
        Continuous O →
        ∀ {τ : ℕ}, τ ≤ M0_seq n →
          0 ≤ weightedConnectedCorrelator (wk_seq n) O τ ∧
          weightedConnectedCorrelator (wk_seq n) O τ ≤
            Real.exp (-γ_phys * (((2 ^ (kseq n) * τ : ℕ) : ℝ) * aseq n)) *
              weightedVariance (wk_seq n) O) ∧
    ∃ (φ : ℕ → ℕ) (δ_RG : ℝ)
      (Γ : Option ι → Option ι → ℕ → ℝ)
      (hΓ : IsJointMultiChannelOSGramFamily Γ)
      (hbd : ∀ o₁ o₂ : Option ι, ∃ B : ℝ, ∀ r : ℕ, |Γ o₁ o₂ r| ≤ B),
      StrictMono φ ∧
      d_RG / 2 ≤ δ_RG ∧
      δ_RG ≤ d_RG ∧
      Tendsto (fun j => ((2 ^ (kseq (φ j)) : ℕ) : ℝ) * aseq (φ j)) atTop (nhds δ_RG) ∧
      (∀ (o₁ o₂ : Option ι) (r : ℕ),
        Tendsto
          (fun j =>
            (Z_var (φ j) o₁ * Z_var (φ j) o₂) *
              osCrossCorrelator N (Lk_seq (φ j)) (βseq (φ j))
                (F_ext (φ j) o₁) (F_ext (φ j) o₂) (r * 2 ^ (kseq (φ j))))
          atTop (nhds (Γ o₁ o₂ r))) ∧
      (∀ (o₁ o₂ : Option ι) (r : ℕ),
        |Γ o₁ o₂ r| ≤ Real.exp (-γ_phys * (((r + 1 : ℕ) : ℝ) * δ_RG))) ∧
      (∀ o : Option ι,
        IsStieltjesHankelPositiveCorrelator (Γ o o) ∧
          IsContinuumOSCorrelator (Γ o o) ∧
          Antitone (Γ o o) ∧
          0 ≤ Γ o o 0 ∧
          Γ o o 0 ≤ Real.exp (-γ_phys * δ_RG) ∧
          (Γ o o 0) ^ 2 ≤ Γ o o 1 ∧
          ∀ r : ℕ, (Γ o o 0) ^ (r + 1) ≤ Γ o o r) ∧
      (∀ Ψ : OSQuotientSpace hΓ,
        0 ≤ osQuotientNormSq hΓ Ψ ∧ (osQuotientNormSq hΓ Ψ = 0 ↔ Ψ = 0)) ∧
      (∀ o : Option ι, osQuotientNormSq hΓ (osChannelClass hΓ o) = Γ o o 0) ∧
      (∀ Ψ : OSQuotientSpace hΓ, osQuotientShift hΓ hbd 0 Ψ = Ψ) ∧
      (∀ (τ₁ τ₂ : ℕ) (Ψ : OSQuotientSpace hΓ),
        osQuotientShift hΓ hbd τ₁ (osQuotientShift hΓ hbd τ₂ Ψ) =
          osQuotientShift hΓ hbd (τ₁ + τ₂) Ψ) ∧
      (∀ (τ : ℕ) (Ψ Φ : OSQuotientSpace hΓ),
        osQuotientInner hΓ (osQuotientShift hΓ hbd τ Ψ) Φ =
          osQuotientInner hΓ Ψ (osQuotientShift hΓ hbd τ Φ)) ∧
      (∀ (o₁ o₂ : Option ι) (r : ℕ),
        osQuotientInner hΓ (osChannelClass hΓ o₁)
          (osQuotientShift hΓ hbd r (osChannelClass hΓ o₂)) = (Γ o₁ o₂ r : ℂ)) ∧
      (∀ α : ι,
        (∀ᶠ n in atTop, ∀ V : GaugeConfig N (Mseq_c n),
          O_ch n α (chargeConjConfig V) = -O_ch n α V) →
        ∀ r : ℕ,
          Γ none (some α) r = 0 ∧
          osQuotientInner hΓ (osChannelClass hΓ none)
            (osQuotientShift hΓ hbd r (osChannelClass hΓ (some α))) = 0) ∧
      osQuotientShiftOpNorm hΓ hbd 1 ≤ Real.exp (-γ_phys * δ_RG) ∧
      (∀ (r : ℕ) (Ψ : OSQuotientSpace hΓ),
        osQuotientNormSq hΓ (osQuotientShift hΓ hbd r Ψ) ≤
          Real.exp (-2 * γ_phys * ((r : ℝ) * δ_RG)) * osQuotientNormSq hΓ Ψ) ∧
      ((osChannelClass hΓ none ≠ 0 ↔ 0 < Γ none none 0) ∧
        (0 < Γ none none 0 ↔
          ∃ c_RG : ℝ, 0 < c_RG ∧
            ∀ᶠ j in atTop,
              c_RG * weightedVariance (wk_seq (φ j)) (O_oct (φ j)) ≤
                weightedConnectedCorrelator (wk_seq (φ j)) (O_oct (φ j)) 1)) ∧
      (∀ o : Option ι,
        osChannelClass hΓ o ≠ 0 →
          Γ o o 0 ≤ osQuotientShiftOpNorm hΓ hbd 1 ∧
          (∀ r : ℕ,
            osQuotientShiftOpNorm hΓ hbd r = (osQuotientShiftOpNorm hΓ hbd 1) ^ r) ∧
          (∀ (r : ℕ) (Ψ : OSQuotientSpace hΓ),
            osQuotientNormSq hΓ (osQuotientShift hΓ hbd r Ψ) ≤
              Real.exp (-2 * osQuotientSpectralGap hΓ hbd δ_RG * ((r : ℝ) * δ_RG)) *
                osQuotientNormSq hΓ Ψ) ∧
          0 < γ_phys ∧
          γ_phys ≤ osQuotientSpectralGap hΓ hbd δ_RG ∧
          osQuotientSpectralGap hΓ hbd δ_RG ≤ (-Real.log (Γ o o 0)) / δ_RG) := by
  have hm51_p2 :=
    (interScale_collarAmplification_and_dirichletSmoothness_continuum_massGap_bridge.{u, 0}
      (N := N)).2.1 hN hΛ hd_RG hγ (ι := ι) βseq hβ_top M0_seq (fun n => 2 * Ms_seq n)
      (fun n => dyadicPhysicalRGScale d_RG (twoLoopLatticeSpacing N Λ_L (βseq n)))
      (fun n => γ_phys *
        (((2 ^ (dyadicPhysicalRGScale d_RG (twoLoopLatticeSpacing N Λ_L (βseq n))) : ℕ) : ℝ) *
          twoLoopLatticeSpacing N Λ_L (βseq n)))
  have hant_ev := fineCollar_to_physicalCoarseAntipodal_ev_m52
    hN hΛ hd_RG hγ hβ_top M0_seq Ms_seq r_seq q_seq hphys_time hphys_space hfine_collar
  exact hm51_p2 O_ch hOch_zs hOch_gauge hOch_cont hphys_time hphys_space hant_ev

private theorem staticVariance_and_fineCollar_continuum_closure_m52.{u}
    {N : ℕ} (hN : 2 ≤ N)
    {Λ_L d_RG γ_phys K_phys : ℝ}
    (hΛ : 0 < Λ_L) (hd_RG : 0 < d_RG) (hγ : 0 < γ_phys) (hK : 0 < K_phys)
    {ι : Type u} [Fintype ι]
    (βseq : ℕ → ℝ) (hβ_top : Tendsto βseq atTop atTop)
    (M0_seq Ms_seq : ℕ → ℕ) [∀ n, NeZero (M0_seq n)] [∀ n, NeZero (Ms_seq n)]
    (r_seq : ℕ → ℕ) (q_seq : ℕ → ℝ)
    (O_ch : ∀ n, ι → GaugeConfig N (spIsoTorus (2 * M0_seq n) (2 * Ms_seq n)) → ℝ)
    (hOch_zs : ∀ n α, IsZeroSliceSpatialObservable (O_ch n α))
    (hOch_gauge : ∀ n α (γ : Site4D (spIsoTorus (2 * M0_seq n) (2 * Ms_seq n)) → SUN N) V,
      O_ch n α (gaugeTransform γ V) = O_ch n α V)
    (hOch_cont : ∀ n α, Continuous (O_ch n α))
    (hphys_time :
      Tendsto
        (fun n =>
          ((2 ^ (dyadicPhysicalRGScale d_RG (twoLoopLatticeSpacing N Λ_L (βseq n))) *
              (2 * M0_seq n) : ℕ) : ℝ) *
            twoLoopLatticeSpacing N Λ_L (βseq n))
        atTop atTop)
    (hphys_space :
      Tendsto
        (fun n =>
          ((2 ^ (dyadicPhysicalRGScale d_RG (twoLoopLatticeSpacing N Λ_L (βseq n))) *
              (2 * Ms_seq n) : ℕ) : ℝ) *
            twoLoopLatticeSpacing N Λ_L (βseq n))
        atTop atTop)
    (hfine_collar :
      ∀ᶠ n in atTop,
        1 ≤ r_seq n ∧
        r_seq n ≤ dyadicPhysicalRGScale d_RG (twoLoopLatticeSpacing N Λ_L (βseq n)) ∧
        0 ≤ q_seq n ∧
        q_seq n ≤
          Real.exp (-γ_phys * (((2 ^ (r_seq n) : ℕ) : ℝ) *
            twoLoopLatticeSpacing N Λ_L (βseq n))) ∧
        ∀ s : ℕ,
          s < 2 ^ (dyadicPhysicalRGScale d_RG (twoLoopLatticeSpacing N Λ_L (βseq n)) - r_seq n) *
              M0_seq n →
            HasSpatialCollarConditionalVarianceFloor N
              (rgScaleLattice
                (dyadicPhysicalRGScale d_RG (twoLoopLatticeSpacing N Λ_L (βseq n)))
                (spIsoTorus (2 * M0_seq n) (2 * Ms_seq n)))
              (2 ^ (dyadicPhysicalRGScale d_RG (twoLoopLatticeSpacing N Λ_L (βseq n))) *
                M0_seq n)
              (s * 2 ^ (r_seq n)) (2 ^ (r_seq n)) (βseq n) (q_seq n))
    (hstatic_var :
      ∀ᶠ n in atTop,
        staticGlueballVarianceDirichletFloor N
            (dyadicPhysicalRGScale d_RG (twoLoopLatticeSpacing N Λ_L (βseq n)))
            0 K_phys (twoLoopLatticeSpacing N Λ_L (βseq n)) (βseq n) ≤
          weightedVariance
            (iteratedPushWeight
              (dyadicPhysicalRGScale d_RG (twoLoopLatticeSpacing N Λ_L (βseq n)))
              (boltzmannWeight (N := N)
                (L := rgScaleLattice
                  (dyadicPhysicalRGScale d_RG (twoLoopLatticeSpacing N Λ_L (βseq n)))
                  (spIsoTorus (2 * M0_seq n) (2 * Ms_seq n)))
                (βseq n)))
            (zeroSliceOctahedralScalarPlaquette
              (0 : Site4D (spIsoTorus (2 * M0_seq n) (2 * Ms_seq n))))) :
    let aseq : ℕ → ℝ := fun n => twoLoopLatticeSpacing N Λ_L (βseq n)
    let kseq : ℕ → ℕ := fun n => dyadicPhysicalRGScale d_RG (aseq n)
    let Mseq_c : ℕ → Fin 4 → ℕ := fun n => spIsoTorus (2 * M0_seq n) (2 * Ms_seq n)
    let Lk_seq : ℕ → Fin 4 → ℕ := fun n => rgScaleLattice (kseq n) (Mseq_c n)
    let Lseq : ℕ → Fin 4 → ℕ := fun n =>
      spIsoTorus (2 ^ (kseq n) * (2 * M0_seq n)) (2 ^ (kseq n) * (2 * Ms_seq n))
    let wk_seq : ∀ n, GaugeConfig N (Mseq_c n) → ℝ := fun n =>
      iteratedPushWeight (kseq n) (boltzmannWeight (N := N) (L := Lk_seq n) (βseq n))
    let O_oct : ∀ n, GaugeConfig N (Mseq_c n) → ℝ := fun n =>
      zeroSliceOctahedralScalarPlaquette (0 : Site4D (Mseq_c n))
    let F_phys : ∀ n, GaugeConfig N (Lseq n) → ℝ := fun n =>
      O_oct n ∘ spIsoPureRGDecimate (kseq n)
    let O_ext : ∀ n, Option ι → GaugeConfig N (Mseq_c n) → ℝ :=
      fun n o => Option.elim o (O_oct n) (O_ch n)
    let F_ext : ∀ n, Option ι → GaugeConfig N (Lk_seq n) → ℝ :=
      fun n o U =>
        O_ext n o
          (pureRGDecimate (kseq n)
            (timeShiftConfig ((2 ^ (kseq n - 1) : ℕ) : ZMod (Lk_seq n 0)) U))
    let Z_ext : ℕ → Option ι → ℝ :=
      fun n o =>
        Option.elim o
          ((Real.sqrt (weightedConnectedCorrelator (wk_seq n) (O_oct n) 1))⁻¹)
          (fun α => (Real.sqrt (weightedVariance (wk_seq n) (O_ch n α)))⁻¹)
    Fintype.card OctahedralGroup48 = 48 ∧
    Fintype.card OctahedralChargeGroup96 = 96 ∧
    (∀ (n : ℕ) (gc : OctahedralChargeGroup96) (U : GaugeConfig N (Lseq n)),
      F_phys n (octahedralChargeActConfig gc U) = F_phys n U) ∧
    ∃ (φ : ℕ → ℕ) (δ_RG : ℝ) (H_cont : ℝ → ℝ)
      (Γ : Option ι → Option ι → ℕ → ℝ)
      (hΓ : IsJointMultiChannelOSGramFamily Γ)
      (hbd : ∀ o₁ o₂ : Option ι, ∃ B : ℝ, ∀ r : ℕ, |Γ o₁ o₂ r| ≤ B),
      StrictMono φ ∧
      d_RG / 2 ≤ δ_RG ∧
      δ_RG ≤ d_RG ∧
      Tendsto (fun j => ((2 ^ (kseq (φ j)) : ℕ) : ℝ) * aseq (φ j)) atTop (nhds δ_RG) ∧
      (∀ (o₁ o₂ : Option ι) (r : ℕ),
        Tendsto
          (fun j =>
            (Z_ext (φ j) o₁ * Z_ext (φ j) o₂) *
              osCrossCorrelator N (Lk_seq (φ j)) (βseq (φ j))
                (F_ext (φ j) o₁) (F_ext (φ j) o₂) (r * 2 ^ (kseq (φ j))))
          atTop (nhds (Γ o₁ o₂ r))) ∧
      (∀ r : ℕ, Γ none none r = H_cont ((r : ℝ) * δ_RG)) ∧
      Γ none none 0 = 1 ∧
      Real.exp (-K_phys * δ_RG) ≤ Γ none none 1 ∧
      (∀ r : ℕ,
        Real.exp (-K_phys * ((r : ℝ) * δ_RG)) ≤ Γ none none r ∧
          Γ none none r ≤ Real.exp (-γ_phys * ((r : ℝ) * δ_RG))) ∧
      (∀ (o₁ o₂ : Option ι) (r : ℕ),
        |Γ o₁ o₂ r| ≤ Real.exp (-γ_phys * ((r : ℝ) * δ_RG))) ∧
      Continuous H_cont ∧
      (∀ t : ℝ, t ≤ 0 → H_cont t = 1) ∧
      (∀ T : ℝ, 0 ≤ T → ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop,
        ∀ t ∈ Set.Icc (0 : ℝ) T,
          |posTimeStepCorrelator N (Lseq (φ j)) (βseq (φ j)) (F_phys (φ j))
            (2 ^ (kseq (φ j))) (aseq (φ j)) t - H_cont t| < ε) ∧
      (∀ Ψ : OSQuotientSpace hΓ,
        0 ≤ osQuotientNormSq hΓ Ψ ∧ (osQuotientNormSq hΓ Ψ = 0 ↔ Ψ = 0)) ∧
      osChannelClass hΓ none ≠ 0 ∧
      osQuotientNormSq hΓ (osChannelClass hΓ none) = 1 ∧
      (∀ Ψ : OSQuotientSpace hΓ, osQuotientShift hΓ hbd 0 Ψ = Ψ) ∧
      (∀ (τ₁ τ₂ : ℕ) (Ψ : OSQuotientSpace hΓ),
        osQuotientShift hΓ hbd τ₁ (osQuotientShift hΓ hbd τ₂ Ψ) =
          osQuotientShift hΓ hbd (τ₁ + τ₂) Ψ) ∧
      (∀ (τ : ℕ) (Ψ Φ : OSQuotientSpace hΓ),
        osQuotientInner hΓ (osQuotientShift hΓ hbd τ Ψ) Φ =
          osQuotientInner hΓ Ψ (osQuotientShift hΓ hbd τ Φ)) ∧
      (∀ (o₁ o₂ : Option ι) (r : ℕ),
        osQuotientInner hΓ (osChannelClass hΓ o₁)
          (osQuotientShift hΓ hbd r (osChannelClass hΓ o₂)) = (Γ o₁ o₂ r : ℂ)) ∧
      (∀ α : ι,
        (∀ᶠ n in atTop, ∀ V : GaugeConfig N (Mseq_c n),
          O_ch n α (chargeConjConfig V) = -O_ch n α V) →
        ∀ r : ℕ,
          Γ none (some α) r = 0 ∧
          osQuotientInner hΓ (osChannelClass hΓ none)
            (osQuotientShift hΓ hbd r (osChannelClass hΓ (some α))) = 0) ∧
      Real.exp (-K_phys * δ_RG) ≤ osQuotientShiftOpNorm hΓ hbd 1 ∧
      osQuotientShiftOpNorm hΓ hbd 1 ≤ Real.exp (-γ_phys * δ_RG) ∧
      (∀ r : ℕ,
        osQuotientShiftOpNorm hΓ hbd r = (osQuotientShiftOpNorm hΓ hbd 1) ^ r) ∧
      (∀ (r : ℕ) (Ψ : OSQuotientSpace hΓ),
        osQuotientNormSq hΓ (osQuotientShift hΓ hbd r Ψ) ≤
          Real.exp (-2 * osQuotientSpectralGap hΓ hbd δ_RG * ((r : ℝ) * δ_RG)) *
            osQuotientNormSq hΓ Ψ) ∧
      (∃ m_gap : ℝ,
        0 < γ_phys ∧
        γ_phys ≤ osQuotientSpectralGap hΓ hbd δ_RG ∧
        osQuotientSpectralGap hΓ hbd δ_RG ≤ m_gap ∧
        m_gap ≤ K_phys ∧
        Tendsto (fun t : ℝ => (-Real.log (H_cont t)) / t) atTop (nhds m_gap) ∧
        (∀ Δt : ℝ, 0 < Δt →
          Tendsto (continuumEffectiveMass Δt (fun r : ℕ => H_cont ((r : ℝ) * Δt)))
            atTop (nhds m_gap)) ∧
        Tendsto (continuumEffectiveMass δ_RG (Γ none none)) atTop (nhds m_gap)) := by
  have hm51_p3 :=
    (interScale_collarAmplification_and_dirichletSmoothness_continuum_massGap_bridge.{0, u}
      (N := N)).2.2 hN hΛ hd_RG hγ hK (ι := ι) βseq hβ_top M0_seq (fun n => 2 * Ms_seq n)
      (fun n => dyadicPhysicalRGScale d_RG (twoLoopLatticeSpacing N Λ_L (βseq n)))
      (fun _ => 0)
      (fun n => γ_phys *
        (((2 ^ (dyadicPhysicalRGScale d_RG (twoLoopLatticeSpacing N Λ_L (βseq n))) : ℕ) : ℝ) *
          twoLoopLatticeSpacing N Λ_L (βseq n)))
  have hant_ev := fineCollar_to_physicalCoarseAntipodal_ev_m52
    hN hΛ hd_RG hγ hβ_top M0_seq Ms_seq r_seq q_seq hphys_time hphys_space hfine_collar
  have h0_le :
      ∀ᶠ n in atTop,
        0 ≤ dyadicPhysicalRGScale d_RG (twoLoopLatticeSpacing N Λ_L (βseq n)) :=
    Filter.Eventually.of_forall fun _ => Nat.zero_le _
  have hk_top :
      Tendsto
        (fun n => dyadicPhysicalRGScale d_RG (twoLoopLatticeSpacing N Λ_L (βseq n)) - 0)
        atTop atTop :=
    (continuumTrajectory_autoGeometry_and_logLattice_m52
      hN hΛ hd_RG hβ_top M0_seq Ms_seq hphys_time hphys_space).1
  have hdir_ev :=
    (staticVariance_implies_dirichlet_and_headroom_m52
      hN hΛ hd_RG hK hβ_top M0_seq Ms_seq hphys_time hphys_space).1
      (fun _ => 0) h0_le hstatic_var
  exact hm51_p3 O_ch hOch_zs hOch_gauge hOch_cont hphys_time hphys_space
    hant_ev h0_le hk_top hdir_ev

/-- **Section 3 Public Theorem — Dynamic-Hypothesis-Free Continuum Mass-Gap Bridge from
Intermediate-Scale Fine-Collar Coercivity and Purely Static Equal-Time (`t = 0`) Coarse `0^{++}`
Variance Scaling**:
1. **Automatic Macroscopic Volume & Log-Lattice Discharges + Constructive Elimination of Dynamic
   Dirichlet Hypotheses with Exponential `Ω_N(2^{k_n})` Headroom**:
   Along any weak-coupling continuum trajectory `(βseq → +∞, M0_seq, Ms_seq)` on
   `Mseq_c n = spIsoTorus (2 M0_seq n) (2 Ms_seq n)` with diverging physical 4D volume:
   - `M0_seq → +∞`, `Ms_seq → +∞`, `1 ≤ β_n`, and `ln β_n ≤ rgScaleLattice k_n (Mseq_c n) i.succ`
     hold automatically from 2-loop asymptotic freedom (`k_n / β_n → 12 π² / (11 N² ln 2)`);
   - At any intermediate RG scale `r'_n ≤ k_n`, the purely static equal-time (`t = 0`) coarse
     variance bound `staticGlueballVarianceDirichletFloor N k_n r'_n K_phys a_n β_n ≤ Var_{w_{k_n}}(O_{0^{++}})`
     automatically implies the dynamic intermediate-scale Dirichlet smoothness bound;
   - At `r'_n = 0`, `staticGlueballVarianceDirichletFloor` is bounded by
     `V_dRG_floor(n) = (4608 · 128^{k_n} · exp(c₁(N)/6)) / (K_phys · d_RG · β_n²)`, whose ratio
     beneath the constructive `O_{0^{++}}` variance upper bound `V_ceil(n) = (2 · 256^{k_n} · exp(c₁(N))) / β_n²`
     equals `((K_phys · d_RG · exp((5/6) c₁(N))) / 2304) · 2^{k_n} → +∞` (`staticGlueballVarianceDirichletFloor < V_ceil`
     eventually).
2. **Intermediate-Scale Fine-Lattice `HasSpatialCollarConditionalVarianceFloor` (`1 ≤ r_n ≤ k_n`)
   to Factor-2-Free & `d_RG`-Free Multi-Channel `OSQuotientSpace hΓ`**:
   Upgrades fine-lattice `HasSpatialCollarConditionalVarianceFloor` across intermediate dyadic
   thickness `2^{r_n}` (`1 ≤ r_n ≤ k_n`, `0 ≤ q_n ≤ exp(-γ_phys · 2^{r_n} a_n)`) to variance-normalized
   multi-channel `OSQuotientSpace hΓ` with `|Γ o₁ o₂ r| ≤ exp(-γ_phys · (r + 1) δ_RG)`,
   `‖T_1‖_op ≤ exp(-γ_phys · δ_RG)`, `C = +1 / -1` superselection orthogonality, and
   `0 < γ_phys ≤ osQuotientSpectralGap hΓ hbd δ_RG ≤ (-ln (Γ o o 0)) / δ_RG` on any surviving channel.
3. **Complete Dynamic-Hypothesis-Free Unified Two-Sided Continuum Mass-Gap Closure
   (`0 < γ_phys ≤ osQuotientSpectralGap hΓ hbd δ_RG ≤ m_gap ≤ K_phys`)**:
   Combining intermediate-scale fine-lattice `HasSpatialCollarConditionalVarianceFloor`
   (`1 ≤ r_n ≤ k_n`) with the **purely static equal-time (`t = 0`)** coarse variance bound
   `staticGlueballVarianceDirichletFloor N k_n 0 K_phys a_n β_n ≤ Var_{w_{k_n}}(O_{0^{++}})`
   (with **zero** dynamic `coarseUnitStepDirichletEnergy`, `c_RG`, or `hsingle_step` hypotheses)
   constructs the 96-element `O_h × ℤ_2^C`-invariant continuous-time `H_cont` + multi-channel
   `OSQuotientSpace hΓ` limit (`osChannelClass hΓ none ≠ 0`, `‖[O_{0^{++}}]‖² = 1`) and proves
   `0 < γ_phys ≤ osQuotientSpectralGap hΓ hbd δ_RG ≤ m_gap ≤ K_phys`. -/
theorem staticVarianceAndIntermediateFineCollar_continuum_massGap_bridge
    {N : ℕ} (hN : 2 ≤ N) :
    (∀ {Λ_L d_RG K_phys : ℝ},
      0 < Λ_L → 0 < d_RG → 0 < K_phys →
      ∀ (βseq : ℕ → ℝ), Tendsto βseq atTop atTop →
      ∀ (M0_seq Ms_seq : ℕ → ℕ) [∀ n, NeZero (M0_seq n)] [∀ n, NeZero (Ms_seq n)],
        let aseq : ℕ → ℝ := fun n => twoLoopLatticeSpacing N Λ_L (βseq n)
        let kseq : ℕ → ℕ := fun n => dyadicPhysicalRGScale d_RG (aseq n)
        let Mseq_c : ℕ → Fin 4 → ℕ := fun n => spIsoTorus (2 * M0_seq n) (2 * Ms_seq n)
        let Lk_seq : ℕ → Fin 4 → ℕ := fun n => rgScaleLattice (kseq n) (Mseq_c n)
        let wk_seq : ∀ n, GaugeConfig N (Mseq_c n) → ℝ := fun n =>
          iteratedPushWeight (kseq n) (boltzmannWeight (N := N) (L := Lk_seq n) (βseq n))
        let O_oct : ∀ n, GaugeConfig N (Mseq_c n) → ℝ := fun n =>
          zeroSliceOctahedralScalarPlaquette (0 : Site4D (Mseq_c n))
        let V_ceil : ℕ → ℝ := fun n =>
          (2 * ((256 : ℝ) ^ (kseq n)) * Real.exp (stage1CancelRate N)) / (βseq n) ^ 2
        let V_dRG_floor : ℕ → ℝ := fun n =>
          (4608 * ((128 : ℝ) ^ (kseq n)) * Real.exp (stage1CancelRate N / 6)) /
            (K_phys * d_RG * (βseq n) ^ 2)
        Tendsto (fun n => ((2 ^ (kseq n) * (2 * M0_seq n) : ℕ) : ℝ) * aseq n) atTop atTop →
        Tendsto (fun n => ((2 ^ (kseq n) * (2 * Ms_seq n) : ℕ) : ℝ) * aseq n) atTop atTop →
        (Tendsto kseq atTop atTop ∧
          Tendsto M0_seq atTop atTop ∧
          Tendsto Ms_seq atTop atTop ∧
          ∀ᶠ n in atTop,
            1 ≤ βseq n ∧
            0 < aseq n ∧
            d_RG / 2 < ((2 ^ (kseq n) : ℕ) : ℝ) * aseq n ∧
            ((2 ^ (kseq n) : ℕ) : ℝ) * aseq n ≤ d_RG ∧
            2 ≤ M0_seq n ∧
            3 ≤ Ms_seq n ∧
            ∀ i : Fin 3, Real.log (βseq n) ≤ ((Lk_seq n i.succ : ℕ) : ℝ)) ∧
        (∀ (r'_seq : ℕ → ℕ),
          (∀ᶠ n in atTop, r'_seq n ≤ kseq n) →
          (∀ᶠ n in atTop,
            staticGlueballVarianceDirichletFloor N (kseq n) (r'_seq n) K_phys (aseq n) (βseq n) ≤
              weightedVariance (wk_seq n) (O_oct n)) →
          ∀ᶠ n in atTop,
            coarseUnitStepDirichletEnergy
              (iteratedPushWeight (r'_seq n)
                (boltzmannWeight (N := N)
                  (L := rgScaleLattice (r'_seq n)
                    (rgScaleLattice (kseq n - r'_seq n) (Mseq_c n)))
                  (βseq n)))
              (O_oct n ∘ pureRGDecimate (kseq n - r'_seq n)) ≤
            2 * (K_phys * (((2 ^ (r'_seq n) : ℕ) : ℝ) * aseq n)) *
              weightedVariance (wk_seq n) (O_oct n)) ∧
        (∀ᶠ n in atTop,
          staticGlueballVarianceDirichletFloor N (kseq n) 0 K_phys (aseq n) (βseq n) ≤
            V_dRG_floor n) ∧
        (∀ᶠ n in atTop,
          V_ceil n / V_dRG_floor n =
            ((K_phys * d_RG * Real.exp ((5 / 6 : ℝ) * stage1CancelRate N)) / 2304) *
              ((2 : ℝ) ^ (kseq n))) ∧
        Tendsto (fun n => V_ceil n / V_dRG_floor n) atTop atTop ∧
        (∀ᶠ n in atTop,
          staticGlueballVarianceDirichletFloor N (kseq n) 0 K_phys (aseq n) (βseq n) <
            V_ceil n)) ∧
    (∀ {Λ_L d_RG γ_phys : ℝ},
      0 < Λ_L → 0 < d_RG → 0 < γ_phys →
      ∀ {ι : Type*} [Fintype ι]
        (βseq : ℕ → ℝ), Tendsto βseq atTop atTop →
      ∀ (M0_seq Ms_seq : ℕ → ℕ) [∀ n, NeZero (M0_seq n)] [∀ n, NeZero (Ms_seq n)]
        (r_seq : ℕ → ℕ) (q_seq : ℕ → ℝ),
        let aseq : ℕ → ℝ := fun n => twoLoopLatticeSpacing N Λ_L (βseq n)
        let kseq : ℕ → ℕ := fun n => dyadicPhysicalRGScale d_RG (aseq n)
        let Mseq_c : ℕ → Fin 4 → ℕ := fun n => spIsoTorus (2 * M0_seq n) (2 * Ms_seq n)
        let Lk_seq : ℕ → Fin 4 → ℕ := fun n => rgScaleLattice (kseq n) (Mseq_c n)
        let wk_seq : ∀ n, GaugeConfig N (Mseq_c n) → ℝ := fun n =>
          iteratedPushWeight (kseq n) (boltzmannWeight (N := N) (L := Lk_seq n) (βseq n))
        let O_oct : ∀ n, GaugeConfig N (Mseq_c n) → ℝ := fun n =>
          zeroSliceOctahedralScalarPlaquette (0 : Site4D (Mseq_c n))
        ∀ (O_ch : ∀ n, ι → GaugeConfig N (Mseq_c n) → ℝ),
          (∀ n α, IsZeroSliceSpatialObservable (O_ch n α)) →
          (∀ n α (γ : Site4D (Mseq_c n) → SUN N) V, O_ch n α (gaugeTransform γ V) = O_ch n α V) →
          (∀ n α, Continuous (O_ch n α)) →
          Tendsto (fun n => ((2 ^ (kseq n) * (2 * M0_seq n) : ℕ) : ℝ) * aseq n) atTop atTop →
          Tendsto (fun n => ((2 ^ (kseq n) * (2 * Ms_seq n) : ℕ) : ℝ) * aseq n) atTop atTop →
          (∀ᶠ n in atTop,
            1 ≤ r_seq n ∧
            r_seq n ≤ kseq n ∧
            0 ≤ q_seq n ∧
            q_seq n ≤ Real.exp (-γ_phys * (((2 ^ (r_seq n) : ℕ) : ℝ) * aseq n)) ∧
            ∀ s : ℕ, s < 2 ^ (kseq n - r_seq n) * M0_seq n →
              HasSpatialCollarConditionalVarianceFloor N (Lk_seq n)
                (2 ^ (kseq n) * M0_seq n) (s * 2 ^ (r_seq n)) (2 ^ (r_seq n))
                (βseq n) (q_seq n)) →
          let O_ext : ∀ n, Option ι → GaugeConfig N (Mseq_c n) → ℝ :=
            fun n o => Option.elim o (O_oct n) (O_ch n)
          let F_ext : ∀ n, Option ι → GaugeConfig N (Lk_seq n) → ℝ :=
            fun n o U =>
              O_ext n o
                (pureRGDecimate (kseq n)
                  (timeShiftConfig ((2 ^ (kseq n - 1) : ℕ) : ZMod (Lk_seq n 0)) U))
          let Z_var : ℕ → Option ι → ℝ :=
            fun n o => (Real.sqrt (weightedVariance (wk_seq n) (O_ext n o)))⁻¹
          (∀ᶠ n in atTop,
            ∀ {O : GaugeConfig N (Mseq_c n) → ℝ},
              IsZeroSliceSpatialObservable O →
              (∀ (γ : Site4D (Mseq_c n) → SUN N) (V : GaugeConfig N (Mseq_c n)),
                O (gaugeTransform γ V) = O V) →
              Continuous O →
              ∀ {τ : ℕ}, τ ≤ M0_seq n →
                0 ≤ weightedConnectedCorrelator (wk_seq n) O τ ∧
                weightedConnectedCorrelator (wk_seq n) O τ ≤
                  Real.exp (-γ_phys * (((2 ^ (kseq n) * τ : ℕ) : ℝ) * aseq n)) *
                    weightedVariance (wk_seq n) O) ∧
          ∃ (φ : ℕ → ℕ) (δ_RG : ℝ)
            (Γ : Option ι → Option ι → ℕ → ℝ)
            (hΓ : IsJointMultiChannelOSGramFamily Γ)
            (hbd : ∀ o₁ o₂ : Option ι, ∃ B : ℝ, ∀ r : ℕ, |Γ o₁ o₂ r| ≤ B),
            StrictMono φ ∧
            d_RG / 2 ≤ δ_RG ∧
            δ_RG ≤ d_RG ∧
            Tendsto (fun j => ((2 ^ (kseq (φ j)) : ℕ) : ℝ) * aseq (φ j)) atTop (nhds δ_RG) ∧
            (∀ (o₁ o₂ : Option ι) (r : ℕ),
              Tendsto
                (fun j =>
                  (Z_var (φ j) o₁ * Z_var (φ j) o₂) *
                    osCrossCorrelator N (Lk_seq (φ j)) (βseq (φ j))
                      (F_ext (φ j) o₁) (F_ext (φ j) o₂) (r * 2 ^ (kseq (φ j))))
                atTop (nhds (Γ o₁ o₂ r))) ∧
            (∀ (o₁ o₂ : Option ι) (r : ℕ),
              |Γ o₁ o₂ r| ≤ Real.exp (-γ_phys * (((r + 1 : ℕ) : ℝ) * δ_RG))) ∧
            (∀ o : Option ι,
              IsStieltjesHankelPositiveCorrelator (Γ o o) ∧
                IsContinuumOSCorrelator (Γ o o) ∧
                Antitone (Γ o o) ∧
                0 ≤ Γ o o 0 ∧
                Γ o o 0 ≤ Real.exp (-γ_phys * δ_RG) ∧
                (Γ o o 0) ^ 2 ≤ Γ o o 1 ∧
                ∀ r : ℕ, (Γ o o 0) ^ (r + 1) ≤ Γ o o r) ∧
            (∀ Ψ : OSQuotientSpace hΓ,
              0 ≤ osQuotientNormSq hΓ Ψ ∧ (osQuotientNormSq hΓ Ψ = 0 ↔ Ψ = 0)) ∧
            (∀ o : Option ι, osQuotientNormSq hΓ (osChannelClass hΓ o) = Γ o o 0) ∧
            (∀ Ψ : OSQuotientSpace hΓ, osQuotientShift hΓ hbd 0 Ψ = Ψ) ∧
            (∀ (τ₁ τ₂ : ℕ) (Ψ : OSQuotientSpace hΓ),
              osQuotientShift hΓ hbd τ₁ (osQuotientShift hΓ hbd τ₂ Ψ) =
                osQuotientShift hΓ hbd (τ₁ + τ₂) Ψ) ∧
            (∀ (τ : ℕ) (Ψ Φ : OSQuotientSpace hΓ),
              osQuotientInner hΓ (osQuotientShift hΓ hbd τ Ψ) Φ =
                osQuotientInner hΓ Ψ (osQuotientShift hΓ hbd τ Φ)) ∧
            (∀ (o₁ o₂ : Option ι) (r : ℕ),
              osQuotientInner hΓ (osChannelClass hΓ o₁)
                (osQuotientShift hΓ hbd r (osChannelClass hΓ o₂)) = (Γ o₁ o₂ r : ℂ)) ∧
            (∀ α : ι,
              (∀ᶠ n in atTop, ∀ V : GaugeConfig N (Mseq_c n),
                O_ch n α (chargeConjConfig V) = -O_ch n α V) →
              ∀ r : ℕ,
                Γ none (some α) r = 0 ∧
                osQuotientInner hΓ (osChannelClass hΓ none)
                  (osQuotientShift hΓ hbd r (osChannelClass hΓ (some α))) = 0) ∧
            osQuotientShiftOpNorm hΓ hbd 1 ≤ Real.exp (-γ_phys * δ_RG) ∧
            (∀ (r : ℕ) (Ψ : OSQuotientSpace hΓ),
              osQuotientNormSq hΓ (osQuotientShift hΓ hbd r Ψ) ≤
                Real.exp (-2 * γ_phys * ((r : ℝ) * δ_RG)) * osQuotientNormSq hΓ Ψ) ∧
            ((osChannelClass hΓ none ≠ 0 ↔ 0 < Γ none none 0) ∧
              (0 < Γ none none 0 ↔
                ∃ c_RG : ℝ, 0 < c_RG ∧
                  ∀ᶠ j in atTop,
                    c_RG * weightedVariance (wk_seq (φ j)) (O_oct (φ j)) ≤
                      weightedConnectedCorrelator (wk_seq (φ j)) (O_oct (φ j)) 1)) ∧
            (∀ o : Option ι,
              osChannelClass hΓ o ≠ 0 →
                Γ o o 0 ≤ osQuotientShiftOpNorm hΓ hbd 1 ∧
                (∀ r : ℕ,
                  osQuotientShiftOpNorm hΓ hbd r = (osQuotientShiftOpNorm hΓ hbd 1) ^ r) ∧
                (∀ (r : ℕ) (Ψ : OSQuotientSpace hΓ),
                  osQuotientNormSq hΓ (osQuotientShift hΓ hbd r Ψ) ≤
                    Real.exp (-2 * osQuotientSpectralGap hΓ hbd δ_RG * ((r : ℝ) * δ_RG)) *
                      osQuotientNormSq hΓ Ψ) ∧
                0 < γ_phys ∧
                γ_phys ≤ osQuotientSpectralGap hΓ hbd δ_RG ∧
                osQuotientSpectralGap hΓ hbd δ_RG ≤ (-Real.log (Γ o o 0)) / δ_RG)) ∧
    (∀ {Λ_L d_RG γ_phys K_phys : ℝ},
      0 < Λ_L → 0 < d_RG → 0 < γ_phys → 0 < K_phys →
      ∀ {ι : Type*} [Fintype ι]
        (βseq : ℕ → ℝ), Tendsto βseq atTop atTop →
      ∀ (M0_seq Ms_seq : ℕ → ℕ) [∀ n, NeZero (M0_seq n)] [∀ n, NeZero (Ms_seq n)]
        (r_seq : ℕ → ℕ) (q_seq : ℕ → ℝ),
        let aseq : ℕ → ℝ := fun n => twoLoopLatticeSpacing N Λ_L (βseq n)
        let kseq : ℕ → ℕ := fun n => dyadicPhysicalRGScale d_RG (aseq n)
        let Mseq_c : ℕ → Fin 4 → ℕ := fun n => spIsoTorus (2 * M0_seq n) (2 * Ms_seq n)
        let Lk_seq : ℕ → Fin 4 → ℕ := fun n => rgScaleLattice (kseq n) (Mseq_c n)
        let Lseq : ℕ → Fin 4 → ℕ := fun n =>
          spIsoTorus (2 ^ (kseq n) * (2 * M0_seq n)) (2 ^ (kseq n) * (2 * Ms_seq n))
        let wk_seq : ∀ n, GaugeConfig N (Mseq_c n) → ℝ := fun n =>
          iteratedPushWeight (kseq n) (boltzmannWeight (N := N) (L := Lk_seq n) (βseq n))
        let O_oct : ∀ n, GaugeConfig N (Mseq_c n) → ℝ := fun n =>
          zeroSliceOctahedralScalarPlaquette (0 : Site4D (Mseq_c n))
        let F_phys : ∀ n, GaugeConfig N (Lseq n) → ℝ := fun n =>
          O_oct n ∘ spIsoPureRGDecimate (kseq n)
        ∀ (O_ch : ∀ n, ι → GaugeConfig N (Mseq_c n) → ℝ),
          (∀ n α, IsZeroSliceSpatialObservable (O_ch n α)) →
          (∀ n α (γ : Site4D (Mseq_c n) → SUN N) V, O_ch n α (gaugeTransform γ V) = O_ch n α V) →
          (∀ n α, Continuous (O_ch n α)) →
          Tendsto (fun n => ((2 ^ (kseq n) * (2 * M0_seq n) : ℕ) : ℝ) * aseq n) atTop atTop →
          Tendsto (fun n => ((2 ^ (kseq n) * (2 * Ms_seq n) : ℕ) : ℝ) * aseq n) atTop atTop →
          (∀ᶠ n in atTop,
            1 ≤ r_seq n ∧
            r_seq n ≤ kseq n ∧
            0 ≤ q_seq n ∧
            q_seq n ≤ Real.exp (-γ_phys * (((2 ^ (r_seq n) : ℕ) : ℝ) * aseq n)) ∧
            ∀ s : ℕ, s < 2 ^ (kseq n - r_seq n) * M0_seq n →
              HasSpatialCollarConditionalVarianceFloor N (Lk_seq n)
                (2 ^ (kseq n) * M0_seq n) (s * 2 ^ (r_seq n)) (2 ^ (r_seq n))
                (βseq n) (q_seq n)) →
          (∀ᶠ n in atTop,
            staticGlueballVarianceDirichletFloor N (kseq n) 0 K_phys (aseq n) (βseq n) ≤
              weightedVariance (wk_seq n) (O_oct n)) →
          let O_ext : ∀ n, Option ι → GaugeConfig N (Mseq_c n) → ℝ :=
            fun n o => Option.elim o (O_oct n) (O_ch n)
          let F_ext : ∀ n, Option ι → GaugeConfig N (Lk_seq n) → ℝ :=
            fun n o U =>
              O_ext n o
                (pureRGDecimate (kseq n)
                  (timeShiftConfig ((2 ^ (kseq n - 1) : ℕ) : ZMod (Lk_seq n 0)) U))
          let Z_ext : ℕ → Option ι → ℝ :=
            fun n o =>
              Option.elim o
                ((Real.sqrt (weightedConnectedCorrelator (wk_seq n) (O_oct n) 1))⁻¹)
                (fun α => (Real.sqrt (weightedVariance (wk_seq n) (O_ch n α)))⁻¹)
          Fintype.card OctahedralGroup48 = 48 ∧
          Fintype.card OctahedralChargeGroup96 = 96 ∧
          (∀ (n : ℕ) (gc : OctahedralChargeGroup96) (U : GaugeConfig N (Lseq n)),
            F_phys n (octahedralChargeActConfig gc U) = F_phys n U) ∧
          ∃ (φ : ℕ → ℕ) (δ_RG : ℝ) (H_cont : ℝ → ℝ)
            (Γ : Option ι → Option ι → ℕ → ℝ)
            (hΓ : IsJointMultiChannelOSGramFamily Γ)
            (hbd : ∀ o₁ o₂ : Option ι, ∃ B : ℝ, ∀ r : ℕ, |Γ o₁ o₂ r| ≤ B),
            StrictMono φ ∧
            d_RG / 2 ≤ δ_RG ∧
            δ_RG ≤ d_RG ∧
            Tendsto (fun j => ((2 ^ (kseq (φ j)) : ℕ) : ℝ) * aseq (φ j)) atTop (nhds δ_RG) ∧
            (∀ (o₁ o₂ : Option ι) (r : ℕ),
              Tendsto
                (fun j =>
                  (Z_ext (φ j) o₁ * Z_ext (φ j) o₂) *
                    osCrossCorrelator N (Lk_seq (φ j)) (βseq (φ j))
                      (F_ext (φ j) o₁) (F_ext (φ j) o₂) (r * 2 ^ (kseq (φ j))))
                atTop (nhds (Γ o₁ o₂ r))) ∧
            (∀ r : ℕ, Γ none none r = H_cont ((r : ℝ) * δ_RG)) ∧
            Γ none none 0 = 1 ∧
            Real.exp (-K_phys * δ_RG) ≤ Γ none none 1 ∧
            (∀ r : ℕ,
              Real.exp (-K_phys * ((r : ℝ) * δ_RG)) ≤ Γ none none r ∧
                Γ none none r ≤ Real.exp (-γ_phys * ((r : ℝ) * δ_RG))) ∧
            (∀ (o₁ o₂ : Option ι) (r : ℕ),
              |Γ o₁ o₂ r| ≤ Real.exp (-γ_phys * ((r : ℝ) * δ_RG))) ∧
            Continuous H_cont ∧
            (∀ t : ℝ, t ≤ 0 → H_cont t = 1) ∧
            (∀ T : ℝ, 0 ≤ T → ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop,
              ∀ t ∈ Set.Icc (0 : ℝ) T,
                |posTimeStepCorrelator N (Lseq (φ j)) (βseq (φ j)) (F_phys (φ j))
                  (2 ^ (kseq (φ j))) (aseq (φ j)) t - H_cont t| < ε) ∧
            (∀ Ψ : OSQuotientSpace hΓ,
              0 ≤ osQuotientNormSq hΓ Ψ ∧ (osQuotientNormSq hΓ Ψ = 0 ↔ Ψ = 0)) ∧
            osChannelClass hΓ none ≠ 0 ∧
            osQuotientNormSq hΓ (osChannelClass hΓ none) = 1 ∧
            (∀ Ψ : OSQuotientSpace hΓ, osQuotientShift hΓ hbd 0 Ψ = Ψ) ∧
            (∀ (τ₁ τ₂ : ℕ) (Ψ : OSQuotientSpace hΓ),
              osQuotientShift hΓ hbd τ₁ (osQuotientShift hΓ hbd τ₂ Ψ) =
                osQuotientShift hΓ hbd (τ₁ + τ₂) Ψ) ∧
            (∀ (τ : ℕ) (Ψ Φ : OSQuotientSpace hΓ),
              osQuotientInner hΓ (osQuotientShift hΓ hbd τ Ψ) Φ =
                osQuotientInner hΓ Ψ (osQuotientShift hΓ hbd τ Φ)) ∧
            (∀ (o₁ o₂ : Option ι) (r : ℕ),
              osQuotientInner hΓ (osChannelClass hΓ o₁)
                (osQuotientShift hΓ hbd r (osChannelClass hΓ o₂)) = (Γ o₁ o₂ r : ℂ)) ∧
            (∀ α : ι,
              (∀ᶠ n in atTop, ∀ V : GaugeConfig N (Mseq_c n),
                O_ch n α (chargeConjConfig V) = -O_ch n α V) →
              ∀ r : ℕ,
                Γ none (some α) r = 0 ∧
                osQuotientInner hΓ (osChannelClass hΓ none)
                  (osQuotientShift hΓ hbd r (osChannelClass hΓ (some α))) = 0) ∧
            Real.exp (-K_phys * δ_RG) ≤ osQuotientShiftOpNorm hΓ hbd 1 ∧
            osQuotientShiftOpNorm hΓ hbd 1 ≤ Real.exp (-γ_phys * δ_RG) ∧
            (∀ r : ℕ,
              osQuotientShiftOpNorm hΓ hbd r = (osQuotientShiftOpNorm hΓ hbd 1) ^ r) ∧
            (∀ (r : ℕ) (Ψ : OSQuotientSpace hΓ),
              osQuotientNormSq hΓ (osQuotientShift hΓ hbd r Ψ) ≤
                Real.exp (-2 * osQuotientSpectralGap hΓ hbd δ_RG * ((r : ℝ) * δ_RG)) *
                  osQuotientNormSq hΓ Ψ) ∧
            (∃ m_gap : ℝ,
              0 < γ_phys ∧
              γ_phys ≤ osQuotientSpectralGap hΓ hbd δ_RG ∧
              osQuotientSpectralGap hΓ hbd δ_RG ≤ m_gap ∧
              m_gap ≤ K_phys ∧
              Tendsto (fun t : ℝ => (-Real.log (H_cont t)) / t) atTop (nhds m_gap) ∧
              (∀ Δt : ℝ, 0 < Δt →
                Tendsto (continuumEffectiveMass Δt (fun r : ℕ => H_cont ((r : ℝ) * Δt)))
                  atTop (nhds m_gap)) ∧
              Tendsto (continuumEffectiveMass δ_RG (Γ none none)) atTop (nhds m_gap))) :=
  ⟨fun {_Λ _d _K} hΛ hd hK _βseq hβ M0 Ms _ _ hpt hps =>
      ⟨continuumTrajectory_autoGeometry_and_logLattice_m52 hN hΛ hd hβ M0 Ms hpt hps,
       staticVariance_implies_dirichlet_and_headroom_m52 hN hΛ hd hK hβ M0 Ms hpt hps⟩,
   fun {_Λ _d _γ} hΛ hd hγ {_ι} _ βseq hβ M0 Ms _ _ rseq qseq Och hzs hg hc hpt hps hfc =>
      fineCollar_varianceNormalized_osQuotient_m52
        hN hΛ hd hγ βseq hβ M0 Ms rseq qseq Och hzs hg hc hpt hps hfc,
   fun {_Λ _d _γ _K} hΛ hd hγ hK {_ι} _ βseq hβ M0 Ms _ _ rseq qseq Och hzs hg hc hpt hps
      hfc hst =>
      staticVariance_and_fineCollar_continuum_closure_m52
        hN hΛ hd hγ hK βseq hβ M0 Ms rseq qseq Och hzs hg hc hpt hps hfc hst⟩

end TruthMines.YangMills4DMassGap
