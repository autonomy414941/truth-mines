module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.Order.Real
public import Mathlib.Topology.Sequences
public import TruthMines.YangMills4DMassGap.ContinuumSpectralAndOctahedral
public import TruthMines.YangMills4DMassGap.PlaquetteThermodynamics

/-!
# Variance-Normalized Joint Two-Slice (`{x_0 = k, x_0 = 2M - k}`) `O_h`-Clover Contraction and Common-Subsequence Reference-Time Shift Identity `H_{2δ}(t) = H_δ(t + δ) / H_δ(δ)`

Extends `CenterNeutralClusterGap` and `ContinuumSpectralAndOctahedral` in two directions:

1. **Plaquette-Disjoint `linkGibbsUpdate` Commutativity, Order-Invariance of Two-Link
   `pastLinkGibbsFluctSum`, Variance-Normalized Two-Slice (`1 ≤ k`) and Separated Zero-Slice
   (`k = 0`) Bilinear `O_h`-Clover Contractions, and Exact Multiscale Thickness-Increment /
   Collective Slab-Residual Decomposition**
   (`linkGibbsUpdate_comm_of_sharedIncidentPlaquettes_empty`,
   `pastLinkGibbsFluctSum_pair_comm_of_sharedIncidentPlaquettes_empty`,
   `sliceOctahedralScalarPlaquette`,
   `wilsonVariance_blockFoldedTransfer_twoSliceOctahedralClover_le_volumeUniform`,
   `pastLinkGibbsFluctSum_and_blockFoldedTransfer_twoSliceBilinearOctahedralClover_ge_wilsonVariance`,
   `pastLinkGibbsFluctSum_shiftedProduct_twoSliceOctahedralClover_ge_wilsonVariance`,
   `zeroSliceClover_disjoint_and_indep_of_coord3_sep`,
   `zeroSliceClover_coord3_shift_two_sep`,
   `pastLinkGibbsFluctSum_and_blockFoldedTransfer_zeroSliceSeparatedBilinearOctahedralClover_ge_wilsonVariance`,
   `blockFoldedTransfer_fluct_eq_add_thickness_increment`,
   `collarOnly_pastLinkGibbsFluctSum_ceiling_and_collectiveSlabResidual_ge`,
   `fixedThickness_and_evenPosition_collarOnly_varianceRatio_le_of_singleStep`,
   `continuum_no_uniform_fixedThickness_or_evenPosition_collarOnly_floor_of_singleStep`,
   `blockFoldedTransfer_fluct_eq_sum_unitRungs_and_interiorSlabUpdates`,
   `wilsonVariance_beyondUnitStep_and_slabContraction_of_perRungFloor`,
   `hasSpatialCollarConditionalVarianceFloor_of_spacingScaledPerRungFloor`,
   `perRungConditionalVarianceFloor_iff_foldedTransferVarianceContraction`,
   `pastPerRungFloor_ceiling_of_singleStep`):
   Proves exact commutativity of single-link heat-bath updates across plaquette-disjoint links and
   order-invariance `pastLinkGibbsFluctSum [e₁, e₂] = pastLinkGibbsFluctSum [e₂, e₁]`, yielding
   deterministic fixed-order `Var_β(H)`-normalized conditional-Gibbs fluctuation lower bounds
   across all 4-parameter nonlinear cross-slice bilinear polynomials (`1 ≤ k`) and spatially
   separated zero-slice bilinear polynomials (`k = 0`, instantiated concretely for `4 ≤ L 3`);
   proves as a **conditional consistency check** (assuming `hsingle_step` and `htemp_sched`) an
   all-`β` finite-torus quantitative ceiling and weak-coupling (`β → ∞`) vanishing theorem showing
   that any uniform variance-ratio floor `1 - q_k²` across fixed lattice thickness `ℓ₀ ≥ 2`
   (`(s + 1) * ℓ₀ ≤ M_k`)—and hence across **even positions `2s` (`2(s + 1) ≤ M_k`) for single-slice
   `ℓ = 1` conditional variance or arbitrary-length collar-only update lists
   `es ⊆ IsPastFoldedLink M_k (2s)`**, as well as any per-rung floor `η_k` on the full past
   algebra `∀ m < M_k` (`pastPerRungFloor_ceiling_of_singleStep`)—is bounded above by `O(a(β_k)) → 0`;
   and proves that a one-step folded-transfer spectral-gap / variance-contraction hypothesis
   `Var_β(T_m g) ≤ (1 - 2 γ_phys a(β_k)) Var_β(g)` on `IsPastFoldedLink M m` (equivalently
   `(2 γ_phys a(β_k)) Var_β(g) ≤ ⟨(g - T_m g)²⟩_β`,
   `perRungConditionalVarianceFloor_iff_foldedTransferVarianceContraction`) compounds across
   `ℓ_k = ⌈d_blk / a(β_k)⌉` interior-slab unit rungs (`∑_{j=0}^{ℓ-1} ⟨(T_j h - T_{j+1} h)²⟩_β`)
   into uniform `q₀ = exp(-γ_phys d_blk) < 1` in `HasSpatialCollarConditionalVarianceFloor` (with
   sharp compatibility `γ_phys ≤ B_step / δ` under `hsingle_step`).

2. **Common-Subsequence Reference-Time Shift Identity `H_{2δ}(t) = H_δ(t + δ) / H_δ(δ)`,
   Quantitative Floor `exp(-B_step) ≤ H_δ(δ)`, and Exact Continuum Mass Invariance
   `m_gap(2δ) = m_gap(δ)`**
   (`exists_subseq_spIso_singleStep_delta_and_twoDelta_shiftIdentity_and_same_massGap`):
   Proves on a single common subsequence `φ` under the single-step reference-time bound at `m_k`
   that the `2 * δ`-normalized continuous-time limit `H_{2δ}` and the `δ`-normalized limit `H_δ`
   satisfy `0 < exp(-B_step) ≤ H_δ(δ)`, `H_{2δ}(t) = H_δ(t + δ) / H_δ(δ)` for all `t ≥ 0`,
   two-sided continuous-time exponential sandwiches
   `exp(-(B_step / δ) * t) ≤ H_δ(t), H_{2δ}(t) ≤ exp(-((-ln q₀) / d_blk) * t)`, and share the
   exact same asymptotic physical mass `m_gap` bounded by
   `0 < (-ln q₀) / d_blk ≤ osQuotientSpectralGap hΓ hbd (2 * δ) ≤ m_gap ≤ B_step / δ`.

3. **Unconditional `e^{-12β}`-Free Polynomial `Ω((1 + β)^{-3})` Dyson–Schwinger Conditional-Gibbs
   and One- and Multi-Rung Folded-Transfer Coercivity on 4D `SU(N)` (`N ≥ 2`)**
   (`plaquette_defect_le_six_mul_avgPlaquette_defect`,
   `exists_beta_individualPlaquette_ge_half`,
   `dysonSchwinger_linkGibbsUpdate_secondVar_indexedPlaquette`,
   `linkGibbsUpdate_fluct_indexedPlaquette_ge_inv_beta_cube`,
   `weakCoupling_inv_beta_cube_coercivity_singlePlaquette`,
   `pastLinkGibbsFluctSum_eq_sum_of_plaquetteDisjoint`,
   `allCoupling_polynomial_coercivity_octahedralClover_and_twoSliceLinear`,
   `sliceZeroMomentumOctahedralClover`,
   `weakCoupling_extensive_zeroMomentum_octahedralClover_inv_beta_cube`):
   Establishes an exact non-perturbative second-variation conditional-Gibbs Dyson–Schwinger
   identity on `SU(N)` (`N ≥ 1`), combines it with 4D translation-invariant individual-plaquette
   positivity `1 / 2 ≤ ⟨P_p⟩_β` (`β ≥ β₀(N)`) and Casimir Cauchy–Schwarz to prove an all-`SU(N)`
   (`N ≥ 2`), 4D-volume-uniform, `e^{-12β}`-free `Ω(β^{-3})` conditional-Gibbs and total-variance
   lower bound on individual plaquettes and an all-coupling (`∀ β ≥ 0`) `c_poly / (2 * (1 + β) ^ 3)`
   (super-exponentially dominating `a(β)^p` for every `p > 0`) one- and multi-rung variance-ratio
   coercivity across single-slice, joint two-slice (`1 ≤ k`), and separated zero-slice (`k = 0`)
   linear `O_h`-clover channels, sharpened to `N`-uniform `Ω(β⁻²)` via the exact fourth-moment
   Dyson–Schwinger identity (`wilsonExpectation_pow_four_firstVar_eq_three_mul`,
   `linkGibbsUpdate_fluct_indexedPlaquette_ge_inv_beta_sq`,
   `weakCoupling_inv_beta_sq_coercivity_singlePlaquette`,
   `wilsonVariance_sliceZeroMomentumOctahedralClover_eq_sum_spatialCov`,
   `weakCoupling_extensive_zeroMomentum_octahedralClover_inv_beta_sq`,
   `blockFoldedTransfer_iterated_rungLoss_product`).

4. **Time-Evolved Folded-Transfer `L²`-Projection Calculus, Exact Quarter-Torus Midpoint Reflection
   Identity `Var_β(T_j O) = C_O(2j)`, UV-vs-IR Rung-`j` Hankel-Defect Balance, and Unconditional
   `Ω(β⁻²)` Positive-Time Correlator Drops**
   (`foldedTransfer_selfAdjoint_and_orthProj_past`,
   `blockFoldedTransfer_rungFluct_inner_eq_cov_diff`,
   `wilsonVariance_blockFoldedTransfer_ge_correlator_ratio`,
   `wilsonVariance_blockFoldedTransfer_quarterTorus_eq_correlator`,
   `quarterTorus_uvIr_rungLoss_balance`,
   `positiveTime_sliceConnectedCorrelator_drop_ge_inv_beta_sq`):
   Proves `L²(μ_β)` self-adjoint orthogonal-projection structure of `foldedTransfer`, sharp
   folded-torus time-evolved variance lower bounds `2 C_O(j)² ≤ (C_O(0) + C_O(2j)) Var_β(T_j O)`
   (guaranteeing `0 < Var_β(T_j P_oct)` at every intermediate rung `1 ≤ j < M` for all `β > 0`),
   the exact non-perturbative midpoint reflection identity `Var_β(T_j O) = C_O(2j)` and cumulative
   rung-loss identity `∑_{r < j} ⟨(T_r O - T_{r+1} O)²⟩_β = C_O(0) - C_O(2j)` on `L 0 = 4 * j`
   (`j ≥ 2`), the exact UV-vs-IR rung-`j` Hankel-defect balance quantifying how multi-state
   log-convexity excess mediates between equal-time `δ_UV = Ω(β⁻²)` and time-evolved `Δ_j`, and
   unconditional `1 / V_3`-free, `N`-uniform `Ω(β⁻²)` positive-time correlator drops across all
   `1 ≤ τ ≤ 2M - 1` for both `P_oct` (including unconditional multiplicative `1 - Ω(β⁻²)`
   contraction) and `O_zm` (unconditional absolute drop + `χ_max`-conditional multiplicative
   contraction).
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.YangMills4DMassGap

open MeasureTheory Filter Topology
open scoped BigOperators Matrix

private theorem linkHaarVariance_const_mul_twoSlice {N : ℕ} {L : Fin 4 → ℕ}
    (e₀ : Link4D L) (c : ℝ) (F : GaugeConfig N L → ℝ)
    (U : GaugeConfig N L) :
    linkHaarVariance e₀ (fun W => c * F W) U = c ^ 2 * linkHaarVariance e₀ F U := by
  have hmean : linkHaarMean e₀ (fun W => c * F W) U = c * linkHaarMean e₀ F U := by
    unfold linkHaarMean
    exact integral_const_mul c _
  unfold linkHaarVariance
  have hpt : (fun V : SUN N => (c * F (Function.update U e₀ V) -
      linkHaarMean e₀ (fun W => c * F W) U) ^ 2) =
      fun V => c ^ 2 * (F (Function.update U e₀ V) - linkHaarMean e₀ F U) ^ 2 := by
    funext V; rw [hmean]; ring
  rw [hpt, integral_const_mul]

/-! ## Section 15: Variance-Normalized Joint Two-Slice (`{x_0 = k, x_0 = 2M - k}`) `O_h`-Clover
Contraction Across All Interior Block Positions `1 ≤ k` and Common-Subsequence Reference-Time
Shift Identity `H_{2δ}(t) = H_δ(t + δ) / H_δ(δ)` (`m_gap(2δ) = m_gap(δ)`) -/

/-- Time-shifted 12-plaquette spatial `O_h` clover supported on Euclidean time slice `τ : ZMod (L 0)`. -/
noncomputable def sliceOctahedralScalarPlaquette {N : ℕ} {L : Fin 4 → ℕ}
    (τ : ZMod (L 0)) (x : Site4D L) (U : GaugeConfig N L) : ℝ :=
  zeroSliceOctahedralScalarPlaquette x (timeShiftConfig τ U)

/-- Canonical spatial anchor link on Euclidean time slice `τ : ZMod (L 0)` for
`sliceOctahedralScalarPlaquette τ x`. -/
def sliceOctahedralCloverAnchorLink {L : Fin 4 → ℕ}
    (τ : ZMod (L 0)) (x : Site4D L) : Link4D L :=
  timeShiftLinkEquiv L τ (octahedralCloverAnchorLink x)

private theorem timeShiftConfig_update_anchor {N : ℕ} {L : Fin 4 → ℕ}
    (τ : ZMod (L 0)) (e₀ : Link4D L) (U : GaugeConfig N L) (V : SUN N) :
    timeShiftConfig τ (Function.update U (timeShiftLinkEquiv L τ e₀) V) =
      Function.update (timeShiftConfig τ U) e₀ V := by
  funext ⟨y, μ⟩
  rw [timeShiftConfig_apply]
  by_cases h : (y, μ) = e₀
  · subst h
    change Function.update U (timeShiftLinkEquiv L τ (y, μ)) V
        (timeShiftLinkEquiv L τ (y, μ)) =
      Function.update (timeShiftConfig τ U) (y, μ) V (y, μ)
    rw [Function.update_self, Function.update_self]
  · have hne : timeShiftLinkEquiv L τ (y, μ) ≠ timeShiftLinkEquiv L τ e₀ :=
      fun heq => h ((timeShiftLinkEquiv L τ).injective heq)
    change Function.update U (timeShiftLinkEquiv L τ e₀) V
        (timeShiftLinkEquiv L τ (y, μ)) =
      Function.update (timeShiftConfig τ U) e₀ V (y, μ)
    rw [Function.update_of_ne hne, Function.update_of_ne h]
    exact (timeShiftConfig_apply τ U y μ).symm

private theorem linkHaarVariance_timeShiftLinkEquiv {N : ℕ} {L : Fin 4 → ℕ}
    (τ : ZMod (L 0)) (e₀ : Link4D L) (F : GaugeConfig N L → ℝ) (U : GaugeConfig N L) :
    linkHaarVariance (timeShiftLinkEquiv L τ e₀) (fun W => F (timeShiftConfig τ W)) U =
      linkHaarVariance e₀ F (timeShiftConfig τ U) := by
  have hmean :
      linkHaarMean (timeShiftLinkEquiv L τ e₀) (fun W => F (timeShiftConfig τ W)) U =
        linkHaarMean e₀ F (timeShiftConfig τ U) := by
    unfold linkHaarMean
    congr 1; funext V; dsimp only
    rw [timeShiftConfig_update_anchor]
  unfold linkHaarVariance
  congr 1; funext V; dsimp only
  rw [timeShiftConfig_update_anchor, hmean]

/-- **Variance-Normalized, 4D-Volume-Uniform, All-Block-Position (`1 ≤ k`, `1 ≤ ℓ`, `k + ℓ ≤ M`)
Joint Two-Slice (`{x_0 = k, x_0 = 2M - k}`) `O_h`-Clover Contraction**:
For every interior block index `1 ≤ k` and thickness `1 ≤ ℓ` with `k + ℓ ≤ M` on `L 0 = 2 * M`
(`L_1, L_2, L_3 ≥ 3`, `β ≥ 0`), and every linear combination
`H(U) = c_+ * sliceOctahedralScalarPlaquette k x_+ U + c_- * sliceOctahedralScalarPlaquette (2M - k) x_- U`
jointly depending on **both** folded spatial boundary slices `{x_0 = k, x_0 = 2M - k}` of
`IsFoldedBoundarySpatialLink M k`:
1. `H` is continuous, globally `SU(N)` gauge-invariant, and supported purely on
   `IsFoldedBoundarySpatialLink M k`;
2. By `sharedIncidentPlaquettes_empty_of_foldedBoundarySlices`, the two slice anchors are
   plaquette-disjoint across all `1 ≤ k < M` (even when `x_+` and `x_-` coincide spatially), giving
   `(1 / 144) e^{-12 β} haarTraceVariance N * (c_+² + c_-²) ≤ ⟨(H - blockFoldedTransfer M k β ℓ H)²⟩_β`;
3. Normalizing by `wilsonVariance N L β H ≤ 2 * (c_+² + c_-²)` yields the **variance-normalized**
   two-slice contraction floor
   `(1 / 288) e^{-12 β} haarTraceVariance N * Var_β(H) ≤ ⟨(H - blockFoldedTransfer M k β ℓ H)²⟩_β`
   and `Var_β(blockFoldedTransfer M k β ℓ H) ≤ (1 - (1 / 288) e^{-12 β} haarTraceVariance N) Var_β(H)`
   uniformly across all `(c_+, c_-) ∈ ℝ²`, all block positions `1 ≤ k`, and all `L_1, L_2, L_3 ≥ 3`.
Scope note: while this survives `Var_β(H)` normalization across joint two-slice clover combinations
at every interior block position `k`, local Haar comparison still leaves `e^{-12 β} → 0` as `β → ∞`,
illustrating why weak-coupling progress must eliminate the `e^{-12 β}` loss via the `e^{-12 β}`-free
Gibbs-Dirichlet criterion `hasSpatialCollarConditionalVarianceFloor_of_pastLinkGibbsFluctSum_ratio`. -/
theorem wilsonVariance_blockFoldedTransfer_twoSliceOctahedralClover_le_volumeUniform
    {N : ℕ} (hN : 2 ≤ N) {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    {M k ℓ : ℕ} (heven : L 0 = 2 * M) (hk1 : 1 ≤ k) (hℓ : 1 ≤ ℓ) (hkℓ : k + ℓ ≤ M)
    (hLs : ∀ i : Fin 3, 3 ≤ L i.succ) {β : ℝ} (hβ : 0 ≤ β)
    (x_pos x_neg : Site4D L) (c_pos c_neg : ℝ) :
    let τ_pos : ZMod (L 0) := ((k : ℕ) : ZMod (L 0))
    let τ_neg : ZMod (L 0) := ((2 * M - k : ℕ) : ZMod (L 0))
    let H : GaugeConfig N L → ℝ := fun U =>
      c_pos * sliceOctahedralScalarPlaquette τ_pos x_pos U +
        c_neg * sliceOctahedralScalarPlaquette τ_neg x_neg U
    let c_ratio : ℝ := (1 / 288 : ℝ) * Real.exp (-12 * β) * haarTraceVariance N
    Continuous H ∧
      (∀ (γ : Site4D L → SUN N) (U : GaugeConfig N L), H (gaugeTransform γ U) = H U) ∧
      (∀ U₁ U₂ : GaugeConfig N L,
        (∀ e : Link4D L, IsFoldedBoundarySpatialLink M k e → U₁ e = U₂ e) → H U₁ = H U₂) ∧
      0 < c_ratio ∧
      c_ratio < 1 ∧
      (1 / 144 : ℝ) * Real.exp (-12 * β) * haarTraceVariance N * (c_pos ^ 2 + c_neg ^ 2) ≤
        wilsonExpectation N L β (fun U => (H U - blockFoldedTransfer M k β ℓ H U) ^ 2) ∧
      c_ratio * wilsonVariance N L β H ≤
        wilsonExpectation N L β (fun U => (H U - blockFoldedTransfer M k β ℓ H U) ^ 2) ∧
      wilsonVariance N L β (blockFoldedTransfer M k β ℓ H) ≤
        (1 - c_ratio) * wilsonVariance N L β H := by
  intro τ_pos τ_neg H c_ratio
  have hN1 : 1 ≤ N := by omega
  have hkM : k < M := by omega
  have hL0 : 2 ≤ L 0 := by omega
  have hval_pos : τ_pos.val = k := by
    dsimp only [τ_pos]
    exact ZMod.val_natCast_of_lt (by omega : k < L 0)
  have hval_neg : τ_neg.val = 2 * M - k := by
    dsimp only [τ_neg]
    exact ZMod.val_natCast_of_lt (by omega : 2 * M - k < L 0)
  have hP_pos_cont : Continuous (sliceOctahedralScalarPlaquette (N := N) τ_pos x_pos) :=
    (continuous_zeroSliceOctahedralScalarPlaquette x_pos).comp (continuous_timeShiftConfig τ_pos)
  have hP_neg_cont : Continuous (sliceOctahedralScalarPlaquette (N := N) τ_neg x_neg) :=
    (continuous_zeroSliceOctahedralScalarPlaquette x_neg).comp (continuous_timeShiftConfig τ_neg)
  have hH_cont : Continuous H :=
    (continuous_const.mul hP_pos_cont).add (continuous_const.mul hP_neg_cont)
  have hH_gauge : ∀ (γ : Site4D L → SUN N) (U : GaugeConfig N L),
      H (gaugeTransform γ U) = H U := by
    intro γ U
    dsimp only [H, sliceOctahedralScalarPlaquette]
    rw [timeShiftConfig_gaugeTransform, timeShiftConfig_gaugeTransform,
      zeroSliceOctahedralScalarPlaquette_gaugeTransform,
      zeroSliceOctahedralScalarPlaquette_gaugeTransform]
  have hslice_bd : ∀ (τ : ZMod (L 0)) (x : Site4D L),
      (τ.val = k ∨ τ.val + k = 2 * M) →
      ∀ U₁ U₂ : GaugeConfig N L,
        (∀ e : Link4D L, IsFoldedBoundarySpatialLink M k e → U₁ e = U₂ e) →
        sliceOctahedralScalarPlaquette (N := N) τ x U₁ =
          sliceOctahedralScalarPlaquette (N := N) τ x U₂ := by
    intro τ x hτ U₁ U₂ heq
    unfold sliceOctahedralScalarPlaquette
    refine isZeroSliceSpatialObservable_zeroSliceOctahedralScalarPlaquette x _ _ ?_
    intro ⟨y, μ⟩ hμ hy0
    dsimp only at hμ hy0
    rw [timeShiftConfig_apply, timeShiftConfig_apply]
    refine heq (timeShiftSite τ y, μ) ⟨hμ, ?_⟩
    have ht0 : timeShiftSite τ y 0 = τ := by
      simp [timeShiftSite, hy0]
    dsimp only
    rw [ht0]
    exact hτ
  have hH_bd : ∀ U₁ U₂ : GaugeConfig N L,
      (∀ e : Link4D L, IsFoldedBoundarySpatialLink M k e → U₁ e = U₂ e) → H U₁ = H U₂ := by
    intro U₁ U₂ heq
    dsimp only [H]
    rw [hslice_bd τ_pos x_pos (Or.inl hval_pos) U₁ U₂ heq,
      hslice_bd τ_neg x_neg (Or.inr (by rw [hval_neg]; omega)) U₁ U₂ heq]
  have hH_past : ∀ U₁ U₂ : GaugeConfig N L,
      (∀ e : Link4D L, IsPastFoldedLink M k e → U₁ e = U₂ e) → H U₁ = H U₂ :=
    fun _ _ heq => hH_bd _ _ fun e he => heq e he.isPastFoldedLink
  let e_pos : Link4D L := sliceOctahedralCloverAnchorLink τ_pos x_pos
  let e_neg : Link4D L := sliceOctahedralCloverAnchorLink τ_neg x_neg
  have hanch_zero : ∀ x : Site4D L,
      (octahedralCloverAnchorLink x).2 ≠ 0 ∧ (octahedralCloverAnchorLink x).1 0 = 0 := by
    intro x
    have hdef : octahedralCloverAnchorLink x =
        (shiftSite (Function.update x 0 0) 1, (2 : Fin 4)) := rfl
    rw [hdef]
    exact ⟨show (2 : Fin 4) ≠ 0 by decide, by simp [shiftSite]⟩
  have he_pos_bd : IsFoldedBoundarySpatialLink M k e_pos ∧ (e_pos.1 0).val = k := by
    rcases hanch_zero x_pos with ⟨hsp, h0⟩
    have ht : e_pos.1 0 = τ_pos := by
      change timeShiftSite τ_pos (octahedralCloverAnchorLink x_pos).1 0 = τ_pos
      simp [timeShiftSite, h0]
    have hvt : (e_pos.1 0).val = k := by rw [ht, hval_pos]
    exact ⟨⟨hsp, Or.inl hvt⟩, hvt⟩
  have he_neg_bd : IsFoldedBoundarySpatialLink M k e_neg ∧ (e_neg.1 0).val + k = 2 * M := by
    rcases hanch_zero x_neg with ⟨hsp, h0⟩
    have ht : e_neg.1 0 = τ_neg := by
      change timeShiftSite τ_neg (octahedralCloverAnchorLink x_neg).1 0 = τ_neg
      simp [timeShiftSite, h0]
    have hvt : (e_neg.1 0).val + k = 2 * M := by rw [ht, hval_neg]; omega
    exact ⟨⟨hsp, Or.inr hvt⟩, hvt⟩
  have hdisj_pn : e_pos ≠ e_neg ∧ sharedIncidentPlaquettes e_pos e_neg = ∅ :=
    sharedIncidentPlaquettes_empty_of_foldedBoundarySlices heven hk1 hkM
      he_pos_bd.2 he_neg_bd.2
  have hdisj_np : e_neg ≠ e_pos ∧ sharedIncidentPlaquettes e_neg e_pos = ∅ := by
    refine ⟨hdisj_pn.1.symm, Finset.eq_empty_iff_forall_notMem.mpr fun p hp => ?_⟩
    rw [sharedIncidentPlaquettes, Finset.mem_filter, incidentPlaquettes, Finset.mem_filter] at hp
    have hp' : p ∈ sharedIncidentPlaquettes e_pos e_neg := by
      rw [sharedIncidentPlaquettes, Finset.mem_filter, incidentPlaquettes, Finset.mem_filter]
      exact ⟨⟨Finset.mem_univ p, hp.2⟩, hp.1.2⟩
    rw [hdisj_pn.2] at hp'
    exact Finset.notMem_empty p hp'
  let links : Fin 2 → Link4D L := fun i => if i = 0 then e_pos else e_neg
  let fs : Fin 2 → GaugeConfig N L → ℝ := fun i =>
    if i = 0 then fun U => c_pos * sliceOctahedralScalarPlaquette τ_pos x_pos U
    else fun U => c_neg * sliceOctahedralScalarPlaquette τ_neg x_neg U
  let f₀ : GaugeConfig N L → ℝ := fun _ => 0
  have hlinks0 : links 0 = e_pos := rfl
  have hlinks1 : links 1 = e_neg := rfl
  have hfs0 : fs 0 = fun U => c_pos * sliceOctahedralScalarPlaquette τ_pos x_pos U := rfl
  have hfs1 : fs 1 = fun U => c_neg * sliceOctahedralScalarPlaquette τ_neg x_neg U := rfl
  have hfin2 : ∀ i : Fin 2, i = 0 ∨ i = 1 := fun i => by
    by_cases h0 : i.val = 0
    · left; exact Fin.ext h0
    · right; exact Fin.ext (by have := i.2; omega)
  have hlinks_past : ∀ i : Fin 2, IsPastFoldedLink M (k + ℓ - 1) (links i) := by
    intro i; rcases hfin2 i with rfl | rfl
    · rw [hlinks0]; exact IsPastFoldedLink.mono (by omega : k ≤ k + ℓ - 1) he_pos_bd.1.isPastFoldedLink
    · rw [hlinks1]; exact IsPastFoldedLink.mono (by omega : k ≤ k + ℓ - 1) he_neg_bd.1.isPastFoldedLink
  have hfs_cont : ∀ i : Fin 2, Continuous (fs i) := by
    intro i; rcases hfin2 i with rfl | rfl
    · rw [hfs0]; exact continuous_const.mul hP_pos_cont
    · rw [hfs1]; exact continuous_const.mul hP_neg_cont
  have hdisj : ∀ i j : Fin 2, i ≠ j →
      links i ≠ links j ∧ sharedIncidentPlaquettes (links i) (links j) = ∅ := by
    intro i j hij
    rcases hfin2 i with rfl | rfl <;> rcases hfin2 j with rfl | rfl
    · exact absurd rfl hij
    · rw [hlinks0, hlinks1]; exact hdisj_pn
    · rw [hlinks1, hlinks0]; exact hdisj_np
    · exact absurd rfl hij
  have hfs_indep : ∀ i j : Fin 2, i ≠ j →
      ∀ (U : GaugeConfig N L) (V : SUN N), fs i (Function.update U (links j) V) = fs i U := by
    intro i j hij U V
    rcases hfin2 i with rfl | rfl <;> rcases hfin2 j with rfl | rfl
    · exact absurd rfl hij
    · rw [hfs0, hlinks1]
      apply congrArg (c_pos * ·)
      unfold sliceOctahedralScalarPlaquette
      refine isZeroSliceSpatialObservable_zeroSliceOctahedralScalarPlaquette x_pos _ _ ?_
      intro ⟨y, μ⟩ _ hy0
      dsimp only at hy0
      rw [timeShiftConfig_apply, timeShiftConfig_apply]
      have hne_link : (timeShiftSite τ_pos y, μ) ≠ e_neg := by
        intro heq
        have hv0 : ((timeShiftSite τ_pos y, μ).1 0).val = k := by
          dsimp only; simp [timeShiftSite, hy0, hval_pos]
        rw [heq] at hv0
        have := he_neg_bd.2
        omega
      exact Function.update_of_ne hne_link V U
    · rw [hfs1, hlinks0]
      apply congrArg (c_neg * ·)
      unfold sliceOctahedralScalarPlaquette
      refine isZeroSliceSpatialObservable_zeroSliceOctahedralScalarPlaquette x_neg _ _ ?_
      intro ⟨y, μ⟩ _ hy0
      dsimp only at hy0
      rw [timeShiftConfig_apply, timeShiftConfig_apply]
      have hne_link : (timeShiftSite τ_neg y, μ) ≠ e_pos := by
        intro heq
        have hv0 : ((timeShiftSite τ_neg y, μ).1 0).val = 2 * M - k := by
          dsimp only; simp [timeShiftSite, hy0, hval_neg]
        rw [heq] at hv0
        have := he_pos_bd.2
        omega
      exact Function.update_of_ne hne_link V U
    · exact absurd rfl hij
  have hH_eq_sum : (fun U : GaugeConfig N L => (∑ i : Fin 2, fs i U) + f₀ U) = H := by
    funext U
    rw [Fin.sum_univ_two, hfs0, hfs1]
    dsimp only [f₀, H]; ring
  have hsupp_sum : ∀ U₁ U₂ : GaugeConfig N L,
      (∀ e : Link4D L, IsPastFoldedLink M k e → U₁ e = U₂ e) →
        (∑ i : Fin 2, fs i U₁) + f₀ U₁ = (∑ i : Fin 2, fs i U₂) + f₀ U₂ := by
    intro U₁ U₂ heq
    have h1 := congrFun hH_eq_sum U₁
    have h2 := congrFun hH_eq_sum U₂
    rw [h1, h2]
    exact hH_past U₁ U₂ heq
  have hfluct_raw0 := exp_neg_twelve_mul_sum_linkHaarVariance_le_blockFoldedTransfer_fluct
    hN1 heven hℓ hkℓ hβ links fs f₀ hlinks_past hfs_cont continuous_const
    hdisj hfs_indep (fun _ _ _ => rfl) hsupp_sum
  have hfluct_raw :
      Real.exp (-12 * β) *
          (∑ i : Fin 2, wilsonExpectation N L β (linkHaarVariance (links i) (fs i))) ≤
        wilsonExpectation N L β (fun U => (H U - blockFoldedTransfer M k β ℓ H U) ^ 2) := by
    have hrhs_eq :
        (fun U : GaugeConfig N L =>
          (((∑ i : Fin 2, fs i U) + f₀ U) -
            blockFoldedTransfer M k β ℓ (fun W => (∑ i : Fin 2, fs i W) + f₀ W) U) ^ 2) =
        fun U => (H U - blockFoldedTransfer M k β ℓ H U) ^ 2 := by
      funext U
      have hu := congrFun hH_eq_sum U
      rw [hu, hH_eq_sum]
    simpa only [hrhs_eq] using hfluct_raw0
  have hterm0 :
      (1 / 144 : ℝ) * haarTraceVariance N * c_pos ^ 2 ≤
        wilsonExpectation N L β (linkHaarVariance (links 0) (fs 0)) := by
    have hpt : ∀ U : GaugeConfig N L,
        (1 / 144 : ℝ) * haarTraceVariance N * c_pos ^ 2 ≤
          linkHaarVariance (links 0) (fs 0) U := by
      intro U
      rw [hlinks0, hfs0]
      rw [linkHaarVariance_const_mul_twoSlice]
      dsimp only [e_pos, sliceOctahedralCloverAnchorLink]; unfold sliceOctahedralScalarPlaquette
      rw [linkHaarVariance_timeShiftLinkEquiv]
      have hge := linkHaarVariance_zeroSliceOctahedralScalarPlaquette_ge hL0 hLs x_pos
        (timeShiftConfig τ_pos U)
      have hc2_nn : 0 ≤ c_pos ^ 2 := sq_nonneg c_pos
      calc
        (1 / 144 : ℝ) * haarTraceVariance N * c_pos ^ 2
            = c_pos ^ 2 * ((1 / 144 : ℝ) * haarTraceVariance N) := by ring
        _ ≤ c_pos ^ 2 * linkHaarVariance (octahedralCloverAnchorLink x_pos)
              (zeroSliceOctahedralScalarPlaquette x_pos) (timeShiftConfig τ_pos U) :=
              mul_le_mul_of_nonneg_left hge hc2_nn
    have hcont_hv : Continuous (linkHaarVariance (links 0) (fs 0)) := by
      have hfn : linkHaarVariance (links 0) (fs 0) =
          fun U => c_pos ^ 2 * linkHaarVariance (octahedralCloverAnchorLink x_pos)
            (zeroSliceOctahedralScalarPlaquette x_pos) (timeShiftConfig τ_pos U) := by
        funext U
        rw [hlinks0, hfs0]
        rw [linkHaarVariance_const_mul_twoSlice]
        dsimp only [e_pos, sliceOctahedralCloverAnchorLink]; unfold sliceOctahedralScalarPlaquette
        rw [linkHaarVariance_timeShiftLinkEquiv]
      rw [hfn]
      exact continuous_const.mul
        ((continuous_linkHaarVariance _ (continuous_zeroSliceOctahedralScalarPlaquette x_pos)).comp
          (continuous_timeShiftConfig τ_pos))
    have hle_exp : wilsonExpectation N L β
        (fun _ => (1 / 144 : ℝ) * haarTraceVariance N * c_pos ^ 2) ≤
        wilsonExpectation N L β (linkHaarVariance (links 0) (fs 0)) := by
      unfold wilsonExpectation
      refine div_le_div_of_nonneg_right ?_ (le_of_lt (partitionFunction_pos N L β))
      exact integral_mono
        ((continuous_const.mul (continuous_boltzmannWeight β)).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _))
        ((hcont_hv.mul (continuous_boltzmannWeight β)).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _))
        fun U => mul_le_mul_of_nonneg_right (hpt U) (le_of_lt (boltzmannWeight_pos β U))
    rwa [wilsonExpectation_const] at hle_exp
  have hterm1 :
      (1 / 144 : ℝ) * haarTraceVariance N * c_neg ^ 2 ≤
        wilsonExpectation N L β (linkHaarVariance (links 1) (fs 1)) := by
    have hpt : ∀ U : GaugeConfig N L,
        (1 / 144 : ℝ) * haarTraceVariance N * c_neg ^ 2 ≤
          linkHaarVariance (links 1) (fs 1) U := by
      intro U
      rw [hlinks1, hfs1]
      rw [linkHaarVariance_const_mul_twoSlice]
      dsimp only [e_neg, sliceOctahedralCloverAnchorLink]; unfold sliceOctahedralScalarPlaquette
      rw [linkHaarVariance_timeShiftLinkEquiv]
      have hge := linkHaarVariance_zeroSliceOctahedralScalarPlaquette_ge hL0 hLs x_neg
        (timeShiftConfig τ_neg U)
      have hc2_nn : 0 ≤ c_neg ^ 2 := sq_nonneg c_neg
      calc
        (1 / 144 : ℝ) * haarTraceVariance N * c_neg ^ 2
            = c_neg ^ 2 * ((1 / 144 : ℝ) * haarTraceVariance N) := by ring
        _ ≤ c_neg ^ 2 * linkHaarVariance (octahedralCloverAnchorLink x_neg)
              (zeroSliceOctahedralScalarPlaquette x_neg) (timeShiftConfig τ_neg U) :=
              mul_le_mul_of_nonneg_left hge hc2_nn
    have hcont_hv : Continuous (linkHaarVariance (links 1) (fs 1)) := by
      have hfn : linkHaarVariance (links 1) (fs 1) =
          fun U => c_neg ^ 2 * linkHaarVariance (octahedralCloverAnchorLink x_neg)
            (zeroSliceOctahedralScalarPlaquette x_neg) (timeShiftConfig τ_neg U) := by
        funext U
        rw [hlinks1, hfs1]
        rw [linkHaarVariance_const_mul_twoSlice]
        dsimp only [e_neg, sliceOctahedralCloverAnchorLink]; unfold sliceOctahedralScalarPlaquette
        rw [linkHaarVariance_timeShiftLinkEquiv]
      rw [hfn]
      exact continuous_const.mul
        ((continuous_linkHaarVariance _ (continuous_zeroSliceOctahedralScalarPlaquette x_neg)).comp
          (continuous_timeShiftConfig τ_neg))
    have hle_exp : wilsonExpectation N L β
        (fun _ => (1 / 144 : ℝ) * haarTraceVariance N * c_neg ^ 2) ≤
        wilsonExpectation N L β (linkHaarVariance (links 1) (fs 1)) := by
      unfold wilsonExpectation
      refine div_le_div_of_nonneg_right ?_ (le_of_lt (partitionFunction_pos N L β))
      exact integral_mono
        ((continuous_const.mul (continuous_boltzmannWeight β)).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _))
        ((hcont_hv.mul (continuous_boltzmannWeight β)).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _))
        fun U => mul_le_mul_of_nonneg_right (hpt U) (le_of_lt (boltzmannWeight_pos β U))
    rwa [wilsonExpectation_const] at hle_exp
  have hfluct_abs :
      (1 / 144 : ℝ) * Real.exp (-12 * β) * haarTraceVariance N * (c_pos ^ 2 + c_neg ^ 2) ≤
        wilsonExpectation N L β (fun U => (H U - blockFoldedTransfer M k β ℓ H U) ^ 2) := by
    have hsum2 : ∑ i : Fin 2, wilsonExpectation N L β (linkHaarVariance (links i) (fs i)) =
        wilsonExpectation N L β (linkHaarVariance (links 0) (fs 0)) +
          wilsonExpectation N L β (linkHaarVariance (links 1) (fs 1)) :=
      Fin.sum_univ_two _
    rw [hsum2] at hfluct_raw
    have hcomb :
        (1 / 144 : ℝ) * Real.exp (-12 * β) * haarTraceVariance N * (c_pos ^ 2 + c_neg ^ 2) ≤
          Real.exp (-12 * β) *
            (wilsonExpectation N L β (linkHaarVariance (links 0) (fs 0)) +
              wilsonExpectation N L β (linkHaarVariance (links 1) (fs 1))) := by
      have hexp_pos : 0 ≤ Real.exp (-12 * β) := le_of_lt (Real.exp_pos _)
      calc
        (1 / 144 : ℝ) * Real.exp (-12 * β) * haarTraceVariance N * (c_pos ^ 2 + c_neg ^ 2)
            = Real.exp (-12 * β) *
                ((1 / 144 : ℝ) * haarTraceVariance N * c_pos ^ 2 +
                  (1 / 144 : ℝ) * haarTraceVariance N * c_neg ^ 2) := by ring
        _ ≤ Real.exp (-12 * β) *
              (wilsonExpectation N L β (linkHaarVariance (links 0) (fs 0)) +
                wilsonExpectation N L β (linkHaarVariance (links 1) (fs 1))) :=
              mul_le_mul_of_nonneg_left (add_le_add hterm0 hterm1) hexp_pos
    exact le_trans hcomb hfluct_raw
  -- Upper bound on `wilsonVariance N L β H ≤ 2 * (c_pos ^ 2 + c_neg ^ 2)`
  have hvar_H_le : wilsonVariance N L β H ≤ 2 * (c_pos ^ 2 + c_neg ^ 2) := by
    let P_p : GaugeConfig N L → ℝ := sliceOctahedralScalarPlaquette τ_pos x_pos
    let P_n : GaugeConfig N L → ℝ := sliceOctahedralScalarPlaquette τ_neg x_neg
    set μ_p : ℝ := wilsonExpectation N L β P_p
    set μ_n : ℝ := wilsonExpectation N L β P_n
    have hmeanH : wilsonExpectation N L β H = c_pos * μ_p + c_neg * μ_n := by
      have hH_def : H = fun U => c_pos * P_p U + c_neg * P_n U := rfl
      rw [hH_def,
        wilsonExpectation_add β (f := fun U => c_pos * P_p U) (g := fun U => c_neg * P_n U)
          (continuous_const.mul hP_pos_cont) (continuous_const.mul hP_neg_cont),
        wilsonExpectation_const_mul, wilsonExpectation_const_mul]
    have hpt_sq : ∀ U : GaugeConfig N L,
        (H U - wilsonExpectation N L β H) ^ 2 ≤
          (2 * c_pos ^ 2) * (P_p U - μ_p) ^ 2 + (2 * c_neg ^ 2) * (P_n U - μ_n) ^ 2 := by
      intro U
      rw [hmeanH]
      have hdiff : (H U - (c_pos * μ_p + c_neg * μ_n)) =
          c_pos * (P_p U - μ_p) + c_neg * (P_n U - μ_n) := by dsimp [H, P_p, P_n]; ring
      rw [hdiff]
      have hsq_nn : 0 ≤ (c_pos * (P_p U - μ_p) - c_neg * (P_n U - μ_n)) ^ 2 := sq_nonneg _
      linarith
    have hcont_lhs : Continuous (fun U : GaugeConfig N L => (H U - wilsonExpectation N L β H) ^ 2) :=
      (hH_cont.sub continuous_const).pow 2
    have hcont_p : Continuous (fun U : GaugeConfig N L => (P_p U - μ_p) ^ 2) :=
      (hP_pos_cont.sub continuous_const).pow 2
    have hcont_n : Continuous (fun U : GaugeConfig N L => (P_n U - μ_n) ^ 2) :=
      (hP_neg_cont.sub continuous_const).pow 2
    have hcont_rhs : Continuous (fun U : GaugeConfig N L =>
        (2 * c_pos ^ 2) * (P_p U - μ_p) ^ 2 + (2 * c_neg ^ 2) * (P_n U - μ_n) ^ 2) :=
      (continuous_const.mul hcont_p).add (continuous_const.mul hcont_n)
    have hle_var : wilsonVariance N L β H ≤
        wilsonExpectation N L β (fun U =>
          (2 * c_pos ^ 2) * (P_p U - μ_p) ^ 2 + (2 * c_neg ^ 2) * (P_n U - μ_n) ^ 2) := by
      unfold wilsonVariance wilsonExpectation
      refine div_le_div_of_nonneg_right ?_ (le_of_lt (partitionFunction_pos N L β))
      exact integral_mono
        ((hcont_lhs.mul (continuous_boltzmannWeight β)).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _))
        ((hcont_rhs.mul (continuous_boltzmannWeight β)).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _))
        fun U => mul_le_mul_of_nonneg_right (hpt_sq U) (le_of_lt (boltzmannWeight_pos β U))
    rw [wilsonExpectation_add β
        (f := fun U => (2 * c_pos ^ 2) * (P_p U - μ_p) ^ 2)
        (g := fun U => (2 * c_neg ^ 2) * (P_n U - μ_n) ^ 2)
        (continuous_const.mul hcont_p) (continuous_const.mul hcont_n),
      wilsonExpectation_const_mul, wilsonExpectation_const_mul] at hle_var
    have hVp_eq : wilsonExpectation N L β (fun U => (P_p U - μ_p) ^ 2) =
        wilsonVariance N L β (zeroSliceOctahedralScalarPlaquette x_pos) :=
      wilsonVariance_timeShiftConfig β τ_pos (zeroSliceOctahedralScalarPlaquette x_pos)
    have hVn_eq : wilsonExpectation N L β (fun U => (P_n U - μ_n) ^ 2) =
        wilsonVariance N L β (zeroSliceOctahedralScalarPlaquette x_neg) :=
      wilsonVariance_timeShiftConfig β τ_neg (zeroSliceOctahedralScalarPlaquette x_neg)
    rw [hVp_eq, hVn_eq] at hle_var
    have hVp1 : wilsonVariance N L β (zeroSliceOctahedralScalarPlaquette x_pos) ≤ 1 := by
      have hv_eq : wilsonVariance N L β (zeroSliceOctahedralScalarPlaquette x_pos) =
          sliceConnectedCorrelator N L β (zeroSliceOctahedralScalarPlaquette x_pos) 0 := by
        unfold wilsonVariance sliceConnectedCorrelator
        congr 1; funext U
        have h0 : timeShiftConfig ((0 : ℕ) : ZMod (L 0)) U = U := by
          rw [Nat.cast_zero, timeShiftConfig_zero]
        rw [h0, sq]
      rw [hv_eq]
      exact (zeroSliceOctahedralScalarPlaquette_correlator_zero_ge_volumeUniform
        hN hL0 hLs hβ x_pos).2
    have hVn1 : wilsonVariance N L β (zeroSliceOctahedralScalarPlaquette x_neg) ≤ 1 := by
      have hv_eq : wilsonVariance N L β (zeroSliceOctahedralScalarPlaquette x_neg) =
          sliceConnectedCorrelator N L β (zeroSliceOctahedralScalarPlaquette x_neg) 0 := by
        unfold wilsonVariance sliceConnectedCorrelator
        congr 1; funext U
        have h0 : timeShiftConfig ((0 : ℕ) : ZMod (L 0)) U = U := by
          rw [Nat.cast_zero, timeShiftConfig_zero]
        rw [h0, sq]
      rw [hv_eq]
      exact (zeroSliceOctahedralScalarPlaquette_correlator_zero_ge_volumeUniform
        hN hL0 hLs hβ x_neg).2
    nlinarith [sq_nonneg c_pos, sq_nonneg c_neg]
  have hc_pos : 0 < c_ratio := by
    dsimp only [c_ratio]
    exact mul_pos (by positivity) (haarTraceVariance_pos hN)
  have hc_lt1 : c_ratio < 1 := by
    have h := zeroSliceOctahedralScalarPlaquette_correlator_zero_ge_volumeUniform
      hN hL0 hLs hβ x_pos
    dsimp only [c_ratio]
    linarith [h.1, h.2]
  have hfluct_norm :
      c_ratio * wilsonVariance N L β H ≤
        wilsonExpectation N L β (fun U => (H U - blockFoldedTransfer M k β ℓ H U) ^ 2) := by
    calc
      c_ratio * wilsonVariance N L β H
          ≤ c_ratio * (2 * (c_pos ^ 2 + c_neg ^ 2)) :=
            mul_le_mul_of_nonneg_left hvar_H_le (le_of_lt hc_pos)
      _ = (1 / 144 : ℝ) * Real.exp (-12 * β) * haarTraceVariance N * (c_pos ^ 2 + c_neg ^ 2) := by
            dsimp only [c_ratio]; ring
      _ ≤ wilsonExpectation N L β (fun U => (H U - blockFoldedTransfer M k β ℓ H U) ^ 2) :=
            hfluct_abs
  set m : ℕ := k + ℓ - 1
  have hm_lt : m < M := by omega
  have hH_suppm : ∀ U₁ U₂ : GaugeConfig N L,
      (∀ e : Link4D L, IsPastFoldedLink M m e → U₁ e = U₂ e) → H U₁ = H U₂ :=
    fun _ _ heq => hH_past _ _ fun e he => heq e (IsPastFoldedLink.mono (by omega : k ≤ m) he)
  have hcollapse : blockFoldedTransfer M k β ℓ H = foldedTransfer M m β H :=
    blockFoldedTransfer_eq_foldedTransfer_last heven hℓ hkℓ β hH_cont hH_past
  have hpyth : wilsonExpectation N L β (fun U => (H U - blockFoldedTransfer M k β ℓ H U) ^ 2) +
      wilsonVariance N L β (blockFoldedTransfer M k β ℓ H) =
    wilsonVariance N L β H := by
    rw [hcollapse]
    exact wilsonVariance_foldedTransfer_pythagoras heven hm_lt β hH_cont hH_suppm
  refine ⟨hH_cont, hH_gauge, hH_bd, hc_pos, hc_lt1, hfluct_abs, hfluct_norm, ?_⟩
  linarith

private theorem linkHaarVariance_mul_indep_add_indep {N : ℕ} {L : Fin 4 → ℕ}
    (e₀ : Link4D L) {A F B : GaugeConfig N L → ℝ} (hF : Continuous F)
    (hA : ∀ (U : GaugeConfig N L) (V : SUN N), A (Function.update U e₀ V) = A U)
    (hB : ∀ (U : GaugeConfig N L) (V : SUN N), B (Function.update U e₀ V) = B U)
    (U : GaugeConfig N L) :
    linkHaarVariance e₀ (fun W => A W * F W + B W) U =
      (A U) ^ 2 * linkHaarVariance e₀ F U := by
  have hmean : linkHaarMean e₀ (fun W => A W * F W + B W) U =
      linkHaarMean e₀ (fun W => (A U * F W) + B U) U := by
    unfold linkHaarMean
    congr 1; funext V; dsimp only
    rw [hA U V, hB U V]
  have hvar : linkHaarVariance e₀ (fun W => A W * F W + B W) U =
      linkHaarVariance e₀ (fun W => (A U * F W) + B U) U := by
    unfold linkHaarVariance
    rw [hmean]
    congr 1; funext V; dsimp only
    rw [hA U V, hB U V]
  rw [hvar,
    linkHaarVariance_add_indep e₀ (F := fun W => A U * F W) (G := fun _ => B U)
      (continuous_const.mul hF) (fun _ _ => rfl) U,
    linkHaarVariance_const_mul_twoSlice e₀ (A U) F U]

private theorem abs_sliceOctahedralScalarPlaquette_le_one {N : ℕ} (hN1 : 1 ≤ N)
    {L : Fin 4 → ℕ} (τ : ZMod (L 0)) (x : Site4D L) (U : GaugeConfig N L) :
    |sliceOctahedralScalarPlaquette τ x U| ≤ 1 := by
  have hNr_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  dsimp only [sliceOctahedralScalarPlaquette, zeroSliceOctahedralScalarPlaquette]
  rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 12 * (N : ℝ)),
    div_le_one (by positivity : (0 : ℝ) < 12 * (N : ℝ))]
  calc
    |∑ c : CloverIdx,
        (plaquetteHolonomy (timeShiftConfig τ U) (zeroSliceCloverPlaquette x c)).1.trace.re|
        ≤ ∑ c : CloverIdx,
            |(plaquetteHolonomy (timeShiftConfig τ U) (zeroSliceCloverPlaquette x c)).1.trace.re| :=
          Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _c : CloverIdx, (N : ℝ) :=
          Finset.sum_le_sum fun c _ =>
            abs_re_trace_le_dim_of_mem_unitaryGroup
              ((Matrix.mem_specialUnitaryGroup_iff.mp
                (plaquetteHolonomy (timeShiftConfig τ U) (zeroSliceCloverPlaquette x c)).2).1)
    _ = (Fintype.card CloverIdx : ℝ) * (N : ℝ) := by simp
    _ = 12 * (N : ℝ) := by rw [card_cloverIdx]; norm_num

/-- Symmetry of plaquette disjointness `sharedIncidentPlaquettes e₁ e₂ = ∅`. -/
theorem sharedIncidentPlaquettes_empty_symm {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    {e₁ e₂ : Link4D L} (hdisj : sharedIncidentPlaquettes e₁ e₂ = ∅) :
    sharedIncidentPlaquettes e₂ e₁ = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem] at hdisj ⊢
  intro p hp
  rw [sharedIncidentPlaquettes, Finset.mem_filter, incidentPlaquettes, Finset.mem_filter] at hp
  refine hdisj p ?_
  rw [sharedIncidentPlaquettes, Finset.mem_filter, incidentPlaquettes, Finset.mem_filter]
  exact ⟨⟨Finset.mem_univ p, hp.2⟩, hp.1.2⟩

private theorem linkLocalKernel_and_denom_update_of_sharedIncidentPlaquettes_empty
    {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    {e₀ e' : Link4D L} (hne : e₀ ≠ e') (hdisj : sharedIncidentPlaquettes e₀ e' = ∅)
    (β : ℝ) (U : GaugeConfig N L) (W : SUN N) :
    (∀ V : SUN N,
      linkLocalKernel e₀ β (Function.update U e' W) V = linkLocalKernel e₀ β U V) ∧
      linkLocalDenom e₀ β (Function.update U e' W) = linkLocalDenom e₀ β U := by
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
        rw [Function.update_comm hne.symm W V U,
          plaquetteHolonomy_update_of_not_mem_boundaryFinset (hnot_bd_all p hp)]
      rw [hhol]
    unfold linkLocalKernel linkLocalAction
    rw [hsum_eq]
  refine ⟨hker_eq, ?_⟩
  unfold linkLocalDenom
  exact integral_congr_ae (Filter.Eventually.of_forall hker_eq)

/-- **Exact Commutativity of Single-Link Gibbs Heat-Bath Updates Across Plaquette-Disjoint Links**:
Whenever `e₁ ≠ e₂` share no common 4D plaquette (`sharedIncidentPlaquettes e₁ e₂ = ∅`),
`linkLocalKernel e₁ β U` is independent of `U e₂` and `linkLocalKernel e₂ β U` is independent of
`U e₁`, so Fubini's theorem on `(sunHaar N).prod (sunHaar N)` yields
`linkGibbsUpdate e₁ β (linkGibbsUpdate e₂ β F) = linkGibbsUpdate e₂ β (linkGibbsUpdate e₁ β F)`
identically for every continuous observable `F` and every coupling `β : ℝ`. -/
theorem linkGibbsUpdate_comm_of_sharedIncidentPlaquettes_empty
    {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    {e₁ e₂ : Link4D L} (hne : e₁ ≠ e₂) (hdisj : sharedIncidentPlaquettes e₁ e₂ = ∅)
    (β : ℝ) {F : GaugeConfig N L → ℝ} (hF : Continuous F) :
    linkGibbsUpdate e₁ β (linkGibbsUpdate e₂ β F) =
      linkGibbsUpdate e₂ β (linkGibbsUpdate e₁ β F) := by
  have hdisj₂₁ : sharedIncidentPlaquettes e₂ e₁ = ∅ :=
    sharedIncidentPlaquettes_empty_symm hdisj
  funext U
  have hc_upd : Continuous
      (fun q : SUN N × SUN N => Function.update (Function.update U e₁ q.1) e₂ q.2) := by
    refine continuous_pi fun e => ?_
    by_cases h2 : e = e₂
    · subst h2
      have hfn : (fun q : SUN N × SUN N =>
          Function.update (Function.update U e₁ q.1) e q.2 e) = fun q => q.2 :=
        funext fun q => Function.update_self e q.2 (Function.update U e₁ q.1)
      rw [hfn]; exact continuous_snd
    · by_cases h1 : e = e₁
      · subst h1
        have hfn : (fun q : SUN N × SUN N =>
            Function.update (Function.update U e q.1) e₂ q.2 e) = fun q => q.1 :=
          funext fun q => by rw [Function.update_of_ne h2, Function.update_self]
        rw [hfn]; exact continuous_fst
      · have hfn : (fun q : SUN N × SUN N =>
            Function.update (Function.update U e₁ q.1) e₂ q.2 e) = fun _ => U e :=
          funext fun q => by rw [Function.update_of_ne h2, Function.update_of_ne h1]
        rw [hfn]; exact continuous_const
  let Φ : SUN N × SUN N → ℝ := fun q =>
    linkLocalKernel e₁ β U q.1 *
      (F (Function.update (Function.update U e₁ q.1) e₂ q.2) * linkLocalKernel e₂ β U q.2)
  have hΦ_cont : Continuous Φ :=
    ((continuous_linkLocalKernel_right e₁ β U).comp continuous_fst).mul
      ((hF.comp hc_upd).mul ((continuous_linkLocalKernel_right e₂ β U).comp continuous_snd))
  have hΦ_int : Integrable Φ ((sunHaar N).prod (sunHaar N)) :=
    hΦ_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hswap :
      (∫ V₁ : SUN N, (∫ V₂ : SUN N, Φ (V₁, V₂) ∂(sunHaar N)) ∂(sunHaar N)) =
        ∫ V₂ : SUN N, (∫ V₁ : SUN N, Φ (V₁, V₂) ∂(sunHaar N)) ∂(sunHaar N) := by
    rw [← integral_prod Φ hΦ_int, integral_prod_symm Φ hΦ_int]
  have hLHS :
      linkGibbsUpdate e₁ β (linkGibbsUpdate e₂ β F) U =
        ((1 / linkLocalDenom e₂ β U) *
          (∫ V₁ : SUN N, (∫ V₂ : SUN N, Φ (V₁, V₂) ∂(sunHaar N)) ∂(sunHaar N))) /
          linkLocalDenom e₁ β U := by
    unfold linkGibbsUpdate
    congr 1
    have hpt₁ :
        (fun V₁ : SUN N =>
          ((∫ V₂ : SUN N,
            F (Function.update (Function.update U e₁ V₁) e₂ V₂) *
              linkLocalKernel e₂ β (Function.update U e₁ V₁) V₂ ∂(sunHaar N)) /
            linkLocalDenom e₂ β (Function.update U e₁ V₁)) *
          linkLocalKernel e₁ β U V₁) =
        fun V₁ => (1 / linkLocalDenom e₂ β U) * (∫ V₂ : SUN N, Φ (V₁, V₂) ∂(sunHaar N)) := by
      funext V₁
      rcases linkLocalKernel_and_denom_update_of_sharedIncidentPlaquettes_empty
          hne.symm hdisj₂₁ β U V₁ with ⟨hker₂, hden₂⟩
      have hinner :
          (∫ V₂ : SUN N,
            F (Function.update (Function.update U e₁ V₁) e₂ V₂) *
              linkLocalKernel e₂ β (Function.update U e₁ V₁) V₂ ∂(sunHaar N)) =
          ∫ V₂ : SUN N,
            F (Function.update (Function.update U e₁ V₁) e₂ V₂) *
              linkLocalKernel e₂ β U V₂ ∂(sunHaar N) :=
        integral_congr_ae (Filter.Eventually.of_forall fun V₂ => by
          dsimp only; rw [hker₂ V₂])
      rw [hinner, hden₂]
      have hmul :
          linkLocalKernel e₁ β U V₁ *
            (∫ V₂ : SUN N,
              F (Function.update (Function.update U e₁ V₁) e₂ V₂) *
                linkLocalKernel e₂ β U V₂ ∂(sunHaar N)) =
          ∫ V₂ : SUN N, Φ (V₁, V₂) ∂(sunHaar N) := by
        dsimp only [Φ]
        rw [← integral_const_mul]
      calc
        ((∫ V₂ : SUN N,
            F (Function.update (Function.update U e₁ V₁) e₂ V₂) *
              linkLocalKernel e₂ β U V₂ ∂(sunHaar N)) /
            linkLocalDenom e₂ β U) * linkLocalKernel e₁ β U V₁
            = (1 / linkLocalDenom e₂ β U) *
                (linkLocalKernel e₁ β U V₁ *
                  (∫ V₂ : SUN N,
                    F (Function.update (Function.update U e₁ V₁) e₂ V₂) *
                      linkLocalKernel e₂ β U V₂ ∂(sunHaar N))) := by ring
        _ = (1 / linkLocalDenom e₂ β U) * (∫ V₂ : SUN N, Φ (V₁, V₂) ∂(sunHaar N)) := by
              rw [hmul]
    rw [hpt₁, integral_const_mul]
  have hRHS :
      linkGibbsUpdate e₂ β (linkGibbsUpdate e₁ β F) U =
        ((1 / linkLocalDenom e₁ β U) *
          (∫ V₂ : SUN N, (∫ V₁ : SUN N, Φ (V₁, V₂) ∂(sunHaar N)) ∂(sunHaar N))) /
          linkLocalDenom e₂ β U := by
    unfold linkGibbsUpdate
    congr 1
    have hpt₂ :
        (fun V₂ : SUN N =>
          ((∫ V₁ : SUN N,
            F (Function.update (Function.update U e₂ V₂) e₁ V₁) *
              linkLocalKernel e₁ β (Function.update U e₂ V₂) V₁ ∂(sunHaar N)) /
            linkLocalDenom e₁ β (Function.update U e₂ V₂)) *
          linkLocalKernel e₂ β U V₂) =
        fun V₂ => (1 / linkLocalDenom e₁ β U) * (∫ V₁ : SUN N, Φ (V₁, V₂) ∂(sunHaar N)) := by
      funext V₂
      rcases linkLocalKernel_and_denom_update_of_sharedIncidentPlaquettes_empty
          hne hdisj β U V₂ with ⟨hker₁, hden₁⟩
      have hinner :
          (∫ V₁ : SUN N,
            F (Function.update (Function.update U e₂ V₂) e₁ V₁) *
              linkLocalKernel e₁ β (Function.update U e₂ V₂) V₁ ∂(sunHaar N)) =
          ∫ V₁ : SUN N,
            F (Function.update (Function.update U e₁ V₁) e₂ V₂) *
              linkLocalKernel e₁ β U V₁ ∂(sunHaar N) :=
        integral_congr_ae (Filter.Eventually.of_forall fun V₁ => by
          dsimp only; rw [Function.update_comm hne.symm V₂ V₁ U, hker₁ V₁])
      rw [hinner, hden₁]
      have hmul :
          linkLocalKernel e₂ β U V₂ *
            (∫ V₁ : SUN N,
              F (Function.update (Function.update U e₁ V₁) e₂ V₂) *
                linkLocalKernel e₁ β U V₁ ∂(sunHaar N)) =
          ∫ V₁ : SUN N, Φ (V₁, V₂) ∂(sunHaar N) := by
        rw [← integral_const_mul]
        refine integral_congr_ae (Filter.Eventually.of_forall fun V₁ => ?_)
        dsimp only [Φ]; ring
      calc
        ((∫ V₁ : SUN N,
            F (Function.update (Function.update U e₁ V₁) e₂ V₂) *
              linkLocalKernel e₁ β U V₁ ∂(sunHaar N)) /
            linkLocalDenom e₁ β U) * linkLocalKernel e₂ β U V₂
            = (1 / linkLocalDenom e₁ β U) *
                (linkLocalKernel e₂ β U V₂ *
                  (∫ V₁ : SUN N,
                    F (Function.update (Function.update U e₁ V₁) e₂ V₂) *
                      linkLocalKernel e₁ β U V₁ ∂(sunHaar N))) := by ring
        _ = (1 / linkLocalDenom e₁ β U) * (∫ V₁ : SUN N, Φ (V₁, V₂) ∂(sunHaar N)) := by
              rw [hmul]
    rw [hpt₂, integral_const_mul]
  rw [hLHS, hRHS, hswap]
  have hd₁ : linkLocalDenom e₁ β U ≠ 0 := ne_of_gt (linkLocalDenom_pos e₁ β U)
  have hd₂ : linkLocalDenom e₂ β U ≠ 0 := ne_of_gt (linkLocalDenom_pos e₂ β U)
  field_simp [hd₁, hd₂]

private theorem pastLinkGibbsFluctSum_pair_eq_joint_sub_sq
    {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    {e₁ e₂ : Link4D L} (hne : e₁ ≠ e₂) (hdisj : sharedIncidentPlaquettes e₁ e₂ = ∅)
    (β : ℝ) {F : GaugeConfig N L → ℝ} (hF : Continuous F) :
    pastLinkGibbsFluctSum N L [e₁, e₂] β F =
      wilsonExpectation N L β
        (fun U => (F U - linkGibbsUpdate e₂ β (linkGibbsUpdate e₁ β F) U) ^ 2) := by
  let F₁ : GaugeConfig N L → ℝ := linkGibbsUpdate e₁ β F
  let T : GaugeConfig N L → ℝ := linkGibbsUpdate e₂ β F₁
  have hF₁ : Continuous F₁ := continuous_linkGibbsUpdate e₁ β hF
  have hT : Continuous T := continuous_linkGibbsUpdate e₂ β hF₁
  have hdisj₂₁ : sharedIncidentPlaquettes e₂ e₁ = ∅ :=
    sharedIncidentPlaquettes_empty_symm hdisj
  have hT_indep₁ : ∀ (U : GaugeConfig N L) (V : SUN N), T (Function.update U e₁ V) = T U :=
    linkGibbsUpdate_indep_of_sharedIncidentPlaquettes_empty hne.symm hdisj₂₁ β
      (fun U V => linkGibbsUpdate_update_self e₁ β F U V)
  have hcross :
      wilsonExpectation N L β (fun U => F₁ U * (F₁ U - T U)) =
        wilsonExpectation N L β (fun U => F U * (F₁ U - T U)) :=
    wilsonExpectation_linkGibbsUpdate_mul e₁ β hF (hF₁.sub hT) fun U V => by
      dsimp only [F₁]
      rw [linkGibbsUpdate_update_self, hT_indep₁]
  have hpyth :
      wilsonExpectation N L β (fun U => (F U - T U) ^ 2) =
        wilsonExpectation N L β (fun U => (F U - F₁ U) ^ 2) +
          wilsonExpectation N L β (fun U => (F₁ U - T U) ^ 2) := by
    have hexp : (fun U : GaugeConfig N L => (F U - T U) ^ 2) =
        fun U => ((F U - F₁ U) ^ 2 + (F₁ U - T U) ^ 2) +
          (2 * (F U * (F₁ U - T U)) + (-2 : ℝ) * (F₁ U * (F₁ U - T U))) := by
      funext U; ring
    rw [hexp,
      wilsonExpectation_add β
        (f := fun U => (F U - F₁ U) ^ 2 + (F₁ U - T U) ^ 2)
        (g := fun U => 2 * (F U * (F₁ U - T U)) + (-2 : ℝ) * (F₁ U * (F₁ U - T U)))
        (((hF.sub hF₁).pow 2).add ((hF₁.sub hT).pow 2))
        ((continuous_const.mul (hF.mul (hF₁.sub hT))).add
          (continuous_const.mul (hF₁.mul (hF₁.sub hT)))),
      wilsonExpectation_add β
        (f := fun U => (F U - F₁ U) ^ 2)
        (g := fun U => (F₁ U - T U) ^ 2)
        ((hF.sub hF₁).pow 2) ((hF₁.sub hT).pow 2),
      wilsonExpectation_add β
        (f := fun U => 2 * (F U * (F₁ U - T U)))
        (g := fun U => (-2 : ℝ) * (F₁ U * (F₁ U - T U)))
        (continuous_const.mul (hF.mul (hF₁.sub hT)))
        (continuous_const.mul (hF₁.mul (hF₁.sub hT))),
      wilsonExpectation_const_mul, wilsonExpectation_const_mul, hcross]
    ring
  change wilsonExpectation N L β (fun U => (F U - F₁ U) ^ 2) +
      (wilsonExpectation N L β (fun U => (F₁ U - T U) ^ 2) + 0) =
    wilsonExpectation N L β (fun U => (F U - T U) ^ 2)
  rw [add_zero, hpyth]

/-- **Exact Order-Invariance of Two-Link `pastLinkGibbsSweep` and `pastLinkGibbsFluctSum` Across
Plaquette-Disjoint Links**:
Whenever `e₁ ≠ e₂` satisfy `sharedIncidentPlaquettes e₁ e₂ = ∅`, both orderings `[e₁, e₂]` and
`[e₂, e₁]` produce the **exact same** two-link conditional expectation `pastLinkGibbsSweep` and
the **exact same** `L²(μ_β)` fluctuation sum `pastLinkGibbsFluctSum` for every continuous `F` and
every coupling `β : ℝ`. -/
theorem pastLinkGibbsFluctSum_pair_comm_of_sharedIncidentPlaquettes_empty
    {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    {e₁ e₂ : Link4D L} (hne : e₁ ≠ e₂) (hdisj : sharedIncidentPlaquettes e₁ e₂ = ∅)
    (β : ℝ) {F : GaugeConfig N L → ℝ} (hF : Continuous F) :
    pastLinkGibbsSweep [e₁, e₂] β F = pastLinkGibbsSweep [e₂, e₁] β F ∧
      pastLinkGibbsFluctSum N L [e₁, e₂] β F =
        wilsonExpectation N L β
          (fun U => (F U - linkGibbsUpdate e₂ β (linkGibbsUpdate e₁ β F) U) ^ 2) ∧
      pastLinkGibbsFluctSum N L [e₁, e₂] β F =
        pastLinkGibbsFluctSum N L [e₂, e₁] β F := by
  have hcomm := linkGibbsUpdate_comm_of_sharedIncidentPlaquettes_empty hne hdisj β hF
  have hdisj₂₁ := sharedIncidentPlaquettes_empty_symm hdisj
  have h12 := pastLinkGibbsFluctSum_pair_eq_joint_sub_sq hne hdisj β hF
  have h21 := pastLinkGibbsFluctSum_pair_eq_joint_sub_sq hne.symm hdisj₂₁ β hF
  refine ⟨?_, h12, ?_⟩
  · change linkGibbsUpdate e₂ β (linkGibbsUpdate e₁ β F) =
      linkGibbsUpdate e₁ β (linkGibbsUpdate e₂ β F)
    exact hcomm.symm
  · rw [h12, h21, hcomm]

/-- **Deterministic Fixed-Order Variance-Normalized Conditional-Gibbs Fluctuation Sum
(`pastLinkGibbsFluctSum`) and Block-Transfer Contraction Across All Nonlinear Cross-Slice Bilinear
`O_h`-Clover Polynomials on `{x_0 = k, x_0 = 2M - k}` (`1 ≤ k`, `1 ≤ ℓ`, `k + ℓ ≤ M`)**:
For every interior block position `1 ≤ k` and thickness `1 ≤ ℓ` with `k + ℓ ≤ M` on `L 0 = 2 * M`
(`L_1, L_2, L_3 ≥ 3`, `β ≥ 0`), and every 4-parameter **nonlinear cross-slice bilinear observable**
`H(U) = c_+ * P_+(U) + c_- * P_-(U) + c_× * (P_+(U) * P_-(U)) + c_0`
(where `P_+ = sliceOctahedralScalarPlaquette k x_+` on `{x_0 = k}` and
`P_- = sliceOctahedralScalarPlaquette (2M - k) x_-` on `{x_0 = 2M - k}`):
1. By `sharedIncidentPlaquettes_empty_of_foldedBoundarySlices` and
   `pastLinkGibbsFluctSum_pair_comm_of_sharedIncidentPlaquettes_empty`, the two 2-link update
   orders coincide identically:
   `pastLinkGibbsFluctSum N L [e_+, e_-] β H = pastLinkGibbsFluctSum N L [e_-, e_+] β H`;
2. Combining `wilsonVariance_eq_half_twoReplica` with order-invariance yields the **deterministic
   fixed-order** `Var_β(H)`-normalized conditional-Gibbs fluctuation lower bound simultaneously
   for **both** `[e_+, e_-]` and `[e_-, e_+]`:
   `(1 / 1152) e^{-12 β} haarTraceVariance N * Var_β(H) ≤ pastLinkGibbsFluctSum N L [e_+, e_-] β H
    = pastLinkGibbsFluctSum N L [e_-, e_+] β H ≤ ⟨(H - blockFoldedTransfer M k β ℓ H)²⟩_β`,
   and hence `Var_β(blockFoldedTransfer M k β ℓ H) ≤ (1 - (1 / 1152) e^{-12 β} haarTraceVariance N) Var_β(H)`
   uniformly across all `(c_+, c_-, c_×, c_0) ∈ ℝ⁴`, all `1 ≤ k ≤ M - ℓ`, and all 4D volumes. -/
theorem pastLinkGibbsFluctSum_and_blockFoldedTransfer_twoSliceBilinearOctahedralClover_ge_wilsonVariance
    {N : ℕ} (hN : 2 ≤ N) {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    {M k ℓ : ℕ} (heven : L 0 = 2 * M) (hk1 : 1 ≤ k) (hℓ : 1 ≤ ℓ) (hkℓ : k + ℓ ≤ M)
    (hLs : ∀ i : Fin 3, 3 ≤ L i.succ) {β : ℝ} (hβ : 0 ≤ β)
    (x_pos x_neg : Site4D L) (c_pos c_neg c_prod c_const : ℝ) :
    let τ_pos : ZMod (L 0) := ((k : ℕ) : ZMod (L 0))
    let τ_neg : ZMod (L 0) := ((2 * M - k : ℕ) : ZMod (L 0))
    let P_pos : GaugeConfig N L → ℝ := sliceOctahedralScalarPlaquette τ_pos x_pos
    let P_neg : GaugeConfig N L → ℝ := sliceOctahedralScalarPlaquette τ_neg x_neg
    let e_pos : Link4D L := sliceOctahedralCloverAnchorLink τ_pos x_pos
    let e_neg : Link4D L := sliceOctahedralCloverAnchorLink τ_neg x_neg
    let H : GaugeConfig N L → ℝ := fun U =>
      c_pos * P_pos U + c_neg * P_neg U + c_prod * (P_pos U * P_neg U) + c_const
    let c_ratio : ℝ := (1 / 1152 : ℝ) * Real.exp (-12 * β) * haarTraceVariance N
    Continuous H ∧
      (∀ (γ : Site4D L → SUN N) (U : GaugeConfig N L), H (gaugeTransform γ U) = H U) ∧
      (∀ U₁ U₂ : GaugeConfig N L,
        (∀ e : Link4D L, IsFoldedBoundarySpatialLink M k e → U₁ e = U₂ e) → H U₁ = H U₂) ∧
      0 < c_ratio ∧
      c_ratio < 1 ∧
      pastLinkGibbsFluctSum N L [e_pos, e_neg] β H =
        pastLinkGibbsFluctSum N L [e_neg, e_pos] β H ∧
      c_ratio * wilsonVariance N L β H ≤
        pastLinkGibbsFluctSum N L [e_pos, e_neg] β H ∧
      c_ratio * wilsonVariance N L β H ≤
        pastLinkGibbsFluctSum N L [e_neg, e_pos] β H ∧
      c_ratio * wilsonVariance N L β H ≤
        wilsonExpectation N L β (fun U => (H U - blockFoldedTransfer M k β ℓ H U) ^ 2) ∧
      wilsonVariance N L β (blockFoldedTransfer M k β ℓ H) ≤
        (1 - c_ratio) * wilsonVariance N L β H := by
  intro τ_pos τ_neg P_pos P_neg e_pos e_neg H c_ratio
  have hN1 : 1 ≤ N := by omega
  have hL0 : 2 ≤ L 0 := by omega
  have hkM : k < M := by omega
  have hval_pos : τ_pos.val = k :=
    ZMod.val_natCast_of_lt (by omega : k < L 0)
  have hval_neg : τ_neg.val = 2 * M - k :=
    ZMod.val_natCast_of_lt (by omega : 2 * M - k < L 0)
  have hP_pos_cont : Continuous P_pos :=
    (continuous_zeroSliceOctahedralScalarPlaquette x_pos).comp (continuous_timeShiftConfig τ_pos)
  have hP_neg_cont : Continuous P_neg :=
    (continuous_zeroSliceOctahedralScalarPlaquette x_neg).comp (continuous_timeShiftConfig τ_neg)
  have hH_cont : Continuous H :=
    (((continuous_const.mul hP_pos_cont).add (continuous_const.mul hP_neg_cont)).add
      (continuous_const.mul (hP_pos_cont.mul hP_neg_cont))).add continuous_const
  have hH_gauge : ∀ (γ : Site4D L → SUN N) (U : GaugeConfig N L),
      H (gaugeTransform γ U) = H U := by
    intro γ U
    dsimp only [H, P_pos, P_neg, sliceOctahedralScalarPlaquette]
    rw [timeShiftConfig_gaugeTransform, timeShiftConfig_gaugeTransform,
      zeroSliceOctahedralScalarPlaquette_gaugeTransform,
      zeroSliceOctahedralScalarPlaquette_gaugeTransform]
  have hslice_bd : ∀ (τ : ZMod (L 0)) (x : Site4D L),
      (τ.val = k ∨ τ.val + k = 2 * M) →
      ∀ U₁ U₂ : GaugeConfig N L,
        (∀ e : Link4D L, IsFoldedBoundarySpatialLink M k e → U₁ e = U₂ e) →
        sliceOctahedralScalarPlaquette (N := N) τ x U₁ =
          sliceOctahedralScalarPlaquette (N := N) τ x U₂ := by
    intro τ x hτ U₁ U₂ heq
    unfold sliceOctahedralScalarPlaquette
    refine isZeroSliceSpatialObservable_zeroSliceOctahedralScalarPlaquette x _ _ ?_
    intro ⟨y, μ⟩ hμ hy0
    dsimp only at hμ hy0
    rw [timeShiftConfig_apply, timeShiftConfig_apply]
    refine heq (timeShiftSite τ y, μ) ⟨hμ, ?_⟩
    have ht0 : timeShiftSite τ y 0 = τ := by simp [timeShiftSite, hy0]
    dsimp only; rw [ht0]; exact hτ
  have hH_bd : ∀ U₁ U₂ : GaugeConfig N L,
      (∀ e : Link4D L, IsFoldedBoundarySpatialLink M k e → U₁ e = U₂ e) → H U₁ = H U₂ := by
    intro U₁ U₂ heq
    dsimp only [H, P_pos, P_neg]
    rw [hslice_bd τ_pos x_pos (Or.inl hval_pos) U₁ U₂ heq,
      hslice_bd τ_neg x_neg (Or.inr (by rw [hval_neg]; omega)) U₁ U₂ heq]
  have hH_past : ∀ U₁ U₂ : GaugeConfig N L,
      (∀ e : Link4D L, IsPastFoldedLink M k e → U₁ e = U₂ e) → H U₁ = H U₂ :=
    fun _ _ heq => hH_bd _ _ fun e he => heq e he.isPastFoldedLink
  have hanch_zero : ∀ x : Site4D L,
      (octahedralCloverAnchorLink x).2 ≠ 0 ∧ (octahedralCloverAnchorLink x).1 0 = 0 := by
    intro x
    have hdef : octahedralCloverAnchorLink x =
        (shiftSite (Function.update x 0 0) 1, (2 : Fin 4)) := rfl
    rw [hdef]
    exact ⟨show (2 : Fin 4) ≠ 0 by decide, by simp [shiftSite]⟩
  have he_pos_bd : IsFoldedBoundarySpatialLink M k e_pos ∧ (e_pos.1 0).val = k := by
    rcases hanch_zero x_pos with ⟨hsp, h0⟩
    have ht : e_pos.1 0 = τ_pos := by
      change timeShiftSite τ_pos (octahedralCloverAnchorLink x_pos).1 0 = τ_pos
      simp [timeShiftSite, h0]
    have hvt : (e_pos.1 0).val = k := by rw [ht, hval_pos]
    exact ⟨⟨hsp, Or.inl hvt⟩, hvt⟩
  have he_neg_bd : IsFoldedBoundarySpatialLink M k e_neg ∧ (e_neg.1 0).val + k = 2 * M := by
    rcases hanch_zero x_neg with ⟨hsp, h0⟩
    have ht : e_neg.1 0 = τ_neg := by
      change timeShiftSite τ_neg (octahedralCloverAnchorLink x_neg).1 0 = τ_neg
      simp [timeShiftSite, h0]
    have hvt : (e_neg.1 0).val + k = 2 * M := by rw [ht, hval_neg]; omega
    exact ⟨⟨hsp, Or.inr hvt⟩, hvt⟩
  have he_pos_past : IsPastFoldedLink M (k + ℓ - 1) e_pos :=
    IsPastFoldedLink.mono (by omega : k ≤ k + ℓ - 1) he_pos_bd.1.isPastFoldedLink
  have he_neg_past : IsPastFoldedLink M (k + ℓ - 1) e_neg :=
    IsPastFoldedLink.mono (by omega : k ≤ k + ℓ - 1) he_neg_bd.1.isPastFoldedLink
  have hP_pos_indep_neg : ∀ (U : GaugeConfig N L) (V : SUN N),
      P_pos (Function.update U e_neg V) = P_pos U := by
    intro U V
    dsimp only [P_pos, sliceOctahedralScalarPlaquette]
    refine isZeroSliceSpatialObservable_zeroSliceOctahedralScalarPlaquette x_pos _ _ ?_
    intro ⟨y, μ⟩ _ hy0
    dsimp only at hy0
    rw [timeShiftConfig_apply, timeShiftConfig_apply]
    have hne_link : (timeShiftSite τ_pos y, μ) ≠ e_neg := by
      intro heq
      have hv0 : ((timeShiftSite τ_pos y, μ).1 0).val = k := by
        dsimp only; simp [timeShiftSite, hy0, hval_pos]
      rw [heq] at hv0; have := he_neg_bd.2; omega
    exact Function.update_of_ne hne_link V U
  have hP_neg_indep_pos : ∀ (U : GaugeConfig N L) (V : SUN N),
      P_neg (Function.update U e_pos V) = P_neg U := by
    intro U V
    dsimp only [P_neg, sliceOctahedralScalarPlaquette]
    refine isZeroSliceSpatialObservable_zeroSliceOctahedralScalarPlaquette x_neg _ _ ?_
    intro ⟨y, μ⟩ _ hy0
    dsimp only at hy0
    rw [timeShiftConfig_apply, timeShiftConfig_apply]
    have hne_link : (timeShiftSite τ_neg y, μ) ≠ e_pos := by
      intro heq
      have hv0 : ((timeShiftSite τ_neg y, μ).1 0).val = 2 * M - k := by
        dsimp only; simp [timeShiftSite, hy0, hval_neg]
      rw [heq] at hv0; have := he_pos_bd.2; omega
    exact Function.update_of_ne hne_link V U
  have hexp_mono : ∀ {f g : GaugeConfig N L → ℝ}, Continuous f → Continuous g →
      (∀ U, f U ≤ g U) → wilsonExpectation N L β f ≤ wilsonExpectation N L β g := by
    intro f g hf hg hle
    unfold wilsonExpectation
    refine div_le_div_of_nonneg_right ?_ (le_of_lt (partitionFunction_pos N L β))
    exact integral_mono
      ((hf.mul (continuous_boltzmannWeight β)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _))
      ((hg.mul (continuous_boltzmannWeight β)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _))
      fun U => mul_le_mul_of_nonneg_right (hle U) (le_of_lt (boltzmannWeight_pos β U))
  -- Lower bound on `pastLinkGibbsFluctSum N L [e_pos, e_neg] β H`
  have hfluct_pn :
      (1 / 144 : ℝ) * Real.exp (-12 * β) * haarTraceVariance N *
          wilsonExpectation N L β (fun U => (c_pos + c_prod * P_neg U) ^ 2) ≤
        pastLinkGibbsFluctSum N L [e_pos, e_neg] β H := by
    have hH_rw : H = fun W =>
        (c_pos + c_prod * P_neg W) * P_pos W + (c_neg * P_neg W + c_const) := by
      funext W; dsimp only [H]; ring
    have hhv_eq : linkHaarVariance e_pos H =
        fun U => (c_pos + c_prod * P_neg U) ^ 2 * linkHaarVariance e_pos P_pos U := by
      funext U
      rw [hH_rw]
      exact linkHaarVariance_mul_indep_add_indep e_pos hP_pos_cont
        (fun U' V => by rw [hP_neg_indep_pos U' V])
        (fun U' V => by rw [hP_neg_indep_pos U' V]) U
    have hpt : ∀ U : GaugeConfig N L,
        ((1 / 144 : ℝ) * haarTraceVariance N) * (c_pos + c_prod * P_neg U) ^ 2 ≤
          linkHaarVariance e_pos H U := by
      intro U
      rw [hhv_eq]
      have hge0 : (1 / 144 : ℝ) * haarTraceVariance N ≤ linkHaarVariance e_pos P_pos U := by
        dsimp only [e_pos, P_pos, sliceOctahedralCloverAnchorLink]
        unfold sliceOctahedralScalarPlaquette
        rw [linkHaarVariance_timeShiftLinkEquiv]
        exact linkHaarVariance_zeroSliceOctahedralScalarPlaquette_ge hL0 hLs x_pos
          (timeShiftConfig τ_pos U)
      have hsq_nn : 0 ≤ (c_pos + c_prod * P_neg U) ^ 2 := sq_nonneg _
      calc
        ((1 / 144 : ℝ) * haarTraceVariance N) * (c_pos + c_prod * P_neg U) ^ 2
            = (c_pos + c_prod * P_neg U) ^ 2 * ((1 / 144 : ℝ) * haarTraceVariance N) := by ring
        _ ≤ (c_pos + c_prod * P_neg U) ^ 2 * linkHaarVariance e_pos P_pos U :=
              mul_le_mul_of_nonneg_left hge0 hsq_nn
    have hcont_lhs : Continuous (fun U : GaugeConfig N L =>
        ((1 / 144 : ℝ) * haarTraceVariance N) * (c_pos + c_prod * P_neg U) ^ 2) :=
      continuous_const.mul ((continuous_const.add (continuous_const.mul hP_neg_cont)).pow 2)
    have hle_hv : ((1 / 144 : ℝ) * haarTraceVariance N) *
          wilsonExpectation N L β (fun U => (c_pos + c_prod * P_neg U) ^ 2) ≤
        wilsonExpectation N L β (linkHaarVariance e_pos H) := by
      rw [← wilsonExpectation_const_mul]
      exact hexp_mono hcont_lhs (continuous_linkHaarVariance e_pos hH_cont) hpt
    have hstep1 := exp_neg_twelve_mul_wilsonExpectation_linkHaarVariance_le hN1 e_pos hβ hH_cont
    have htail_nn : 0 ≤ pastLinkGibbsFluctSum N L [e_neg] β (linkGibbsUpdate e_pos β H) :=
      pastLinkGibbsFluctSum_nonneg [e_neg] β _
    have hcons : pastLinkGibbsFluctSum N L [e_pos, e_neg] β H =
        wilsonExpectation N L β (fun U => (H U - linkGibbsUpdate e_pos β H U) ^ 2) +
          pastLinkGibbsFluctSum N L [e_neg] β (linkGibbsUpdate e_pos β H) := rfl
    rw [hcons]
    have hexp_nn : 0 ≤ Real.exp (-12 * β) := le_of_lt (Real.exp_pos _)
    have hmul := mul_le_mul_of_nonneg_left hle_hv hexp_nn
    linarith
  -- Symmetric lower bound on `pastLinkGibbsFluctSum N L [e_neg, e_pos] β H`
  have hfluct_np :
      (1 / 144 : ℝ) * Real.exp (-12 * β) * haarTraceVariance N *
          wilsonExpectation N L β (fun U => (c_neg + c_prod * P_pos U) ^ 2) ≤
        pastLinkGibbsFluctSum N L [e_neg, e_pos] β H := by
    have hH_rw : H = fun W =>
        (c_neg + c_prod * P_pos W) * P_neg W + (c_pos * P_pos W + c_const) := by
      funext W; dsimp only [H]; ring
    have hhv_eq : linkHaarVariance e_neg H =
        fun U => (c_neg + c_prod * P_pos U) ^ 2 * linkHaarVariance e_neg P_neg U := by
      funext U
      rw [hH_rw]
      exact linkHaarVariance_mul_indep_add_indep e_neg hP_neg_cont
        (fun U' V => by rw [hP_pos_indep_neg U' V])
        (fun U' V => by rw [hP_pos_indep_neg U' V]) U
    have hpt : ∀ U : GaugeConfig N L,
        ((1 / 144 : ℝ) * haarTraceVariance N) * (c_neg + c_prod * P_pos U) ^ 2 ≤
          linkHaarVariance e_neg H U := by
      intro U
      rw [hhv_eq]
      have hge0 : (1 / 144 : ℝ) * haarTraceVariance N ≤ linkHaarVariance e_neg P_neg U := by
        dsimp only [e_neg, P_neg, sliceOctahedralCloverAnchorLink]
        unfold sliceOctahedralScalarPlaquette
        rw [linkHaarVariance_timeShiftLinkEquiv]
        exact linkHaarVariance_zeroSliceOctahedralScalarPlaquette_ge hL0 hLs x_neg
          (timeShiftConfig τ_neg U)
      have hsq_nn : 0 ≤ (c_neg + c_prod * P_pos U) ^ 2 := sq_nonneg _
      calc
        ((1 / 144 : ℝ) * haarTraceVariance N) * (c_neg + c_prod * P_pos U) ^ 2
            = (c_neg + c_prod * P_pos U) ^ 2 * ((1 / 144 : ℝ) * haarTraceVariance N) := by ring
        _ ≤ (c_neg + c_prod * P_pos U) ^ 2 * linkHaarVariance e_neg P_neg U :=
              mul_le_mul_of_nonneg_left hge0 hsq_nn
    have hcont_lhs : Continuous (fun U : GaugeConfig N L =>
        ((1 / 144 : ℝ) * haarTraceVariance N) * (c_neg + c_prod * P_pos U) ^ 2) :=
      continuous_const.mul ((continuous_const.add (continuous_const.mul hP_pos_cont)).pow 2)
    have hle_hv : ((1 / 144 : ℝ) * haarTraceVariance N) *
          wilsonExpectation N L β (fun U => (c_neg + c_prod * P_pos U) ^ 2) ≤
        wilsonExpectation N L β (linkHaarVariance e_neg H) := by
      rw [← wilsonExpectation_const_mul]
      exact hexp_mono hcont_lhs (continuous_linkHaarVariance e_neg hH_cont) hpt
    have hstep1 := exp_neg_twelve_mul_wilsonExpectation_linkHaarVariance_le hN1 e_neg hβ hH_cont
    have htail_nn : 0 ≤ pastLinkGibbsFluctSum N L [e_pos] β (linkGibbsUpdate e_neg β H) :=
      pastLinkGibbsFluctSum_nonneg [e_pos] β _
    have hcons : pastLinkGibbsFluctSum N L [e_neg, e_pos] β H =
        wilsonExpectation N L β (fun U => (H U - linkGibbsUpdate e_neg β H U) ^ 2) +
          pastLinkGibbsFluctSum N L [e_pos] β (linkGibbsUpdate e_neg β H) := rfl
    rw [hcons]
    have hexp_nn : 0 ≤ Real.exp (-12 * β) := le_of_lt (Real.exp_pos _)
    have hmul := mul_le_mul_of_nonneg_left hle_hv hexp_nn
    linarith
  -- Two-replica upper bound on `wilsonVariance N L β H`
  have hvar_H_le :
      wilsonVariance N L β H ≤
        4 * wilsonExpectation N L β (fun U => (c_pos + c_prod * P_neg U) ^ 2) +
          4 * wilsonExpectation N L β (fun U => (c_neg + c_prod * P_pos U) ^ 2) := by
    rw [wilsonVariance_eq_half_twoReplica β hH_cont]
    let g_neg : GaugeConfig N L → ℝ := fun U => (c_pos + c_prod * P_neg U) ^ 2
    let g_pos : GaugeConfig N L → ℝ := fun U => (c_neg + c_prod * P_pos U) ^ 2
    have hg_neg_cont : Continuous g_neg :=
      (continuous_const.add (continuous_const.mul hP_neg_cont)).pow 2
    have hg_pos_cont : Continuous g_pos :=
      (continuous_const.add (continuous_const.mul hP_pos_cont)).pow 2
    have hpt2 : ∀ U U' : GaugeConfig N L,
        (1 / 2 : ℝ) * (H U - H U') ^ 2 ≤ 4 * g_neg U + 4 * g_pos U' := by
      intro U U'
      have hdiff : H U - H U' =
          (P_pos U - P_pos U') * (c_pos + c_prod * P_neg U) +
            (P_neg U - P_neg U') * (c_neg + c_prod * P_pos U') := by
        dsimp only [H]; ring
      have hp1 := abs_le.mp (abs_sliceOctahedralScalarPlaquette_le_one hN1 τ_pos x_pos U)
      have hp2 := abs_le.mp (abs_sliceOctahedralScalarPlaquette_le_one hN1 τ_pos x_pos U')
      have hn1 := abs_le.mp (abs_sliceOctahedralScalarPlaquette_le_one hN1 τ_neg x_neg U)
      have hn2 := abs_le.mp (abs_sliceOctahedralScalarPlaquette_le_one hN1 τ_neg x_neg U')
      have hdp_le : (P_pos U - P_pos U') ^ 2 ≤ 4 := by
        dsimp only [P_pos]; nlinarith
      have hdn_le : (P_neg U - P_neg U') ^ 2 ≤ 4 := by
        dsimp only [P_neg]; nlinarith
      have h2ab : ((P_pos U - P_pos U') * (c_pos + c_prod * P_neg U) +
          (P_neg U - P_neg U') * (c_neg + c_prod * P_pos U')) ^ 2 ≤
          2 * ((P_pos U - P_pos U') ^ 2 * g_neg U) +
            2 * ((P_neg U - P_neg U') ^ 2 * g_pos U') := by
        have hsq := sq_nonneg ((P_pos U - P_pos U') * (c_pos + c_prod * P_neg U) -
          (P_neg U - P_neg U') * (c_neg + c_prod * P_pos U'))
        dsimp only [g_neg, g_pos]
        linarith
      rw [hdiff]
      have hm1 : (P_pos U - P_pos U') ^ 2 * g_neg U ≤ 4 * g_neg U :=
        mul_le_mul_of_nonneg_right hdp_le (sq_nonneg _)
      have hm2 : (P_neg U - P_neg U') ^ 2 * g_pos U' ≤ 4 * g_pos U' :=
        mul_le_mul_of_nonneg_right hdn_le (sq_nonneg _)
      linarith
    have hinner_le : ∀ U : GaugeConfig N L,
        wilsonExpectation N L β (fun U' => (1 / 2 : ℝ) * (H U - H U') ^ 2) ≤
          4 * g_neg U + 4 * wilsonExpectation N L β g_pos := by
      intro U
      have h1 : wilsonExpectation N L β (fun U' => (1 / 2 : ℝ) * (H U - H U') ^ 2) ≤
          wilsonExpectation N L β (fun U' => 4 * g_neg U + 4 * g_pos U') :=
        hexp_mono (continuous_const.mul ((continuous_const.sub hH_cont).pow 2))
          (continuous_const.add (continuous_const.mul hg_pos_cont)) (hpt2 U)
      have hc4 : wilsonExpectation N L β (fun U' => 4 * g_pos U') =
          4 * wilsonExpectation N L β g_pos := by
        rw [wilsonExpectation_const_mul]
      rw [wilsonExpectation_add β (f := fun _ => 4 * g_neg U) (g := fun U' => 4 * g_pos U')
          continuous_const (continuous_const.mul hg_pos_cont),
        wilsonExpectation_const, hc4] at h1
      exact h1
    have hinner_cont : Continuous (fun U : GaugeConfig N L =>
        wilsonExpectation N L β (fun U' => (1 / 2 : ℝ) * (H U - H U') ^ 2)) := by
      have hfn : (fun U : GaugeConfig N L =>
          wilsonExpectation N L β (fun U' => (1 / 2 : ℝ) * (H U - H U') ^ 2)) =
          fun U => (1 / 2 : ℝ) * ((H U) ^ 2 - 2 * H U * wilsonExpectation N L β H +
            wilsonExpectation N L β (fun U' => (H U') ^ 2)) := by
        funext U
        have hexp_pt : (fun U' : GaugeConfig N L => (1 / 2 : ℝ) * (H U - H U') ^ 2) =
            fun U' => ((1 / 2 : ℝ) * (H U) ^ 2 - H U * H U') + (1 / 2 : ℝ) * (H U') ^ 2 := by
          funext U'; ring
        have hexp_sub : (fun U' : GaugeConfig N L => (1 / 2 : ℝ) * (H U) ^ 2 - H U * H U') =
            fun U' => (1 / 2 : ℝ) * (H U) ^ 2 + (-H U) * H U' := by
          funext U'; ring
        rw [hexp_pt,
          wilsonExpectation_add β
            (f := fun U' => (1 / 2 : ℝ) * (H U) ^ 2 - H U * H U')
            (g := fun U' => (1 / 2 : ℝ) * (H U') ^ 2)
            (continuous_const.sub (continuous_const.mul hH_cont))
            (continuous_const.mul (hH_cont.pow 2)),
          hexp_sub,
          wilsonExpectation_add β
            (f := fun _ => (1 / 2 : ℝ) * (H U) ^ 2)
            (g := fun U' => (-H U) * H U')
            continuous_const (continuous_const.mul hH_cont),
          wilsonExpectation_const, wilsonExpectation_const_mul, wilsonExpectation_const_mul]
        ring
      rw [hfn]
      exact continuous_const.mul
        (((hH_cont.pow 2).sub ((continuous_const.mul hH_cont).mul continuous_const)).add
          continuous_const)
    have houter : wilsonExpectation N L β
        (fun U => wilsonExpectation N L β (fun U' => (1 / 2 : ℝ) * (H U - H U') ^ 2)) ≤
        wilsonExpectation N L β
          (fun U => 4 * g_neg U + 4 * wilsonExpectation N L β g_pos) :=
      hexp_mono hinner_cont
        ((continuous_const.mul hg_neg_cont).add continuous_const) hinner_le
    rw [wilsonExpectation_add β
        (f := fun U => 4 * g_neg U)
        (g := fun _ => 4 * wilsonExpectation N L β g_pos)
        (continuous_const.mul hg_neg_cont) continuous_const,
      wilsonExpectation_const_mul, wilsonExpectation_const] at houter
    exact houter
  have hc_pos : 0 < c_ratio := by
    dsimp only [c_ratio]
    exact mul_pos (by positivity) (haarTraceVariance_pos hN)
  have hc_lt1 : c_ratio < 1 := by
    have h := zeroSliceOctahedralScalarPlaquette_correlator_zero_ge_volumeUniform
      hN hL0 hLs hβ x_pos
    dsimp only [c_ratio]
    have hhv_nn : 0 ≤ Real.exp (-12 * β) * haarTraceVariance N :=
      mul_nonneg (le_of_lt (Real.exp_pos _)) (le_of_lt (haarTraceVariance_pos hN))
    linarith [h.1, h.2]
  have hsum_fluct :
      (2 * c_ratio) * wilsonVariance N L β H ≤
        pastLinkGibbsFluctSum N L [e_pos, e_neg] β H +
          pastLinkGibbsFluctSum N L [e_neg, e_pos] β H := by
    have h1 := mul_le_mul_of_nonneg_left hvar_H_le (by positivity : 0 ≤ 2 * c_ratio)
    have hrew : (2 * c_ratio) *
        (4 * wilsonExpectation N L β (fun U => (c_pos + c_prod * P_neg U) ^ 2) +
          4 * wilsonExpectation N L β (fun U => (c_neg + c_prod * P_pos U) ^ 2)) =
        (1 / 144 : ℝ) * Real.exp (-12 * β) * haarTraceVariance N *
          wilsonExpectation N L β (fun U => (c_pos + c_prod * P_neg U) ^ 2) +
        (1 / 144 : ℝ) * Real.exp (-12 * β) * haarTraceVariance N *
          wilsonExpectation N L β (fun U => (c_neg + c_prod * P_pos U) ^ 2) := by
      dsimp only [c_ratio]; ring
    linarith
  have hes_pn : ∀ e ∈ ([e_pos, e_neg] : List (Link4D L)), IsPastFoldedLink M (k + ℓ - 1) e := by
    intro e he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl
    · exact he_pos_past
    · exact he_neg_past
  rcases sharedIncidentPlaquettes_empty_of_foldedBoundarySlices
      heven hk1 hkM he_pos_bd.2 he_neg_bd.2 with ⟨hne_pn, hdisj_pn⟩
  have hcomm_fluct :
      pastLinkGibbsFluctSum N L [e_pos, e_neg] β H =
        pastLinkGibbsFluctSum N L [e_neg, e_pos] β H :=
    (pastLinkGibbsFluctSum_pair_comm_of_sharedIncidentPlaquettes_empty
      hne_pn hdisj_pn β hH_cont).2.2
  have hge_pn : c_ratio * wilsonVariance N L β H ≤
      pastLinkGibbsFluctSum N L [e_pos, e_neg] β H := by
    linarith [hsum_fluct, hcomm_fluct]
  have hge_np : c_ratio * wilsonVariance N L β H ≤
      pastLinkGibbsFluctSum N L [e_neg, e_pos] β H := by
    linarith [hge_pn, hcomm_fluct]
  have hfluct_blk :
      c_ratio * wilsonVariance N L β H ≤
        wilsonExpectation N L β (fun U => (H U - blockFoldedTransfer M k β ℓ H U) ^ 2) :=
    le_trans hge_pn
      (pastLinkGibbsFluctSum_le_blockFoldedTransfer_fluct
        heven hℓ hkℓ [e_pos, e_neg] hes_pn β hH_cont hH_past)
  set m : ℕ := k + ℓ - 1
  have hm_lt : m < M := by omega
  have hH_suppm : ∀ U₁ U₂ : GaugeConfig N L,
      (∀ e : Link4D L, IsPastFoldedLink M m e → U₁ e = U₂ e) → H U₁ = H U₂ :=
    fun _ _ heq => hH_past _ _ fun e he => heq e (IsPastFoldedLink.mono (by omega : k ≤ m) he)
  have hcollapse : blockFoldedTransfer M k β ℓ H = foldedTransfer M m β H :=
    blockFoldedTransfer_eq_foldedTransfer_last heven hℓ hkℓ β hH_cont hH_past
  have hpyth : wilsonExpectation N L β (fun U => (H U - blockFoldedTransfer M k β ℓ H U) ^ 2) +
      wilsonVariance N L β (blockFoldedTransfer M k β ℓ H) =
    wilsonVariance N L β H := by
    rw [hcollapse]
    exact wilsonVariance_foldedTransfer_pythagoras heven hm_lt β hH_cont hH_suppm
  exact ⟨hH_cont, hH_gauge, hH_bd, hc_pos, hc_lt1, hcomm_fluct, hge_pn, hge_np,
    hfluct_blk, by linarith⟩

/-- **Fixed-Order Variance-Normalized Conditional-Gibbs Fluctuation Lower Bound for Shifted
Cross-Slice `O_h`-Clover Products `c_× (P_+(U) - a_+) (P_-(U) - a_-)`**:
For any real shifts `a_+, a_- ∈ ℝ` (including both the uncentered product `P_+ * P_-` at
`a_+ = a_- = 0`, where the prefactor is `(1 / 144) e^{-12 β} haarTraceVariance N`, and the
centered connected product `(P_+ - ⟨P_+⟩_β) * (P_- - ⟨P_-⟩_β)` at `a_± = ⟨P_±⟩_β ∈ [-1, 1]`),
the single fixed 2-link conditional-Gibbs update sequence `[e_+, e_-]` satisfies
`((1 / (144 * (1 + |a_+|)²)) e^{-12 β} haarTraceVariance N) * Var_β(H_×) ≤
 pastLinkGibbsFluctSum N L [e_+, e_-] β H_× ≤ ⟨(H_× - blockFoldedTransfer M k β ℓ H_×)²⟩_β`. -/
theorem pastLinkGibbsFluctSum_shiftedProduct_twoSliceOctahedralClover_ge_wilsonVariance
    {N : ℕ} (hN : 2 ≤ N) {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    {M k ℓ : ℕ} (heven : L 0 = 2 * M) (hk1 : 1 ≤ k) (hℓ : 1 ≤ ℓ) (hkℓ : k + ℓ ≤ M)
    (hLs : ∀ i : Fin 3, 3 ≤ L i.succ) {β : ℝ} (hβ : 0 ≤ β)
    (x_pos x_neg : Site4D L) (c_prod a_pos a_neg : ℝ) :
    let τ_pos : ZMod (L 0) := ((k : ℕ) : ZMod (L 0))
    let τ_neg : ZMod (L 0) := ((2 * M - k : ℕ) : ZMod (L 0))
    let P_pos : GaugeConfig N L → ℝ := sliceOctahedralScalarPlaquette τ_pos x_pos
    let P_neg : GaugeConfig N L → ℝ := sliceOctahedralScalarPlaquette τ_neg x_neg
    let e_pos : Link4D L := sliceOctahedralCloverAnchorLink τ_pos x_pos
    let e_neg : Link4D L := sliceOctahedralCloverAnchorLink τ_neg x_neg
    let H_prod : GaugeConfig N L → ℝ := fun U =>
      c_prod * (P_pos U - a_pos) * (P_neg U - a_neg)
    ((1 / (144 * (1 + |a_pos|) ^ 2)) * Real.exp (-12 * β) * haarTraceVariance N) *
        wilsonVariance N L β H_prod ≤
      pastLinkGibbsFluctSum N L [e_pos, e_neg] β H_prod ∧
    pastLinkGibbsFluctSum N L [e_pos, e_neg] β H_prod ≤
      wilsonExpectation N L β (fun U => (H_prod U - blockFoldedTransfer M k β ℓ H_prod U) ^ 2) := by
  intro τ_pos τ_neg P_pos P_neg e_pos e_neg H_prod
  have hN1 : 1 ≤ N := by omega
  have hL0 : 2 ≤ L 0 := by omega
  have hval_pos : τ_pos.val = k := ZMod.val_natCast_of_lt (by omega : k < L 0)
  have hval_neg : τ_neg.val = 2 * M - k := ZMod.val_natCast_of_lt (by omega : 2 * M - k < L 0)
  have hP_pos_cont : Continuous P_pos :=
    (continuous_zeroSliceOctahedralScalarPlaquette x_pos).comp (continuous_timeShiftConfig τ_pos)
  have hP_neg_cont : Continuous P_neg :=
    (continuous_zeroSliceOctahedralScalarPlaquette x_neg).comp (continuous_timeShiftConfig τ_neg)
  have hH_cont : Continuous H_prod :=
    (continuous_const.mul (hP_pos_cont.sub continuous_const)).mul (hP_neg_cont.sub continuous_const)
  have hanch_zero : ∀ x : Site4D L,
      (octahedralCloverAnchorLink x).2 ≠ 0 ∧ (octahedralCloverAnchorLink x).1 0 = 0 := by
    intro x
    have hdef : octahedralCloverAnchorLink x =
        (shiftSite (Function.update x 0 0) 1, (2 : Fin 4)) := rfl
    rw [hdef]; exact ⟨show (2 : Fin 4) ≠ 0 by decide, by simp [shiftSite]⟩
  have he_pos_bd : IsFoldedBoundarySpatialLink M k e_pos ∧ (e_pos.1 0).val = k := by
    rcases hanch_zero x_pos with ⟨hsp, h0⟩
    have ht : e_pos.1 0 = τ_pos := by
      change timeShiftSite τ_pos (octahedralCloverAnchorLink x_pos).1 0 = τ_pos
      simp [timeShiftSite, h0]
    have hvt : (e_pos.1 0).val = k := by rw [ht, hval_pos]
    exact ⟨⟨hsp, Or.inl hvt⟩, hvt⟩
  have he_neg_bd : IsFoldedBoundarySpatialLink M k e_neg ∧ (e_neg.1 0).val + k = 2 * M := by
    rcases hanch_zero x_neg with ⟨hsp, h0⟩
    have ht : e_neg.1 0 = τ_neg := by
      change timeShiftSite τ_neg (octahedralCloverAnchorLink x_neg).1 0 = τ_neg
      simp [timeShiftSite, h0]
    have hvt : (e_neg.1 0).val + k = 2 * M := by rw [ht, hval_neg]; omega
    exact ⟨⟨hsp, Or.inr hvt⟩, hvt⟩
  have he_pos_past : IsPastFoldedLink M (k + ℓ - 1) e_pos :=
    IsPastFoldedLink.mono (by omega : k ≤ k + ℓ - 1) he_pos_bd.1.isPastFoldedLink
  have he_neg_past : IsPastFoldedLink M (k + ℓ - 1) e_neg :=
    IsPastFoldedLink.mono (by omega : k ≤ k + ℓ - 1) he_neg_bd.1.isPastFoldedLink
  have hslice_bd : ∀ (τ : ZMod (L 0)) (x : Site4D L),
      (τ.val = k ∨ τ.val + k = 2 * M) →
      ∀ U₁ U₂ : GaugeConfig N L,
        (∀ e : Link4D L, IsFoldedBoundarySpatialLink M k e → U₁ e = U₂ e) →
        sliceOctahedralScalarPlaquette (N := N) τ x U₁ =
          sliceOctahedralScalarPlaquette (N := N) τ x U₂ := by
    intro τ x hτ U₁ U₂ heq
    unfold sliceOctahedralScalarPlaquette
    refine isZeroSliceSpatialObservable_zeroSliceOctahedralScalarPlaquette x _ _ ?_
    intro ⟨y, μ⟩ hμ hy0
    dsimp only at hμ hy0
    rw [timeShiftConfig_apply, timeShiftConfig_apply]
    refine heq (timeShiftSite τ y, μ) ⟨hμ, ?_⟩
    have ht0 : timeShiftSite τ y 0 = τ := by simp [timeShiftSite, hy0]
    dsimp only; rw [ht0]; exact hτ
  have hH_past : ∀ U₁ U₂ : GaugeConfig N L,
      (∀ e : Link4D L, IsPastFoldedLink M k e → U₁ e = U₂ e) → H_prod U₁ = H_prod U₂ := by
    intro U₁ U₂ heq
    have hbd : ∀ e : Link4D L, IsFoldedBoundarySpatialLink M k e → U₁ e = U₂ e :=
      fun e he => heq e he.isPastFoldedLink
    dsimp only [H_prod, P_pos, P_neg]
    rw [hslice_bd τ_pos x_pos (Or.inl hval_pos) U₁ U₂ hbd,
      hslice_bd τ_neg x_neg (Or.inr (by rw [hval_neg]; omega)) U₁ U₂ hbd]
  have hP_neg_indep_pos : ∀ (U : GaugeConfig N L) (V : SUN N),
      P_neg (Function.update U e_pos V) = P_neg U := by
    intro U V
    dsimp only [P_neg, sliceOctahedralScalarPlaquette]
    refine isZeroSliceSpatialObservable_zeroSliceOctahedralScalarPlaquette x_neg _ _ ?_
    intro ⟨y, μ⟩ _ hy0
    dsimp only at hy0
    rw [timeShiftConfig_apply, timeShiftConfig_apply]
    have hne_link : (timeShiftSite τ_neg y, μ) ≠ e_pos := by
      intro heq
      have hv0 : ((timeShiftSite τ_neg y, μ).1 0).val = 2 * M - k := by
        dsimp only; simp [timeShiftSite, hy0, hval_neg]
      rw [heq] at hv0; have := he_pos_bd.2; omega
    exact Function.update_of_ne hne_link V U
  have hexp_mono : ∀ {f g : GaugeConfig N L → ℝ}, Continuous f → Continuous g →
      (∀ U, f U ≤ g U) → wilsonExpectation N L β f ≤ wilsonExpectation N L β g := by
    intro f g hf hg hle
    unfold wilsonExpectation
    refine div_le_div_of_nonneg_right ?_ (le_of_lt (partitionFunction_pos N L β))
    exact integral_mono
      ((hf.mul (continuous_boltzmannWeight β)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _))
      ((hg.mul (continuous_boltzmannWeight β)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _))
      fun U => mul_le_mul_of_nonneg_right (hle U) (le_of_lt (boltzmannWeight_pos β U))
  have hes_pn : ∀ e ∈ ([e_pos, e_neg] : List (Link4D L)), IsPastFoldedLink M (k + ℓ - 1) e := by
    intro e he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl
    · exact he_pos_past
    · exact he_neg_past
  refine ⟨?_, pastLinkGibbsFluctSum_le_blockFoldedTransfer_fluct
    heven hℓ hkℓ [e_pos, e_neg] hes_pn β hH_cont hH_past⟩
  have hH_rw : H_prod = fun W =>
      (c_prod * (P_neg W - a_neg)) * P_pos W + (-c_prod * a_pos * (P_neg W - a_neg)) := by
    funext W; dsimp only [H_prod]; ring
  have hhv_eq : linkHaarVariance e_pos H_prod =
      fun U => (c_prod * (P_neg U - a_neg)) ^ 2 * linkHaarVariance e_pos P_pos U := by
    funext U
    rw [hH_rw]
    exact linkHaarVariance_mul_indep_add_indep e_pos hP_pos_cont
      (fun U' V => by rw [hP_neg_indep_pos U' V])
      (fun U' V => by rw [hP_neg_indep_pos U' V]) U
  have hpt : ∀ U : GaugeConfig N L,
      ((1 / 144 : ℝ) * haarTraceVariance N) * (c_prod * (P_neg U - a_neg)) ^ 2 ≤
        linkHaarVariance e_pos H_prod U := by
    intro U
    rw [hhv_eq]
    have hge0 : (1 / 144 : ℝ) * haarTraceVariance N ≤ linkHaarVariance e_pos P_pos U := by
      dsimp only [e_pos, P_pos, sliceOctahedralCloverAnchorLink]
      unfold sliceOctahedralScalarPlaquette
      rw [linkHaarVariance_timeShiftLinkEquiv]
      exact linkHaarVariance_zeroSliceOctahedralScalarPlaquette_ge hL0 hLs x_pos
        (timeShiftConfig τ_pos U)
    calc
      ((1 / 144 : ℝ) * haarTraceVariance N) * (c_prod * (P_neg U - a_neg)) ^ 2
          = (c_prod * (P_neg U - a_neg)) ^ 2 * ((1 / 144 : ℝ) * haarTraceVariance N) := by ring
      _ ≤ (c_prod * (P_neg U - a_neg)) ^ 2 * linkHaarVariance e_pos P_pos U :=
            mul_le_mul_of_nonneg_left hge0 (sq_nonneg _)
  have hle_hv : ((1 / 144 : ℝ) * haarTraceVariance N) *
        wilsonExpectation N L β (fun U => (c_prod * (P_neg U - a_neg)) ^ 2) ≤
      wilsonExpectation N L β (linkHaarVariance e_pos H_prod) := by
    rw [← wilsonExpectation_const_mul]
    exact hexp_mono
      (continuous_const.mul ((continuous_const.mul (hP_neg_cont.sub continuous_const)).pow 2))
      (continuous_linkHaarVariance e_pos hH_cont) hpt
  have hstep1 := exp_neg_twelve_mul_wilsonExpectation_linkHaarVariance_le hN1 e_pos hβ hH_cont
  have htail_nn : 0 ≤ pastLinkGibbsFluctSum N L [e_neg] β (linkGibbsUpdate e_pos β H_prod) :=
    pastLinkGibbsFluctSum_nonneg [e_neg] β _
  have hcons : pastLinkGibbsFluctSum N L [e_pos, e_neg] β H_prod =
      wilsonExpectation N L β (fun U => (H_prod U - linkGibbsUpdate e_pos β H_prod U) ^ 2) +
        pastLinkGibbsFluctSum N L [e_neg] β (linkGibbsUpdate e_pos β H_prod) := rfl
  have hfluct_lb :
      ((1 / 144 : ℝ) * Real.exp (-12 * β) * haarTraceVariance N) *
          wilsonExpectation N L β (fun U => (c_prod * (P_neg U - a_neg)) ^ 2) ≤
        pastLinkGibbsFluctSum N L [e_pos, e_neg] β H_prod := by
    rw [hcons]
    have hmul := mul_le_mul_of_nonneg_left hle_hv (le_of_lt (Real.exp_pos (-12 * β)))
    linarith
  have hvar_le_sq : wilsonVariance N L β H_prod ≤
      wilsonExpectation N L β (fun U => (H_prod U) ^ 2) := by
    set μH : ℝ := wilsonExpectation N L β H_prod
    have hvar_eq : wilsonVariance N L β H_prod =
        wilsonExpectation N L β (fun U => (H_prod U) ^ 2) - μH ^ 2 := by
      unfold wilsonVariance
      have hfn : (fun U : GaugeConfig N L => (H_prod U - μH) ^ 2) =
          fun U => ((H_prod U) ^ 2 + (-2 * μH) * H_prod U) + μH ^ 2 := by
        funext U; ring
      rw [hfn,
        wilsonExpectation_add β
          (f := fun U => (H_prod U) ^ 2 + (-2 * μH) * H_prod U)
          (g := fun _ => μH ^ 2)
          ((hH_cont.pow 2).add (continuous_const.mul hH_cont)) continuous_const,
        wilsonExpectation_add β
          (f := fun U => (H_prod U) ^ 2)
          (g := fun U => (-2 * μH) * H_prod U)
          (hH_cont.pow 2) (continuous_const.mul hH_cont),
        wilsonExpectation_const_mul, wilsonExpectation_const]
      dsimp only [μH]; ring
    linarith [sq_nonneg μH]
  have hsq_le : wilsonExpectation N L β (fun U => (H_prod U) ^ 2) ≤
      (1 + |a_pos|) ^ 2 *
        wilsonExpectation N L β (fun U => (c_prod * (P_neg U - a_neg)) ^ 2) := by
    rw [← wilsonExpectation_const_mul]
    refine hexp_mono (hH_cont.pow 2)
      (continuous_const.mul ((continuous_const.mul (hP_neg_cont.sub continuous_const)).pow 2))
      fun U => ?_
    have habsP : |P_pos U| ≤ 1 := abs_sliceOctahedralScalarPlaquette_le_one hN1 τ_pos x_pos U
    have habs_diff : |P_pos U - a_pos| ≤ 1 + |a_pos| := by
      calc
        |P_pos U - a_pos| = |P_pos U + (-a_pos)| := by ring_nf
        _ ≤ |P_pos U| + |-a_pos| := abs_add_le _ _
        _ = |P_pos U| + |a_pos| := by rw [abs_neg]
        _ ≤ 1 + |a_pos| := by linarith
    have hsq_diff : (P_pos U - a_pos) ^ 2 ≤ (1 + |a_pos|) ^ 2 := by
      have h1 := abs_le.mp habs_diff
      have h2 : 0 ≤ 1 + |a_pos| := by positivity
      nlinarith [abs_nonneg a_pos]
    have hfac : (H_prod U) ^ 2 =
        (P_pos U - a_pos) ^ 2 * (c_prod * (P_neg U - a_neg)) ^ 2 := by
      dsimp only [H_prod]; ring
    rw [hfac]
    exact mul_le_mul_of_nonneg_right hsq_diff (sq_nonneg _)
  have hden_pos : 0 < (1 + |a_pos|) ^ 2 := by positivity
  have hvar_comb : wilsonVariance N L β H_prod ≤
      (1 + |a_pos|) ^ 2 *
        wilsonExpectation N L β (fun U => (c_prod * (P_neg U - a_neg)) ^ 2) :=
    le_trans hvar_le_sq hsq_le
  have hcoeff_nn : 0 ≤ (1 / (144 * (1 + |a_pos|) ^ 2)) * Real.exp (-12 * β) * haarTraceVariance N :=
    mul_nonneg (mul_nonneg (by positivity) (le_of_lt (Real.exp_pos _)))
      (le_of_lt (haarTraceVariance_pos hN))
  calc
    ((1 / (144 * (1 + |a_pos|) ^ 2)) * Real.exp (-12 * β) * haarTraceVariance N) *
        wilsonVariance N L β H_prod
        ≤ ((1 / (144 * (1 + |a_pos|) ^ 2)) * Real.exp (-12 * β) * haarTraceVariance N) *
            ((1 + |a_pos|) ^ 2 *
              wilsonExpectation N L β (fun U => (c_prod * (P_neg U - a_neg)) ^ 2)) :=
          mul_le_mul_of_nonneg_left hvar_comb hcoeff_nn
    _ = ((1 / 144 : ℝ) * Real.exp (-12 * β) * haarTraceVariance N) *
          wilsonExpectation N L β (fun U => (c_prod * (P_neg U - a_neg)) ^ 2) := by
          have hne : (1 + |a_pos|) ^ 2 ≠ 0 := ne_of_gt hden_pos
          field_simp [hne]
    _ ≤ pastLinkGibbsFluctSum N L [e_pos, e_neg] β H_prod := hfluct_lb

/-- Any link `e` on the boundary of plaquette `p` has coordinate `α` equal to `p.1.1 α` or
`p.1.1 α + 1` along every spacetime axis `α : Fin 4`. -/
theorem link_mem_boundaryFinset_coord {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (α : Fin 4) {p : Plaquette4D L} {e : Link4D L} (hp : e ∈ boundaryFinset p) :
    e.1 α = p.1.1 α ∨ e.1 α = p.1.1 α + 1 := by
  rcases Finset.mem_image.mp hp with ⟨idx, _, hidx⟩
  rcases p with ⟨⟨x, μ, ν⟩, _⟩
  fin_cases idx
  · dsimp only [plaquetteBoundaryLinks] at hidx
    rw [← hidx]; left; rfl
  · dsimp only [plaquetteBoundaryLinks] at hidx
    rw [← hidx]
    by_cases hμα : μ = α
    · right; subst hμα; simp [shiftSite]
    · left; simp [shiftSite, Ne.symm hμα]
  · dsimp only [plaquetteBoundaryLinks] at hidx
    rw [← hidx]
    by_cases hνα : ν = α
    · right; subst hνα; simp [shiftSite]
    · left; simp [shiftSite, Ne.symm hνα]
  · dsimp only [plaquetteBoundaryLinks] at hidx
    rw [← hidx]; left; rfl

private theorem plaquette_link_ne_dir2_of_coord3_sep
    {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    {x₁_3 x₂_3 : ZMod (L 3)}
    (hne0 : x₂_3 ≠ x₁_3) (hne1 : x₂_3 ≠ x₁_3 + 1) (hne2 : x₁_3 ≠ x₂_3 + 1)
    {base : Site4D L} {μ ν : Fin 4} (hlt : μ < ν) (hμ3 : μ ≠ (3 : Fin 4))
    (hb_ν3 : ν = (3 : Fin 4) → base 3 = x₁_3 ∨ base 3 = x₁_3 - 1)
    (hb_nν3 : ν ≠ (3 : Fin 4) → base 3 = x₁_3)
    {e₂ : Link4D L} (he₂_3 : e₂.1 3 = x₂_3) (he₂_dir : e₂.2 = (2 : Fin 4))
    (idx : Fin 4) :
    plaquetteBoundaryLinks (⟨(base, (μ, ν)), hlt⟩ : Plaquette4D L) idx ≠ e₂ := by
  intro hidx
  rcases idx with ⟨i, hi⟩
  by_cases hν3 : ν = (3 : Fin 4)
  · have hbase3 := hb_ν3 hν3
    interval_cases i
    · have hc3 : base 3 = x₂_3 := by
        have h := congrArg (fun e : Link4D L => e.1 3) hidx
        dsimp only [plaquetteBoundaryLinks] at h
        exact h.trans he₂_3
      rcases hbase3 with hb | hb
      · exact hne0 (hc3.symm.trans hb)
      · have h21 : x₁_3 = x₂_3 + 1 := by rw [← hc3, hb, sub_add_cancel]
        exact hne2 h21
    · have hdir : ν = (2 : Fin 4) := by
        have h := congrArg Prod.snd hidx
        dsimp only [plaquetteBoundaryLinks] at h
        exact h.trans he₂_dir
      rw [hν3] at hdir
      exact absurd hdir (by decide)
    · have hc3 : base 3 + 1 = x₂_3 := by
        have h := congrArg (fun e : Link4D L => e.1 3) hidx
        dsimp only [plaquetteBoundaryLinks] at h
        rw [hν3, shiftSite, Function.update_self] at h
        exact h.trans he₂_3
      rcases hbase3 with hb | hb
      · rw [hb] at hc3; exact hne1 hc3.symm
      · rw [hb, sub_add_cancel] at hc3; exact hne0 hc3.symm
    · have hdir : ν = (2 : Fin 4) := by
        have h := congrArg Prod.snd hidx
        dsimp only [plaquetteBoundaryLinks] at h
        exact h.trans he₂_dir
      rw [hν3] at hdir
      exact absurd hdir (by decide)
  · have hbase3 := hb_nν3 hν3
    interval_cases i
    · have hc3 : base 3 = x₂_3 := by
        have h := congrArg (fun e : Link4D L => e.1 3) hidx
        dsimp only [plaquetteBoundaryLinks] at h
        exact h.trans he₂_3
      exact hne0 (hc3.symm.trans hbase3)
    · have hc3 : base 3 = x₂_3 := by
        have h := congrArg (fun e : Link4D L => e.1 3) hidx
        dsimp only [plaquetteBoundaryLinks] at h
        rw [shiftSite, Function.update_of_ne (Ne.symm hμ3)] at h
        exact h.trans he₂_3
      exact hne0 (hc3.symm.trans hbase3)
    · have hc3 : base 3 = x₂_3 := by
        have h := congrArg (fun e : Link4D L => e.1 3) hidx
        dsimp only [plaquetteBoundaryLinks] at h
        rw [shiftSite, Function.update_of_ne (Ne.symm hν3)] at h
        exact h.trans he₂_3
      exact hne0 (hc3.symm.trans hbase3)
    · have hc3 : base 3 = x₂_3 := by
        have h := congrArg (fun e : Link4D L => e.1 3) hidx
        dsimp only [plaquetteBoundaryLinks] at h
        exact h.trans he₂_3
      exact hne0 (hc3.symm.trans hbase3)

private theorem octahedralCloverAnchorLink_not_mem_zeroSliceCloverPlaquette_of_coord3_sep
    {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    {x₁ x₂ : Site4D L}
    (hne0 : x₂ 3 ≠ x₁ 3) (hne1 : x₂ 3 ≠ x₁ 3 + 1) (hne2 : x₁ 3 ≠ x₂ 3 + 1)
    (c : CloverIdx) :
    octahedralCloverAnchorLink x₂ ∉ boundaryFinset (zeroSliceCloverPlaquette x₁ c) := by
  have hanch : octahedralCloverAnchorLink x₂ =
      (shiftSite (Function.update x₂ 0 0) 1, (2 : Fin 4)) := rfl
  have he₂_3 : (octahedralCloverAnchorLink x₂).1 3 = x₂ 3 := by
    rw [hanch]; dsimp only [shiftSite]
    rw [Function.update_of_ne (by decide : (3 : Fin 4) ≠ 1),
      Function.update_of_ne (by decide : (3 : Fin 4) ≠ 0)]
  have he₂_dir : (octahedralCloverAnchorLink x₂).2 = (2 : Fin 4) := rfl
  let μ : Fin 4 := c.1.1.1.succ
  let ν : Fin 4 := c.1.1.2.succ
  have hμ_val : μ.val < 3 := by
    change c.1.1.1.val + 1 < 3
    have h12 : c.1.1.1.val < c.1.1.2.val := c.1.2
    have h23 : c.1.1.2.val < 3 := c.1.1.2.isLt
    omega
  have hμ3 : μ ≠ (3 : Fin 4) := by
    intro h
    rw [h] at hμ_val
    norm_num at hμ_val
  let u₁ : Site4D L := unshiftSiteIf (Function.update x₁ 0 0) μ c.2.1
  have hu₁_3 : u₁ 3 = x₁ 3 := by
    dsimp only [u₁, unshiftSiteIf]
    cases c.2.1
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact Function.update_of_ne (by decide : (3 : Fin 4) ≠ 0) 0 x₁
    · simp only [↓reduceIte]
      rw [Function.update_of_ne (Ne.symm hμ3),
        Function.update_of_ne (by decide : (3 : Fin 4) ≠ 0)]
  let base : Site4D L := unshiftSiteIf u₁ ν c.2.2
  have hb_ν3 : ν = (3 : Fin 4) → base 3 = x₁ 3 ∨ base 3 = x₁ 3 - 1 := by
    intro hν3
    dsimp only [base, unshiftSiteIf]
    cases c.2.2
    · simp only [Bool.false_eq_true, ↓reduceIte]; left; exact hu₁_3
    · simp only [↓reduceIte]; rw [hν3, Function.update_self, hu₁_3]; right; rfl
  have hb_nν3 : ν ≠ (3 : Fin 4) → base 3 = x₁ 3 := by
    intro hν3
    dsimp only [base, unshiftSiteIf]
    cases c.2.2
    · simp only [Bool.false_eq_true, ↓reduceIte]; exact hu₁_3
    · simp only [↓reduceIte]; rw [Function.update_of_ne (Ne.symm hν3), hu₁_3]
  intro hp
  rcases Finset.mem_image.mp hp with ⟨idx, _, hidx⟩
  exact plaquette_link_ne_dir2_of_coord3_sep hne0 hne1 hne2
    (Fin.succ_lt_succ_iff.mpr c.1.2) hμ3 hb_ν3 hb_nν3 he₂_3 he₂_dir idx hidx

/-- **Spatial Coordinate-3 Separation Criterion for Plaquette Disjointness and Mutual Anchor
Independence on the Merged Zero-Slice `{x_0 = 0}` (`k = 0`)**:
Whenever two sites `x₁, x₂ : Site4D L` have `x₂ 3 ∉ {x₁ 3 - 1, x₁ 3, x₁ 3 + 1}`, their zero-slice
`O_h` clover anchor links `octahedralCloverAnchorLink x₁` and `octahedralCloverAnchorLink x₂` are
distinct, share no 4D plaquette (`sharedIncidentPlaquettes = ∅`), and neither anchor link belongs
to any of the 12 clover plaquettes of the other site. -/
theorem zeroSliceClover_disjoint_and_indep_of_coord3_sep
    {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    {x₁ x₂ : Site4D L}
    (hne0 : x₂ 3 ≠ x₁ 3) (hne1 : x₂ 3 ≠ x₁ 3 + 1) (hne2 : x₁ 3 ≠ x₂ 3 + 1) :
    octahedralCloverAnchorLink x₁ ≠ octahedralCloverAnchorLink x₂ ∧
      sharedIncidentPlaquettes
        (octahedralCloverAnchorLink x₁) (octahedralCloverAnchorLink x₂) = ∅ ∧
      (∀ (U : GaugeConfig N L) (V : SUN N),
        zeroSliceOctahedralScalarPlaquette x₁
          (Function.update U (octahedralCloverAnchorLink x₂) V) =
          zeroSliceOctahedralScalarPlaquette x₁ U) ∧
      (∀ (U : GaugeConfig N L) (V : SUN N),
        zeroSliceOctahedralScalarPlaquette x₂
          (Function.update U (octahedralCloverAnchorLink x₁) V) =
          zeroSliceOctahedralScalarPlaquette x₂ U) := by
  have he₁_3 : (octahedralCloverAnchorLink x₁).1 3 = x₁ 3 := by
    have h : octahedralCloverAnchorLink x₁ =
        (shiftSite (Function.update x₁ 0 0) 1, (2 : Fin 4)) := rfl
    rw [h]; dsimp only [shiftSite]
    rw [Function.update_of_ne (by decide : (3 : Fin 4) ≠ 1),
      Function.update_of_ne (by decide : (3 : Fin 4) ≠ 0)]
  have he₂_3 : (octahedralCloverAnchorLink x₂).1 3 = x₂ 3 := by
    have h : octahedralCloverAnchorLink x₂ =
        (shiftSite (Function.update x₂ 0 0) 1, (2 : Fin 4)) := rfl
    rw [h]; dsimp only [shiftSite]
    rw [Function.update_of_ne (by decide : (3 : Fin 4) ≠ 1),
      Function.update_of_ne (by decide : (3 : Fin 4) ≠ 0)]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro heq
    have h3 := congrArg (fun e : Link4D L => e.1 3) heq
    rw [he₁_3, he₂_3] at h3
    exact hne0 h3.symm
  · refine Finset.eq_empty_iff_forall_notMem.mpr fun p hp => ?_
    rw [sharedIncidentPlaquettes, Finset.mem_filter, incidentPlaquettes, Finset.mem_filter] at hp
    rcases hp with ⟨⟨_, hp₁⟩, hp₂⟩
    have hc₁ := link_mem_boundaryFinset_coord 3 hp₁
    have hc₂ := link_mem_boundaryFinset_coord 3 hp₂
    rw [he₁_3] at hc₁
    rw [he₂_3] at hc₂
    rcases hc₁ with h1 | h1 <;> rcases hc₂ with h2 | h2
    · exact hne0 (h2.trans h1.symm)
    · exact hne1 (h2.trans (congrArg (· + 1) h1.symm))
    · exact hne2 (h1.trans (congrArg (· + 1) h2.symm))
    · exact hne0 (h2.trans h1.symm)
  · intro U V
    have hfn :
        (fun c : CloverIdx =>
          (plaquetteHolonomy (Function.update U (octahedralCloverAnchorLink x₂) V)
            (zeroSliceCloverPlaquette x₁ c)).1.trace.re) =
        fun c : CloverIdx =>
          (plaquetteHolonomy U (zeroSliceCloverPlaquette x₁ c)).1.trace.re := by
      funext c
      rw [plaquetteHolonomy_update_of_not_mem_boundaryFinset
        (octahedralCloverAnchorLink_not_mem_zeroSliceCloverPlaquette_of_coord3_sep
          hne0 hne1 hne2 c)]
    unfold zeroSliceOctahedralScalarPlaquette
    rw [hfn]
  · intro U V
    have hfn :
        (fun c : CloverIdx =>
          (plaquetteHolonomy (Function.update U (octahedralCloverAnchorLink x₁) V)
            (zeroSliceCloverPlaquette x₂ c)).1.trace.re) =
        fun c : CloverIdx =>
          (plaquetteHolonomy U (zeroSliceCloverPlaquette x₂ c)).1.trace.re := by
      funext c
      rw [plaquetteHolonomy_update_of_not_mem_boundaryFinset
        (octahedralCloverAnchorLink_not_mem_zeroSliceCloverPlaquette_of_coord3_sep
          hne0.symm hne2 hne1 c)]
    unfold zeroSliceOctahedralScalarPlaquette
    rw [hfn]

/-- Concrete non-vacuity witness on any 4D torus with `4 ≤ L 3`: shifting coordinate `3` by `+2`
(`x₂ = Function.update x₁ 3 (x₁ 3 + 2)`) satisfies `x₂ 3 ∉ {x₁ 3 - 1, x₁ 3, x₁ 3 + 1}` and hence
all hypotheses of `zeroSliceClover_disjoint_and_indep_of_coord3_sep`. -/
theorem zeroSliceClover_coord3_shift_two_sep {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (hL3 : 4 ≤ L 3) (x₁ : Site4D L) :
    let x₂ : Site4D L := Function.update x₁ 3 (x₁ 3 + 2)
    x₂ 3 ≠ x₁ 3 ∧ x₂ 3 ≠ x₁ 3 + 1 ∧ x₁ 3 ≠ x₂ 3 + 1 := by
  intro x₂
  have hx₂ : x₂ 3 = x₁ 3 + ((2 : ℕ) : ZMod (L 3)) := by
    dsimp only [x₂]; rw [Function.update_self]; norm_num
  have hv0 : ((0 : ℕ) : ZMod (L 3)).val = 0 := ZMod.val_natCast_of_lt (by omega)
  have hv1 : ((1 : ℕ) : ZMod (L 3)).val = 1 := ZMod.val_natCast_of_lt (by omega)
  have hv2 : ((2 : ℕ) : ZMod (L 3)).val = 2 := ZMod.val_natCast_of_lt (by omega)
  have hv3 : ((3 : ℕ) : ZMod (L 3)).val = 3 := ZMod.val_natCast_of_lt (by omega)
  refine ⟨?_, ?_, ?_⟩
  · intro h
    have h0 : x₁ 3 + ((2 : ℕ) : ZMod (L 3)) = x₁ 3 + ((0 : ℕ) : ZMod (L 3)) := by
      simpa [hx₂] using h
    have hv := congrArg ZMod.val (add_left_cancel h0)
    omega
  · intro h
    have h1 : x₁ 3 + ((2 : ℕ) : ZMod (L 3)) = x₁ 3 + ((1 : ℕ) : ZMod (L 3)) := by
      simpa [hx₂] using h
    have hv := congrArg ZMod.val (add_left_cancel h1)
    omega
  · intro h
    have h3 : x₁ 3 + ((0 : ℕ) : ZMod (L 3)) = x₁ 3 + ((3 : ℕ) : ZMod (L 3)) := by
      calc
        x₁ 3 + ((0 : ℕ) : ZMod (L 3)) = x₁ 3 := by simp
        _ = x₂ 3 + 1 := h
        _ = x₁ 3 + ((3 : ℕ) : ZMod (L 3)) := by rw [hx₂]; norm_num; ring
    have hv := congrArg ZMod.val (add_left_cancel h3)
    omega

/-- **Merged Zero-Slice (`k = 0`, `s = 0`) Deterministic Fixed-Order Variance-Normalized
Conditional-Gibbs Fluctuation Sum and Block-Transfer Contraction Across Spatially Separated
Zero-Slice Bilinear `O_h`-Clover Polynomials**:
Addresses the `s = 0` (`k = 0`) merged zero-slice boundary `IsFoldedBoundarySpatialLink M 0`
(`{x_0 = 0}`, `1 ≤ ℓ ≤ M` on `L 0 = 2 * M`, `L_1, L_2, L_3 ≥ 3`, `β ≥ 0`). For any two spatially
separated zero-slice sites `x₁, x₂ : Site4D L` whose clover anchor links `e₁, e₂` satisfy
`e₁ ≠ e₂`, `sharedIncidentPlaquettes e₁ e₂ = ∅`, and mutual clover-anchor independence (concretely
realized whenever `4 ≤ L 3` by `x₂ = Function.update x₁ 3 (x₁ 3 + 2)` via
`zeroSliceClover_disjoint_and_indep_of_coord3_sep` and `zeroSliceClover_coord3_shift_two_sep`),
every 4-parameter nonlinear zero-slice bilinear `O_h`-clover polynomial
`H(U) = c₁ * P_oct(0, x₁)(U) + c₂ * P_oct(0, x₂)(U) + c_× * (P_oct(0, x₁)(U) * P_oct(0, x₂)(U)) + c_0`
satisfies exact order-invariance `pastLinkGibbsFluctSum [e₁, e₂] = pastLinkGibbsFluctSum [e₂, e₁]`
and the deterministic fixed-order `Var_β(H)`-normalized bound
`(1 / 1152) e^{-12 β} haarTraceVariance N * Var_β(H) ≤ pastLinkGibbsFluctSum N L [e₁, e₂] β H
 ≤ ⟨(H - blockFoldedTransfer M 0 β ℓ H)²⟩_β`.
(Scope note: this covers spatially separated zero-slice bilinear products; coincident or overlapping
higher-degree polynomials on `{x_0 = 0}` and `β → ∞` uniformity without `e^{-12 β}` require
collective multi-link slab updates across thickness `ℓ`.) -/
theorem pastLinkGibbsFluctSum_and_blockFoldedTransfer_zeroSliceSeparatedBilinearOctahedralClover_ge_wilsonVariance
    {N : ℕ} (hN : 2 ≤ N) {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    {M ℓ : ℕ} (heven : L 0 = 2 * M) (hℓ : 1 ≤ ℓ) (hℓM : ℓ ≤ M)
    (hLs : ∀ i : Fin 3, 3 ≤ L i.succ) {β : ℝ} (hβ : 0 ≤ β)
    (x₁ x₂ : Site4D L)
    (hne_e : octahedralCloverAnchorLink x₁ ≠ octahedralCloverAnchorLink x₂)
    (hdisj_e : sharedIncidentPlaquettes
      (octahedralCloverAnchorLink x₁) (octahedralCloverAnchorLink x₂) = ∅)
    (hsep₁₂ : ∀ (U : GaugeConfig N L) (V : SUN N),
      zeroSliceOctahedralScalarPlaquette x₁
        (Function.update U (octahedralCloverAnchorLink x₂) V) =
        zeroSliceOctahedralScalarPlaquette x₁ U)
    (hsep₂₁ : ∀ (U : GaugeConfig N L) (V : SUN N),
      zeroSliceOctahedralScalarPlaquette x₂
        (Function.update U (octahedralCloverAnchorLink x₁) V) =
        zeroSliceOctahedralScalarPlaquette x₂ U)
    (c₁ c₂ c_prod c_const : ℝ) :
    let P₁ : GaugeConfig N L → ℝ := zeroSliceOctahedralScalarPlaquette x₁
    let P₂ : GaugeConfig N L → ℝ := zeroSliceOctahedralScalarPlaquette x₂
    let e₁ : Link4D L := octahedralCloverAnchorLink x₁
    let e₂ : Link4D L := octahedralCloverAnchorLink x₂
    let H : GaugeConfig N L → ℝ := fun U =>
      c₁ * P₁ U + c₂ * P₂ U + c_prod * (P₁ U * P₂ U) + c_const
    let c_ratio : ℝ := (1 / 1152 : ℝ) * Real.exp (-12 * β) * haarTraceVariance N
    Continuous H ∧
      (∀ (γ : Site4D L → SUN N) (U : GaugeConfig N L), H (gaugeTransform γ U) = H U) ∧
      (∀ U₁ U₂ : GaugeConfig N L,
        (∀ e : Link4D L, IsFoldedBoundarySpatialLink M 0 e → U₁ e = U₂ e) → H U₁ = H U₂) ∧
      0 < c_ratio ∧
      c_ratio < 1 ∧
      pastLinkGibbsFluctSum N L [e₁, e₂] β H =
        pastLinkGibbsFluctSum N L [e₂, e₁] β H ∧
      c_ratio * wilsonVariance N L β H ≤
        pastLinkGibbsFluctSum N L [e₁, e₂] β H ∧
      c_ratio * wilsonVariance N L β H ≤
        pastLinkGibbsFluctSum N L [e₂, e₁] β H ∧
      c_ratio * wilsonVariance N L β H ≤
        wilsonExpectation N L β (fun U => (H U - blockFoldedTransfer M 0 β ℓ H U) ^ 2) ∧
      wilsonVariance N L β (blockFoldedTransfer M 0 β ℓ H) ≤
        (1 - c_ratio) * wilsonVariance N L β H := by
  intro P₁ P₂ e₁ e₂ H c_ratio
  have hN1 : 1 ≤ N := by omega
  have hL0 : 2 ≤ L 0 := by omega
  have hP₁_cont : Continuous P₁ := continuous_zeroSliceOctahedralScalarPlaquette x₁
  have hP₂_cont : Continuous P₂ := continuous_zeroSliceOctahedralScalarPlaquette x₂
  have hH_cont : Continuous H :=
    (((continuous_const.mul hP₁_cont).add (continuous_const.mul hP₂_cont)).add
      (continuous_const.mul (hP₁_cont.mul hP₂_cont))).add continuous_const
  have hH_gauge : ∀ (γ : Site4D L → SUN N) (U : GaugeConfig N L),
      H (gaugeTransform γ U) = H U := by
    intro γ U
    dsimp only [H, P₁, P₂]
    rw [zeroSliceOctahedralScalarPlaquette_gaugeTransform,
      zeroSliceOctahedralScalarPlaquette_gaugeTransform]
  have hzero_bd : ∀ (x : Site4D L) (U₁ U₂ : GaugeConfig N L),
      (∀ e : Link4D L, IsFoldedBoundarySpatialLink M 0 e → U₁ e = U₂ e) →
      zeroSliceOctahedralScalarPlaquette (N := N) x U₁ =
        zeroSliceOctahedralScalarPlaquette (N := N) x U₂ := by
    intro x U₁ U₂ heq
    refine isZeroSliceSpatialObservable_zeroSliceOctahedralScalarPlaquette x U₁ U₂ ?_
    intro ⟨y, μ⟩ hμ hy0
    dsimp only at hμ hy0
    refine heq (y, μ) ⟨hμ, Or.inl ?_⟩
    dsimp only; rw [hy0]; exact ZMod.val_zero
  have hH_bd : ∀ U₁ U₂ : GaugeConfig N L,
      (∀ e : Link4D L, IsFoldedBoundarySpatialLink M 0 e → U₁ e = U₂ e) → H U₁ = H U₂ := by
    intro U₁ U₂ heq
    dsimp only [H, P₁, P₂]
    rw [hzero_bd x₁ U₁ U₂ heq, hzero_bd x₂ U₁ U₂ heq]
  have hH_past : ∀ U₁ U₂ : GaugeConfig N L,
      (∀ e : Link4D L, IsPastFoldedLink M 0 e → U₁ e = U₂ e) → H U₁ = H U₂ :=
    fun _ _ heq => hH_bd _ _ fun e he => heq e he.isPastFoldedLink
  have hanch_past : ∀ x : Site4D L,
      IsPastFoldedLink M (0 + ℓ - 1) (octahedralCloverAnchorLink x) := by
    intro x
    have hp0 : IsPastFoldedLink M 0 (octahedralCloverAnchorLink x) := by
      rw [isPastFoldedLink_zero_iff heven]
      have hdef : octahedralCloverAnchorLink x =
          (shiftSite (Function.update x 0 0) 1, (2 : Fin 4)) := rfl
      rw [hdef]; exact ⟨show (2 : Fin 4) ≠ 0 by decide, by simp [shiftSite]⟩
    exact IsPastFoldedLink.mono (Nat.zero_le _) hp0
  have hexp_mono : ∀ {f g : GaugeConfig N L → ℝ}, Continuous f → Continuous g →
      (∀ U, f U ≤ g U) → wilsonExpectation N L β f ≤ wilsonExpectation N L β g := by
    intro f g hf hg hle
    unfold wilsonExpectation
    refine div_le_div_of_nonneg_right ?_ (le_of_lt (partitionFunction_pos N L β))
    exact integral_mono
      ((hf.mul (continuous_boltzmannWeight β)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _))
      ((hg.mul (continuous_boltzmannWeight β)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _))
      fun U => mul_le_mul_of_nonneg_right (hle U) (le_of_lt (boltzmannWeight_pos β U))
  have hfluct_12 :
      (1 / 144 : ℝ) * Real.exp (-12 * β) * haarTraceVariance N *
          wilsonExpectation N L β (fun U => (c₁ + c_prod * P₂ U) ^ 2) ≤
        pastLinkGibbsFluctSum N L [e₁, e₂] β H := by
    have hH_rw : H = fun W =>
        (c₁ + c_prod * P₂ W) * P₁ W + (c₂ * P₂ W + c_const) := by
      funext W; dsimp only [H]; ring
    have hhv_eq : linkHaarVariance e₁ H =
        fun U => (c₁ + c_prod * P₂ U) ^ 2 * linkHaarVariance e₁ P₁ U := by
      funext U
      rw [hH_rw]
      exact linkHaarVariance_mul_indep_add_indep e₁ hP₁_cont
        (fun U' V => by dsimp only [P₂, e₁]; rw [hsep₂₁ U' V])
        (fun U' V => by dsimp only [P₂, e₁]; rw [hsep₂₁ U' V]) U
    have hpt : ∀ U : GaugeConfig N L,
        ((1 / 144 : ℝ) * haarTraceVariance N) * (c₁ + c_prod * P₂ U) ^ 2 ≤
          linkHaarVariance e₁ H U := by
      intro U
      rw [hhv_eq]
      have hge0 : (1 / 144 : ℝ) * haarTraceVariance N ≤ linkHaarVariance e₁ P₁ U :=
        linkHaarVariance_zeroSliceOctahedralScalarPlaquette_ge hL0 hLs x₁ U
      calc
        ((1 / 144 : ℝ) * haarTraceVariance N) * (c₁ + c_prod * P₂ U) ^ 2
            = (c₁ + c_prod * P₂ U) ^ 2 * ((1 / 144 : ℝ) * haarTraceVariance N) := by ring
        _ ≤ (c₁ + c_prod * P₂ U) ^ 2 * linkHaarVariance e₁ P₁ U :=
              mul_le_mul_of_nonneg_left hge0 (sq_nonneg _)
    have hle_hv : ((1 / 144 : ℝ) * haarTraceVariance N) *
          wilsonExpectation N L β (fun U => (c₁ + c_prod * P₂ U) ^ 2) ≤
        wilsonExpectation N L β (linkHaarVariance e₁ H) := by
      rw [← wilsonExpectation_const_mul]
      exact hexp_mono
        (continuous_const.mul ((continuous_const.add (continuous_const.mul hP₂_cont)).pow 2))
        (continuous_linkHaarVariance e₁ hH_cont) hpt
    have hstep1 := exp_neg_twelve_mul_wilsonExpectation_linkHaarVariance_le hN1 e₁ hβ hH_cont
    have htail_nn : 0 ≤ pastLinkGibbsFluctSum N L [e₂] β (linkGibbsUpdate e₁ β H) :=
      pastLinkGibbsFluctSum_nonneg [e₂] β _
    have hcons : pastLinkGibbsFluctSum N L [e₁, e₂] β H =
        wilsonExpectation N L β (fun U => (H U - linkGibbsUpdate e₁ β H U) ^ 2) +
          pastLinkGibbsFluctSum N L [e₂] β (linkGibbsUpdate e₁ β H) := rfl
    rw [hcons]
    have hmul := mul_le_mul_of_nonneg_left hle_hv (le_of_lt (Real.exp_pos (-12 * β)))
    linarith
  have hfluct_21 :
      (1 / 144 : ℝ) * Real.exp (-12 * β) * haarTraceVariance N *
          wilsonExpectation N L β (fun U => (c₂ + c_prod * P₁ U) ^ 2) ≤
        pastLinkGibbsFluctSum N L [e₂, e₁] β H := by
    have hH_rw : H = fun W =>
        (c₂ + c_prod * P₁ W) * P₂ W + (c₁ * P₁ W + c_const) := by
      funext W; dsimp only [H]; ring
    have hhv_eq : linkHaarVariance e₂ H =
        fun U => (c₂ + c_prod * P₁ U) ^ 2 * linkHaarVariance e₂ P₂ U := by
      funext U
      rw [hH_rw]
      exact linkHaarVariance_mul_indep_add_indep e₂ hP₂_cont
        (fun U' V => by dsimp only [P₁, e₂]; rw [hsep₁₂ U' V])
        (fun U' V => by dsimp only [P₁, e₂]; rw [hsep₁₂ U' V]) U
    have hpt : ∀ U : GaugeConfig N L,
        ((1 / 144 : ℝ) * haarTraceVariance N) * (c₂ + c_prod * P₁ U) ^ 2 ≤
          linkHaarVariance e₂ H U := by
      intro U
      rw [hhv_eq]
      have hge0 : (1 / 144 : ℝ) * haarTraceVariance N ≤ linkHaarVariance e₂ P₂ U :=
        linkHaarVariance_zeroSliceOctahedralScalarPlaquette_ge hL0 hLs x₂ U
      calc
        ((1 / 144 : ℝ) * haarTraceVariance N) * (c₂ + c_prod * P₁ U) ^ 2
            = (c₂ + c_prod * P₁ U) ^ 2 * ((1 / 144 : ℝ) * haarTraceVariance N) := by ring
        _ ≤ (c₂ + c_prod * P₁ U) ^ 2 * linkHaarVariance e₂ P₂ U :=
              mul_le_mul_of_nonneg_left hge0 (sq_nonneg _)
    have hle_hv : ((1 / 144 : ℝ) * haarTraceVariance N) *
          wilsonExpectation N L β (fun U => (c₂ + c_prod * P₁ U) ^ 2) ≤
        wilsonExpectation N L β (linkHaarVariance e₂ H) := by
      rw [← wilsonExpectation_const_mul]
      exact hexp_mono
        (continuous_const.mul ((continuous_const.add (continuous_const.mul hP₁_cont)).pow 2))
        (continuous_linkHaarVariance e₂ hH_cont) hpt
    have hstep1 := exp_neg_twelve_mul_wilsonExpectation_linkHaarVariance_le hN1 e₂ hβ hH_cont
    have htail_nn : 0 ≤ pastLinkGibbsFluctSum N L [e₁] β (linkGibbsUpdate e₂ β H) :=
      pastLinkGibbsFluctSum_nonneg [e₁] β _
    have hcons : pastLinkGibbsFluctSum N L [e₂, e₁] β H =
        wilsonExpectation N L β (fun U => (H U - linkGibbsUpdate e₂ β H U) ^ 2) +
          pastLinkGibbsFluctSum N L [e₁] β (linkGibbsUpdate e₂ β H) := rfl
    rw [hcons]
    have hmul := mul_le_mul_of_nonneg_left hle_hv (le_of_lt (Real.exp_pos (-12 * β)))
    linarith
  have hts0 : ∀ U : GaugeConfig N L, timeShiftConfig (0 : ZMod (L 0)) U = U := by
    intro U; funext ⟨y, μ⟩
    rw [timeShiftConfig_apply]
    congr 1; refine Prod.ext ?_ rfl
    funext i
    unfold timeShiftSite
    by_cases hi : i = 0
    · subst hi; simp
    · simp [Function.update_of_ne hi]
  have habs_zero : ∀ (x : Site4D L) (U : GaugeConfig N L),
      |zeroSliceOctahedralScalarPlaquette x U| ≤ 1 := by
    intro x U
    simpa only [sliceOctahedralScalarPlaquette, hts0 U] using
      abs_sliceOctahedralScalarPlaquette_le_one hN1 0 x U
  have hvar_H_le :
      wilsonVariance N L β H ≤
        4 * wilsonExpectation N L β (fun U => (c₁ + c_prod * P₂ U) ^ 2) +
          4 * wilsonExpectation N L β (fun U => (c₂ + c_prod * P₁ U) ^ 2) := by
    rw [wilsonVariance_eq_half_twoReplica β hH_cont]
    let g₂ : GaugeConfig N L → ℝ := fun U => (c₁ + c_prod * P₂ U) ^ 2
    let g₁ : GaugeConfig N L → ℝ := fun U => (c₂ + c_prod * P₁ U) ^ 2
    have hg₂_cont : Continuous g₂ :=
      (continuous_const.add (continuous_const.mul hP₂_cont)).pow 2
    have hg₁_cont : Continuous g₁ :=
      (continuous_const.add (continuous_const.mul hP₁_cont)).pow 2
    have hpt2 : ∀ U U' : GaugeConfig N L,
        (1 / 2 : ℝ) * (H U - H U') ^ 2 ≤ 4 * g₂ U + 4 * g₁ U' := by
      intro U U'
      have hdiff : H U - H U' =
          (P₁ U - P₁ U') * (c₁ + c_prod * P₂ U) +
            (P₂ U - P₂ U') * (c₂ + c_prod * P₁ U') := by
        dsimp only [H]; ring
      have hp1 := abs_le.mp (habs_zero x₁ U)
      have hp2 := abs_le.mp (habs_zero x₁ U')
      have hn1 := abs_le.mp (habs_zero x₂ U)
      have hn2 := abs_le.mp (habs_zero x₂ U')
      have hdp_le : (P₁ U - P₁ U') ^ 2 ≤ 4 := by dsimp only [P₁]; nlinarith
      have hdn_le : (P₂ U - P₂ U') ^ 2 ≤ 4 := by dsimp only [P₂]; nlinarith
      have h2ab : ((P₁ U - P₁ U') * (c₁ + c_prod * P₂ U) +
          (P₂ U - P₂ U') * (c₂ + c_prod * P₁ U')) ^ 2 ≤
          2 * ((P₁ U - P₁ U') ^ 2 * g₂ U) +
            2 * ((P₂ U - P₂ U') ^ 2 * g₁ U') := by
        have hsq := sq_nonneg ((P₁ U - P₁ U') * (c₁ + c_prod * P₂ U) -
          (P₂ U - P₂ U') * (c₂ + c_prod * P₁ U'))
        dsimp only [g₂, g₁]; linarith
      rw [hdiff]
      have hm1 : (P₁ U - P₁ U') ^ 2 * g₂ U ≤ 4 * g₂ U :=
        mul_le_mul_of_nonneg_right hdp_le (sq_nonneg _)
      have hm2 : (P₂ U - P₂ U') ^ 2 * g₁ U' ≤ 4 * g₁ U' :=
        mul_le_mul_of_nonneg_right hdn_le (sq_nonneg _)
      linarith
    have hinner_le : ∀ U : GaugeConfig N L,
        wilsonExpectation N L β (fun U' => (1 / 2 : ℝ) * (H U - H U') ^ 2) ≤
          4 * g₂ U + 4 * wilsonExpectation N L β g₁ := by
      intro U
      have h1 : wilsonExpectation N L β (fun U' => (1 / 2 : ℝ) * (H U - H U') ^ 2) ≤
          wilsonExpectation N L β (fun U' => 4 * g₂ U + 4 * g₁ U') :=
        hexp_mono (continuous_const.mul ((continuous_const.sub hH_cont).pow 2))
          (continuous_const.add (continuous_const.mul hg₁_cont)) (hpt2 U)
      have hc4 : wilsonExpectation N L β (fun U' => 4 * g₁ U') =
          4 * wilsonExpectation N L β g₁ := by rw [wilsonExpectation_const_mul]
      rw [wilsonExpectation_add β (f := fun _ => 4 * g₂ U) (g := fun U' => 4 * g₁ U')
          continuous_const (continuous_const.mul hg₁_cont),
        wilsonExpectation_const, hc4] at h1
      exact h1
    have hinner_cont : Continuous (fun U : GaugeConfig N L =>
        wilsonExpectation N L β (fun U' => (1 / 2 : ℝ) * (H U - H U') ^ 2)) := by
      have hfn : (fun U : GaugeConfig N L =>
          wilsonExpectation N L β (fun U' => (1 / 2 : ℝ) * (H U - H U') ^ 2)) =
          fun U => (1 / 2 : ℝ) * ((H U) ^ 2 - 2 * H U * wilsonExpectation N L β H +
            wilsonExpectation N L β (fun U' => (H U') ^ 2)) := by
        funext U
        have hexp_pt : (fun U' : GaugeConfig N L => (1 / 2 : ℝ) * (H U - H U') ^ 2) =
            fun U' => ((1 / 2 : ℝ) * (H U) ^ 2 - H U * H U') + (1 / 2 : ℝ) * (H U') ^ 2 := by
          funext U'; ring
        have hexp_sub : (fun U' : GaugeConfig N L => (1 / 2 : ℝ) * (H U) ^ 2 - H U * H U') =
            fun U' => (1 / 2 : ℝ) * (H U) ^ 2 + (-H U) * H U' := by
          funext U'; ring
        rw [hexp_pt,
          wilsonExpectation_add β
            (f := fun U' => (1 / 2 : ℝ) * (H U) ^ 2 - H U * H U')
            (g := fun U' => (1 / 2 : ℝ) * (H U') ^ 2)
            (continuous_const.sub (continuous_const.mul hH_cont))
            (continuous_const.mul (hH_cont.pow 2)),
          hexp_sub,
          wilsonExpectation_add β
            (f := fun _ => (1 / 2 : ℝ) * (H U) ^ 2)
            (g := fun U' => (-H U) * H U')
            continuous_const (continuous_const.mul hH_cont),
          wilsonExpectation_const, wilsonExpectation_const_mul, wilsonExpectation_const_mul]
        ring
      rw [hfn]
      exact continuous_const.mul
        (((hH_cont.pow 2).sub ((continuous_const.mul hH_cont).mul continuous_const)).add
          continuous_const)
    have houter : wilsonExpectation N L β
        (fun U => wilsonExpectation N L β (fun U' => (1 / 2 : ℝ) * (H U - H U') ^ 2)) ≤
        wilsonExpectation N L β
          (fun U => 4 * g₂ U + 4 * wilsonExpectation N L β g₁) :=
      hexp_mono hinner_cont
        ((continuous_const.mul hg₂_cont).add continuous_const) hinner_le
    rw [wilsonExpectation_add β
        (f := fun U => 4 * g₂ U)
        (g := fun _ => 4 * wilsonExpectation N L β g₁)
        (continuous_const.mul hg₂_cont) continuous_const,
      wilsonExpectation_const_mul, wilsonExpectation_const] at houter
    exact houter
  have hc_pos : 0 < c_ratio := by
    dsimp only [c_ratio]
    exact mul_pos (by positivity) (haarTraceVariance_pos hN)
  have hc_lt1 : c_ratio < 1 := by
    have h := zeroSliceOctahedralScalarPlaquette_correlator_zero_ge_volumeUniform
      hN hL0 hLs hβ x₁
    dsimp only [c_ratio]
    have hhv_nn : 0 ≤ Real.exp (-12 * β) * haarTraceVariance N :=
      mul_nonneg (le_of_lt (Real.exp_pos _)) (le_of_lt (haarTraceVariance_pos hN))
    linarith [h.1, h.2]
  have hsum_fluct :
      (2 * c_ratio) * wilsonVariance N L β H ≤
        pastLinkGibbsFluctSum N L [e₁, e₂] β H +
          pastLinkGibbsFluctSum N L [e₂, e₁] β H := by
    have h1 := mul_le_mul_of_nonneg_left hvar_H_le (by positivity : 0 ≤ 2 * c_ratio)
    have hrew : (2 * c_ratio) *
        (4 * wilsonExpectation N L β (fun U => (c₁ + c_prod * P₂ U) ^ 2) +
          4 * wilsonExpectation N L β (fun U => (c₂ + c_prod * P₁ U) ^ 2)) =
        (1 / 144 : ℝ) * Real.exp (-12 * β) * haarTraceVariance N *
          wilsonExpectation N L β (fun U => (c₁ + c_prod * P₂ U) ^ 2) +
        (1 / 144 : ℝ) * Real.exp (-12 * β) * haarTraceVariance N *
          wilsonExpectation N L β (fun U => (c₂ + c_prod * P₁ U) ^ 2) := by
      dsimp only [c_ratio]; ring
    linarith
  have hes_12 : ∀ e ∈ ([e₁, e₂] : List (Link4D L)), IsPastFoldedLink M (0 + ℓ - 1) e := by
    intro e he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl
    · exact hanch_past x₁
    · exact hanch_past x₂
  have hcomm_fluct :
      pastLinkGibbsFluctSum N L [e₁, e₂] β H =
        pastLinkGibbsFluctSum N L [e₂, e₁] β H :=
    (pastLinkGibbsFluctSum_pair_comm_of_sharedIncidentPlaquettes_empty
      hne_e hdisj_e β hH_cont).2.2
  have hge_12 : c_ratio * wilsonVariance N L β H ≤
      pastLinkGibbsFluctSum N L [e₁, e₂] β H := by
    linarith [hsum_fluct, hcomm_fluct]
  have hge_21 : c_ratio * wilsonVariance N L β H ≤
      pastLinkGibbsFluctSum N L [e₂, e₁] β H := by
    linarith [hge_12, hcomm_fluct]
  have h0ℓ : 0 + ℓ ≤ M := by omega
  have hfluct_blk :
      c_ratio * wilsonVariance N L β H ≤
        wilsonExpectation N L β (fun U => (H U - blockFoldedTransfer M 0 β ℓ H U) ^ 2) :=
    le_trans hge_12
      (pastLinkGibbsFluctSum_le_blockFoldedTransfer_fluct
        heven hℓ h0ℓ [e₁, e₂] hes_12 β hH_cont hH_past)
  set m : ℕ := 0 + ℓ - 1
  have hm_lt : m < M := by omega
  have hH_suppm : ∀ U₁ U₂ : GaugeConfig N L,
      (∀ e : Link4D L, IsPastFoldedLink M m e → U₁ e = U₂ e) → H U₁ = H U₂ :=
    fun _ _ heq => hH_past _ _ fun e he => heq e (IsPastFoldedLink.mono (Nat.zero_le m) he)
  have hcollapse : blockFoldedTransfer M 0 β ℓ H = foldedTransfer M m β H :=
    blockFoldedTransfer_eq_foldedTransfer_last heven hℓ h0ℓ β hH_cont hH_past
  have hpyth : wilsonExpectation N L β (fun U => (H U - blockFoldedTransfer M 0 β ℓ H U) ^ 2) +
      wilsonVariance N L β (blockFoldedTransfer M 0 β ℓ H) =
    wilsonVariance N L β H := by
    rw [hcollapse]
    exact wilsonVariance_foldedTransfer_pythagoras heven hm_lt β hH_cont hH_suppm
  exact ⟨hH_cont, hH_gauge, hH_bd, hc_pos, hc_lt1, hcomm_fluct, hge_12, hge_21,
    hfluct_blk, by linarith⟩

private theorem blockFoldedTransfer_add_local {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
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

/-- **Exact Orthogonal Block-Thickness Increment Decomposition Across `1 ≤ ℓ₁ ≤ ℓ₂`**:
For every folded block start `k ≥ 0` (covering both the merged zero-slice `k = 0` and all two-slice
interior collars `1 ≤ k`), thicknesses `1 ≤ ℓ₁ ≤ ℓ₂` (`k + ℓ₂ ≤ M` on `L 0 = 2 * M`), coupling
`β : ℝ`, and continuous observable `h` supported on `IsPastFoldedLink M k`, the thickness-`ℓ₂`
conditional-Gibbs fluctuation decomposes orthogonally into the thickness-`ℓ₁` fluctuation plus the
non-negative multiscale slab increment `⟨(blockFoldedTransfer M k β ℓ₁ h - blockFoldedTransfer M k β ℓ₂ h)²⟩_β`. -/
theorem blockFoldedTransfer_fluct_eq_add_thickness_increment
    {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] {M k ℓ₁ ℓ₂ : ℕ}
    (heven : L 0 = 2 * M) (hℓ₁ : 1 ≤ ℓ₁) (hℓ₁₂ : ℓ₁ ≤ ℓ₂) (hkℓ₂ : k + ℓ₂ ≤ M)
    (β : ℝ) {h : GaugeConfig N L → ℝ} (hh : Continuous h)
    (hh_past : ∀ U₁ U₂ : GaugeConfig N L,
      (∀ e : Link4D L, IsPastFoldedLink M k e → U₁ e = U₂ e) → h U₁ = h U₂) :
    wilsonExpectation N L β (fun U => (h U - blockFoldedTransfer M k β ℓ₂ h U) ^ 2) =
      wilsonExpectation N L β (fun U => (h U - blockFoldedTransfer M k β ℓ₁ h U) ^ 2) +
        wilsonExpectation N L β
          (fun U => (blockFoldedTransfer M k β ℓ₁ h U -
            blockFoldedTransfer M k β ℓ₂ h U) ^ 2) ∧
      wilsonExpectation N L β (fun U => (h U - blockFoldedTransfer M k β ℓ₁ h U) ^ 2) ≤
        wilsonExpectation N L β (fun U => (h U - blockFoldedTransfer M k β ℓ₂ h U) ^ 2) := by
  let T₁ : GaugeConfig N L → ℝ := blockFoldedTransfer M k β ℓ₁ h
  let T₂ : GaugeConfig N L → ℝ := blockFoldedTransfer M k β ℓ₂ h
  have hkℓ₁ : k + ℓ₁ ≤ M := by omega
  set m₁ : ℕ := k + ℓ₁ - 1
  set m₂ : ℕ := k + ℓ₂ - 1
  have hm₁_lt : m₁ < M := by omega
  have hm₂_lt : m₂ < M := by omega
  have hh_supp₁ : ∀ U₁ U₂ : GaugeConfig N L,
      (∀ e : Link4D L, IsPastFoldedLink M m₁ e → U₁ e = U₂ e) → h U₁ = h U₂ :=
    fun _ _ heq => hh_past _ _ fun e he => heq e (IsPastFoldedLink.mono (by omega : k ≤ m₁) he)
  have hh_supp₂ : ∀ U₁ U₂ : GaugeConfig N L,
      (∀ e : Link4D L, IsPastFoldedLink M m₂ e → U₁ e = U₂ e) → h U₁ = h U₂ :=
    fun _ _ heq => hh_past _ _ fun e he => heq e (IsPastFoldedLink.mono (by omega : k ≤ m₂) he)
  have hcol₁ : T₁ = foldedTransfer M m₁ β h :=
    blockFoldedTransfer_eq_foldedTransfer_last heven hℓ₁ hkℓ₁ β hh hh_past
  have hcol₂ : T₂ = foldedTransfer M m₂ β h :=
    blockFoldedTransfer_eq_foldedTransfer_last heven (by omega : 1 ≤ ℓ₂) hkℓ₂ β hh hh_past
  have hpyth₁ :
      wilsonExpectation N L β (fun U => (h U - T₁ U) ^ 2) + wilsonVariance N L β T₁ =
        wilsonVariance N L β h := by
    rw [hcol₁]; exact wilsonVariance_foldedTransfer_pythagoras heven hm₁_lt β hh hh_supp₁
  have hpyth₂ :
      wilsonExpectation N L β (fun U => (h U - T₂ U) ^ 2) + wilsonVariance N L β T₂ =
        wilsonVariance N L β h := by
    rw [hcol₂]; exact wilsonVariance_foldedTransfer_pythagoras heven hm₂_lt β hh hh_supp₂
  have heq_inc :
      wilsonExpectation N L β (fun U => (h U - T₂ U) ^ 2) =
        wilsonExpectation N L β (fun U => (h U - T₁ U) ^ 2) +
          wilsonExpectation N L β (fun U => (T₁ U - T₂ U) ^ 2) := by
    by_cases heqℓ : ℓ₁ = ℓ₂
    · have hT12 : T₁ = T₂ := by dsimp only [T₁, T₂]; rw [heqℓ]
      have hzero : (fun U : GaugeConfig N L => (T₁ U - T₂ U) ^ 2) = fun _ => (0 : ℝ) := by
        funext U; rw [hT12]; ring
      rw [hzero, hT12, wilsonExpectation_const, add_zero]
    · set d : ℕ := ℓ₂ - ℓ₁
      have hd1 : 1 ≤ d := by omega
      have hsum : ℓ₁ + d = ℓ₂ := by omega
      have hT₂_step : T₂ = blockFoldedTransfer M (k + ℓ₁) β d T₁ := by
        dsimp only [T₁, T₂]
        rw [← hsum, blockFoldedTransfer_add_local]
      have hT₁_cont : Continuous T₁ := by
        rw [hcol₁]; exact continuous_foldedTransfer M m₁ β hh
      have hT₁_past : ∀ U₁ U₂ : GaugeConfig N L,
          (∀ e : Link4D L, IsPastFoldedLink M (k + ℓ₁) e → U₁ e = U₂ e) → T₁ U₁ = T₁ U₂ := by
        intro U₁ U₂ heq
        rw [hcol₁]
        have hm1_succ : m₁ + 1 = k + ℓ₁ := by omega
        refine foldedTransfer_congr_succ heven hm₁_lt β h fun e he => ?_
        rw [hm1_succ] at he; exact heq e he
      have hk1d : (k + ℓ₁) + d ≤ M := by omega
      have hcol₁₂ : blockFoldedTransfer M (k + ℓ₁) β d T₁ =
          foldedTransfer M ((k + ℓ₁) + d - 1) β T₁ :=
        blockFoldedTransfer_eq_foldedTransfer_last heven hd1 hk1d β hT₁_cont hT₁_past
      have hm12_lt : (k + ℓ₁) + d - 1 < M := by omega
      have hT₁_suppm : ∀ U₁ U₂ : GaugeConfig N L,
          (∀ e : Link4D L, IsPastFoldedLink M ((k + ℓ₁) + d - 1) e → U₁ e = U₂ e) →
            T₁ U₁ = T₁ U₂ :=
        fun _ _ heq => hT₁_past _ _ fun e he =>
          heq e (IsPastFoldedLink.mono (by omega : k + ℓ₁ ≤ (k + ℓ₁) + d - 1) he)
      have hpyth₁₂ :
          wilsonExpectation N L β (fun U => (T₁ U - T₂ U) ^ 2) + wilsonVariance N L β T₂ =
            wilsonVariance N L β T₁ := by
        rw [hT₂_step, hcol₁₂]
        exact wilsonVariance_foldedTransfer_pythagoras heven hm12_lt β hT₁_cont hT₁_suppm
      linarith [hpyth₁, hpyth₂, hpyth₁₂]
  have hinc_nn : 0 ≤ wilsonExpectation N L β (fun U => (T₁ U - T₂ U) ^ 2) := by
    unfold wilsonExpectation
    exact div_nonneg
      (integral_nonneg fun U => mul_nonneg (sq_nonneg _) (le_of_lt (boltzmannWeight_pos β U)))
      (le_of_lt (partitionFunction_pos N L β))
  exact ⟨heq_inc, by linarith⟩

/-- **Collar-Only Update Ceiling and Collective Multi-Link Slab-Residual Lower Bound as a Function
of Block Thickness `ℓ` (`k ≥ 0`, `1 ≤ ℓ`, `k + ℓ ≤ M`)**:
Directly quantifies why any update list `es` confined to `IsPastFoldedLink M k` (in particular, any
short or exhaustive update list on the inner spatial collar `IsFoldedBoundarySpatialLink M k` at
either `k = 0` or `1 ≤ k`) cannot improve with slab thickness `ℓ`, and isolates the exact
`ℓ`-dependent collective slab residual discarded by `es`:
1. **Exact Slab Decomposition**:
   `⟨(h - blockFoldedTransfer M k β ℓ h)²⟩_β = pastLinkGibbsFluctSum N L es β h +
    ⟨(pastLinkGibbsSweep es β h - blockFoldedTransfer M k β ℓ h)²⟩_β`;
2. **Thickness-Independent Single-Slice (`ℓ = 1`) Ceiling on `pastLinkGibbsFluctSum`**:
   `pastLinkGibbsFluctSum N L es β h ≤ ⟨(h - blockFoldedTransfer M k β 1 h)²⟩_β`;
3. **All-`β` Multiscale Increment Lower Bound on the Discarded Collective Residual**:
   `⟨(blockFoldedTransfer M k β 1 h - blockFoldedTransfer M k β ℓ h)²⟩_β ≤
    ⟨(pastLinkGibbsSweep es β h - blockFoldedTransfer M k β ℓ h)²⟩_β`
   (100% of the thickness-`ℓ` multiscale increment sits inside the collective slab residual); and
4. **Conditional-Variance Floor (`HasSpatialCollarConditionalVarianceFloor`) Residual Bound**:
   Whenever `h` is gauge-invariant and `HasSpatialCollarConditionalVarianceFloor N L M k ℓ β q`
   holds at thickness `ℓ`, the collective residual discarded by `es` carries at least
   `(1 - q²) Var_β(h) - pastLinkGibbsFluctSum N L es β h ≥
    (1 - q²) Var_β(h) - ⟨(h - blockFoldedTransfer M k β 1 h)²⟩_β`. -/
theorem collarOnly_pastLinkGibbsFluctSum_ceiling_and_collectiveSlabResidual_ge
    {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] {M k ℓ : ℕ}
    (heven : L 0 = 2 * M) (hℓ : 1 ≤ ℓ) (hkℓ : k + ℓ ≤ M)
    (es : List (Link4D L)) (hes_collar : ∀ e ∈ es, IsPastFoldedLink M k e)
    (β : ℝ) {h : GaugeConfig N L → ℝ} (hh : Continuous h)
    (hh_bd : ∀ U₁ U₂ : GaugeConfig N L,
      (∀ e : Link4D L, IsFoldedBoundarySpatialLink M k e → U₁ e = U₂ e) → h U₁ = h U₂) :
    wilsonExpectation N L β (fun U => (h U - blockFoldedTransfer M k β ℓ h U) ^ 2) =
        pastLinkGibbsFluctSum N L es β h +
          wilsonExpectation N L β
            (fun U => (pastLinkGibbsSweep es β h U - blockFoldedTransfer M k β ℓ h U) ^ 2) ∧
      pastLinkGibbsFluctSum N L es β h ≤
        wilsonExpectation N L β (fun U => (h U - blockFoldedTransfer M k β 1 h U) ^ 2) ∧
      wilsonExpectation N L β
          (fun U => (blockFoldedTransfer M k β 1 h U -
            blockFoldedTransfer M k β ℓ h U) ^ 2) ≤
        wilsonExpectation N L β
          (fun U => (pastLinkGibbsSweep es β h U - blockFoldedTransfer M k β ℓ h U) ^ 2) ∧
      (∀ q : ℝ,
        (∀ (γ : Site4D L → SUN N) (U : GaugeConfig N L), h (gaugeTransform γ U) = h U) →
        HasSpatialCollarConditionalVarianceFloor N L M k ℓ β q →
        (1 - q ^ 2) * wilsonVariance N L β h - pastLinkGibbsFluctSum N L es β h ≤
            wilsonExpectation N L β
              (fun U => (pastLinkGibbsSweep es β h U -
                blockFoldedTransfer M k β ℓ h U) ^ 2) ∧
          (1 - q ^ 2) * wilsonVariance N L β h -
              wilsonExpectation N L β
                (fun U => (h U - blockFoldedTransfer M k β 1 h U) ^ 2) ≤
            wilsonExpectation N L β
              (fun U => (pastLinkGibbsSweep es β h U -
                blockFoldedTransfer M k β ℓ h U) ^ 2)) := by
  have hh_past : ∀ U₁ U₂ : GaugeConfig N L,
      (∀ e : Link4D L, IsPastFoldedLink M k e → U₁ e = U₂ e) → h U₁ = h U₂ :=
    fun _ _ heq => hh_bd _ _ fun e he => heq e he.isPastFoldedLink
  set m : ℕ := k + ℓ - 1
  have hm_lt : m < M := by omega
  have hes_m : ∀ e ∈ es, IsPastFoldedLink M m e :=
    fun e he => IsPastFoldedLink.mono (by omega : k ≤ m) (hes_collar e he)
  have hh_suppm : ∀ U₁ U₂ : GaugeConfig N L,
      (∀ e : Link4D L, IsPastFoldedLink M m e → U₁ e = U₂ e) → h U₁ = h U₂ :=
    fun _ _ heq => hh_past _ _ fun e he => heq e (IsPastFoldedLink.mono (by omega : k ≤ m) he)
  have hcol_ℓ : blockFoldedTransfer M k β ℓ h = foldedTransfer M m β h :=
    blockFoldedTransfer_eq_foldedTransfer_last heven hℓ hkℓ β hh hh_past
  have hdecomp :
      wilsonExpectation N L β (fun U => (h U - blockFoldedTransfer M k β ℓ h U) ^ 2) =
        pastLinkGibbsFluctSum N L es β h +
          wilsonExpectation N L β
            (fun U => (pastLinkGibbsSweep es β h U - blockFoldedTransfer M k β ℓ h U) ^ 2) := by
    rw [hcol_ℓ, ← wilsonExpectation_foldedCondVariance_eq heven hm_lt β hh hh_suppm]
    exact wilsonExpectation_foldedCondVariance_eq_pastLinkGibbsFluctSum
      heven hm_lt es hes_m β hh hh_suppm
  have hk1 : k + 1 ≤ M := by omega
  have hes_1 : ∀ e ∈ es, IsPastFoldedLink M (k + 1 - 1) e := by
    simpa only [Nat.add_sub_cancel] using hes_collar
  have hceil1 :
      pastLinkGibbsFluctSum N L es β h ≤
        wilsonExpectation N L β (fun U => (h U - blockFoldedTransfer M k β 1 h U) ^ 2) :=
    pastLinkGibbsFluctSum_le_blockFoldedTransfer_fluct heven le_rfl hk1 es hes_1 β hh hh_past
  have hinc := (blockFoldedTransfer_fluct_eq_add_thickness_increment
    heven le_rfl hℓ hkℓ β hh hh_past).1
  refine ⟨hdecomp, hceil1, by linarith [hdecomp, hceil1, hinc], ?_⟩
  intro q hhg hfloor
  have hfl := hfloor h hh hhg hh_bd
  exact ⟨by linarith [hfl, hdecomp], by linarith [hfl, hdecomp, hceil1]⟩

/-- **Finite-Torus Quantitative Ceiling on Fixed-Thickness (`ℓ₀ ≥ 2`) and Even-Position (`2 * s`)
Single-Slice (`ℓ = 1`) / Collar-Only Variance-Ratio Floors Under a Single-Step Reference Ceiling**:
Substitutes doubled reference lag `2 * m` (`1 ≤ m`, `4 * m ≤ (M / ℓ₀) * ℓ₀`) and fixed slab
thickness `ℓ₀ ≥ 2` into `octahedralPlaquette_halfIntervalRatio_sq_le_of_centeredSlabCovariance`
together with `halfIntervalLogStepSum_two_mul_le_of_singleStep` and
`hasCenteredGaugeInvariantSlabCovarianceDecay_iff_spatialCollarVarianceFloor`:
1. Whenever `HasSpatialCollarConditionalVarianceFloor N L M (s * ℓ₀) ℓ₀ β q` (`0 < q ≤ 1`) holds
   across all block positions `s` with `(s + 1) * ℓ₀ ≤ M`, the variance-ratio floor `1 - q²` is
   bounded *above* by `((ℓ₀ : ℝ) * (2 * B_step + E_oct)) / (m : ℝ)`;
2. Specializing to `ℓ₀ = 2` via `blockFoldedTransfer_fluct_eq_add_thickness_increment` (`1 ≤ 2`)
   and `collarOnly_pastLinkGibbsFluctSum_ceiling_and_collectiveSlabResidual_ge`, any variance-ratio
   floor `1 - q²` holding uniformly across **all even collar positions `2 * s` (`2 * (s + 1) ≤ M`)**
   for either the full single-slice (`ℓ = 1`) conditional variance
   `HasSpatialCollarConditionalVarianceFloor N L M (2 * s) 1 β q` or arbitrary-length collar-only
   update lists `es ⊆ IsPastFoldedLink M (2 * s)` satisfies
   `1 - q² ≤ (2 * (2 * B_step + E_oct₂)) / (m : ℝ)`. -/
theorem fixedThickness_and_evenPosition_collarOnly_varianceRatio_le_of_singleStep
    {N : ℕ} (hN : 2 ≤ N) {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] {M ℓ₀ m : ℕ}
    (heven : L 0 = 2 * M) (hM2 : 2 ≤ M) (hLs : ∀ i : Fin 3, 3 ≤ L i.succ)
    (hℓ₀ : 2 ≤ ℓ₀) (hm1 : 1 ≤ m) (h4m : 4 * m ≤ (M / ℓ₀) * ℓ₀)
    {β q B_step : ℝ} (hβ : 0 < β) (hq_pos : 0 < q) (hq_le1 : q ≤ 1)
    (x : Site4D L)
    (hstep : (m : ℝ) *
      Real.log
        (sliceConnectedCorrelator N L β (zeroSliceOctahedralScalarPlaquette x) m /
          sliceConnectedCorrelator N L β (zeroSliceOctahedralScalarPlaquette x) (m + 1)) ≤
      B_step) :
    let K_oct : ℝ := (144 * Real.exp (156 * β) * (2 + 768 * (N : ℝ) ^ 6 / β ^ 4)) /
      haarTraceVariance N
    let E_oct : ℝ := (((2 * m : ℕ) : ℝ) ^ 2 * Real.log K_oct) /
      (((M / ℓ₀) * ℓ₀ - 2 * m : ℕ) : ℝ)
    ((∀ s : ℕ, (s + 1) * ℓ₀ ≤ M →
        HasSpatialCollarConditionalVarianceFloor N L M (s * ℓ₀) ℓ₀ β q) →
      -Real.log q ≤ ((ℓ₀ : ℝ) * (2 * B_step + E_oct)) / (2 * (m : ℝ)) ∧
        1 - q ^ 2 ≤ ((ℓ₀ : ℝ) * (2 * B_step + E_oct)) / (m : ℝ)) ∧
    (ℓ₀ = 2 →
      ((∀ s : ℕ, 2 * (s + 1) ≤ M →
          HasSpatialCollarConditionalVarianceFloor N L M (2 * s) 1 β q) ∨
        (∀ s : ℕ, 2 * (s + 1) ≤ M →
          ∀ (h : GaugeConfig N L → ℝ), Continuous h →
            (∀ (γ : Site4D L → SUN N) (U : GaugeConfig N L), h (gaugeTransform γ U) = h U) →
            (∀ U₁ U₂ : GaugeConfig N L,
              (∀ e : Link4D L, IsFoldedBoundarySpatialLink M (2 * s) e → U₁ e = U₂ e) →
              h U₁ = h U₂) →
            ∃ es : List (Link4D L),
              (∀ e ∈ es, IsPastFoldedLink M (2 * s) e) ∧
              (1 - q ^ 2) * wilsonVariance N L β h ≤ pastLinkGibbsFluctSum N L es β h)) →
      1 - q ^ 2 ≤ (2 * (2 * B_step + E_oct)) / (m : ℝ)) := by
  intro K_oct E_oct
  have hmain :
      (∀ s : ℕ, (s + 1) * ℓ₀ ≤ M →
        HasSpatialCollarConditionalVarianceFloor N L M (s * ℓ₀) ℓ₀ β q) →
      -Real.log q ≤ ((ℓ₀ : ℝ) * (2 * B_step + E_oct)) / (2 * (m : ℝ)) ∧
        1 - q ^ 2 ≤ ((ℓ₀ : ℝ) * (2 * B_step + E_oct)) / (m : ℝ) := by
    intro hcollar
    have hslab : HasCenteredGaugeInvariantSlabCovarianceDecay N L M ℓ₀ β q :=
      (hasCenteredGaugeInvariantSlabCovarianceDecay_iff_spatialCollarVarianceFloor
        heven hℓ₀ β q).mpr hcollar
    have hKM : (M / ℓ₀) * ℓ₀ ≤ M := Nat.div_mul_le_self M ℓ₀
    let C := sliceConnectedCorrelator N L β (zeroSliceOctahedralScalarPlaquette x)
    have hall_pos : ∀ τ : ℕ, 0 < C τ :=
      (zeroSliceOctahedralScalarPlaquette_correlator_pos_and_ratio_ge
        hN heven hM2 hLs hβ x).1
    have hlc : ∀ τ : ℕ, m + 1 ≤ τ → τ ≤ 2 * m → (C τ) ^ 2 ≤ C (τ - 1) * C (τ + 1) :=
      fun τ hlo hhi => sliceConnectedCorrelator_unit_logConvex
        heven hM2 (le_of_lt hβ)
        (isZeroSliceSpatialObservable_zeroSliceOctahedralScalarPlaquette x)
        (zeroSliceOctahedralScalarPlaquette_gaugeTransform x)
        (continuous_zeroSliceOctahedralScalarPlaquette x) (by omega) (by omega)
    have hlog2 : halfIntervalLogStepSum C (2 * m) ≤ B_step :=
      halfIntervalLogStepSum_two_mul_le_of_singleStep C hm1
        (fun τ _ _ => hall_pos τ) hlc hstep
    have hhalf2 : Real.exp (-B_step) * C ((2 * m) / 2) ≤ C (2 * m) :=
      (halfIntervalLogStepSum_le_iff_exp_neg_mul_le C (2 * m)
        (fun d _ => hall_pos ((2 * m) / 2 + d)) B_step).mp hlog2
    have hgate := (octahedralPlaquette_halfIntervalRatio_sq_le_of_centeredSlabCovariance
      hN heven hM2 hLs hℓ₀ (by omega : 2 ≤ 2 * m)
      (by omega : 2 * (2 * m) ≤ (M / ℓ₀) * ℓ₀)
      hβ hq_pos hq_le1 (Real.exp_pos (-B_step)) hslab x hhalf2).2
    have hsq_exp : (Real.exp (-B_step)) ^ 2 = Real.exp (-2 * B_step) := by
      rw [← Real.exp_nat_mul]
      congr 1; push_cast; ring
    rw [hsq_exp] at hgate
    have hexp_ineq :
        -2 * B_step ≤ -((-Real.log q) / (ℓ₀ : ℝ)) * ((2 * m : ℕ) : ℝ) + E_oct :=
      Real.exp_le_exp.mp hgate
    have hℓ_pos : (0 : ℝ) < (ℓ₀ : ℝ) := Nat.cast_pos.mpr (by omega)
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm1
    have h2m_cast : ((2 * m : ℕ) : ℝ) = 2 * (m : ℝ) := by push_cast; ring
    rw [h2m_cast] at hexp_ineq
    have hlogq_le : -Real.log q ≤ ((ℓ₀ : ℝ) * (2 * B_step + E_oct)) / (2 * (m : ℝ)) := by
      rw [le_div_iff₀ (by positivity : (0 : ℝ) < 2 * (m : ℝ))]
      have hmulℓ := mul_le_mul_of_nonneg_left
        (by linarith : ((-Real.log q) / (ℓ₀ : ℝ)) * (2 * (m : ℝ)) ≤ 2 * B_step + E_oct)
        (le_of_lt hℓ_pos)
      have hcancel : (ℓ₀ : ℝ) * (((-Real.log q) / (ℓ₀ : ℝ)) * (2 * (m : ℝ))) =
          (-Real.log q) * (2 * (m : ℝ)) := by
        have hℓ_ne : (ℓ₀ : ℝ) ≠ 0 := ne_of_gt hℓ_pos
        field_simp [hℓ_ne]
      linarith
    have h1_sub_q2 : 1 - q ^ 2 ≤ -2 * Real.log q := by
      have hq2_pos : 0 < q ^ 2 := pow_pos hq_pos 2
      have hexp_q2 : Real.exp (2 * Real.log q) = q ^ 2 := by
        have hlog2q : 2 * Real.log q = Real.log (q ^ 2) := by
          rw [Real.log_pow]; push_cast; rfl
        rw [hlog2q, Real.exp_log hq2_pos]
      have h1 := Real.add_one_le_exp (2 * Real.log q)
      rw [hexp_q2] at h1
      linarith
    have h1_le : 1 - q ^ 2 ≤ ((ℓ₀ : ℝ) * (2 * B_step + E_oct)) / (m : ℝ) := by
      calc
        1 - q ^ 2 ≤ -2 * Real.log q := h1_sub_q2
        _ = 2 * (-Real.log q) := by ring
        _ ≤ 2 * (((ℓ₀ : ℝ) * (2 * B_step + E_oct)) / (2 * (m : ℝ))) :=
              mul_le_mul_of_nonneg_left hlogq_le (by norm_num)
        _ = ((ℓ₀ : ℝ) * (2 * B_step + E_oct)) / (m : ℝ) := by
              have hm_ne : (m : ℝ) ≠ 0 := ne_of_gt hm_pos
              field_simp [hm_ne]
    exact ⟨hlogq_le, h1_le⟩
  refine ⟨hmain, fun hℓ2 hhyp => ?_⟩
  have hcol2 : ∀ s : ℕ, (s + 1) * ℓ₀ ≤ M →
      HasSpatialCollarConditionalVarianceFloor N L M (s * ℓ₀) ℓ₀ β q := by
    intro s hsM
    subst hℓ2
    have hs2 : 2 * (s + 1) ≤ M := by omega
    have hmul_comm : s * 2 = 2 * s := Nat.mul_comm s 2
    rw [hmul_comm]
    have hunit : HasSpatialCollarConditionalVarianceFloor N L M (2 * s) 1 β q := by
      rcases hhyp with hfl1 | hdir1
      · exact hfl1 s hs2
      · refine hasSpatialCollarConditionalVarianceFloor_of_pastLinkGibbsFluctSum_ratio
          heven le_rfl (by omega : 2 * s + 1 ≤ M) β q ?_
        intro h hh hhg hh_bd
        rcases hdir1 s hs2 h hh hhg hh_bd with ⟨es, hes, hge⟩
        refine ⟨es, ?_, hge⟩
        simpa only [Nat.add_sub_cancel] using hes
    intro h hh hhg hh_bd
    have hh_past : ∀ U₁ U₂ : GaugeConfig N L,
        (∀ e : Link4D L, IsPastFoldedLink M (2 * s) e → U₁ e = U₂ e) → h U₁ = h U₂ :=
      fun _ _ heq => hh_bd _ _ fun e he => heq e he.isPastFoldedLink
    exact le_trans (hunit h hh hhg hh_bd)
      (blockFoldedTransfer_fluct_eq_add_thickness_increment
        heven le_rfl (by decide : 1 ≤ 2) (by omega : 2 * s + 2 ≤ M) β hh hh_past).2
  have hres := (hmain hcol2).2
  rwa [hℓ2, Nat.cast_ofNat] at hres

/-- **Weak-Coupling (`β → ∞`) Continuum No-Go & Sharp `O(a(β_k))` Rate Ceiling for Fixed-Thickness
(`ℓ₀ ≥ 2`), Single-Slice (`ℓ = 1`), and Collar-Only Variance-Ratio Floors Under `hsingle_step`**:
Along any continuum scaling sequence `(Lseq k, Mseq k, βseq k, mseq k)` (`Lseq k 0 = 2 * Mseq k`,
`∀ k i, 3 ≤ Lseq k i.succ`, `βseq k → ∞`, `mseq k * a(βseq k) → δ > 0`,
`((mseq k)² * βseq k) / Mseq k → 0`) satisfying the single-step reference-time ceiling
`(mseq k : ℝ) * log(C_k(mseq k) / C_k(mseq k + 1)) ≤ B_step`:
1. Any fixed-lattice-thickness (`ℓ₀ ≥ 2`) collar variance-ratio sequence `1 - (qseq k)²` holding
   across `(s + 1) * ℓ₀ ≤ Mseq k` must decay at explicit `O(a(βseq k))` rate:
   `∀ ε > 0, ∀ᶠ k in atTop, 1 - (qseq k)² ≤ ((2 * ℓ₀ * B_step) / δ + ε) * a(βseq k)`,
   forcing `1 - (qseq k)² → 0`, `qseq k → 1`, and **ruling out any constant `q₀ ∈ (0, 1)`**;
2. Specializing to `ℓ₀ = 2`, any variance-ratio sequence `1 - (qseq k)²` holding uniformly across
   **all even positions `2 * s` (`2 * (s + 1) ≤ Mseq k`)** for either the full single-slice (`ℓ = 1`)
   conditional variance `HasSpatialCollarConditionalVarianceFloor N (Lseq k) (Mseq k) (2 * s) 1`
   or arbitrary-length collar-only update lists `es ⊆ IsPastFoldedLink (Mseq k) (2 * s)` satisfies
   `∀ ε > 0, ∀ᶠ k in atTop, 1 - (qseq k)² ≤ ((4 * B_step) / δ + ε) * a(βseq k)` and
   `1 - (qseq k)² → 0`—proving machine-checked that collar-only updates (of *any* length) and
   thickness-1 conditional variance cannot supply a `β`-uniform `q₀ < 1` across even collar positions
   in the weak-coupling continuum regime. -/
theorem continuum_no_uniform_fixedThickness_or_evenPosition_collarOnly_floor_of_singleStep
    {N : ℕ} (hN : 2 ≤ N) {Λ_L δ B_step : ℝ}
    (hΛ : 0 < Λ_L) (hδ : 0 < δ)
    (Lseq : ℕ → Fin 4 → ℕ) [∀ k μ, NeZero (Lseq k μ)]
    (Mseq : ℕ → ℕ) (heven : ∀ k, Lseq k 0 = 2 * Mseq k)
    (hLs : ∀ k (i : Fin 3), 3 ≤ Lseq k i.succ)
    (βseq : ℕ → ℝ) (hβ_top : Tendsto βseq atTop atTop)
    (xseq : ∀ k, Site4D (Lseq k))
    (mseq : ℕ → ℕ)
    (hmesh : Tendsto (fun k => (mseq k : ℝ) * twoLoopLatticeSpacing N Λ_L (βseq k))
      atTop (nhds δ))
    (htemp_sched : Tendsto
      (fun k => ((mseq k : ℝ) ^ 2 * βseq k) / (Mseq k : ℝ))
      atTop (nhds 0))
    (hsingle_step : ∀ᶠ k in atTop,
      (mseq k : ℝ) *
        Real.log
          (sliceConnectedCorrelator N (Lseq k) (βseq k)
              (zeroSliceOctahedralScalarPlaquette (xseq k)) (mseq k) /
            sliceConnectedCorrelator N (Lseq k) (βseq k)
              (zeroSliceOctahedralScalarPlaquette (xseq k)) (mseq k + 1)) ≤
      B_step) :
    (∀ {ℓ₀ : ℕ}, 2 ≤ ℓ₀ →
      (∀ (qseq : ℕ → ℝ),
        (∀ᶠ k in atTop, 0 < qseq k ∧ qseq k ≤ 1) →
        (∀ᶠ k in atTop, ∀ s : ℕ, (s + 1) * ℓ₀ ≤ Mseq k →
          HasSpatialCollarConditionalVarianceFloor N (Lseq k) (Mseq k)
            (s * ℓ₀) ℓ₀ (βseq k) (qseq k)) →
        (∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop,
          1 - (qseq k) ^ 2 ≤
            (((2 * (ℓ₀ : ℝ) * B_step) / δ + ε) *
              twoLoopLatticeSpacing N Λ_L (βseq k))) ∧
          Tendsto (fun k => 1 - (qseq k) ^ 2) atTop (nhds 0)) ∧
      (∀ q₀ : ℝ, 0 < q₀ → q₀ < 1 →
        ¬(∀ᶠ k in atTop, ∀ s : ℕ, (s + 1) * ℓ₀ ≤ Mseq k →
          HasSpatialCollarConditionalVarianceFloor N (Lseq k) (Mseq k)
            (s * ℓ₀) ℓ₀ (βseq k) q₀))) ∧
    (∀ (qseq : ℕ → ℝ),
      (∀ᶠ k in atTop, 0 < qseq k ∧ qseq k ≤ 1) →
      (∀ᶠ k in atTop,
        (∀ s : ℕ, 2 * (s + 1) ≤ Mseq k →
          HasSpatialCollarConditionalVarianceFloor N (Lseq k) (Mseq k)
            (2 * s) 1 (βseq k) (qseq k)) ∨
        (∀ s : ℕ, 2 * (s + 1) ≤ Mseq k →
          ∀ (h : GaugeConfig N (Lseq k) → ℝ), Continuous h →
            (∀ (γ : Site4D (Lseq k) → SUN N) (U : GaugeConfig N (Lseq k)),
              h (gaugeTransform γ U) = h U) →
            (∀ U₁ U₂ : GaugeConfig N (Lseq k),
              (∀ e : Link4D (Lseq k), IsFoldedBoundarySpatialLink (Mseq k) (2 * s) e →
                U₁ e = U₂ e) → h U₁ = h U₂) →
            ∃ es : List (Link4D (Lseq k)),
              (∀ e ∈ es, IsPastFoldedLink (Mseq k) (2 * s) e) ∧
              (1 - (qseq k) ^ 2) * wilsonVariance N (Lseq k) (βseq k) h ≤
                pastLinkGibbsFluctSum N (Lseq k) es (βseq k) h)) →
      (∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop,
        1 - (qseq k) ^ 2 ≤
          (((4 * B_step) / δ + ε) *
            twoLoopLatticeSpacing N Λ_L (βseq k))) ∧
        Tendsto (fun k => 1 - (qseq k) ^ 2) atTop (nhds 0)) := by
  have hN1 : 1 ≤ N := by omega
  let aseq : ℕ → ℝ := fun k => twoLoopLatticeSpacing N Λ_L (βseq k)
  have ha0 : Tendsto aseq atTop (nhds 0) :=
    (tendsto_twoLoopLatticeSpacing_zero hN1 hΛ).comp hβ_top
  have ha_pos_ev : ∀ᶠ k in atTop, 0 < aseq k := by
    filter_upwards [hβ_top.eventually_gt_atTop 0] with k hβk
    exact twoLoopLatticeSpacing_pos hN1 hΛ hβk
  have hM_pos : ∀ k, 1 ≤ Mseq k := by
    intro k
    have hne : Lseq k 0 ≠ 0 := NeZero.ne (Lseq k 0)
    rw [heven k] at hne
    omega
  have hm1_ev : ∀ᶠ k in atTop, 1 ≤ mseq k := by
    filter_upwards [hmesh.eventually (lt_mem_nhds (half_lt_self hδ)),
      ha0.eventually (gt_mem_nhds (half_pos hδ)), ha_pos_ev] with k hkm hka hkap
    by_contra hlt
    have hm0 : mseq k = 0 := by omega
    rw [hm0, Nat.cast_zero, zero_mul] at hkm
    linarith
  have hM_top : Tendsto (fun k => (Mseq k : ℝ)) atTop atTop := by
    rw [Filter.tendsto_atTop]
    intro B
    let B' : ℝ := max B 1
    have hB'_pos : 0 < B' := by positivity
    filter_upwards [hm1_ev, hβ_top.eventually_ge_atTop 1,
      htemp_sched.eventually (gt_mem_nhds (div_pos zero_lt_one (by linarith : (0 : ℝ) < B' + 1)))]
      with k hm1k hβ1 htk
    have hMp : (0 : ℝ) < (Mseq k : ℝ) := Nat.cast_pos.mpr (hM_pos k)
    have hm_ge1 : (1 : ℝ) ≤ (mseq k : ℝ) := Nat.one_le_cast.mpr hm1k
    have hnum_ge1 : (1 : ℝ) ≤ (mseq k : ℝ) ^ 2 * βseq k := by nlinarith
    have hmul1 : ((mseq k : ℝ) ^ 2 * βseq k) < (1 / (B' + 1)) * (Mseq k : ℝ) :=
      (div_lt_iff₀ hMp).mp htk
    have hmul2 : (B' + 1) * 1 < (Mseq k : ℝ) := by
      have h := mul_lt_mul_of_pos_left (lt_of_le_of_lt hnum_ge1 hmul1) (by linarith : (0 : ℝ) < B' + 1)
      have hne : B' + 1 ≠ 0 := by linarith
      have hrw : (B' + 1) * ((1 / (B' + 1)) * (Mseq k : ℝ)) = (Mseq k : ℝ) := by
        field_simp [hne]
      rwa [hrw] at h
    have hleB : B ≤ B' := le_max_left B 1
    linarith
  have hm_div_M : Tendsto (fun k => (mseq k : ℝ) / (Mseq k : ℝ)) atTop (nhds 0) := by
    refine squeeze_zero_norm' ?_ htemp_sched
    filter_upwards [hm1_ev, hβ_top.eventually_ge_atTop 1] with k hm1k hβ1
    have hMp : (0 : ℝ) ≤ (Mseq k : ℝ) := Nat.cast_nonneg (Mseq k)
    have hm_ge1 : (1 : ℝ) ≤ (mseq k : ℝ) := Nat.one_le_cast.mpr hm1k
    rw [Real.norm_of_nonneg (div_nonneg (by linarith) hMp)]
    refine div_le_div_of_nonneg_right ?_ hMp
    nlinarith
  have hcore : ∀ {ℓ₀ : ℕ}, 2 ≤ ℓ₀ →
      ∀ (qseq : ℕ → ℝ),
      (∀ᶠ k in atTop, 0 < qseq k ∧ qseq k ≤ 1) →
      (∀ᶠ k in atTop,
        ((∀ s : ℕ, (s + 1) * ℓ₀ ≤ Mseq k →
          HasSpatialCollarConditionalVarianceFloor N (Lseq k) (Mseq k)
            (s * ℓ₀) ℓ₀ (βseq k) (qseq k)) ∨
        (ℓ₀ = 2 ∧
          ((∀ s : ℕ, 2 * (s + 1) ≤ Mseq k →
            HasSpatialCollarConditionalVarianceFloor N (Lseq k) (Mseq k)
              (2 * s) 1 (βseq k) (qseq k)) ∨
          (∀ s : ℕ, 2 * (s + 1) ≤ Mseq k →
            ∀ (h : GaugeConfig N (Lseq k) → ℝ), Continuous h →
              (∀ (γ : Site4D (Lseq k) → SUN N) (U : GaugeConfig N (Lseq k)),
                h (gaugeTransform γ U) = h U) →
              (∀ U₁ U₂ : GaugeConfig N (Lseq k),
                (∀ e : Link4D (Lseq k), IsFoldedBoundarySpatialLink (Mseq k) (2 * s) e →
                  U₁ e = U₂ e) → h U₁ = h U₂) →
              ∃ es : List (Link4D (Lseq k)),
                (∀ e ∈ es, IsPastFoldedLink (Mseq k) (2 * s) e) ∧
                (1 - (qseq k) ^ 2) * wilsonVariance N (Lseq k) (βseq k) h ≤
                  pastLinkGibbsFluctSum N (Lseq k) es (βseq k) h))))) →
      (∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop,
        1 - (qseq k) ^ 2 ≤
          (((2 * (ℓ₀ : ℝ) * B_step) / δ + ε) * aseq k)) ∧
        Tendsto (fun k => 1 - (qseq k) ^ 2) atTop (nhds 0) := by
    intro ℓ₀ hℓ₀ qseq hq_ev hfl_ev
    set C_const : ℝ := (144 * (2 + 768 * (N : ℝ) ^ 6)) / haarTraceVariance N
    have hC_pos : 0 < C_const :=
      div_pos (by positivity) (haarTraceVariance_pos hN)
    let K_k : ℕ → ℝ := fun k =>
      (144 * Real.exp (156 * βseq k) * (2 + 768 * (N : ℝ) ^ 6 / (βseq k) ^ 4)) /
        haarTraceVariance N
    let E_k : ℕ → ℝ := fun k =>
      (((2 * mseq k : ℕ) : ℝ) ^ 2 * Real.log (K_k k)) /
        ((((Mseq k / ℓ₀) * ℓ₀ - 2 * mseq k : ℕ) : ℝ))
    have hgeom_ev : ∀ᶠ k in atTop,
        2 ≤ Mseq k ∧ 4 * mseq k ≤ (Mseq k / ℓ₀) * ℓ₀ ∧
          (Mseq k : ℝ) / 2 ≤ (((Mseq k / ℓ₀) * ℓ₀ - 2 * mseq k : ℕ) : ℝ) := by
      filter_upwards [hM_top.eventually_ge_atTop (4 * (ℓ₀ : ℝ) + 4),
        hm_div_M.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 16))] with k hMk hratk
      have hMp : (0 : ℝ) < (Mseq k : ℝ) := Nat.cast_pos.mpr (hM_pos k)
      have hm_lt : (mseq k : ℝ) < (Mseq k : ℝ) / 16 := by
        have h1 := (div_lt_iff₀ hMp).mp hratk
        linarith
      have hmod_lt : Mseq k % ℓ₀ < ℓ₀ := Nat.mod_lt (Mseq k) (by omega)
      have hdiv_eq : (Mseq k / ℓ₀) * ℓ₀ + Mseq k % ℓ₀ = Mseq k := Nat.div_add_mod' (Mseq k) ℓ₀
      have hdiv_ge : (Mseq k : ℝ) - (ℓ₀ : ℝ) ≤ (((Mseq k / ℓ₀) * ℓ₀ : ℕ) : ℝ) := by
        have hnat : Mseq k ≤ (Mseq k / ℓ₀) * ℓ₀ + ℓ₀ := by omega
        have hcast : (Mseq k : ℝ) ≤ (((Mseq k / ℓ₀) * ℓ₀ : ℕ) : ℝ) + (ℓ₀ : ℝ) := by
          exact_mod_cast hnat
        linarith
      have h4m_real : ((4 * mseq k : ℕ) : ℝ) ≤ (((Mseq k / ℓ₀) * ℓ₀ : ℕ) : ℝ) := by
        have h4c : ((4 * mseq k : ℕ) : ℝ) = 4 * (mseq k : ℝ) := by push_cast; ring
        linarith
      have h4m_nat : 4 * mseq k ≤ (Mseq k / ℓ₀) * ℓ₀ := by exact_mod_cast h4m_real
      have h2m_le : 2 * mseq k ≤ (Mseq k / ℓ₀) * ℓ₀ := by omega
      have hsub_cast : ((((Mseq k / ℓ₀) * ℓ₀ - 2 * mseq k : ℕ) : ℝ)) =
          (((Mseq k / ℓ₀) * ℓ₀ : ℕ) : ℝ) - 2 * (mseq k : ℝ) := by
        rw [Nat.cast_sub h2m_le]; push_cast; ring
      have hM2 : 2 ≤ Mseq k := by
        have hℓ2 : (2 : ℝ) ≤ (ℓ₀ : ℝ) := by exact_mod_cast hℓ₀
        have hMc : (2 : ℝ) ≤ (Mseq k : ℝ) := by linarith
        exact_mod_cast hMc
      refine ⟨hM2, h4m_nat, ?_⟩
      rw [hsub_cast]
      have hℓ_nn : (0 : ℝ) ≤ (ℓ₀ : ℝ) := Nat.cast_nonneg ℓ₀
      linarith
    have hE0 : Tendsto E_k atTop (nhds 0) := by
      let c_big : ℝ := 8 * (|Real.log C_const| + 156)
      have hmul0 : Tendsto (fun k => c_big * (((mseq k : ℝ) ^ 2 * βseq k) / (Mseq k : ℝ)))
          atTop (nhds 0) := by
        simpa only [mul_zero] using htemp_sched.const_mul c_big
      refine squeeze_zero_norm' ?_ hmul0
      filter_upwards [hgeom_ev, hβ_top.eventually_ge_atTop 1] with k ⟨_, _, hden_ge⟩ hβ1
      have hMp : (0 : ℝ) < (Mseq k : ℝ) := Nat.cast_pos.mpr (hM_pos k)
      have hden_pos : (0 : ℝ) < ((((Mseq k / ℓ₀) * ℓ₀ - 2 * mseq k : ℕ) : ℝ)) := by linarith
      have hβ4_ge1 : (1 : ℝ) ≤ (βseq k) ^ 4 := one_le_pow₀ hβ1
      have h768_le : 768 * (N : ℝ) ^ 6 / (βseq k) ^ 4 ≤ 768 * (N : ℝ) ^ 6 :=
        div_le_self (by positivity) hβ4_ge1
      have hv_pos : 0 < haarTraceVariance N := haarTraceVariance_pos hN
      have hKk_ge1 : 1 ≤ K_k k := by
        dsimp only [K_k]
        rw [one_le_div hv_pos]
        have hv_le144 : haarTraceVariance N ≤ 144 := by
          have h0 := zeroSliceOctahedralScalarPlaquette_correlator_zero_ge_volumeUniform
            hN (by have := hM_pos k; rw [heven k]; omega : 2 ≤ Lseq k 0)
            (hLs k) (le_refl (0 : ℝ)) (xseq k)
          have htr := le_trans h0.1 h0.2
          have hex0 : Real.exp (-12 * (0 : ℝ)) = 1 := by norm_num
          rw [hex0] at htr
          linarith
        have hex1 : (1 : ℝ) ≤ Real.exp (156 * βseq k) := Real.one_le_exp (by linarith)
        have h2 : (2 : ℝ) ≤ 2 + 768 * (N : ℝ) ^ 6 / (βseq k) ^ 4 :=
          le_add_of_nonneg_right (by positivity)
        nlinarith
      have hKk_le : K_k k ≤ C_const * Real.exp (156 * βseq k) := by
        dsimp only [K_k, C_const]
        have hrw : (144 * (2 + 768 * (N : ℝ) ^ 6)) / haarTraceVariance N *
            Real.exp (156 * βseq k) =
            (144 * Real.exp (156 * βseq k) * (2 + 768 * (N : ℝ) ^ 6)) /
              haarTraceVariance N := by ring
        rw [hrw]
        refine div_le_div_of_nonneg_right ?_ (le_of_lt hv_pos)
        have hfac_nn : 0 ≤ 144 * Real.exp (156 * βseq k) := by positivity
        nlinarith
      have hlogK_nn : 0 ≤ Real.log (K_k k) := Real.log_nonneg hKk_ge1
      have hlogK_le : Real.log (K_k k) ≤ (|Real.log C_const| + 156) * βseq k := by
        calc
          Real.log (K_k k) ≤ Real.log (C_const * Real.exp (156 * βseq k)) :=
            Real.log_le_log (by linarith) hKk_le
          _ = Real.log C_const + 156 * βseq k := by
            rw [Real.log_mul (ne_of_gt hC_pos) (ne_of_gt (Real.exp_pos _)), Real.log_exp]
          _ ≤ |Real.log C_const| + 156 * βseq k := by linarith [le_abs_self (Real.log C_const)]
          _ ≤ (|Real.log C_const| + 156) * βseq k := by
            nlinarith [abs_nonneg (Real.log C_const)]
      have hEk_nn : 0 ≤ E_k k := by
        dsimp only [E_k]
        exact div_nonneg (mul_nonneg (sq_nonneg _) hlogK_nn) (le_of_lt hden_pos)
      rw [Real.norm_of_nonneg hEk_nn]
      have hnum_le : (((2 * mseq k : ℕ) : ℝ) ^ 2 * Real.log (K_k k)) ≤
          4 * (mseq k : ℝ) ^ 2 * ((|Real.log C_const| + 156) * βseq k) := by
        have h2c : (((2 * mseq k : ℕ) : ℝ) ^ 2) = 4 * (mseq k : ℝ) ^ 2 := by push_cast; ring
        rw [h2c]
        exact mul_le_mul_of_nonneg_left hlogK_le (by positivity)
      calc
        E_k k ≤ (4 * (mseq k : ℝ) ^ 2 * ((|Real.log C_const| + 156) * βseq k)) /
            ((((Mseq k / ℓ₀) * ℓ₀ - 2 * mseq k : ℕ) : ℝ)) :=
          div_le_div_of_nonneg_right hnum_le (le_of_lt hden_pos)
        _ ≤ (4 * (mseq k : ℝ) ^ 2 * ((|Real.log C_const| + 156) * βseq k)) /
            ((Mseq k : ℝ) / 2) :=
          div_le_div_of_nonneg_left
            (by nlinarith [abs_nonneg (Real.log C_const), sq_nonneg (mseq k : ℝ)])
            (half_pos hMp) hden_ge
        _ = c_big * (((mseq k : ℝ) ^ 2 * βseq k) / (Mseq k : ℝ)) := by
          dsimp only [c_big]
          have hM_ne : (Mseq k : ℝ) ≠ 0 := ne_of_gt hMp
          field_simp [hM_ne]; ring
    have hfin_ev : ∀ᶠ k in atTop,
        0 ≤ 1 - (qseq k) ^ 2 ∧
          1 - (qseq k) ^ 2 ≤ (((ℓ₀ : ℝ) * (2 * B_step + E_k k)) / (mseq k : ℝ)) := by
      filter_upwards [hq_ev, hfl_ev, hgeom_ev, hm1_ev, hβ_top.eventually_gt_atTop 0, hsingle_step]
        with k ⟨hqp, hqle1⟩ hflk ⟨hM2k, h4mk, _⟩ hm1k hβk hstk
      have h1nn : 0 ≤ 1 - (qseq k) ^ 2 := by nlinarith
      have hthm := fixedThickness_and_evenPosition_collarOnly_varianceRatio_le_of_singleStep
        hN (heven k) hM2k (hLs k) hℓ₀ hm1k h4mk hβk hqp hqle1 (xseq k) hstk
      refine ⟨h1nn, ?_⟩
      rcases hflk with hcolk | ⟨hℓ2, hcol1k⟩
      · exact (hthm.1 hcolk).2
      · have h2 := hthm.2 hℓ2 hcol1k
        rwa [hℓ2, Nat.cast_ofNat]
    have hratio_lim :
        Tendsto (fun k => ((ℓ₀ : ℝ) * (2 * B_step + E_k k)) / ((mseq k : ℝ) * aseq k))
          atTop (nhds ((2 * (ℓ₀ : ℝ) * B_step) / δ)) := by
      have hnum_lim : Tendsto (fun k => (ℓ₀ : ℝ) * (2 * B_step + E_k k))
          atTop (nhds (2 * (ℓ₀ : ℝ) * B_step)) := by
        have h1 : Tendsto (fun k => 2 * B_step + E_k k) atTop (nhds (2 * B_step + 0)) :=
          tendsto_const_nhds.add hE0
        have h2 := h1.const_mul (ℓ₀ : ℝ)
        have hrw0 : (ℓ₀ : ℝ) * (2 * B_step + 0) = 2 * (ℓ₀ : ℝ) * B_step := by ring
        rwa [hrw0] at h2
      exact hnum_lim.div hmesh (ne_of_gt hδ)
    refine ⟨?_, ?_⟩
    · intro ε hε
      filter_upwards [hfin_ev, hm1_ev, ha_pos_ev,
        hratio_lim.eventually (gt_mem_nhds (by linarith :
          (2 * (ℓ₀ : ℝ) * B_step) / δ < (2 * (ℓ₀ : ℝ) * B_step) / δ + ε))]
        with k ⟨_, hle_k⟩ hm1k hkap hrat_lt
      have hm_pos : (0 : ℝ) < (mseq k : ℝ) := Nat.cast_pos.mpr hm1k
      have hm_ne : (mseq k : ℝ) ≠ 0 := ne_of_gt hm_pos
      have ha_ne : aseq k ≠ 0 := ne_of_gt hkap
      have hrw : ((ℓ₀ : ℝ) * (2 * B_step + E_k k)) / (mseq k : ℝ) =
          (((ℓ₀ : ℝ) * (2 * B_step + E_k k)) / ((mseq k : ℝ) * aseq k)) * aseq k := by
        field_simp [hm_ne, ha_ne]
      calc
        1 - (qseq k) ^ 2 ≤ ((ℓ₀ : ℝ) * (2 * B_step + E_k k)) / (mseq k : ℝ) := hle_k
        _ = (((ℓ₀ : ℝ) * (2 * B_step + E_k k)) / ((mseq k : ℝ) * aseq k)) * aseq k := hrw
        _ ≤ (((2 * (ℓ₀ : ℝ) * B_step) / δ + ε) * aseq k) :=
              mul_le_mul_of_nonneg_right (le_of_lt hrat_lt) (le_of_lt hkap)
    · have hup0 : Tendsto (fun k => (((2 * (ℓ₀ : ℝ) * B_step) / δ + 1) * aseq k))
          atTop (nhds 0) := by
        simpa only [mul_zero] using ha0.const_mul ((2 * (ℓ₀ : ℝ) * B_step) / δ + 1)
      refine squeeze_zero_norm' ?_ hup0
      filter_upwards [hfin_ev, hm1_ev, ha_pos_ev,
        hratio_lim.eventually (gt_mem_nhds (by linarith :
          (2 * (ℓ₀ : ℝ) * B_step) / δ < (2 * (ℓ₀ : ℝ) * B_step) / δ + 1))]
        with k ⟨h1nn, hle_k⟩ hm1k hkap hrat_lt
      rw [Real.norm_of_nonneg h1nn]
      have hm_ne : (mseq k : ℝ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr hm1k)
      have ha_ne : aseq k ≠ 0 := ne_of_gt hkap
      have hrw : ((ℓ₀ : ℝ) * (2 * B_step + E_k k)) / (mseq k : ℝ) =
          (((ℓ₀ : ℝ) * (2 * B_step + E_k k)) / ((mseq k : ℝ) * aseq k)) * aseq k := by
        field_simp [hm_ne, ha_ne]
      calc
        1 - (qseq k) ^ 2 ≤ ((ℓ₀ : ℝ) * (2 * B_step + E_k k)) / (mseq k : ℝ) := hle_k
        _ = (((ℓ₀ : ℝ) * (2 * B_step + E_k k)) / ((mseq k : ℝ) * aseq k)) * aseq k := hrw
        _ ≤ (((2 * (ℓ₀ : ℝ) * B_step) / δ + 1) * aseq k) :=
              mul_le_mul_of_nonneg_right (le_of_lt hrat_lt) (le_of_lt hkap)
  refine ⟨fun {ℓ₀} hℓ₀ => ⟨fun qseq hq hfl => ?_, fun q₀ hqp hqlt1 hfl0 => ?_⟩,
    fun qseq hq hfl1 => ?_⟩
  · exact hcore hℓ₀ qseq hq (hfl.mono fun k hk => Or.inl hk)
  · have htend := (hcore hℓ₀ (fun _ => q₀)
      (Filter.Eventually.of_forall fun _ => ⟨hqp, le_of_lt hqlt1⟩)
      (hfl0.mono fun k hk => Or.inl hk)).2
    have hconst : Tendsto (fun _ : ℕ => 1 - q₀ ^ 2) atTop (nhds (1 - q₀ ^ 2)) :=
      tendsto_const_nhds
    have heq0 : 1 - q₀ ^ 2 = 0 := tendsto_nhds_unique hconst htend
    have hq2_lt1 : q₀ ^ 2 < 1 := by nlinarith
    linarith
  · have hc2 := hcore (le_refl 2) qseq hq
      (hfl1.mono fun k hk => Or.inr ⟨rfl, hk⟩)
    refine ⟨fun ε hε => ?_, hc2.2⟩
    have hrw4 : (2 : ℝ) * ((2 : ℕ) : ℝ) * B_step = 4 * B_step := by push_cast; ring
    have h1 := hc2.1 ε hε
    rwa [hrw4] at h1

/-- **Exact Orthogonal `ℓ`-Rung Sum Decomposition and Interior-Slab Link Update Lower Bound on the
Beyond-Thickness-1 Multiscale Increment (`1 ≤ ℓ`, `k + ℓ ≤ M`)**:
1. `⟨(h - blockFoldedTransfer M k β ℓ h)²⟩_β` decomposes orthogonally into the sum of `ℓ`
   consecutive unit-rung fluctuations `∑_{j=0}^{ℓ-1} ⟨(T_j h - T_{j+1} h)²⟩_β`, and the
   beyond-thickness-1 increment `⟨(T_1 h - T_ℓ h)²⟩_β` equals the sum of the `ℓ - 1` interior-slab
   rungs `∑_{i=0}^{ℓ-2} ⟨(T_{i+1} h - T_{i+2} h)²⟩_β`;
2. Extending single-link heat-bath updates to interior-slab link lists `es_rung (i + 1)` in
   `IsPastFoldedLink M (k + i + 1)` across `i ∈ [0, ℓ - 2]` bounds `⟨(T_1 h - T_ℓ h)²⟩_β` from
   below with unit prefactor (`0` `e^{-12 β}` loss);
3. Appending interior-slab links `es_int ⊆ IsPastFoldedLink M (k + ℓ - 1)` after any collar list
   `es_collar ⊆ IsPastFoldedLink M k` adds the strictly non-negative post-collar interior
   fluctuation `pastLinkGibbsFluctSum N L es_int β (pastLinkGibbsSweep es_collar β h)` inside
   `⟨(h - blockFoldedTransfer M k β ℓ h)²⟩_β`. -/
theorem blockFoldedTransfer_fluct_eq_sum_unitRungs_and_interiorSlabUpdates
    {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] {M k ℓ : ℕ}
    (heven : L 0 = 2 * M) (hℓ : 1 ≤ ℓ) (hkℓ : k + ℓ ≤ M)
    (β : ℝ) {h : GaugeConfig N L → ℝ} (hh : Continuous h)
    (hh_past : ∀ U₁ U₂ : GaugeConfig N L,
      (∀ e : Link4D L, IsPastFoldedLink M k e → U₁ e = U₂ e) → h U₁ = h U₂) :
    (wilsonExpectation N L β (fun U => (h U - blockFoldedTransfer M k β ℓ h U) ^ 2) =
      ∑ j ∈ Finset.range ℓ,
        wilsonExpectation N L β
          (fun U => (blockFoldedTransfer M k β j h U -
            blockFoldedTransfer M k β (j + 1) h U) ^ 2)) ∧
    (wilsonExpectation N L β
        (fun U => (blockFoldedTransfer M k β 1 h U -
          blockFoldedTransfer M k β ℓ h U) ^ 2) =
      ∑ i ∈ Finset.range (ℓ - 1),
        wilsonExpectation N L β
          (fun U => (blockFoldedTransfer M k β (i + 1) h U -
            blockFoldedTransfer M k β (i + 2) h U) ^ 2)) ∧
    (∀ (es_rung : ℕ → List (Link4D L)),
      (∀ i < ℓ - 1, ∀ e ∈ es_rung (i + 1), IsPastFoldedLink M (k + (i + 1)) e) →
      (∑ i ∈ Finset.range (ℓ - 1),
        pastLinkGibbsFluctSum N L (es_rung (i + 1)) β
          (blockFoldedTransfer M k β (i + 1) h)) ≤
        wilsonExpectation N L β
          (fun U => (blockFoldedTransfer M k β 1 h U -
            blockFoldedTransfer M k β ℓ h U) ^ 2)) ∧
    (∀ (es_collar es_int : List (Link4D L)),
      (∀ e ∈ es_collar, IsPastFoldedLink M k e) →
      (∀ e ∈ es_int, IsPastFoldedLink M (k + ℓ - 1) e) →
      pastLinkGibbsFluctSum N L (es_collar ++ es_int) β h =
        pastLinkGibbsFluctSum N L es_collar β h +
          pastLinkGibbsFluctSum N L es_int β (pastLinkGibbsSweep es_collar β h) ∧
      pastLinkGibbsFluctSum N L (es_collar ++ es_int) β h ≤
        wilsonExpectation N L β
          (fun U => (h U - blockFoldedTransfer M k β ℓ h U) ^ 2)) := by
  have hsum_all : ∀ d : ℕ, k + (d + 1) ≤ M →
      wilsonExpectation N L β
        (fun U => (h U - blockFoldedTransfer M k β (d + 1) h U) ^ 2) =
      ∑ j ∈ Finset.range (d + 1),
        wilsonExpectation N L β
          (fun U => (blockFoldedTransfer M k β j h U -
            blockFoldedTransfer M k β (j + 1) h U) ^ 2) := by
    intro d
    induction d with
    | zero =>
      intro _
      rw [Finset.sum_range_one]
      rfl
    | succ r ih =>
      intro hkr
      have hinc := (blockFoldedTransfer_fluct_eq_add_thickness_increment
        heven (by omega : 1 ≤ r + 1) (by omega : r + 1 ≤ r + 2) hkr β hh hh_past).1
      rw [hinc, ih (by omega), ← Finset.sum_range_succ]
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hℓ
  have hall := hsum_all d hkℓ
  have hsplit := Finset.sum_range_succ'
    (fun j => wilsonExpectation N L β
      (fun U => (blockFoldedTransfer M k β j h U -
        blockFoldedTransfer M k β (j + 1) h U) ^ 2)) d
  have hinc1 := (blockFoldedTransfer_fluct_eq_add_thickness_increment
    heven le_rfl (by omega : 1 ≤ d + 1) hkℓ β hh hh_past).1
  have h0_eq : blockFoldedTransfer M k β 0 h = h := rfl
  have hbeyond :
      wilsonExpectation N L β
        (fun U => (blockFoldedTransfer M k β 1 h U -
          blockFoldedTransfer M k β (d + 1) h U) ^ 2) =
      ∑ i ∈ Finset.range ((d + 1) - 1),
        wilsonExpectation N L β
          (fun U => (blockFoldedTransfer M k β (i + 1) h U -
            blockFoldedTransfer M k β (i + 2) h U) ^ 2) := by
    rw [Nat.add_sub_cancel]
    rw [h0_eq] at hsplit
    linarith [hall, hsplit, hinc1]
  refine ⟨hall, hbeyond, ?_, ?_⟩
  · intro es_rung hes_r
    rw [hbeyond, Nat.add_sub_cancel]
    refine Finset.sum_le_sum fun i hi => ?_
    have hi_lt : i < d := Finset.mem_range.mp hi
    let h_i1 : GaugeConfig N L → ℝ := blockFoldedTransfer M k β (i + 1) h
    have hcol_i1 : h_i1 = foldedTransfer M (k + i) β h := by
      have hc := blockFoldedTransfer_eq_foldedTransfer_last
        heven (by omega : 1 ≤ i + 1) (by omega : k + (i + 1) ≤ M) β hh hh_past
      simpa only [show k + (i + 1) - 1 = k + i by omega] using hc
    have hh_i1_cont : Continuous h_i1 := by
      rw [hcol_i1]; exact continuous_foldedTransfer M (k + i) β hh
    have hh_i1_past : ∀ U₁ U₂ : GaugeConfig N L,
        (∀ e : Link4D L, IsPastFoldedLink M (k + (i + 1)) e → U₁ e = U₂ e) →
          h_i1 U₁ = h_i1 U₂ := by
      intro U₁ U₂ heq
      rw [hcol_i1]
      exact foldedTransfer_congr_succ heven (by omega : k + i < M) β h
        (by simpa only [Nat.add_assoc] using heq)
    have hstep_eq : blockFoldedTransfer M k β (i + 2) h =
        blockFoldedTransfer M (k + (i + 1)) β 1 h_i1 := by
      rw [show i + 2 = (i + 1) + 1 by omega, blockFoldedTransfer_add_local]
    rw [hstep_eq]
    have hes_i1 : ∀ e ∈ es_rung (i + 1), IsPastFoldedLink M ((k + (i + 1)) + 1 - 1) e := by
      rw [Nat.add_sub_cancel]
      exact hes_r i hi_lt
    exact pastLinkGibbsFluctSum_le_blockFoldedTransfer_fluct
      heven le_rfl (by omega : (k + (i + 1)) + 1 ≤ M) (es_rung (i + 1)) hes_i1 β
      hh_i1_cont hh_i1_past
  · intro es_collar es_int hes_c hes_i
    have hes_all : ∀ e ∈ (es_collar ++ es_int), IsPastFoldedLink M (k + (d + 1) - 1) e := by
      intro e he
      rcases List.mem_append.mp he with hc | hi
      · exact IsPastFoldedLink.mono (by omega : k ≤ k + (d + 1) - 1) (hes_c e hc)
      · exact hes_i e hi
    exact ⟨pastLinkGibbsFluctSum_append es_collar es_int β h,
      pastLinkGibbsFluctSum_le_blockFoldedTransfer_fluct
        heven (by omega : 1 ≤ d + 1) hkℓ (es_collar ++ es_int) hes_all β hh hh_past⟩

/-- **`Var_β(h)`-Normalized Multiscale Rung Contraction and Quantitative Beyond-Thickness-1
(`⟨(T_1 h - T_ℓ h)²⟩_β`) Lower Bound Under a Per-Rung Gauge-Invariant Conditional-Variance Floor**:
If each unit rung `m ∈ [k, k + ℓ - 1]` satisfies the gauge-invariant single-slice Poincaré floor
`η * Var_β(g) ≤ ⟨(g - foldedTransfer M m β g)²⟩_β` (`0 ≤ η ≤ 1`), then across thickness `ℓ`:
1. `Var_β(blockFoldedTransfer M k β ℓ h) ≤ (1 - η) ^ ℓ * Var_β(h) ≤ exp(-η * ℓ) * Var_β(h)`;
2. `(1 - (1 - η) ^ ℓ) * Var_β(h) ≥ (1 - exp(-η * ℓ)) * Var_β(h)` bounds the full slab fluctuation
   `⟨(h - blockFoldedTransfer M k β ℓ h)²⟩_β` from below; and
3. The **beyond-thickness-1 multiscale increment** `⟨(T_1 h - T_ℓ h)²⟩_β` satisfies
   `(1 - (1 - η) ^ (ℓ - 1)) * Var_β(T_1 h) ≤ ⟨(T_1 h - T_ℓ h)²⟩_β`, and hence whenever the
   thickness-1 fluctuation for a given observable `h` satisfies
   `⟨(h - T_1 h)²⟩_β ≤ ε₁ * Var_β(h)`, `⟨(T_1 h - T_ℓ h)²⟩_β` captures at least
   `((1 - (1 - η) ^ (ℓ - 1)) * (1 - ε₁)) * Var_β(h)` of the original Wilson variance `Var_β(h)`. -/
theorem wilsonVariance_beyondUnitStep_and_slabContraction_of_perRungFloor
    {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] {M k ℓ : ℕ}
    (heven : L 0 = 2 * M) (hℓ : 1 ≤ ℓ) (hkℓ : k + ℓ ≤ M)
    {β η : ℝ} (hη_nn : 0 ≤ η) (hη_le1 : η ≤ 1)
    (hrung : ∀ m : ℕ, k ≤ m → m < k + ℓ →
      ∀ (g : GaugeConfig N L → ℝ), Continuous g →
        (∀ (γ : Site4D L → SUN N) (U : GaugeConfig N L), g (gaugeTransform γ U) = g U) →
        (∀ U₁ U₂ : GaugeConfig N L,
          (∀ e : Link4D L, IsPastFoldedLink M m e → U₁ e = U₂ e) → g U₁ = g U₂) →
        η * wilsonVariance N L β g ≤
          wilsonExpectation N L β (fun U => (g U - foldedTransfer M m β g U) ^ 2))
    {h : GaugeConfig N L → ℝ} (hh : Continuous h)
    (hhg : ∀ (γ : Site4D L → SUN N) (U : GaugeConfig N L), h (gaugeTransform γ U) = h U)
    (hh_past : ∀ U₁ U₂ : GaugeConfig N L,
      (∀ e : Link4D L, IsPastFoldedLink M k e → U₁ e = U₂ e) → h U₁ = h U₂) :
    wilsonVariance N L β (blockFoldedTransfer M k β ℓ h) ≤
        (1 - η) ^ ℓ * wilsonVariance N L β h ∧
      wilsonVariance N L β (blockFoldedTransfer M k β ℓ h) ≤
        Real.exp (-(η * (ℓ : ℝ))) * wilsonVariance N L β h ∧
      (1 - (1 - η) ^ ℓ) * wilsonVariance N L β h ≤
        wilsonExpectation N L β (fun U => (h U - blockFoldedTransfer M k β ℓ h U) ^ 2) ∧
      (1 - Real.exp (-(η * (ℓ : ℝ)))) * wilsonVariance N L β h ≤
        wilsonExpectation N L β (fun U => (h U - blockFoldedTransfer M k β ℓ h U) ^ 2) ∧
      (1 - (1 - η) ^ (ℓ - 1)) * wilsonVariance N L β (blockFoldedTransfer M k β 1 h) ≤
        wilsonExpectation N L β
          (fun U => (blockFoldedTransfer M k β 1 h U -
            blockFoldedTransfer M k β ℓ h U) ^ 2) ∧
      (∀ ε₁ : ℝ,
        wilsonExpectation N L β (fun U => (h U - blockFoldedTransfer M k β 1 h U) ^ 2) ≤
          ε₁ * wilsonVariance N L β h →
        ((1 - (1 - η) ^ (ℓ - 1)) * (1 - ε₁)) * wilsonVariance N L β h ≤
          wilsonExpectation N L β
            (fun U => (blockFoldedTransfer M k β 1 h U -
              blockFoldedTransfer M k β ℓ h U) ^ 2)) := by
  have h1_sub_nn : 0 ≤ 1 - η := by linarith
  have hiter : ∀ (k₀ j : ℕ), k ≤ k₀ → k₀ + j ≤ k + ℓ →
      ∀ (g : GaugeConfig N L → ℝ), Continuous g →
        (∀ (γ : Site4D L → SUN N) (U : GaugeConfig N L), g (gaugeTransform γ U) = g U) →
        (∀ U₁ U₂ : GaugeConfig N L,
          (∀ e : Link4D L, IsPastFoldedLink M k₀ e → U₁ e = U₂ e) → g U₁ = g U₂) →
        wilsonVariance N L β (blockFoldedTransfer M k₀ β j g) ≤
          (1 - η) ^ j * wilsonVariance N L β g := by
    intro k₀ j
    induction j with
    | zero =>
      intro _ _ g _ _ _
      simp [blockFoldedTransfer]
    | succ r ih =>
      intro hk₀ hkr g hg hgg hg_past
      have hr_var := ih hk₀ (by omega) g hg hgg hg_past
      let gr := blockFoldedTransfer M k₀ β r g
      have hkr_lt : k₀ + r < M := by omega
      have hgr_state : Continuous gr ∧
          (∀ (γ : Site4D L → SUN N) (U : GaugeConfig N L), gr (gaugeTransform γ U) = gr U) ∧
          (∀ U₁ U₂ : GaugeConfig N L,
            (∀ e : Link4D L, IsPastFoldedLink M (k₀ + r) e → U₁ e = U₂ e) → gr U₁ = gr U₂) := by
        cases r with
        | zero =>
          dsimp only [gr, blockFoldedTransfer]
          simpa only [Nat.add_zero] using ⟨hg, hgg, hg_past⟩
        | succ r' =>
          have hcol : gr = foldedTransfer M (k₀ + r') β g := by
            have hc := blockFoldedTransfer_eq_foldedTransfer_last
              heven (by omega : 1 ≤ r' + 1) (by omega : k₀ + (r' + 1) ≤ M) β hg hg_past
            simpa only [show k₀ + (r' + 1) - 1 = k₀ + r' by omega] using hc
          have hg_suppr' : ∀ U₁ U₂ : GaugeConfig N L,
              (∀ e : Link4D L, IsPastFoldedLink M (k₀ + r') e → U₁ e = U₂ e) → g U₁ = g U₂ :=
            fun _ _ heq => hg_past _ _ fun e he =>
              heq e (IsPastFoldedLink.mono (by omega : k₀ ≤ k₀ + r') he)
          rw [hcol]
          exact ⟨continuous_foldedTransfer M (k₀ + r') β hg,
            foldedTransfer_gaugeTransform heven (by omega : k₀ + r' < M) β hg hg_suppr' hgg,
            fun _ _ heq => foldedTransfer_congr_succ heven (by omega : k₀ + r' < M) β g
              (by simpa only [Nat.add_assoc] using heq)⟩
      rcases hgr_state with ⟨hgr_cont, hgr_g, hgr_past⟩
      have hpyth_r := wilsonVariance_foldedTransfer_pythagoras
        heven hkr_lt β hgr_cont hgr_past
      have hfl_r := hrung (k₀ + r) (by omega) (by omega) gr hgr_cont hgr_g hgr_past
      have hstep_var :
          wilsonVariance N L β (foldedTransfer M (k₀ + r) β gr) ≤
            (1 - η) * wilsonVariance N L β gr := by
        linarith [hpyth_r, hfl_r]
      calc
        wilsonVariance N L β (blockFoldedTransfer M k₀ β (r + 1) g)
            = wilsonVariance N L β (foldedTransfer M (k₀ + r) β gr) := rfl
        _ ≤ (1 - η) * wilsonVariance N L β gr := hstep_var
        _ ≤ (1 - η) * ((1 - η) ^ r * wilsonVariance N L β g) :=
              mul_le_mul_of_nonneg_left hr_var h1_sub_nn
        _ = (1 - η) ^ (r + 1) * wilsonVariance N L β g := by rw [pow_succ']; ring
  have hvar_ℓ : wilsonVariance N L β (blockFoldedTransfer M k β ℓ h) ≤
      (1 - η) ^ ℓ * wilsonVariance N L β h :=
    hiter k ℓ le_rfl le_rfl h hh hhg hh_past
  have h1_sub_le_exp : (1 - η) ^ ℓ ≤ Real.exp (-(η * (ℓ : ℝ))) := by
    have hbase : 1 - η ≤ Real.exp (-η) := by
      have h := Real.add_one_le_exp (-η)
      linarith
    have hpow := pow_le_pow_left₀ h1_sub_nn hbase ℓ
    rw [← Real.exp_nat_mul] at hpow
    simpa [show (ℓ : ℝ) * (-η) = -(η * (ℓ : ℝ)) by ring] using hpow
  have hvh_nn : 0 ≤ wilsonVariance N L β h := by
    unfold wilsonVariance wilsonExpectation
    exact div_nonneg
      (integral_nonneg fun U => mul_nonneg (sq_nonneg _) (le_of_lt (boltzmannWeight_pos β U)))
      (le_of_lt (partitionFunction_pos N L β))
  have hvar_exp : wilsonVariance N L β (blockFoldedTransfer M k β ℓ h) ≤
      Real.exp (-(η * (ℓ : ℝ))) * wilsonVariance N L β h :=
    le_trans hvar_ℓ (mul_le_mul_of_nonneg_right h1_sub_le_exp hvh_nn)
  set m_last : ℕ := k + ℓ - 1
  have hm_lt : m_last < M := by omega
  have hh_suppm : ∀ U₁ U₂ : GaugeConfig N L,
      (∀ e : Link4D L, IsPastFoldedLink M m_last e → U₁ e = U₂ e) → h U₁ = h U₂ :=
    fun _ _ heq => hh_past _ _ fun e he => heq e (IsPastFoldedLink.mono (by omega : k ≤ m_last) he)
  have hcol_ℓ : blockFoldedTransfer M k β ℓ h = foldedTransfer M m_last β h :=
    blockFoldedTransfer_eq_foldedTransfer_last heven hℓ hkℓ β hh hh_past
  have hpyth_ℓ :
      wilsonExpectation N L β (fun U => (h U - blockFoldedTransfer M k β ℓ h U) ^ 2) +
        wilsonVariance N L β (blockFoldedTransfer M k β ℓ h) =
      wilsonVariance N L β h := by
    rw [hcol_ℓ]; exact wilsonVariance_foldedTransfer_pythagoras heven hm_lt β hh hh_suppm
  have hfl_pow : (1 - (1 - η) ^ ℓ) * wilsonVariance N L β h ≤
      wilsonExpectation N L β (fun U => (h U - blockFoldedTransfer M k β ℓ h U) ^ 2) := by
    linarith [hpyth_ℓ, hvar_ℓ]
  have hfl_exp : (1 - Real.exp (-(η * (ℓ : ℝ)))) * wilsonVariance N L β h ≤
      wilsonExpectation N L β (fun U => (h U - blockFoldedTransfer M k β ℓ h U) ^ 2) := by
    linarith [hpyth_ℓ, hvar_exp]
  let T₁ : GaugeConfig N L → ℝ := blockFoldedTransfer M k β 1 h
  have hT₁_eq : T₁ = foldedTransfer M k β h := rfl
  have hk_lt : k < M := by omega
  have hpyth_1 :
      wilsonExpectation N L β (fun U => (h U - T₁ U) ^ 2) + wilsonVariance N L β T₁ =
        wilsonVariance N L β h :=
    wilsonVariance_foldedTransfer_pythagoras heven hk_lt β hh hh_past
  have hbeyond_T₁ :
      (1 - (1 - η) ^ (ℓ - 1)) * wilsonVariance N L β T₁ ≤
        wilsonExpectation N L β
          (fun U => (T₁ U - blockFoldedTransfer M k β ℓ h U) ^ 2) := by
    by_cases hℓ1 : ℓ = 1
    · subst hℓ1
      simp only [Nat.sub_self, pow_zero, sub_self, zero_mul]
      unfold wilsonExpectation
      exact div_nonneg
        (integral_nonneg fun U => mul_nonneg (sq_nonneg _) (le_of_lt (boltzmannWeight_pos β U)))
        (le_of_lt (partitionFunction_pos N L β))
    · set d : ℕ := ℓ - 1
      have hd1 : 1 ≤ d := by omega
      have hsum : 1 + d = ℓ := by omega
      have hTℓ_step : blockFoldedTransfer M k β ℓ h =
          blockFoldedTransfer M (k + 1) β d T₁ := by
        rw [← hsum, blockFoldedTransfer_add_local]
      have hT₁_cont : Continuous T₁ := continuous_foldedTransfer M k β hh
      have hT₁_g : ∀ (γ : Site4D L → SUN N) (U : GaugeConfig N L),
          T₁ (gaugeTransform γ U) = T₁ U :=
        foldedTransfer_gaugeTransform heven hk_lt β hh hh_past hhg
      have hT₁_past1 : ∀ U₁ U₂ : GaugeConfig N L,
          (∀ e : Link4D L, IsPastFoldedLink M (k + 1) e → U₁ e = U₂ e) → T₁ U₁ = T₁ U₂ :=
        fun _ _ heq => foldedTransfer_congr_succ heven hk_lt β h heq
      have hvar_d : wilsonVariance N L β (blockFoldedTransfer M (k + 1) β d T₁) ≤
          (1 - η) ^ d * wilsonVariance N L β T₁ :=
        hiter (k + 1) d (by omega) (by omega) T₁ hT₁_cont hT₁_g hT₁_past1
      have hcol_d : blockFoldedTransfer M (k + 1) β d T₁ =
          foldedTransfer M ((k + 1) + d - 1) β T₁ :=
        blockFoldedTransfer_eq_foldedTransfer_last heven hd1 (by omega) β hT₁_cont hT₁_past1
      have hT₁_suppd : ∀ U₁ U₂ : GaugeConfig N L,
          (∀ e : Link4D L, IsPastFoldedLink M ((k + 1) + d - 1) e → U₁ e = U₂ e) →
            T₁ U₁ = T₁ U₂ :=
        fun _ _ heq => hT₁_past1 _ _ fun e he =>
          heq e (IsPastFoldedLink.mono (by omega : k + 1 ≤ (k + 1) + d - 1) he)
      have hpyth_d :
          wilsonExpectation N L β
              (fun U => (T₁ U - blockFoldedTransfer M (k + 1) β d T₁ U) ^ 2) +
            wilsonVariance N L β (blockFoldedTransfer M (k + 1) β d T₁) =
          wilsonVariance N L β T₁ := by
        rw [hcol_d]
        exact wilsonVariance_foldedTransfer_pythagoras heven (by omega) β hT₁_cont hT₁_suppd
      rw [hTℓ_step]
      linarith [hpyth_d, hvar_d]
  refine ⟨hvar_ℓ, hvar_exp, hfl_pow, hfl_exp, hbeyond_T₁, ?_⟩
  intro ε₁ hε₁
  have hT₁_ge : (1 - ε₁) * wilsonVariance N L β h ≤ wilsonVariance N L β T₁ := by
    linarith [hpyth_1, hε₁]
  have hpow_le1 : (1 - η) ^ (ℓ - 1) ≤ 1 := pow_le_one₀ h1_sub_nn (by linarith)
  have hfac_nn : 0 ≤ 1 - (1 - η) ^ (ℓ - 1) := by linarith
  calc
    ((1 - (1 - η) ^ (ℓ - 1)) * (1 - ε₁)) * wilsonVariance N L β h
        = (1 - (1 - η) ^ (ℓ - 1)) * ((1 - ε₁) * wilsonVariance N L β h) := by ring
    _ ≤ (1 - (1 - η) ^ (ℓ - 1)) * wilsonVariance N L β T₁ :=
          mul_le_mul_of_nonneg_left hT₁_ge hfac_nn
    _ ≤ wilsonExpectation N L β
          (fun U => (T₁ U - blockFoldedTransfer M k β ℓ h U) ^ 2) := hbeyond_T₁

/-- **Composing One-Step Past-Algebra Conditional-Variance Floors Across Physical Thickness
`ℓ = ⌈d_blk / a⌉`**:
If each unit rung `m ∈ [k, k + ⌈d_blk / a⌉ - 1]` satisfies the one-step gauge-invariant
past-algebra conditional-variance floor `(2 * γ_phys * a) * Var_β(g) ≤ ⟨(g - foldedTransfer M m β g)²⟩_β`
(`0 < a`, `0 < d_blk`, `0 < γ_phys`, `2 * γ_phys * a ≤ 1`—which by
`perRungConditionalVarianceFloor_iff_foldedTransferVarianceContraction` is equivalent to the
one-step folded-transfer variance contraction `Var_β(foldedTransfer M m β g) ≤ (1 - 2 γ_phys a) Var_β(g)`
on the full gauge-invariant past algebra `IsPastFoldedLink M m`, i.e., a physical transfer gap of
at least `γ_phys`, and satisfies `γ_phys ≤ B_step / δ` under `hsingle_step` by
`pastPerRungFloor_ceiling_of_singleStep`), then across physical block thickness
`ℓ = ⌈d_blk / a⌉`, `HasSpatialCollarConditionalVarianceFloor` holds with `a`-independent uniform
contraction factor `q₀ = exp(-γ_phys * d_blk) ∈ (0, 1)`. -/
theorem hasSpatialCollarConditionalVarianceFloor_of_spacingScaledPerRungFloor
    {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] {M k : ℕ}
    (heven : L 0 = 2 * M)
    {a d_blk γ_phys β : ℝ} (ha : 0 < a) (hd : 0 < d_blk) (hγ : 0 < γ_phys)
    (hη_le1 : 2 * γ_phys * a ≤ 1)
    (hkℓ : k + Nat.ceil (d_blk / a) ≤ M)
    (hrung : ∀ m : ℕ, k ≤ m → m < k + Nat.ceil (d_blk / a) →
      ∀ (g : GaugeConfig N L → ℝ), Continuous g →
        (∀ (γ : Site4D L → SUN N) (U : GaugeConfig N L), g (gaugeTransform γ U) = g U) →
        (∀ U₁ U₂ : GaugeConfig N L,
          (∀ e : Link4D L, IsPastFoldedLink M m e → U₁ e = U₂ e) → g U₁ = g U₂) →
        (2 * γ_phys * a) * wilsonVariance N L β g ≤
          wilsonExpectation N L β (fun U => (g U - foldedTransfer M m β g U) ^ 2)) :
    0 < Real.exp (-γ_phys * d_blk) ∧
      Real.exp (-γ_phys * d_blk) < 1 ∧
      HasSpatialCollarConditionalVarianceFloor N L M k
        (Nat.ceil (d_blk / a)) β (Real.exp (-γ_phys * d_blk)) := by
  set ℓ : ℕ := Nat.ceil (d_blk / a)
  have hℓ1 : 1 ≤ ℓ := Nat.one_le_iff_ne_zero.mpr <|
    Nat.ceil_pos.mpr (div_pos hd ha) |>.ne'
  refine ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr (by nlinarith), ?_⟩
  intro h hh hhg hh_bd
  have hh_past : ∀ U₁ U₂ : GaugeConfig N L,
      (∀ e : Link4D L, IsPastFoldedLink M k e → U₁ e = U₂ e) → h U₁ = h U₂ :=
    fun _ _ heq => hh_bd _ _ fun e he => heq e he.isPastFoldedLink
  have hfl_exp := (wilsonVariance_beyondUnitStep_and_slabContraction_of_perRungFloor
    heven hℓ1 hkℓ (by positivity : 0 ≤ 2 * γ_phys * a) hη_le1 hrung hh hhg hh_past).2.2.2.1
  have hvh_nn : 0 ≤ wilsonVariance N L β h := by
    unfold wilsonVariance wilsonExpectation
    exact div_nonneg
      (integral_nonneg fun U => mul_nonneg (sq_nonneg _) (le_of_lt (boltzmannWeight_pos β U)))
      (le_of_lt (partitionFunction_pos N L β))
  have hceil_ge : d_blk / a ≤ (ℓ : ℝ) := Nat.le_ceil (d_blk / a)
  have hprod_ge : 2 * γ_phys * d_blk ≤ (2 * γ_phys * a) * (ℓ : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_left hceil_ge (by positivity : 0 ≤ 2 * γ_phys * a)
    have hrw : (2 * γ_phys * a) * (d_blk / a) = 2 * γ_phys * d_blk := by
      have ha_ne : a ≠ 0 := ne_of_gt ha
      field_simp [ha_ne]
    rwa [hrw] at hmul
  have hexp_le : Real.exp (-((2 * γ_phys * a) * (ℓ : ℝ))) ≤
      (Real.exp (-γ_phys * d_blk)) ^ 2 := by
    have hsq : (Real.exp (-γ_phys * d_blk)) ^ 2 = Real.exp (-(2 * γ_phys * d_blk)) := by
      rw [← Real.exp_nat_mul]
      congr 1; push_cast; ring
    rw [hsq]
    exact Real.exp_le_exp.mpr (by linarith)
  refine le_trans ?_ hfl_exp
  exact mul_le_mul_of_nonneg_right (by linarith) hvh_nn

/-- **Common-Subsequence Reference-Scale Shift Identity `H_{2δ}(t) = H_δ(t + δ) / H_δ(δ)` and
Exact Continuum Mass Invariance Between Physical Reference Times `δ` (`m_k`) and `2 * δ` (`2 * m_k`)**:
Under the single-step reference-time bound `(m_k : ℝ) * log(C_k(m_k) / C_k(m_k + 1)) ≤ B_step` and
`HasSpatialCollarConditionalVarianceFloor` (`0 < q₀ < 1`), extracts a **single common subsequence
`φ`** on which:
1. `posTimeStepCorrelator ... (mseq (φ j))` converges uniformly on every `[0, T]` to `H_δ : ℝ → ℝ`
   with `0 < H_δ δ`;
2. `posTimeStepCorrelator ... (2 * mseq (φ j))` converges uniformly on every `[0, T]` to
   `H_{2δ} : ℝ → ℝ` coupled to the finite-channel-family quotient `OSQuotientSpace hΓ`
   (`Γ none none n = H_{2δ} ((n : ℝ) * (2 * δ))`);
3. **Exact shift-ratio identity**: `∀ t ≥ 0, H_{2δ} t = H_δ (t + δ) / H_δ δ`; and
4. **Exact asymptotic physical mass equality**: BOTH `(-ln H_δ(t)) / t` and `(-ln H_{2δ}(t)) / t`
   (as well as `continuumEffectiveMass Δt` of both `H_δ` and `H_{2δ}` for every `Δt > 0`) converge
   to the **same** continuum mass `m_gap` satisfying
   `0 < (-ln q₀) / d_blk ≤ osQuotientSpectralGap hΓ hbd (2 * δ) ≤ m_gap ≤ B_step / δ`. -/
theorem exists_subseq_spIso_singleStep_delta_and_twoDelta_shiftIdentity_and_same_massGap
    {N : ℕ} (hN : 2 ≤ N) {Λ_L δ d_blk q₀ B_step : ℝ}
    (hΛ : 0 < Λ_L) (hδ : 0 < δ) (hd : 0 < d_blk)
    (hq_pos : 0 < q₀) (hq_lt1 : q₀ < 1)
    {ι : Type*} [Fintype ι]
    (Mseq Ls_seq : ℕ → ℕ) [∀ k, NeZero (2 * Mseq k)] [∀ k, NeZero (Ls_seq k)]
    (hLs3 : ∀ k, 3 ≤ Ls_seq k)
    (βseq : ℕ → ℝ) (hβ_top : Tendsto βseq atTop atTop)
    (hphys_time : Tendsto
      (fun k => ((2 * Mseq k : ℕ) : ℝ) * twoLoopLatticeSpacing N Λ_L (βseq k)) atTop atTop)
    (hphys_space : Tendsto
      (fun k => (Ls_seq k : ℝ) * twoLoopLatticeSpacing N Λ_L (βseq k)) atTop atTop)
    (mseq : ℕ → ℕ)
    (hmesh : Tendsto (fun k => (mseq k : ℝ) * twoLoopLatticeSpacing N Λ_L (βseq k))
      atTop (nhds δ))
    (htemp_sched : Tendsto
      (fun k => ((mseq k : ℝ) ^ 2 * βseq k) / (Mseq k : ℝ))
      atTop (nhds 0))
    (hseq_collar_floor : ∀ᶠ k in atTop, ∀ s : ℕ,
      (s + 1) * Nat.ceil (d_blk / twoLoopLatticeSpacing N Λ_L (βseq k)) ≤ Mseq k →
      HasSpatialCollarConditionalVarianceFloor N
        (spIsoTorus (2 * Mseq k) (Ls_seq k)) (Mseq k)
        (s * Nat.ceil (d_blk / twoLoopLatticeSpacing N Λ_L (βseq k)))
        (Nat.ceil (d_blk / twoLoopLatticeSpacing N Λ_L (βseq k)))
        (βseq k) q₀)
    (hsingle_step : ∀ᶠ k in atTop,
      (mseq k : ℝ) *
        Real.log
          (sliceConnectedCorrelator N (spIsoTorus (2 * Mseq k) (Ls_seq k)) (βseq k)
              (zeroSliceOctahedralScalarPlaquette 0) (mseq k) /
            sliceConnectedCorrelator N (spIsoTorus (2 * Mseq k) (Ls_seq k)) (βseq k)
              (zeroSliceOctahedralScalarPlaquette 0) (mseq k + 1)) ≤ B_step)
    (rseq : ℕ → ι → ℕ)
    (hR_phys : ∃ R_phys : ℝ, 0 ≤ R_phys ∧ ∀ᶠ k in atTop, ∀ α : ι,
      (rseq k α : ℝ) * twoLoopLatticeSpacing N Λ_L (βseq k) ≤ R_phys)
    (Fseq : ∀ k, ι → GaugeConfig N (spIsoTorus (2 * Mseq k) (Ls_seq k)) → ℝ)
    (hF : ∀ k α, IsMultiTimePosWindowObservable (rseq k α) (Fseq k α))
    (Zseq : ℕ → ι → ℝ)
    (hos_bd : ∃ B_os : ℝ, 0 ≤ B_os ∧ ∀ᶠ k in atTop, ∀ α : ι,
      (Zseq k α) ^ 2 *
        osCorrelator N (spIsoTorus (2 * Mseq k) (Ls_seq k)) (βseq k) (Fseq k α) 0 ≤ B_os)
    (huv_os : ∀ α : ι,
      Tendsto
        (fun k =>
          ((mseq k : ℝ) *
            Real.log (max 1 ((Zseq k α) ^ 2 *
              wilsonVariance N (spIsoTorus (2 * Mseq k) (Ls_seq k)) (βseq k) (Fseq k α)))) /
          (Mseq k : ℝ))
        atTop (nhds 0)) :
    let Lseq : ℕ → Fin 4 → ℕ := fun k => spIsoTorus (2 * Mseq k) (Ls_seq k)
    let aseq2 : ℕ → ℕ := fun k => min ((2 * mseq k + 1) / 2) (Lseq k 0 - 1)
    let Fext : ∀ k, Option ι → GaugeConfig N (Lseq k) → ℝ := fun k o =>
      match o with
      | none => fun U => zeroSliceOctahedralScalarPlaquette (0 : Site4D (Lseq k))
          (timeShiftConfig ((aseq2 k : ℕ) : ZMod (Lseq k 0)) U)
      | some α => Fseq k α
    let Zext : ℕ → Option ι → ℝ := fun k o =>
      match o with
      | none => (Real.sqrt (osCorrelator N (Lseq k) (βseq k) (Fext k none) 0))⁻¹
      | some α => Zseq k α
    ∃ (φ : ℕ → ℕ) (Γ : Option ι → Option ι → ℕ → ℝ)
      (hΓ : IsJointMultiChannelOSGramFamily Γ)
      (hbd : ∀ o₁ o₂ : Option ι, ∃ B : ℝ, ∀ n : ℕ, |Γ o₁ o₂ n| ≤ B)
      (H_δ H_2δ : ℝ → ℝ) (m_gap : ℝ),
      StrictMono φ ∧
      (∀ (o₁ o₂ : Option ι) (n : ℕ),
        Tendsto
          (fun j =>
            (Zext (φ j) o₁ * Zext (φ j) o₂) *
              osCrossCorrelator N (Lseq (φ j)) (βseq (φ j))
                (Fext (φ j) o₁) (Fext (φ j) o₂) (n * (2 * mseq (φ j))))
          atTop (nhds (Γ o₁ o₂ n))) ∧
      Continuous H_δ ∧
      Continuous H_2δ ∧
      H_δ 0 = 1 ∧
      H_2δ 0 = 1 ∧
      0 < H_δ δ ∧
      Real.exp (-B_step) ≤ H_δ δ ∧
      (∀ t : ℝ, 0 ≤ t →
        Real.exp (-(B_step / δ) * t) ≤ H_δ t ∧
          H_δ t ≤ Real.exp (-((-Real.log q₀) / d_blk) * t)) ∧
      (∀ t : ℝ, 0 ≤ t →
        Real.exp (-(B_step / δ) * t) ≤ H_2δ t ∧
          H_2δ t ≤ Real.exp (-((-Real.log q₀) / d_blk) * t)) ∧
      (∀ T : ℝ, 0 ≤ T → ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop,
        ∀ t ∈ Set.Icc (0 : ℝ) T,
          |posTimeStepCorrelator N (Lseq (φ j)) (βseq (φ j))
            (zeroSliceOctahedralScalarPlaquette 0) (mseq (φ j))
            (twoLoopLatticeSpacing N Λ_L (βseq (φ j))) t - H_δ t| < ε) ∧
      (∀ T : ℝ, 0 ≤ T → ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop,
        ∀ t ∈ Set.Icc (0 : ℝ) T,
          |posTimeStepCorrelator N (Lseq (φ j)) (βseq (φ j))
            (zeroSliceOctahedralScalarPlaquette 0) (2 * mseq (φ j))
            (twoLoopLatticeSpacing N Λ_L (βseq (φ j))) t - H_2δ t| < ε) ∧
      (∀ t : ℝ, 0 ≤ t → H_2δ t = H_δ (t + δ) / H_δ δ) ∧
      (∀ n : ℕ, Γ none none n = H_2δ ((n : ℝ) * (2 * δ))) ∧
      0 < (-Real.log q₀) / d_blk ∧
      (-Real.log q₀) / d_blk ≤ osQuotientSpectralGap hΓ hbd (2 * δ) ∧
      osQuotientSpectralGap hΓ hbd (2 * δ) ≤ m_gap ∧
      m_gap ≤ B_step / δ ∧
      Tendsto (continuumEffectiveMass (2 * δ) (Γ none none)) atTop (nhds m_gap) ∧
      Tendsto (fun t : ℝ => (-Real.log (H_δ t)) / t) atTop (nhds m_gap) ∧
      Tendsto (fun t : ℝ => (-Real.log (H_2δ t)) / t) atTop (nhds m_gap) ∧
      (∀ Δt : ℝ, 0 < Δt →
        Tendsto (continuumEffectiveMass Δt (fun n : ℕ => H_δ ((n : ℝ) * Δt)))
          atTop (nhds m_gap) ∧
        Tendsto (continuumEffectiveMass Δt (fun n : ℕ => H_2δ ((n : ℝ) * Δt)))
          atTop (nhds m_gap)) := by
  intro Lseq aseq2 Fext Zext
  have hN1 : 1 ≤ N := by omega
  rcases exists_subseq_spIso_A1ppCertified_osQuotient_and_continuousTime_massGap_at_twoDelta_of_singleStep
    hN hΛ hδ hd hq_pos hq_lt1 Mseq Ls_seq hLs3 βseq hβ_top hphys_time hphys_space
    mseq hmesh htemp_sched hseq_collar_floor hsingle_step rseq hR_phys Fseq hF Zseq hos_bd huv_os
    with ⟨_, _, _, _, _, _, hB_pos, φ₁, Γ, hΓ, hbd, H_2δ, hφ₁_mono, hconv_Γ,
      _, _, _, _, _, _, _, _, hH2_cont, hH2_0, _, hH2_unif, hΓH2, _, hH2_sand,
      ⟨m_gap, hm_pos, hm_lb, hm_mid, hm_ub, hm_Γ, hm_H2_cont, hm_H2_mesh⟩⟩
  let K_step : ℝ := B_step / δ + 1
  have hK_nn : 0 ≤ K_step := by dsimp [K_step]; positivity
  let aseq : ℕ → ℝ := fun k => twoLoopLatticeSpacing N Λ_L (βseq k)
  have ha0 : Tendsto aseq atTop (nhds 0) :=
    (tendsto_twoLoopLatticeSpacing_zero hN1 hΛ).comp hβ_top
  have ha_pos_ev : ∀ᶠ k in atTop, 0 < aseq k :=
    (hβ_top.eventually_gt_atTop 0).mono fun k hβk => twoLoopLatticeSpacing_pos hN1 hΛ hβk
  have hMa_top : Tendsto (fun k => (Mseq k : ℝ) * aseq k) atTop atTop := by
    rw [Filter.tendsto_atTop]
    intro B
    filter_upwards [hphys_time.eventually_ge_atTop (2 * B)] with k hk
    have hL0 : ((2 * Mseq k : ℕ) : ℝ) * aseq k = 2 * ((Mseq k : ℝ) * aseq k) := by
      push_cast; ring
    linarith
  have hM2_ev : ∀ᶠ k in atTop, 2 ≤ Mseq k := by
    filter_upwards [hMa_top.eventually_ge_atTop 2,
      ha0.eventually (gt_mem_nhds zero_lt_one)] with k hkM hka1
    have hle : (2 : ℝ) ≤ (Mseq k : ℝ) * 1 :=
      le_trans hkM (mul_le_mul_of_nonneg_left (le_of_lt hka1) (Nat.cast_nonneg _))
    exact_mod_cast (show (2 : ℝ) ≤ (Mseq k : ℝ) by linarith)
  have hm1_ev : ∀ᶠ k in atTop, 1 ≤ mseq k := by
    filter_upwards [hmesh.eventually (lt_mem_nhds (half_lt_self hδ)),
      ha0.eventually (gt_mem_nhds (half_pos hδ)), ha_pos_ev] with k hkm hka hkap
    by_contra hlt
    have hm0 : mseq k = 0 := by omega
    rw [hm0, Nat.cast_zero, zero_mul] at hkm
    linarith
  have hsingle_K_ev : ∀ᶠ k in atTop,
      Real.exp (-K_step * twoLoopLatticeSpacing N Λ_L (βseq k)) *
        sliceConnectedCorrelator N (Lseq k) (βseq k)
          (zeroSliceOctahedralScalarPlaquette 0) (mseq k) ≤
      sliceConnectedCorrelator N (Lseq k) (βseq k)
        (zeroSliceOctahedralScalarPlaquette 0) (mseq k + 1) := by
    have hKδ_gt : B_step < K_step * δ := by
      dsimp only [K_step]
      rw [add_mul, div_mul_cancel₀ _ (ne_of_gt hδ), one_mul]
      linarith
    have hK_mesh : Tendsto (fun k => K_step * ((mseq k : ℝ) * aseq k))
        atTop (nhds (K_step * δ)) := hmesh.const_mul K_step
    filter_upwards [hm1_ev, hM2_ev, hβ_top.eventually_gt_atTop 0, hsingle_step,
      hK_mesh.eventually (lt_mem_nhds hKδ_gt)] with k hm1k hM2k hβk hstk hKmk
    let Ck := sliceConnectedCorrelator N (Lseq k) (βseq k) (zeroSliceOctahedralScalarPlaquette 0)
    have hall_pos : ∀ τ : ℕ, 0 < Ck τ :=
      (zeroSliceOctahedralScalarPlaquette_correlator_pos_and_ratio_ge
        (L := Lseq k) hN rfl hM2k (fun _ => hLs3 k) hβk 0).1
    have hm_pos_r : (0 : ℝ) < (mseq k : ℝ) := Nat.cast_pos.mpr hm1k
    have hlog_le : Real.log (Ck (mseq k) / Ck (mseq k + 1)) ≤ K_step * aseq k := by
      have hB_le : B_step ≤ (mseq k : ℝ) * (K_step * aseq k) := by
        dsimp only [aseq] at hKmk ⊢; linarith
      exact le_of_mul_le_mul_left (le_trans hstk hB_le) hm_pos_r
    have hexp_le : Ck (mseq k) / Ck (mseq k + 1) ≤ Real.exp (K_step * aseq k) := by
      rw [← Real.exp_log (div_pos (hall_pos (mseq k)) (hall_pos (mseq k + 1)))]
      exact Real.exp_le_exp.mpr hlog_le
    have hmul_le : Ck (mseq k) ≤ Real.exp (K_step * aseq k) * Ck (mseq k + 1) :=
      (div_le_iff₀ (hall_pos (mseq k + 1))).mp hexp_le
    calc
      Real.exp (-K_step * aseq k) * Ck (mseq k)
          ≤ Real.exp (-K_step * aseq k) * (Real.exp (K_step * aseq k) * Ck (mseq k + 1)) :=
            mul_le_mul_of_nonneg_left hmul_le (le_of_lt (Real.exp_pos _))
      _ = (Real.exp (-K_step * aseq k) * Real.exp (K_step * aseq k)) * Ck (mseq k + 1) := by ring
      _ = Ck (mseq k + 1) := by
            rw [← Real.exp_add, show -K_step * aseq k + K_step * aseq k = 0 by ring,
              Real.exp_zero, one_mul]
  have hφ₁_top : Tendsto φ₁ atTop atTop := hφ₁_mono.tendsto_atTop
  rcases exists_subseq_continuousTime_octahedralPlaquette_massGap_of_spatialCollarVarianceFloor_and_singleStep
    hN hΛ hδ hd hq_pos hq_lt1 hK_nn
    (fun j => Mseq (φ₁ j)) (fun j => Ls_seq (φ₁ j)) (fun j => hLs3 (φ₁ j))
    (fun j => βseq (φ₁ j)) (hβ_top.comp hφ₁_top)
    (hphys_time.comp hφ₁_top) (hphys_space.comp hφ₁_top)
    (fun j => mseq (φ₁ j)) (hmesh.comp hφ₁_top) (htemp_sched.comp hφ₁_top)
    (hφ₁_top.eventually hseq_collar_floor) (hφ₁_top.eventually hsingle_K_ev)
    with ⟨ψ, H_δ, hψ_mono, hH1_cont, hH1_0, _, hH1_unif, hH1_disc, _, hH1_sand,
      ⟨m_gap1, _, _, _, hm_H1_cont, hm_H1_mesh⟩⟩
  let φ : ℕ → ℕ := fun r => φ₁ (ψ r)
  have hφ_mono : StrictMono φ := hφ₁_mono.comp hψ_mono
  have hψ_top : Tendsto ψ atTop atTop := hψ_mono.tendsto_atTop
  have hφ_top : Tendsto φ atTop atTop := hφ_mono.tendsto_atTop
  have hH1_δ_pos : 0 < H_δ δ := (hH1_sand δ (le_of_lt hδ)).1
  have hH2_unif_φ : ∀ T : ℝ, 0 ≤ T → ∀ ε : ℝ, 0 < ε → ∀ᶠ r in atTop,
      ∀ t ∈ Set.Icc (0 : ℝ) T,
        |posTimeStepCorrelator N (Lseq (φ r)) (βseq (φ r))
          (zeroSliceOctahedralScalarPlaquette 0) (2 * mseq (φ r))
          (twoLoopLatticeSpacing N Λ_L (βseq (φ r))) t - H_2δ t| < ε :=
    fun T hT ε hε => hψ_top.eventually (hH2_unif T hT ε hε)
  -- Pointwise shift identity `H_2δ t = H_δ (t + δ) / H_δ δ` for all `t ≥ 0`
  have hshift_id : ∀ t : ℝ, 0 ≤ t → H_2δ t = H_δ (t + δ) / H_δ δ := by
    intro t ht
    have htδ_nn : 0 ≤ t + δ := by linarith
    have hlim_lhs : Tendsto
        (fun r => posTimeStepCorrelator N (Lseq (φ r)) (βseq (φ r))
          (zeroSliceOctahedralScalarPlaquette 0) (2 * mseq (φ r)) (aseq (φ r)) t)
        atTop (nhds (H_2δ t)) := by
      rw [Metric.tendsto_nhds]
      intro ε hε
      filter_upwards [hH2_unif_φ t ht ε hε] with r hr
      rw [Real.dist_eq]
      exact hr t ⟨ht, le_rfl⟩
    have hlim_den : Tendsto
        (fun r =>
          sliceConnectedCorrelator N (Lseq (φ r)) (βseq (φ r))
              (zeroSliceOctahedralScalarPlaquette 0) (2 * mseq (φ r)) /
            sliceConnectedCorrelator N (Lseq (φ r)) (βseq (φ r))
              (zeroSliceOctahedralScalarPlaquette 0) (mseq (φ r)))
        atTop (nhds (H_δ δ)) := by
      have hd1 := hH1_disc 1
      simpa only [Nat.cast_one, one_mul] using hd1
    have hlim_num_base : Tendsto
        (fun r => posTimeStepCorrelator N (Lseq (φ r)) (βseq (φ r))
          (zeroSliceOctahedralScalarPlaquette 0) (mseq (φ r)) (aseq (φ r)) (t + δ))
        atTop (nhds (H_δ (t + δ))) := by
      rw [Metric.tendsto_nhds]
      intro ε hε
      filter_upwards [hH1_unif (t + δ) htδ_nn ε hε] with r hr
      rw [Real.dist_eq]
      exact hr (t + δ) ⟨htδ_nn, le_rfl⟩
    have herr_num : Tendsto
        (fun r =>
          sliceConnectedCorrelator N (Lseq (φ r)) (βseq (φ r))
              (zeroSliceOctahedralScalarPlaquette 0)
              (mseq (φ r) + (mseq (φ r) + Nat.floor (t / aseq (φ r)))) /
            sliceConnectedCorrelator N (Lseq (φ r)) (βseq (φ r))
              (zeroSliceOctahedralScalarPlaquette 0) (mseq (φ r)) -
          posTimeStepCorrelator N (Lseq (φ r)) (βseq (φ r))
            (zeroSliceOctahedralScalarPlaquette 0) (mseq (φ r)) (aseq (φ r)) (t + δ))
        atTop (nhds 0) := by
      have hbd0 : Tendsto
          (fun r => K_step * (|(mseq (φ r) : ℝ) * aseq (φ r) - δ| + 2 * aseq (φ r)))
          atTop (nhds 0) := by
        have hm_abs : Tendsto (fun r => |(mseq (φ r) : ℝ) * aseq (φ r) - δ|) atTop (nhds 0) := by
          have h1 : Tendsto (fun r => (mseq (φ r) : ℝ) * aseq (φ r) - δ) atTop (nhds (δ - δ)) :=
            (hmesh.comp hφ_top).sub tendsto_const_nhds
          rw [sub_self] at h1
          simpa using h1.abs
        have ha2 : Tendsto (fun r => 2 * aseq (φ r)) atTop (nhds 0) := by
          simpa only [Function.comp_apply, mul_zero] using (ha0.comp hφ_top).const_mul 2
        have hsum0 : Tendsto
            (fun r => |(mseq (φ r) : ℝ) * aseq (φ r) - δ| + 2 * aseq (φ r))
            atTop (nhds (0 + 0)) := hm_abs.add ha2
        rw [add_zero] at hsum0
        simpa only [mul_zero] using hsum0.const_mul K_step
      refine squeeze_zero_norm' ?_ hbd0
      have hhor_ev : ∀ᶠ k in atTop,
          2 * mseq k + Nat.floor (t / aseq k) + Nat.floor ((t + δ) / aseq k) + 2 ≤ Mseq k := by
        filter_upwards [hmesh.eventually (gt_mem_nhds (by linarith : δ < δ + 1)),
          ha0.eventually (gt_mem_nhds zero_lt_one),
          hMa_top.eventually_ge_atTop (2 * (δ + 1) + t + (t + δ) + 4),
          ha_pos_ev] with k hkm hka1 hkMa hkap
        have hfl1 : (Nat.floor (t / aseq k) : ℝ) * aseq k ≤ t :=
          (le_div_iff₀ hkap).mp (Nat.floor_le (div_nonneg ht (le_of_lt hkap)))
        have hfl2 : (Nat.floor ((t + δ) / aseq k) : ℝ) * aseq k ≤ t + δ :=
          (le_div_iff₀ hkap).mp (Nat.floor_le (div_nonneg htδ_nn (le_of_lt hkap)))
        have hprod : ((2 * mseq k + Nat.floor (t / aseq k) +
            Nat.floor ((t + δ) / aseq k) + 2 : ℕ) : ℝ) * aseq k ≤ (Mseq k : ℝ) * aseq k := by
          push_cast; rw [add_mul, add_mul, add_mul]; dsimp only [aseq] at *; linarith
        exact_mod_cast le_of_mul_le_mul_right hprod hkap
      filter_upwards [hφ_top.eventually
        (hM2_ev.and ((hβ_top.eventually_gt_atTop 0).and
          (hsingle_K_ev.and (ha_pos_ev.and hhor_ev))))]
        with r ⟨hM2r, hβr, hstr, hkap, hhor⟩
      rw [Real.norm_eq_abs]
      unfold posTimeStepCorrelator
      rw [max_eq_left htδ_nn]
      let Cr := sliceConnectedCorrelator N (Lseq (φ r)) (βseq (φ r))
        (zeroSliceOctahedralScalarPlaquette 0)
      have hCmp : 0 < Cr (mseq (φ r)) :=
        (zeroSliceOctahedralScalarPlaquette_correlator_pos_and_ratio_ge
          (L := Lseq (φ r)) hN rfl hM2r (fun _ => hLs3 (φ r)) hβr 0).1 (mseq (φ r))
      rcases sliceConnectedCorrelator_posTime_uniform_step_and_equicontinuity_of_singleStep
        (L := Lseq (φ r)) rfl hM2r (le_of_lt hβr)
        (isZeroSliceSpatialObservable_zeroSliceOctahedralScalarPlaquette 0)
        (zeroSliceOctahedralScalarPlaquette_gaugeTransform 0)
        (continuous_zeroSliceOctahedralScalarPlaquette 0)
        (mseq (φ r)) hK_nn hkap hCmp hstr with ⟨_, hdisc_v, _⟩
      let d₁ : ℕ := mseq (φ r) + Nat.floor (t / aseq (φ r))
      let d₂ : ℕ := Nat.floor ((t + δ) / aseq (φ r))
      have habs_d :
          |Cr (mseq (φ r) + d₁) / Cr (mseq (φ r)) -
            Cr (mseq (φ r) + d₂) / Cr (mseq (φ r))| ≤
          (K_step * aseq (φ r)) * |(d₁ : ℝ) - (d₂ : ℝ)| := by
        rcases le_total d₁ d₂ with h12 | h21
        · rcases hdisc_v h12 (by omega) with ⟨h0, hle⟩
          rw [abs_of_nonneg h0, abs_sub_comm (d₁ : ℝ) (d₂ : ℝ),
            abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast h12)), ← Nat.cast_sub h12]
          exact hle
        · rcases hdisc_v h21 (by omega) with ⟨h0, hle⟩
          rw [abs_sub_comm, abs_of_nonneg h0,
            abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast h21)), ← Nat.cast_sub h21]
          exact hle
      have hdist_d : |(d₁ : ℝ) - (d₂ : ℝ)| * aseq (φ r) ≤
          |(mseq (φ r) : ℝ) * aseq (φ r) - δ| + 2 * aseq (φ r) := by
        have hlhs : |(d₁ : ℝ) - (d₂ : ℝ)| * aseq (φ r) =
            |(d₁ : ℝ) * aseq (φ r) - (d₂ : ℝ) * aseq (φ r)| := by
          rw [← sub_mul, abs_mul, abs_of_pos hkap]
        rw [hlhs]
        have hd1_r : (d₁ : ℝ) * aseq (φ r) =
            (mseq (φ r) : ℝ) * aseq (φ r) + (Nat.floor (t / aseq (φ r)) : ℝ) * aseq (φ r) := by
          dsimp only [d₁]; push_cast; ring
        have hfl1_le : (Nat.floor (t / aseq (φ r)) : ℝ) * aseq (φ r) ≤ t :=
          (le_div_iff₀ hkap).mp (Nat.floor_le (div_nonneg ht (le_of_lt hkap)))
        have hfl1_gt : t - aseq (φ r) < (Nat.floor (t / aseq (φ r)) : ℝ) * aseq (φ r) := by
          have h := mul_lt_mul_of_pos_right (Nat.lt_floor_add_one (t / aseq (φ r))) hkap
          rw [div_mul_cancel₀ _ (ne_of_gt hkap), add_mul, one_mul] at h
          linarith
        have hfl2_le : (d₂ : ℝ) * aseq (φ r) ≤ t + δ :=
          (le_div_iff₀ hkap).mp (Nat.floor_le (div_nonneg htδ_nn (le_of_lt hkap)))
        have hfl2_gt : (t + δ) - aseq (φ r) < (d₂ : ℝ) * aseq (φ r) := by
          have h := mul_lt_mul_of_pos_right (Nat.lt_floor_add_one ((t + δ) / aseq (φ r))) hkap
          rw [div_mul_cancel₀ _ (ne_of_gt hkap), add_mul, one_mul] at h
          dsimp only [d₂]; linarith
        have hsplit : (d₁ : ℝ) * aseq (φ r) - (d₂ : ℝ) * aseq (φ r) =
            ((mseq (φ r) : ℝ) * aseq (φ r) - δ) +
              (((Nat.floor (t / aseq (φ r)) : ℝ) * aseq (φ r) - t) +
                ((t + δ) - (d₂ : ℝ) * aseq (φ r))) := by
          rw [hd1_r]; ring
        rw [hsplit]
        refine le_trans (abs_add_le _ _) ?_
        have htail : |((Nat.floor (t / aseq (φ r)) : ℝ) * aseq (φ r) - t) +
            ((t + δ) - (d₂ : ℝ) * aseq (φ r))| ≤ 2 * aseq (φ r) :=
          abs_le.mpr ⟨by linarith, by linarith⟩
        linarith
      calc
        |Cr (mseq (φ r) + d₁) / Cr (mseq (φ r)) - Cr (mseq (φ r) + d₂) / Cr (mseq (φ r))|
            ≤ (K_step * aseq (φ r)) * |(d₁ : ℝ) - (d₂ : ℝ)| := habs_d
        _ = K_step * (|(d₁ : ℝ) - (d₂ : ℝ)| * aseq (φ r)) := by ring
        _ ≤ K_step * (|(mseq (φ r) : ℝ) * aseq (φ r) - δ| + 2 * aseq (φ r)) :=
              mul_le_mul_of_nonneg_left hdist_d hK_nn
    have hlim_num : Tendsto
        (fun r =>
          sliceConnectedCorrelator N (Lseq (φ r)) (βseq (φ r))
              (zeroSliceOctahedralScalarPlaquette 0)
              (mseq (φ r) + (mseq (φ r) + Nat.floor (t / aseq (φ r)))) /
            sliceConnectedCorrelator N (Lseq (φ r)) (βseq (φ r))
              (zeroSliceOctahedralScalarPlaquette 0) (mseq (φ r)))
        atTop (nhds (H_δ (t + δ))) := by
      simpa using herr_num.add hlim_num_base
    have hlim_quot := Filter.Tendsto.div hlim_num hlim_den (ne_of_gt hH1_δ_pos)
    have hlim_rhs : Tendsto
        (fun r => posTimeStepCorrelator N (Lseq (φ r)) (βseq (φ r))
          (zeroSliceOctahedralScalarPlaquette 0) (2 * mseq (φ r)) (aseq (φ r)) t)
        atTop (nhds (H_δ (t + δ) / H_δ δ)) := by
      refine hlim_quot.congr' ?_
      filter_upwards [hφ_top.eventually (hM2_ev.and (hβ_top.eventually_gt_atTop 0))]
        with r ⟨hM2r, hβr⟩
      unfold posTimeStepCorrelator
      rw [max_eq_left ht]
      let Cr := sliceConnectedCorrelator N (Lseq (φ r)) (βseq (φ r))
        (zeroSliceOctahedralScalarPlaquette 0)
      have hall_pos : ∀ τ : ℕ, 0 < Cr τ :=
        (zeroSliceOctahedralScalarPlaquette_correlator_pos_and_ratio_ge
          (L := Lseq (φ r)) hN rfl hM2r (fun _ => hLs3 (φ r)) hβr 0).1
      have hCm_ne : Cr (mseq (φ r)) ≠ 0 := ne_of_gt (hall_pos (mseq (φ r)))
      have hC2m_ne : Cr (2 * mseq (φ r)) ≠ 0 := ne_of_gt (hall_pos (2 * mseq (φ r)))
      have hidx_eq : mseq (φ r) + (mseq (φ r) + Nat.floor (t / aseq (φ r))) =
          2 * mseq (φ r) + Nat.floor (t / aseq (φ r)) := by ring
      change (Cr (mseq (φ r) + (mseq (φ r) + Nat.floor (t / aseq (φ r)))) / Cr (mseq (φ r))) /
          (Cr (2 * mseq (φ r)) / Cr (mseq (φ r))) =
        Cr (2 * mseq (φ r) + Nat.floor (t / aseq (φ r))) / Cr (2 * mseq (φ r))
      rw [hidx_eq]
      field_simp [hCm_ne, hC2m_ne]
    exact tendsto_nhds_unique hlim_lhs hlim_rhs
  -- Deduce `m_gap1 = m_gap` by evaluating along `t_n = (n + 1) * δ → +∞`
  have hmgap_eq : m_gap1 = m_gap := by
    let tn : ℕ → ℝ := fun n => ((n + 1 : ℕ) : ℝ) * δ
    have htn_top : Tendsto tn atTop atTop :=
      Filter.Tendsto.atTop_mul_const hδ
        (tendsto_natCast_atTop_atTop.comp (Filter.tendsto_add_atTop_nat 1))
    have hlim2_seq : Tendsto (fun n : ℕ => (-Real.log (H_2δ (tn n))) / tn n)
        atTop (nhds m_gap) := hm_H2_cont.comp htn_top
    have hlim1_shift : Tendsto (fun n : ℕ => (-Real.log (H_δ (tn (n + 1)))) / tn (n + 1))
        atTop (nhds m_gap1) :=
      (hm_H1_cont.comp htn_top).comp (Filter.tendsto_add_atTop_nat 1)
    have hrat_1 : Tendsto (fun n : ℕ => ((n + 2 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ))
        atTop (nhds 1) := by
      have hfn : ∀ᶠ n : ℕ in atTop,
          ((n + 2 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ) = 1 + 1 / ((n + 1 : ℕ) : ℝ) := by
        refine Filter.Eventually.of_forall fun n => ?_
        have hne : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        push_cast; field_simp [hne]; ring
      refine Tendsto.congr' (hfn.mono fun _ h => h.symm) ?_
      have hinv : Tendsto (fun n : ℕ => 1 / ((n + 1 : ℕ) : ℝ)) atTop (nhds 0) := by
        have h1 : Tendsto (fun n : ℕ => (((n + 1 : ℕ) : ℝ))⁻¹) atTop (nhds 0) :=
          tendsto_inv_atTop_zero.comp
            (tendsto_natCast_atTop_atTop.comp (Filter.tendsto_add_atTop_nat 1))
        simpa only [one_div] using h1
      simpa using tendsto_const_nhds.add hinv
    have htail_0 : Tendsto (fun n : ℕ => Real.log (H_δ δ) / tn n) atTop (nhds 0) := by
      have hinv : Tendsto (fun n : ℕ => (tn n)⁻¹) atTop (nhds 0) :=
        tendsto_inv_atTop_zero.comp htn_top
      have hfn : (fun n : ℕ => Real.log (H_δ δ) / tn n) =
          fun n => Real.log (H_δ δ) * (tn n)⁻¹ := by
        funext n; ring
      rw [hfn]
      simpa only [mul_zero] using hinv.const_mul (Real.log (H_δ δ))
    have hcomb : Tendsto
        (fun n : ℕ =>
          ((-Real.log (H_δ (tn (n + 1)))) / tn (n + 1)) *
            (((n + 2 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ)) +
          Real.log (H_δ δ) / tn n)
        atTop (nhds m_gap1) := by
      simpa using (hlim1_shift.mul hrat_1).add htail_0
    have hcomb_eq : Tendsto (fun n : ℕ => (-Real.log (H_2δ (tn n))) / tn n)
        atTop (nhds m_gap1) := by
      refine hcomb.congr' (Filter.Eventually.of_forall fun n => ?_)
      have htn_pos : 0 < tn n := by dsimp [tn]; positivity
      have htn1_pos : 0 < tn (n + 1) := by dsimp [tn]; positivity
      have htn_shift : tn n + δ = tn (n + 1) := by dsimp [tn]; push_cast; ring
      dsimp only
      rw [hshift_id (tn n) (le_of_lt htn_pos), htn_shift]
      have hnum_pos : 0 < H_δ (tn (n + 1)) := (hH1_sand (tn (n + 1)) (le_of_lt htn1_pos)).1
      rw [Real.log_div (ne_of_gt hnum_pos) (ne_of_gt hH1_δ_pos)]
      have hn1_ne : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      have hn2_ne : ((n + 2 : ℕ) : ℝ) ≠ 0 := by positivity
      have hδ_ne : δ ≠ 0 := ne_of_gt hδ
      dsimp only [tn]
      field_simp [hn1_ne, hn2_ne, hδ_ne]
      ring
    exact tendsto_nhds_unique hcomb_eq hlim2_seq
  rw [hmgap_eq] at hm_H1_cont hm_H1_mesh
  -- Quantitative sharp lower bound `exp(-(B_step / δ) * t) ≤ H_δ t` for all `t ≥ 0`
  -- and `exp(-B_step) ≤ H_δ δ`
  have hH1_sharp_lb : ∀ t : ℝ, 0 ≤ t → Real.exp (-(B_step / δ) * t) ≤ H_δ t := by
    intro t ht
    have hlim_rhs : Tendsto
        (fun r => posTimeStepCorrelator N (Lseq (φ r)) (βseq (φ r))
          (zeroSliceOctahedralScalarPlaquette 0) (mseq (φ r)) (aseq (φ r)) t)
        atTop (nhds (H_δ t)) := by
      rw [Metric.tendsto_nhds]
      intro ε hε
      filter_upwards [hH1_unif t ht ε hε] with r hr
      rw [Real.dist_eq]
      exact hr t ⟨ht, le_rfl⟩
    have hlim_lhs : Tendsto
        (fun r => Real.exp (-(B_step / ((mseq (φ r) : ℝ) * aseq (φ r))) * t))
        atTop (nhds (Real.exp (-(B_step / δ) * t))) := by
      have hdiv : Tendsto (fun r => B_step / ((mseq (φ r) : ℝ) * aseq (φ r)))
          atTop (nhds (B_step / δ)) :=
        tendsto_const_nhds.div (hmesh.comp hφ_top) (ne_of_gt hδ)
      exact Real.continuous_exp.continuousAt.tendsto.comp ((hdiv.neg).mul_const t)
    have hhor_t : ∀ᶠ k in atTop, mseq k + Nat.floor (t / aseq k) ≤ Mseq k := by
      filter_upwards [hmesh.eventually (gt_mem_nhds (by linarith : δ < δ + 1)),
        ha0.eventually (gt_mem_nhds zero_lt_one),
        hMa_top.eventually_ge_atTop ((δ + 1) + t + 2),
        ha_pos_ev] with k hkm _ hkMa hkap
      have hfl : (Nat.floor (t / aseq k) : ℝ) * aseq k ≤ t :=
        (le_div_iff₀ hkap).mp (Nat.floor_le (div_nonneg ht (le_of_lt hkap)))
      have hprod : ((mseq k + Nat.floor (t / aseq k) : ℕ) : ℝ) * aseq k ≤
          (Mseq k : ℝ) * aseq k := by
        push_cast; rw [add_mul]; dsimp only [aseq] at *; linarith
      exact_mod_cast le_of_mul_le_mul_right hprod hkap
    refine le_of_tendsto_of_tendsto hlim_lhs hlim_rhs ?_
    filter_upwards [hφ_top.eventually
      (hm1_ev.and (hM2_ev.and ((hβ_top.eventually_gt_atTop 0).and
        (hsingle_step.and (ha_pos_ev.and hhor_t)))))]
      with r ⟨hm1r, hM2r, hβr, hstr, hkap, hhor⟩
    unfold posTimeStepCorrelator
    rw [max_eq_left ht]
    let Cr := sliceConnectedCorrelator N (Lseq (φ r)) (βseq (φ r))
      (zeroSliceOctahedralScalarPlaquette 0)
    have hall_pos : ∀ τ : ℕ, 0 < Cr τ :=
      (zeroSliceOctahedralScalarPlaquette_correlator_pos_and_ratio_ge
        (L := Lseq (φ r)) hN rfl hM2r (fun _ => hLs3 (φ r)) hβr 0).1
    have hmr_pos : (0 : ℝ) < (mseq (φ r) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hlog_le : Real.log (Cr (mseq (φ r)) / Cr (mseq (φ r) + 1)) ≤
        B_step / (mseq (φ r) : ℝ) := by
      refine (le_div_iff₀ hmr_pos).mpr ?_
      linarith
    have hstep_r : Real.exp (-(B_step / (mseq (φ r) : ℝ))) * Cr (mseq (φ r)) ≤
        Cr (mseq (φ r) + 1) := by
      have hexp_le : Cr (mseq (φ r)) / Cr (mseq (φ r) + 1) ≤
          Real.exp (B_step / (mseq (φ r) : ℝ)) := by
        rw [← Real.exp_log (div_pos (hall_pos _) (hall_pos _))]
        exact Real.exp_le_exp.mpr hlog_le
      have hmul1 : Cr (mseq (φ r)) ≤
          Real.exp (B_step / (mseq (φ r) : ℝ)) * Cr (mseq (φ r) + 1) :=
        (div_le_iff₀ (hall_pos _)).mp hexp_le
      calc
        Real.exp (-(B_step / (mseq (φ r) : ℝ))) * Cr (mseq (φ r))
            ≤ Real.exp (-(B_step / (mseq (φ r) : ℝ))) *
                (Real.exp (B_step / (mseq (φ r) : ℝ)) * Cr (mseq (φ r) + 1)) :=
              mul_le_mul_of_nonneg_left hmul1 (le_of_lt (Real.exp_pos _))
        _ = (Real.exp (-(B_step / (mseq (φ r) : ℝ))) *
              Real.exp (B_step / (mseq (φ r) : ℝ))) * Cr (mseq (φ r) + 1) := by ring
        _ = Cr (mseq (φ r) + 1) := by
              rw [← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
    have hpow_ge := (sliceConnectedCorrelator_ge_pow_posTime_unit_ratio
      (L := Lseq (φ r)) rfl hM2r (le_of_lt hβr)
      (isZeroSliceSpatialObservable_zeroSliceOctahedralScalarPlaquette 0)
      (zeroSliceOctahedralScalarPlaquette_gaugeTransform 0)
      (continuous_zeroSliceOctahedralScalarPlaquette 0)
      (Real.exp_pos _) (hall_pos (mseq (φ r))) hstep_r
      (Nat.floor (t / aseq (φ r))) hhor).2.2
    have hdiv_ge : (Real.exp (-(B_step / (mseq (φ r) : ℝ)))) ^ (Nat.floor (t / aseq (φ r))) ≤
        Cr (mseq (φ r) + Nat.floor (t / aseq (φ r))) / Cr (mseq (φ r)) :=
      (le_div_iff₀ (hall_pos (mseq (φ r)))).mpr hpow_ge
    rw [← Real.exp_nat_mul] at hdiv_ge
    refine le_trans (Real.exp_le_exp.mpr ?_) hdiv_ge
    have hfl_le : (Nat.floor (t / aseq (φ r)) : ℝ) ≤ t / aseq (φ r) :=
      Nat.floor_le (div_nonneg ht (le_of_lt hkap))
    have hB_div_nn : 0 ≤ B_step / (mseq (φ r) : ℝ) :=
      div_nonneg (le_of_lt hB_pos) (le_of_lt hmr_pos)
    have hmul_fl : (Nat.floor (t / aseq (φ r)) : ℝ) * (B_step / (mseq (φ r) : ℝ)) ≤
        (t / aseq (φ r)) * (B_step / (mseq (φ r) : ℝ)) :=
      mul_le_mul_of_nonneg_right hfl_le hB_div_nn
    have hrew : (t / aseq (φ r)) * (B_step / (mseq (φ r) : ℝ)) =
        (B_step / ((mseq (φ r) : ℝ) * aseq (φ r))) * t := by
      have hm_ne : (mseq (φ r) : ℝ) ≠ 0 := ne_of_gt hmr_pos
      have ha_ne : aseq (φ r) ≠ 0 := ne_of_gt hkap
      field_simp [hm_ne, ha_ne]
    rw [hrew] at hmul_fl
    linarith
  have hH1_δ_ge : Real.exp (-B_step) ≤ H_δ δ := by
    have h := hH1_sharp_lb δ (le_of_lt hδ)
    have hexp_eq : -(B_step / δ) * δ = -B_step := by
      have hδ_ne : δ ≠ 0 := ne_of_gt hδ
      field_simp [hδ_ne]
    rwa [hexp_eq] at h
  exact ⟨φ, Γ, hΓ, hbd, H_δ, H_2δ, m_gap, hφ_mono,
    fun o₁ o₂ n => (hconv_Γ o₁ o₂ n).comp hψ_top,
    hH1_cont, hH2_cont, hH1_0, hH2_0, hH1_δ_pos, hH1_δ_ge,
    fun t ht => ⟨hH1_sharp_lb t ht, (hH1_sand t ht).2.2⟩,
    fun t ht => ⟨(hH2_sand t ht).2.1, (hH2_sand t ht).2.2⟩,
    hH1_unif, hH2_unif_φ, hshift_id, hΓH2,
    hm_pos, hm_lb, hm_mid, hm_ub, hm_Γ, hm_H1_cont, hm_H2_cont,
    fun Δt hΔt => ⟨hm_H1_mesh Δt hΔt, hm_H2_mesh Δt hΔt⟩⟩

/-! ## Section 16: Exact Past-Algebra Per-Rung Variance-Contraction Equivalence & Ceiling,
and All-Coupling (`β ≥ 0`) 4D-Volume-Uniform Polynomial `Ω((1 + β)^{-3})` Dyson–Schwinger
Conditional-Gibbs & Plaquette/Clover Variance Coercivity (`e^{-12β}`-Free) -/

/-- **Exact Equivalence Between the One-Rung Past-Algebra Conditional-Variance Floor and
One-Step Folded-Transfer Variance Contraction**:
For every rung `m < M` on `L 0 = 2 * M`, coupling `β ∈ ℝ`, and constant `η ∈ ℝ`, the one-rung
conditional-variance floor `η * Var_β(g) ≤ ⟨(g - foldedTransfer M m β g)²⟩_β` across continuous
gauge-invariant observables on `IsPastFoldedLink M m` holds **if and only if** the one-step folded
transfer operator contracts Wilson variance by `(1 - η)` across that same past-observable class:
`Var_β(foldedTransfer M m β g) ≤ (1 - η) * Var_β(g)`. At `η = 2 * γ_phys * a`, this makes explicit
that `hrung` in `hasSpatialCollarConditionalVarianceFloor_of_spacingScaledPerRungFloor` already
encodes a one-step folded-transfer spectral gap of order `γ_phys * a` on the gauge-invariant past
algebra (not a weaker open hypothesis than physical-thickness slab contraction). -/
theorem perRungConditionalVarianceFloor_iff_foldedTransferVarianceContraction
    {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] {M m : ℕ}
    (heven : L 0 = 2 * M) (hm_lt : m < M) (β η : ℝ) :
    (∀ (g : GaugeConfig N L → ℝ), Continuous g →
      (∀ (γ : Site4D L → SUN N) (U : GaugeConfig N L), g (gaugeTransform γ U) = g U) →
      (∀ U₁ U₂ : GaugeConfig N L,
        (∀ e : Link4D L, IsPastFoldedLink M m e → U₁ e = U₂ e) → g U₁ = g U₂) →
      η * wilsonVariance N L β g ≤
        wilsonExpectation N L β (fun U => (g U - foldedTransfer M m β g U) ^ 2)) ↔
    (∀ (g : GaugeConfig N L → ℝ), Continuous g →
      (∀ (γ : Site4D L → SUN N) (U : GaugeConfig N L), g (gaugeTransform γ U) = g U) →
      (∀ U₁ U₂ : GaugeConfig N L,
        (∀ e : Link4D L, IsPastFoldedLink M m e → U₁ e = U₂ e) → g U₁ = g U₂) →
      wilsonVariance N L β (foldedTransfer M m β g) ≤ (1 - η) * wilsonVariance N L β g) := by
  constructor
  · intro hfl g hg hgg hg_past
    have hpyth := wilsonVariance_foldedTransfer_pythagoras heven hm_lt β hg hg_past
    have h := hfl g hg hgg hg_past
    linarith
  · intro hcon g hg hgg hg_past
    have hpyth := wilsonVariance_foldedTransfer_pythagoras heven hm_lt β hg hg_past
    have h := hcon g hg hgg hg_past
    linarith

/-- **Conditional Consistency Ceiling on Uniform Past-Algebra Per-Rung Floors Under `hsingle_step`**:
Aligns the exact past-measurable quantifier (`∀ m < Mseq k` on `IsPastFoldedLink (Mseq k) m`) of
`hrung` with the conditional weak-coupling `O(a(β_k))` ceiling under `hsingle_step` and
`htemp_sched`: whenever `(ηseq k) * Var_{β_k}(g) ≤ ⟨(g - foldedTransfer (Mseq k) m (βseq k) g)²⟩`
(`0 ≤ ηseq k < 1`) holds across all rungs `m < Mseq k`, composing two consecutive rungs (`ℓ₀ = 2`)
forces `ηseq k ≤ ((2 * B_step) / δ + ε) * a(βseq k) → 0`—and in particular, any spacing-scaled
floor `2 * γ_phys * a(βseq k) ≤ ηseq k` satisfies the sharp inequality `γ_phys ≤ B_step / δ`. -/
theorem pastPerRungFloor_ceiling_of_singleStep
    {N : ℕ} (hN : 2 ≤ N) {Λ_L δ B_step : ℝ}
    (hΛ : 0 < Λ_L) (hδ : 0 < δ)
    (Lseq : ℕ → Fin 4 → ℕ) [∀ k μ, NeZero (Lseq k μ)]
    (Mseq : ℕ → ℕ) (heven : ∀ k, Lseq k 0 = 2 * Mseq k)
    (hLs : ∀ k (i : Fin 3), 3 ≤ Lseq k i.succ)
    (βseq : ℕ → ℝ) (hβ_top : Tendsto βseq atTop atTop)
    (xseq : ∀ k, Site4D (Lseq k))
    (mseq : ℕ → ℕ)
    (hmesh : Tendsto (fun k => (mseq k : ℝ) * twoLoopLatticeSpacing N Λ_L (βseq k))
      atTop (nhds δ))
    (htemp_sched : Tendsto
      (fun k => ((mseq k : ℝ) ^ 2 * βseq k) / (Mseq k : ℝ))
      atTop (nhds 0))
    (hsingle_step : ∀ᶠ k in atTop,
      (mseq k : ℝ) *
        Real.log
          (sliceConnectedCorrelator N (Lseq k) (βseq k)
              (zeroSliceOctahedralScalarPlaquette (xseq k)) (mseq k) /
            sliceConnectedCorrelator N (Lseq k) (βseq k)
              (zeroSliceOctahedralScalarPlaquette (xseq k)) (mseq k + 1)) ≤
      B_step)
    (ηseq : ℕ → ℝ)
    (hη_bounds : ∀ᶠ k in atTop, 0 ≤ ηseq k ∧ ηseq k < 1)
    (hrung_ev : ∀ᶠ k in atTop, ∀ m : ℕ, m < Mseq k →
      ∀ (g : GaugeConfig N (Lseq k) → ℝ), Continuous g →
        (∀ (γ : Site4D (Lseq k) → SUN N) (U : GaugeConfig N (Lseq k)),
          g (gaugeTransform γ U) = g U) →
        (∀ U₁ U₂ : GaugeConfig N (Lseq k),
          (∀ e : Link4D (Lseq k), IsPastFoldedLink (Mseq k) m e → U₁ e = U₂ e) →
            g U₁ = g U₂) →
        (ηseq k) * wilsonVariance N (Lseq k) (βseq k) g ≤
          wilsonExpectation N (Lseq k) (βseq k)
            (fun U => (g U - foldedTransfer (Mseq k) m (βseq k) g U) ^ 2)) :
    (∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop,
      ηseq k ≤ (((2 * B_step) / δ + ε) * twoLoopLatticeSpacing N Λ_L (βseq k))) ∧
      Tendsto ηseq atTop (nhds 0) ∧
      (∀ γ_phys : ℝ,
        (∀ᶠ k in atTop, 2 * γ_phys * twoLoopLatticeSpacing N Λ_L (βseq k) ≤ ηseq k) →
        γ_phys ≤ B_step / δ) := by
  have hN1 : 1 ≤ N := by omega
  let aseq : ℕ → ℝ := fun k => twoLoopLatticeSpacing N Λ_L (βseq k)
  have ha0 : Tendsto aseq atTop (nhds 0) :=
    (tendsto_twoLoopLatticeSpacing_zero hN1 hΛ).comp hβ_top
  have ha_pos_ev : ∀ᶠ k in atTop, 0 < aseq k :=
    (hβ_top.eventually_gt_atTop 0).mono fun k hβk => twoLoopLatticeSpacing_pos hN1 hΛ hβk
  have hM_pos : ∀ k, 1 ≤ Mseq k := by
    intro k
    have hne : Lseq k 0 ≠ 0 := NeZero.ne (Lseq k 0)
    rw [heven k] at hne; omega
  have hm1_ev : ∀ᶠ k in atTop, 1 ≤ mseq k := by
    filter_upwards [hmesh.eventually (lt_mem_nhds (half_lt_self hδ)),
      ha0.eventually (gt_mem_nhds (half_pos hδ)), ha_pos_ev] with k hkm _ _
    by_contra hlt
    have hm0 : mseq k = 0 := by omega
    rw [hm0, Nat.cast_zero, zero_mul] at hkm; linarith
  have hM_top : Tendsto (fun k => (Mseq k : ℝ)) atTop atTop := by
    rw [Filter.tendsto_atTop]
    intro B
    let B' : ℝ := max B 1
    filter_upwards [hm1_ev, hβ_top.eventually_ge_atTop 1,
      htemp_sched.eventually (gt_mem_nhds (div_pos zero_lt_one (by positivity : (0 : ℝ) < B' + 1)))]
      with k hm1k hβ1 htk
    have hMp : (0 : ℝ) < (Mseq k : ℝ) := Nat.cast_pos.mpr (hM_pos k)
    have hm_ge1 : (1 : ℝ) ≤ (mseq k : ℝ) := Nat.one_le_cast.mpr hm1k
    have hnum_ge1 : (1 : ℝ) ≤ (mseq k : ℝ) ^ 2 * βseq k := by nlinarith
    have hmul1 : ((mseq k : ℝ) ^ 2 * βseq k) < (1 / (B' + 1)) * (Mseq k : ℝ) :=
      (div_lt_iff₀ hMp).mp htk
    have h := mul_lt_mul_of_pos_left (lt_of_le_of_lt hnum_ge1 hmul1)
      (by positivity : (0 : ℝ) < B' + 1)
    have hne : B' + 1 ≠ 0 := by positivity
    have hrw : (B' + 1) * ((1 / (B' + 1)) * (Mseq k : ℝ)) = (Mseq k : ℝ) := by field_simp [hne]
    rw [hrw] at h
    have hleB : B ≤ B' := le_max_left B 1
    linarith
  have hm_div_M : Tendsto (fun k => (mseq k : ℝ) / (Mseq k : ℝ)) atTop (nhds 0) := by
    refine squeeze_zero_norm' ?_ htemp_sched
    filter_upwards [hm1_ev, hβ_top.eventually_ge_atTop 1] with k hm1k hβ1
    have hMp : (0 : ℝ) ≤ (Mseq k : ℝ) := Nat.cast_nonneg (Mseq k)
    have hm_ge1 : (1 : ℝ) ≤ (mseq k : ℝ) := Nat.one_le_cast.mpr hm1k
    rw [Real.norm_of_nonneg (div_nonneg (by linarith) hMp)]
    exact div_le_div_of_nonneg_right (by nlinarith) hMp
  set C_const : ℝ := (144 * (2 + 768 * (N : ℝ) ^ 6)) / haarTraceVariance N
  have hC_pos : 0 < C_const := div_pos (by positivity) (haarTraceVariance_pos hN)
  let K_k : ℕ → ℝ := fun k =>
    (144 * Real.exp (156 * βseq k) * (2 + 768 * (N : ℝ) ^ 6 / (βseq k) ^ 4)) /
      haarTraceVariance N
  let E_k : ℕ → ℝ := fun k =>
    (((2 * mseq k : ℕ) : ℝ) ^ 2 * Real.log (K_k k)) /
      ((((Mseq k / 2) * 2 - 2 * mseq k : ℕ) : ℝ))
  have hgeom_ev : ∀ᶠ k in atTop,
      2 ≤ Mseq k ∧ 4 * mseq k ≤ (Mseq k / 2) * 2 ∧
        (Mseq k : ℝ) / 2 ≤ (((Mseq k / 2) * 2 - 2 * mseq k : ℕ) : ℝ) := by
    filter_upwards [hM_top.eventually_ge_atTop 12,
      hm_div_M.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 16))] with k hMk hratk
    have hMp : (0 : ℝ) < (Mseq k : ℝ) := Nat.cast_pos.mpr (hM_pos k)
    have hm_lt : (mseq k : ℝ) < (Mseq k : ℝ) / 16 := by
      have h1 := (div_lt_iff₀ hMp).mp hratk; linarith
    have hdiv_ge : (Mseq k : ℝ) - 2 ≤ (((Mseq k / 2) * 2 : ℕ) : ℝ) := by
      have hnat : Mseq k ≤ (Mseq k / 2) * 2 + 2 := by omega
      have hcast : (Mseq k : ℝ) ≤ (((Mseq k / 2) * 2 : ℕ) : ℝ) + 2 := by exact_mod_cast hnat
      linarith
    have h4m_real : ((4 * mseq k : ℕ) : ℝ) ≤ (((Mseq k / 2) * 2 : ℕ) : ℝ) := by
      have h4c : ((4 * mseq k : ℕ) : ℝ) = 4 * (mseq k : ℝ) := by push_cast; ring
      linarith
    have h4m_nat : 4 * mseq k ≤ (Mseq k / 2) * 2 := by exact_mod_cast h4m_real
    have h2m_le : 2 * mseq k ≤ (Mseq k / 2) * 2 := by omega
    have hsub_cast : ((((Mseq k / 2) * 2 - 2 * mseq k : ℕ) : ℝ)) =
        (((Mseq k / 2) * 2 : ℕ) : ℝ) - 2 * (mseq k : ℝ) := by
      rw [Nat.cast_sub h2m_le]; push_cast; ring
    have hM2 : 2 ≤ Mseq k := by
      have hMc : (2 : ℝ) ≤ (Mseq k : ℝ) := by linarith
      exact_mod_cast hMc
    refine ⟨hM2, h4m_nat, ?_⟩
    rw [hsub_cast]; linarith
  have hE0 : Tendsto E_k atTop (nhds 0) := by
    let c_big : ℝ := 8 * (|Real.log C_const| + 156)
    have hmul0 : Tendsto (fun k => c_big * (((mseq k : ℝ) ^ 2 * βseq k) / (Mseq k : ℝ)))
        atTop (nhds 0) := by
      simpa only [mul_zero] using htemp_sched.const_mul c_big
    refine squeeze_zero_norm' ?_ hmul0
    filter_upwards [hgeom_ev, hβ_top.eventually_ge_atTop 1] with k ⟨_, _, hden_ge⟩ hβ1
    have hMp : (0 : ℝ) < (Mseq k : ℝ) := Nat.cast_pos.mpr (hM_pos k)
    have hden_pos : (0 : ℝ) < ((((Mseq k / 2) * 2 - 2 * mseq k : ℕ) : ℝ)) := by linarith
    have hβ4_ge1 : (1 : ℝ) ≤ (βseq k) ^ 4 := one_le_pow₀ hβ1
    have h768_le : 768 * (N : ℝ) ^ 6 / (βseq k) ^ 4 ≤ 768 * (N : ℝ) ^ 6 :=
      div_le_self (by positivity) hβ4_ge1
    have hv_pos : 0 < haarTraceVariance N := haarTraceVariance_pos hN
    have hKk_ge1 : 1 ≤ K_k k := by
      dsimp only [K_k]
      rw [one_le_div hv_pos]
      have hv_le144 : haarTraceVariance N ≤ 144 := by
        have h0 := zeroSliceOctahedralScalarPlaquette_correlator_zero_ge_volumeUniform
          hN (by have := hM_pos k; rw [heven k]; omega : 2 ≤ Lseq k 0)
          (hLs k) (le_refl (0 : ℝ)) (xseq k)
        have htr := le_trans h0.1 h0.2
        have hex0 : Real.exp (-12 * (0 : ℝ)) = 1 := by norm_num
        rw [hex0] at htr; linarith
      have hex1 : (1 : ℝ) ≤ Real.exp (156 * βseq k) := Real.one_le_exp (by linarith)
      have h2 : (2 : ℝ) ≤ 2 + 768 * (N : ℝ) ^ 6 / (βseq k) ^ 4 :=
        le_add_of_nonneg_right (by positivity)
      nlinarith
    have hKk_le : K_k k ≤ C_const * Real.exp (156 * βseq k) := by
      dsimp only [K_k, C_const]
      have hrw : (144 * (2 + 768 * (N : ℝ) ^ 6)) / haarTraceVariance N *
          Real.exp (156 * βseq k) =
          (144 * Real.exp (156 * βseq k) * (2 + 768 * (N : ℝ) ^ 6)) /
            haarTraceVariance N := by ring
      rw [hrw]
      refine div_le_div_of_nonneg_right ?_ (le_of_lt hv_pos)
      have hfac_nn : 0 ≤ 144 * Real.exp (156 * βseq k) := by positivity
      nlinarith
    have hlogK_nn : 0 ≤ Real.log (K_k k) := Real.log_nonneg hKk_ge1
    have hlogK_le : Real.log (K_k k) ≤ (|Real.log C_const| + 156) * βseq k := by
      calc
        Real.log (K_k k) ≤ Real.log (C_const * Real.exp (156 * βseq k)) :=
          Real.log_le_log (by linarith) hKk_le
        _ = Real.log C_const + 156 * βseq k := by
          rw [Real.log_mul (ne_of_gt hC_pos) (ne_of_gt (Real.exp_pos _)), Real.log_exp]
        _ ≤ |Real.log C_const| + 156 * βseq k := by linarith [le_abs_self (Real.log C_const)]
        _ ≤ (|Real.log C_const| + 156) * βseq k := by
          nlinarith [abs_nonneg (Real.log C_const)]
    have hEk_nn : 0 ≤ E_k k := by
      dsimp only [E_k]
      exact div_nonneg (mul_nonneg (sq_nonneg _) hlogK_nn) (le_of_lt hden_pos)
    rw [Real.norm_of_nonneg hEk_nn]
    have hnum_le : (((2 * mseq k : ℕ) : ℝ) ^ 2 * Real.log (K_k k)) ≤
        4 * (mseq k : ℝ) ^ 2 * ((|Real.log C_const| + 156) * βseq k) := by
      have h2c : (((2 * mseq k : ℕ) : ℝ) ^ 2) = 4 * (mseq k : ℝ) ^ 2 := by push_cast; ring
      rw [h2c]; exact mul_le_mul_of_nonneg_left hlogK_le (by positivity)
    calc
      E_k k ≤ (4 * (mseq k : ℝ) ^ 2 * ((|Real.log C_const| + 156) * βseq k)) /
          ((((Mseq k / 2) * 2 - 2 * mseq k : ℕ) : ℝ)) :=
        div_le_div_of_nonneg_right hnum_le (le_of_lt hden_pos)
      _ ≤ (4 * (mseq k : ℝ) ^ 2 * ((|Real.log C_const| + 156) * βseq k)) /
          ((Mseq k : ℝ) / 2) :=
        div_le_div_of_nonneg_left
          (by nlinarith [abs_nonneg (Real.log C_const), sq_nonneg (mseq k : ℝ)])
          (half_pos hMp) hden_ge
      _ = c_big * (((mseq k : ℝ) ^ 2 * βseq k) / (Mseq k : ℝ)) := by
        dsimp only [c_big]
        have hM_ne : (Mseq k : ℝ) ≠ 0 := ne_of_gt hMp
        field_simp [hM_ne]; ring
  have hfin_ev : ∀ᶠ k in atTop,
      0 ≤ ηseq k ∧ ηseq k ≤ (2 * B_step + E_k k) / (mseq k : ℝ) := by
    filter_upwards [hη_bounds, hrung_ev, hgeom_ev, hm1_ev,
      hβ_top.eventually_gt_atTop 0, hsingle_step]
      with k ⟨hη_nn, hη_lt1⟩ hrungk ⟨hM2k, h4mk, _⟩ hm1k hβk hstk
    have hq_pos : 0 < 1 - ηseq k := by linarith
    have hq_le1 : 1 - ηseq k ≤ 1 := by linarith
    have hcol2 : ∀ s : ℕ, (s + 1) * 2 ≤ Mseq k →
        HasSpatialCollarConditionalVarianceFloor N (Lseq k) (Mseq k)
          (s * 2) 2 (βseq k) (1 - ηseq k) := by
      intro s hsM h hh hhg hh_bd
      have hh_past : ∀ U₁ U₂ : GaugeConfig N (Lseq k),
          (∀ e : Link4D (Lseq k), IsPastFoldedLink (Mseq k) (s * 2) e → U₁ e = U₂ e) →
            h U₁ = h U₂ :=
        fun _ _ heq => hh_bd _ _ fun e he => heq e he.isPastFoldedLink
      exact (wilsonVariance_beyondUnitStep_and_slabContraction_of_perRungFloor
        (heven k) (by decide : 1 ≤ 2) (by omega : s * 2 + 2 ≤ Mseq k)
        hη_nn (le_of_lt hη_lt1)
        (fun m _ hm_hi => hrungk m (by omega)) hh hhg hh_past).2.2.1
    have hlogq := ((fixedThickness_and_evenPosition_collarOnly_varianceRatio_le_of_singleStep
      hN (heven k) hM2k (hLs k) (le_refl 2) hm1k h4mk hβk hq_pos hq_le1
      (xseq k) hstk).1 hcol2).1
    have hη_le_log : ηseq k ≤ -Real.log (1 - ηseq k) := by
      have hexp : 1 - ηseq k ≤ Real.exp (-ηseq k) := by
        have h := Real.add_one_le_exp (-ηseq k); linarith
      have hlog := Real.log_le_log hq_pos hexp
      rw [Real.log_exp] at hlog; linarith
    have hm_ne : (mseq k : ℝ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr hm1k)
    have hrw2 : (((2 : ℕ) : ℝ) * (2 * B_step + E_k k)) / (2 * (mseq k : ℝ)) =
        (2 * B_step + E_k k) / (mseq k : ℝ) := by
      push_cast; field_simp [hm_ne]
    rw [hrw2] at hlogq
    exact ⟨hη_nn, le_trans hη_le_log hlogq⟩
  have hratio_lim :
      Tendsto (fun k => (2 * B_step + E_k k) / ((mseq k : ℝ) * aseq k))
        atTop (nhds ((2 * B_step) / δ)) := by
    have hnum_lim : Tendsto (fun k => 2 * B_step + E_k k) atTop (nhds (2 * B_step)) := by
      simpa only [add_zero] using tendsto_const_nhds.add hE0
    exact hnum_lim.div hmesh (ne_of_gt hδ)
  have hrate : ∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop,
      ηseq k ≤ (((2 * B_step) / δ + ε) * aseq k) := by
    intro ε hε
    filter_upwards [hfin_ev, hm1_ev, ha_pos_ev,
      hratio_lim.eventually (gt_mem_nhds (by linarith :
        (2 * B_step) / δ < (2 * B_step) / δ + ε))]
      with k ⟨_, hle_k⟩ hm1k hkap hrat_lt
    have hm_ne : (mseq k : ℝ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr hm1k)
    have ha_ne : aseq k ≠ 0 := ne_of_gt hkap
    have hrw : (2 * B_step + E_k k) / (mseq k : ℝ) =
        ((2 * B_step + E_k k) / ((mseq k : ℝ) * aseq k)) * aseq k := by
      field_simp [hm_ne, ha_ne]
    calc
      ηseq k ≤ (2 * B_step + E_k k) / (mseq k : ℝ) := hle_k
      _ = ((2 * B_step + E_k k) / ((mseq k : ℝ) * aseq k)) * aseq k := hrw
      _ ≤ (((2 * B_step) / δ + ε) * aseq k) :=
            mul_le_mul_of_nonneg_right (le_of_lt hrat_lt) (le_of_lt hkap)
  refine ⟨hrate, ?_, ?_⟩
  · have hup0 : Tendsto (fun k => (((2 * B_step) / δ + 1) * aseq k)) atTop (nhds 0) := by
      simpa only [mul_zero] using ha0.const_mul ((2 * B_step) / δ + 1)
    refine squeeze_zero_norm' ?_ hup0
    filter_upwards [hfin_ev, hrate 1 zero_lt_one] with k ⟨hnn, _⟩ hle1
    rw [Real.norm_of_nonneg hnn]; exact hle1
  · intro γ_phys hγ_ev
    by_contra hgt
    have hgt' : B_step / δ < γ_phys := lt_of_not_ge hgt
    set ε : ℝ := γ_phys - B_step / δ
    have hε_pos : 0 < ε := by dsimp [ε]; linarith
    have hev := (hγ_ev.and ((hrate ε hε_pos).and ha_pos_ev))
    rcases Filter.eventually_atTop.mp hev with ⟨k, hk⟩
    rcases hk k (le_refl k) with ⟨hlow, ⟨hhi, hkap⟩⟩
    have hcoef : 2 * γ_phys ≤ (2 * B_step) / δ + ε :=
      le_of_mul_le_mul_right (le_trans hlow hhi) hkap
    have h2div : (2 * B_step) / δ = 2 * (B_step / δ) := by ring
    dsimp only [ε] at hcoef
    linarith

/-! ### 4D Periodic Site Translation Invariance & Individual Plaquette UV Ordering -/

private def siteTranslate4D {L : Fin 4 → ℕ} (z x : Site4D L) : Site4D L :=
  fun μ => x μ + z μ

private def linkTranslateEquiv4D (L : Fin 4 → ℕ) (z : Site4D L) : Link4D L ≃ Link4D L where
  toFun e := (siteTranslate4D z e.1, e.2)
  invFun e := (siteTranslate4D (-z) e.1, e.2)
  left_inv e := by
    ext μ
    · dsimp [siteTranslate4D]; ring
    · rfl
  right_inv e := by
    ext μ
    · dsimp [siteTranslate4D]; ring
    · rfl

private def plaquetteTranslateEquiv4D (L : Fin 4 → ℕ) (z : Site4D L) :
    Plaquette4D L ≃ Plaquette4D L where
  toFun p := ⟨(siteTranslate4D z p.1.1, p.1.2), p.2⟩
  invFun p := ⟨(siteTranslate4D (-z) p.1.1, p.1.2), p.2⟩
  left_inv p := by
    apply Subtype.ext
    apply Prod.ext
    · funext μ; dsimp [siteTranslate4D]; ring
    · rfl
  right_inv p := by
    apply Subtype.ext
    apply Prod.ext
    · funext μ; dsimp [siteTranslate4D]; ring
    · rfl

private noncomputable def configTranslate4D {N : ℕ} {L : Fin 4 → ℕ} (z : Site4D L) :
    GaugeConfig N L ≃ᵐ GaugeConfig N L :=
  MeasurableEquiv.piCongrLeft (fun _ : Link4D L => SUN N) (linkTranslateEquiv4D L z).symm

private theorem configTranslate4D_apply {N : ℕ} {L : Fin 4 → ℕ}
    (z : Site4D L) (U : GaugeConfig N L) (x : Site4D L) (μ : Fin 4) :
    configTranslate4D z U (x, μ) = U (siteTranslate4D z x, μ) := by
  simp only [configTranslate4D, MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply,
    Equiv.symm_symm, linkTranslateEquiv4D, Equiv.coe_fn_mk, eqRec_eq_cast, cast_eq]

private theorem shiftSite_siteTranslate4D {L : Fin 4 → ℕ} (z x : Site4D L) (ρ : Fin 4) :
    shiftSite (siteTranslate4D z x) ρ = siteTranslate4D z (shiftSite x ρ) := by
  funext σ
  unfold shiftSite siteTranslate4D
  by_cases h : σ = ρ
  · subst h; simp [add_right_comm]
  · simp [h]

private theorem plaquetteHolonomy_configTranslate4D {N : ℕ} {L : Fin 4 → ℕ}
    (z : Site4D L) (U : GaugeConfig N L) (p : Plaquette4D L) :
    plaquetteHolonomy (configTranslate4D z U) p =
      plaquetteHolonomy U (plaquetteTranslateEquiv4D L z p) := by
  unfold plaquetteHolonomy plaquetteTranslateEquiv4D
  simp only [Equiv.coe_fn_mk, configTranslate4D_apply, shiftSite_siteTranslate4D]

private theorem wilsonExpectation_configTranslate4D {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (z : Site4D L) (β : ℝ) (f : GaugeConfig N L → ℝ) :
    wilsonExpectation N L β (fun U => f (configTranslate4D z U)) =
      wilsonExpectation N L β f := by
  have hmp : MeasurePreserving (configTranslate4D (N := N) z) (configHaar N L) (configHaar N L) :=
    measurePreserving_piCongrLeft (fun _ : Link4D L => sunHaar N) (linkTranslateEquiv4D L z).symm
  have hact : ∀ U : GaugeConfig N L,
      wilsonAction β (configTranslate4D z U) = wilsonAction β U := by
    intro U
    unfold wilsonAction
    apply congrArg (β * ·)
    simp_rw [plaquetteHolonomy_configTranslate4D]
    exact Equiv.sum_comp (plaquetteTranslateEquiv4D L z)
      (fun q => 1 - ((plaquetteHolonomy U q).1.trace.re) / (N : ℝ))
  unfold wilsonExpectation
  congr 1
  rw [← hmp.integral_comp' (fun U => f U * boltzmannWeight β U)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun U => ?_)
  dsimp only; unfold boltzmannWeight; rw [hact U]

private theorem card_plaquette4D_eq_six_mul_site4D (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)] :
    Fintype.card (Plaquette4D L) = 6 * Fintype.card (Site4D L) := by
  let e : Plaquette4D L ≃ Site4D L × { q : Fin 4 × Fin 4 // q.1 < q.2 } :=
    { toFun := fun p => (p.1.1, ⟨p.1.2, p.2⟩)
      invFun := fun r => ⟨(r.1, r.2.1), r.2.2⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
      right_inv := fun ⟨_, ⟨_, _⟩⟩ => rfl }
  have hplane : Fintype.card { q : Fin 4 × Fin 4 // q.1 < q.2 } = 6 := by decide
  rw [Fintype.card_congr e, Fintype.card_prod, hplane, Nat.mul_comm]

/-- **4D-Volume-Uniform Individual-Plaquette Defect Domination (`≤ 6 * (1 - avgPlaquette)`)**:
On **every** (even arbitrarily anisotropic) 4D periodic torus `L`, 4D site translation symmetry
implies that all `∏_μ L_μ` plaquettes in the same coordinate plane `(μ, ν)` share the exact same
Wilson expectation, and hence **every individual plaquette `p₀ : Plaquette4D L`** satisfies
`0 ≤ 1 - ⟨(1/N) Re Tr(U_{p₀})⟩_{N, L, β} ≤ 6 * (1 - avgPlaquette N L β)`. -/
theorem plaquette_defect_le_six_mul_avgPlaquette_defect
    {N : ℕ} (hN : 1 ≤ N) {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (β : ℝ) (p₀ : Plaquette4D L) :
    0 ≤ 1 - wilsonExpectation N L β
        (fun U => ((plaquetteHolonomy U p₀).1.trace.re) / (N : ℝ)) ∧
      1 - wilsonExpectation N L β
          (fun U => ((plaquetteHolonomy U p₀).1.trace.re) / (N : ℝ)) ≤
        6 * (1 - avgPlaquette N L β) := by
  let d : Plaquette4D L → ℝ := fun p =>
    wilsonExpectation N L β (fun U => 1 - ((plaquetteHolonomy U p).1.trace.re) / (N : ℝ))
  have hd_eq : ∀ p : Plaquette4D L,
      d p = 1 - wilsonExpectation N L β
        (fun U => ((plaquetteHolonomy U p).1.trace.re) / (N : ℝ)) := by
    intro p
    dsimp only [d]
    have hc : Continuous (fun U : GaugeConfig N L =>
        ((plaquetteHolonomy U p).1.trace.re) / (N : ℝ)) :=
      (Complex.continuous_re.comp
        ((continuous_plaquetteHolonomy p).subtype_val.matrix_trace)).div_const _
    have hpt : (fun U : GaugeConfig N L =>
        1 - ((plaquetteHolonomy U p).1.trace.re) / (N : ℝ)) =
        fun U => (1 : ℝ) + (-1 : ℝ) * (((plaquetteHolonomy U p).1.trace.re) / (N : ℝ)) := by
      funext U; ring
    rw [hpt,
      wilsonExpectation_add β
        (f := fun _ => (1 : ℝ))
        (g := fun U => (-1 : ℝ) * (((plaquetteHolonomy U p).1.trace.re) / (N : ℝ)))
        continuous_const (continuous_const.mul hc),
      wilsonExpectation_const, wilsonExpectation_const_mul]
    ring
  have hd_nn : ∀ p : Plaquette4D L, 0 ≤ d p := by
    intro p
    unfold d wilsonExpectation
    exact div_nonneg
      (integral_nonneg fun U =>
        mul_nonneg (plaquetteDefect_nonneg hN U p) (le_of_lt (boltzmannWeight_pos β U)))
      (le_of_lt (partitionFunction_pos N L β))
  have htrans : ∀ y : Site4D L, d ⟨(y, p₀.1.2), p₀.2⟩ = d p₀ := by
    intro y
    rw [hd_eq, hd_eq]
    congr 1
    let z : Site4D L := fun μ => y μ - p₀.1.1 μ
    have hz : plaquetteTranslateEquiv4D L z p₀ = ⟨(y, p₀.1.2), p₀.2⟩ := by
      apply Subtype.ext; apply Prod.ext
      · funext μ; dsimp [plaquetteTranslateEquiv4D, siteTranslate4D, z]; ring
      · rfl
    rw [← wilsonExpectation_configTranslate4D z β
      (fun U => ((plaquetteHolonomy U p₀).1.trace.re) / (N : ℝ))]
    congr 1; funext U
    rw [plaquetteHolonomy_configTranslate4D, hz]
  have hsum_d : (∑ p : Plaquette4D L, d p) =
      (Fintype.card (Plaquette4D L) : ℝ) * (1 - avgPlaquette N L β) := by
    have hP_pos : (0 : ℝ) < (Fintype.card (Plaquette4D L) : ℝ) :=
      Nat.cast_pos.mpr (card_plaquette4D_pos L)
    have hP_ne : (Fintype.card (Plaquette4D L) : ℝ) ≠ 0 := ne_of_gt hP_pos
    have havg : avgPlaquette N L β =
        (∑ p : Plaquette4D L,
          wilsonExpectation N L β
            (fun U => ((plaquetteHolonomy U p).1.trace.re) / (N : ℝ))) /
          (Fintype.card (Plaquette4D L) : ℝ) := by
      unfold avgPlaquette wilsonExpectation
      have hZ_ne : partitionFunction N L β ≠ 0 := ne_of_gt (partitionFunction_pos N L β)
      have hfn : (fun U : GaugeConfig N L =>
          ((∑ p : Plaquette4D L, ((plaquetteHolonomy U p).1.trace.re) / (N : ℝ)) /
            (Fintype.card (Plaquette4D L) : ℝ)) * boltzmannWeight β U) =
          fun U => (1 / (Fintype.card (Plaquette4D L) : ℝ)) *
            ∑ p : Plaquette4D L,
              (((plaquetteHolonomy U p).1.trace.re) / (N : ℝ)) * boltzmannWeight β U := by
        funext U
        rw [div_eq_mul_inv, mul_comm _ ((Fintype.card (Plaquette4D L) : ℝ))⁻¹, mul_assoc,
          ← Finset.sum_mul, one_div]
      rw [hfn, integral_const_mul,
        integral_finsetSum (f := fun p (U : GaugeConfig N L) =>
            (((plaquetteHolonomy U p).1.trace.re) / (N : ℝ)) * boltzmannWeight β U)
          Finset.univ fun p _ =>
          ((((Complex.continuous_re.comp
            ((continuous_plaquetteHolonomy p).subtype_val.matrix_trace)).div_const _).mul
            (continuous_boltzmannWeight β)).integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _))]
      rw [← Finset.sum_div]
      ring
    simp_rw [hd_eq]
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, havg]
    field_simp [hP_ne]
  let emb : Site4D L → Plaquette4D L := fun y => ⟨(y, p₀.1.2), p₀.2⟩
  have hemb_inj : Function.Injective emb := by
    intro y₁ y₂ h
    exact (Prod.mk.inj (Subtype.mk.inj h)).1
  let S : Finset (Plaquette4D L) := Finset.univ.image emb
  have hS_sum : ∑ p ∈ S, d p = (Fintype.card (Site4D L) : ℝ) * d p₀ := by
    rw [Finset.sum_image (fun _ _ _ _ h => hemb_inj h)]
    simp_rw [emb, htrans]
    simp
  have hle_tot : ∑ p ∈ S, d p ≤ ∑ p : Plaquette4D L, d p :=
    Finset.sum_le_univ_sum_of_nonneg hd_nn
  rw [hS_sum, hsum_d, card_plaquette4D_eq_six_mul_site4D L] at hle_tot
  push_cast at hle_tot
  have hV_pos : (0 : ℝ) < (Fintype.card (Site4D L) : ℝ) :=
    Nat.cast_pos.mpr Fintype.card_pos
  have hd_le : d p₀ ≤ 6 * (1 - avgPlaquette N L β) :=
    le_of_mul_le_mul_left (by linarith) hV_pos
  rw [← hd_eq p₀]
  exact ⟨hd_nn p₀, hd_le⟩

/-- **4D-Volume-Uniform Weak-Coupling Lower Bound `1 / 2 ≤ ⟨(1/N) Re Tr(U_p)⟩_{N, L, β} ≤ 1` for
Every Individual Plaquette `p`**:
Combines `plaquette_defect_le_six_mul_avgPlaquette_defect` with `exists_beta_plaquetteDefect_le`
(`ε = 1 / 12`) to yield a coupling threshold `β₀ > 0` **independent of all four torus dimensions
`L_0, L_1, L_2, L_3`** above which every single plaquette expectation is at least `1 / 2`. -/
theorem exists_beta_individualPlaquette_ge_half {N : ℕ} (hN : 1 ≤ N) :
    ∃ β₀ : ℝ, 0 < β₀ ∧
      ∀ (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)] {β : ℝ}, β₀ ≤ β →
        ∀ p : Plaquette4D L,
          (1 / 2 : ℝ) ≤ wilsonExpectation N L β
              (fun U => ((plaquetteHolonomy U p).1.trace.re) / (N : ℝ)) ∧
            wilsonExpectation N L β
              (fun U => ((plaquetteHolonomy U p).1.trace.re) / (N : ℝ)) ≤ 1 := by
  rcases exists_beta_plaquetteDefect_le (N := N) hN (by norm_num : (0 : ℝ) < 1 / 12) with
    ⟨β₀, hβ₀_pos, hdef⟩
  refine ⟨β₀, hβ₀_pos, fun L _ {β} hβ p => ?_⟩
  have h1 := plaquette_defect_le_six_mul_avgPlaquette_defect hN β p
  have h2 := (hdef L hβ).2
  exact ⟨by linarith [h1.2, h2], by linarith [h1.1]⟩

/-! ### Exact Second-Variation Conditional-Gibbs Dyson–Schwinger Identity & `e^{-12β}`-Free
`Ω(β^{-3})` Fluctuation Lower Bound -/

private theorem singleLinkMultiplier_mul_eq_update {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (e₀ : Link4D L) (V : SUN N) (U : GaugeConfig N L) :
    singleLinkMultiplier e₀ V * U = Function.update U e₀ (V * U e₀) := by
  funext e
  change singleLinkMultiplier e₀ V e * U e = Function.update U e₀ (V * U e₀) e
  unfold singleLinkMultiplier
  by_cases h : e = e₀
  · subst h; simp
  · simp [h]

private theorem rootedIncidentHolonomy_singleLinkMultiplier_mem {N : ℕ}
    {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] (hL : ∀ μ, 2 ≤ L μ)
    (U : GaugeConfig N L) (e₀ : Link4D L) (V : SUN N)
    {p : Plaquette4D L} (hp : e₀ ∈ boundaryFinset p) :
    (rootedIncidentHolonomy (singleLinkMultiplier e₀ V * U) e₀ p).1 =
      V.1 * (rootedIncidentHolonomy U e₀ p).1 := by
  have hinj := plaquetteBoundaryLinks_injective hL p
  have hne01 : plaquetteBoundaryLinks p 0 ≠ plaquetteBoundaryLinks p 1 :=
    fun h => absurd (hinj h) (by decide)
  have hne02 : plaquetteBoundaryLinks p 0 ≠ plaquetteBoundaryLinks p 2 :=
    fun h => absurd (hinj h) (by decide)
  have hne03 : plaquetteBoundaryLinks p 0 ≠ plaquetteBoundaryLinks p 3 :=
    fun h => absurd (hinj h) (by decide)
  have hne12 : plaquetteBoundaryLinks p 1 ≠ plaquetteBoundaryLinks p 2 :=
    fun h => absurd (hinj h) (by decide)
  have hne13 : plaquetteBoundaryLinks p 1 ≠ plaquetteBoundaryLinks p 3 :=
    fun h => absurd (hinj h) (by decide)
  have hne23 : plaquetteBoundaryLinks p 2 ≠ plaquetteBoundaryLinks p 3 :=
    fun h => absurd (hinj h) (by decide)
  rcases Finset.mem_image.mp hp with ⟨j, _, rfl⟩
  rw [singleLinkMultiplier_mul_eq_update]
  fin_cases j
  · dsimp only [plaquetteBoundaryLinks] at hne01 hne02 hne03 ⊢
    unfold rootedIncidentHolonomy
    simp only [↓reduceIte, Function.update_self, Function.update_of_ne hne01.symm,
      Function.update_of_ne hne02.symm, Function.update_of_ne hne03.symm,
      Submonoid.coe_mul, Matrix.mul_assoc]
  · dsimp only [plaquetteBoundaryLinks] at hne01 hne12 hne13 ⊢
    unfold rootedIncidentHolonomy
    simp only [hne01.symm, ↓reduceIte, Function.update_self, Function.update_of_ne hne01,
      Function.update_of_ne hne12.symm, Function.update_of_ne hne13.symm,
      Submonoid.coe_mul, Matrix.mul_assoc]
  · dsimp only [plaquetteBoundaryLinks] at hne02 hne12 hne23 ⊢
    unfold rootedIncidentHolonomy
    simp only [hne02.symm, hne12.symm, ↓reduceIte, Function.update_self,
      Function.update_of_ne hne02, Function.update_of_ne hne12,
      Function.update_of_ne hne23.symm, Submonoid.coe_mul, Matrix.mul_assoc]
  · dsimp only [plaquetteBoundaryLinks] at hne03 hne13 hne23 ⊢
    unfold rootedIncidentHolonomy
    simp only [hne03.symm, hne13.symm, hne23.symm, ↓reduceIte, Function.update_self,
      Function.update_of_ne hne03, Function.update_of_ne hne13, Function.update_of_ne hne23,
      Submonoid.coe_mul, Matrix.mul_assoc]

private theorem hasDerivAt_integral_compact_prob_p20 {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (F F' : ℝ → GaugeConfig N L → ℝ) (t₀ : ℝ)
    (hF_cont : ∀ t : ℝ, Continuous (F t))
    (hF'_cont : Continuous (F' t₀))
    (hF'_bdd : ∃ C : ℝ, ∀ (t : ℝ) (U : GaugeConfig N L), |F' t U| ≤ C)
    (h_deriv : ∀ (U : GaugeConfig N L) (t : ℝ), HasDerivAt (fun r => F r U) (F' t U) t) :
    HasDerivAt (fun t => ∫ U : GaugeConfig N L, F t U ∂(configHaar N L))
      (∫ U : GaugeConfig N L, F' t₀ U ∂(configHaar N L)) t₀ := by
  rcases hF'_bdd with ⟨C, hC⟩
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (s := Set.univ) (bound := fun _ => C)
    Filter.univ_mem
    (Filter.Eventually.of_forall fun t => (hF_cont t).aestronglyMeasurable)
    ((hF_cont t₀).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    hF'_cont.aestronglyMeasurable
    (Filter.Eventually.of_forall fun U t _ => by rw [Real.norm_eq_abs]; exact hC t U)
    (integrable_const C)
    (Filter.Eventually.of_forall fun U t _ => h_deriv U t)).2

private theorem hasDerivAt_re_trace_unitaryExpCurve_p20 {N : ℕ}
    (W B : Matrix (Fin N) (Fin N) ℂ) (t : ℝ) :
    HasDerivAt (fun s => ((TruthMines.Core.unitaryExpCurve W B s).trace).re)
      (-((B * TruthMines.Core.unitaryExpCurve W B t).trace).im) t := by
  have hsum : (fun s => ((TruthMines.Core.unitaryExpCurve W B s).trace).re) =
      fun s => ∑ i : Fin N, ((TruthMines.Core.unitaryExpCurve W B s i i).re) := by
    funext s
    change Complex.reAddGroupHom (∑ i : Fin N, TruthMines.Core.unitaryExpCurve W B s i i) = _
    exact map_sum Complex.reAddGroupHom _ _
  rw [hsum]
  have hd : HasDerivAt
      (fun s => ∑ i : Fin N, ((TruthMines.Core.unitaryExpCurve W B s i i).re))
      (∑ i : Fin N, (((TruthMines.Core.unitaryExpCurve W B t * (Complex.I • B)) i i).re)) t := by
    refine HasDerivAt.fun_sum fun i _ => ?_
    exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt t
      (TruthMines.Core.hasDerivAt_unitaryExpCurve_entry W B i i t)
  have hval : (∑ i : Fin N,
      (((TruthMines.Core.unitaryExpCurve W B t * (Complex.I • B)) i i).re)) =
      -((B * TruthMines.Core.unitaryExpCurve W B t).trace).im := by
    have h1 : (∑ i : Fin N,
        (((TruthMines.Core.unitaryExpCurve W B t * (Complex.I • B)) i i).re)) =
        ((TruthMines.Core.unitaryExpCurve W B t * (Complex.I • B)).trace).re := by
      change _ = Complex.reAddGroupHom (∑ i : Fin N,
        (TruthMines.Core.unitaryExpCurve W B t * (Complex.I • B)) i i)
      exact (map_sum Complex.reAddGroupHom _ _).symm
    rw [h1, Matrix.mul_smul, Matrix.trace_smul, Matrix.trace_mul_comm, smul_eq_mul,
      Complex.mul_re, Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_sub]
  rwa [hval] at hd

private theorem hasDerivAt_im_trace_unitaryExpCurve_p20 {N : ℕ}
    (W B : Matrix (Fin N) (Fin N) ℂ) (t : ℝ) :
    HasDerivAt (fun s => ((B * TruthMines.Core.unitaryExpCurve W B s).trace).im)
      ((((B ^ 2) * TruthMines.Core.unitaryExpCurve W B t).trace).re) t := by
  have hfn : (fun s => ((B * TruthMines.Core.unitaryExpCurve W B s).trace).im) =
      fun s => -(∑ i : Fin N,
        (((TruthMines.Core.unitaryExpCurve W B s * (Complex.I • B)) i i).re)) := by
    funext s
    have h1 : (∑ i : Fin N,
        (((TruthMines.Core.unitaryExpCurve W B s * (Complex.I • B)) i i).re)) =
        ((TruthMines.Core.unitaryExpCurve W B s * (Complex.I • B)).trace).re := by
      change _ = Complex.reAddGroupHom (∑ i : Fin N, _)
      exact (map_sum Complex.reAddGroupHom _ _).symm
    rw [h1, Matrix.mul_smul, Matrix.trace_smul, Matrix.trace_mul_comm, smul_eq_mul,
      Complex.mul_re, Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_sub, neg_neg]
  rw [hfn]
  have hd : HasDerivAt
      (fun s => -(∑ i : Fin N,
        (((TruthMines.Core.unitaryExpCurve W B s * (Complex.I • B)) i i).re)))
      (-(∑ i : Fin N, (-((TruthMines.Core.unitaryExpCurve W B t * (B * B)) i i)).re)) t := by
    refine (HasDerivAt.fun_sum fun i _ => ?_).fun_neg
    exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt t
      (TruthMines.Core.hasDerivAt_unitaryExpCurve_deriv_entry W B i i t)
  have hval : -(∑ i : Fin N, (-((TruthMines.Core.unitaryExpCurve W B t * (B * B)) i i)).re) =
      (((B ^ 2) * TruthMines.Core.unitaryExpCurve W B t).trace).re := by
    simp_rw [Complex.neg_re, Finset.sum_neg_distrib, neg_neg]
    have h1 : (∑ i : Fin N, ((TruthMines.Core.unitaryExpCurve W B t * (B * B)) i i).re) =
        ((TruthMines.Core.unitaryExpCurve W B t * (B * B)).trace).re := by
      change _ = Complex.reAddGroupHom (∑ i : Fin N, _)
      exact (map_sum Complex.reAddGroupHom _ _).symm
    rw [h1, Matrix.trace_mul_comm, sq]
  rwa [hval] at hd

private theorem norm_matrix_trace_mul_le_p20 {N : ℕ}
    (A W : Matrix (Fin N) (Fin N) ℂ) :
    ‖(A * W).trace‖ ≤ ∑ i : Fin N, ∑ j : Fin N, ‖A i j‖ * ‖W j i‖ := by
  unfold Matrix.trace Matrix.diag
  calc
    ‖∑ i : Fin N, (A * W) i i‖ ≤ ∑ i : Fin N, ‖(A * W) i i‖ := norm_sum_le _ _
    _ ≤ ∑ i : Fin N, ∑ j : Fin N, ‖A i j‖ * ‖W j i‖ := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [Matrix.mul_apply]
          exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => norm_mul_le _ _)

private theorem unitaryExp_comm_self_p20 {N : ℕ} (B : Matrix (Fin N) (Fin N) ℂ) (t : ℝ) :
    B * TruthMines.Core.unitaryExp B t = TruthMines.Core.unitaryExp B t * B := by
  ext i j
  let f₁ : ℝ → ℂ := fun h =>
    (TruthMines.Core.unitaryExp B h * TruthMines.Core.unitaryExp B t) i j
  let f₂ : ℝ → ℂ := fun h =>
    (TruthMines.Core.unitaryExp B t * TruthMines.Core.unitaryExp B h) i j
  have hf_eq : f₁ = f₂ := by
    funext h
    dsimp only [f₁, f₂]
    rw [← TruthMines.Core.unitaryExp_add, add_comm, TruthMines.Core.unitaryExp_add]
  have hd1 : HasDerivAt f₁
      (((Complex.I • B) * TruthMines.Core.unitaryExp B t) i j) 0 := by
    have hsum_fn : f₁ = fun h =>
        ∑ k : Fin N,
          TruthMines.Core.unitaryExpCurve (1 : Matrix (Fin N) (Fin N) ℂ) B h i k *
            TruthMines.Core.unitaryExp B t k j := by
      funext h
      dsimp only [f₁, TruthMines.Core.unitaryExpCurve]
      rw [Matrix.one_mul, Matrix.mul_apply]
    rw [hsum_fn]
    have hd := HasDerivAt.fun_sum (u := Finset.univ) fun k _ =>
      (TruthMines.Core.hasDerivAt_unitaryExpCurve_entry
        (1 : Matrix (Fin N) (Fin N) ℂ) B i k 0).mul_const
        (TruthMines.Core.unitaryExp B t k j)
    have hval : (∑ k : Fin N,
        (TruthMines.Core.unitaryExpCurve (1 : Matrix (Fin N) (Fin N) ℂ) B 0 *
          (Complex.I • B)) i k *
          TruthMines.Core.unitaryExp B t k j) =
        (((Complex.I • B) * TruthMines.Core.unitaryExp B t) i j) := by
      rw [TruthMines.Core.unitaryExpCurve_zero, Matrix.one_mul, Matrix.mul_apply]
    rwa [hval] at hd
  have hd2 : HasDerivAt f₂
      ((TruthMines.Core.unitaryExp B t * (Complex.I • B)) i j) 0 := by
    have hcurve := TruthMines.Core.hasDerivAt_unitaryExpCurve_entry
      (TruthMines.Core.unitaryExp B t) B i j 0
    rw [TruthMines.Core.unitaryExpCurve_zero] at hcurve
    exact hcurve
  rw [hf_eq] at hd1
  have heq_I := hd1.unique hd2
  rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_apply, Matrix.smul_apply,
    smul_eq_mul, smul_eq_mul] at heq_I
  exact mul_left_cancel₀ Complex.I_ne_zero heq_I

private theorem dysonSchwinger_product_second_deriv_p20
    {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (s s1 s2 g g1 g2 : ℝ → GaugeConfig N L → ℝ) (I₀ J₀ : ℝ)
    (hexp_cont : ∀ t : ℝ, Continuous (fun U => Real.exp (-s t U)))
    (hg_cont : ∀ t : ℝ, Continuous (g t))
    (hs1_cont : ∀ t : ℝ, Continuous (s1 t))
    (hs2_cont0 : Continuous (s2 0))
    (hg1_cont : ∀ t : ℝ, Continuous (g1 t))
    (hg2_cont0 : Continuous (g2 0))
    (hexp_bdd : ∃ B0 : ℝ, 0 ≤ B0 ∧ ∀ t U, |Real.exp (-s t U)| ≤ B0)
    (hg_bdd : ∃ Cg : ℝ, 0 ≤ Cg ∧ ∀ t U, |g t U| ≤ Cg)
    (hs1_bdd : ∃ Cs1 : ℝ, 0 ≤ Cs1 ∧ ∀ t U, |s1 t U| ≤ Cs1)
    (hs2_bdd : ∃ Cs2 : ℝ, 0 ≤ Cs2 ∧ ∀ t U, |s2 t U| ≤ Cs2)
    (hg1_bdd : ∃ Cg1 : ℝ, 0 ≤ Cg1 ∧ ∀ t U, |g1 t U| ≤ Cg1)
    (hg2_bdd : ∃ Cg2 : ℝ, 0 ≤ Cg2 ∧ ∀ t U, |g2 t U| ≤ Cg2)
    (hs_deriv : ∀ U t, HasDerivAt (fun r => s r U) (s1 t U) t)
    (hs1_deriv : ∀ U t, HasDerivAt (fun r => s1 r U) (s2 t U) t)
    (hg_deriv : ∀ U t, HasDerivAt (fun r => g r U) (g1 t U) t)
    (hg1_deriv : ∀ U t, HasDerivAt (fun r => g1 r U) (g2 t U) t)
    (hI_const : ∀ t : ℝ, ∫ U : GaugeConfig N L, g t U * Real.exp (-s t U) ∂(configHaar N L) = I₀)
    (hJ_const : ∀ t : ℝ, ∫ U : GaugeConfig N L, g1 t U * Real.exp (-s t U) ∂(configHaar N L) = J₀) :
    ∫ U : GaugeConfig N L, g2 0 U * Real.exp (-s 0 U) ∂(configHaar N L) =
      ∫ U : GaugeConfig N L,
        (g 0 U * ((s1 0 U) ^ 2 - s2 0 U)) * Real.exp (-s 0 U) ∂(configHaar N L) := by
  rcases hexp_bdd with ⟨B0, hB0_nn, hexp_b⟩
  rcases hg_bdd with ⟨Cg, hCg_nn, hg_b⟩
  rcases hs1_bdd with ⟨Cs1, hCs1_nn, hs1_b⟩
  rcases hs2_bdd with ⟨Cs2, hCs2_nn, hs2_b⟩
  rcases hg1_bdd with ⟨Cg1, hCg1_nn, hg1_b⟩
  rcases hg2_bdd with ⟨Cg2, hCg2_nn, hg2_b⟩
  let H : ℝ → GaugeConfig N L → ℝ := fun t U => g t U * Real.exp (-s t U)
  let H1 : ℝ → GaugeConfig N L → ℝ := fun t U =>
    (g1 t U - g t U * s1 t U) * Real.exp (-s t U)
  let H2 : ℝ → GaugeConfig N L → ℝ := fun t U =>
    (g2 t U - 2 * g1 t U * s1 t U + g t U * ((s1 t U) ^ 2 - s2 t U)) * Real.exp (-s t U)
  have hH_deriv : ∀ U t, HasDerivAt (fun r => H r U) (H1 t U) t := by
    intro U t
    have hexp_d : HasDerivAt (fun r => Real.exp (-s r U)) (Real.exp (-s t U) * -s1 t U) t :=
      HasDerivAt.comp (h₂ := Real.exp) t (Real.hasDerivAt_exp (-s t U)) (hs_deriv U t).fun_neg
    have hd := (hg_deriv U t).fun_mul hexp_d
    have hval : g1 t U * Real.exp (-s t U) +
        g t U * (Real.exp (-s t U) * -s1 t U) = H1 t U := by dsimp only [H1]; ring
    exact hd.congr_deriv hval
  have hH1_deriv : ∀ U t, HasDerivAt (fun r => H1 r U) (H2 t U) t := by
    intro U t
    have hexp_d : HasDerivAt (fun r => Real.exp (-s r U)) (Real.exp (-s t U) * -s1 t U) t :=
      HasDerivAt.comp (h₂ := Real.exp) t (Real.hasDerivAt_exp (-s t U)) (hs_deriv U t).fun_neg
    have hA_d := (hg1_deriv U t).fun_sub ((hg_deriv U t).fun_mul (hs1_deriv U t))
    have hd := hA_d.fun_mul hexp_d
    have hval : (g2 t U - (g1 t U * s1 t U + g t U * s2 t U)) * Real.exp (-s t U) +
        (g1 t U - g t U * s1 t U) * (Real.exp (-s t U) * -s1 t U) = H2 t U := by
      dsimp only [H2]; ring
    exact hd.congr_deriv hval
  have hH1_cont : ∀ t : ℝ, Continuous (H1 t) :=
    fun t => ((hg1_cont t).sub ((hg_cont t).mul (hs1_cont t))).mul (hexp_cont t)
  have hH2_cont0 : Continuous (H2 0) :=
    (((hg2_cont0.sub ((continuous_const.mul (hg1_cont 0)).mul (hs1_cont 0))).add
      ((hg_cont 0).mul (((hs1_cont 0).pow 2).sub hs2_cont0)))).mul (hexp_cont 0)
  have hH1_zero : ∀ t : ℝ, ∫ U : GaugeConfig N L, H1 t U ∂(configHaar N L) = 0 := by
    intro t
    have hd1 := hasDerivAt_integral_compact_prob_p20 H H1 t
      (fun r => (hg_cont r).mul (hexp_cont r)) (hH1_cont t)
      ⟨(Cg1 + Cg * Cs1) * B0, fun r U => by
        dsimp only [H1]; rw [abs_mul]
        have hgs : |g r U * s1 r U| ≤ Cg * Cs1 := by
          rw [abs_mul]; exact mul_le_mul (hg_b r U) (hs1_b r U) (abs_nonneg _) hCg_nn
        exact mul_le_mul ((abs_sub _ _).trans (add_le_add (hg1_b r U) hgs)) (hexp_b r U)
          (abs_nonneg _) (add_nonneg hCg1_nn (mul_nonneg hCg_nn hCs1_nn))⟩
      hH_deriv
    have hd0 : HasDerivAt (fun r => ∫ U, H r U ∂(configHaar N L)) 0 t := by
      simp_rw [show ∀ r, (∫ U, H r U ∂(configHaar N L)) = I₀ from hI_const]
      exact hasDerivAt_const t I₀
    exact hd1.unique hd0
  have hH2_zero : ∫ U : GaugeConfig N L, H2 0 U ∂(configHaar N L) = 0 := by
    have hd2 := hasDerivAt_integral_compact_prob_p20 H1 H2 0
      hH1_cont hH2_cont0
      ⟨(Cg2 + 2 * Cg1 * Cs1 + Cg * (Cs1 ^ 2 + Cs2)) * B0, fun r U => by
        dsimp only [H2]; rw [abs_mul]
        have h1 := abs_add_le (g2 r U - 2 * g1 r U * s1 r U)
          (g r U * ((s1 r U) ^ 2 - s2 r U))
        have h2 := abs_sub (g2 r U) (2 * g1 r U * s1 r U)
        have h2a : |2 * g1 r U * s1 r U| ≤ 2 * Cg1 * Cs1 := by
          rw [abs_mul, abs_mul, abs_of_pos (zero_lt_two : (0 : ℝ) < 2), mul_assoc, mul_assoc]
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul (hg1_b r U) (hs1_b r U) (abs_nonneg _) hCg1_nn)
            (zero_le_two : (0 : ℝ) ≤ 2)
        have h3 : |g r U * ((s1 r U) ^ 2 - s2 r U)| ≤ Cg * (Cs1 ^ 2 + Cs2) := by
          rw [abs_mul]
          refine mul_le_mul (hg_b r U) ?_ (abs_nonneg _) hCg_nn
          calc
            |(s1 r U) ^ 2 - s2 r U| ≤ |(s1 r U) ^ 2| + |s2 r U| := abs_sub _ _
            _ = |s1 r U| ^ 2 + |s2 r U| := by rw [abs_pow]
            _ ≤ Cs1 ^ 2 + Cs2 := add_le_add
                (pow_le_pow_left₀ (abs_nonneg _) (hs1_b r U) 2) (hs2_b r U)
        have hsum_nn : 0 ≤ Cg2 + 2 * Cg1 * Cs1 + Cg * (Cs1 ^ 2 + Cs2) :=
          add_nonneg
            (add_nonneg hCg2_nn
              (mul_nonneg (mul_nonneg (zero_le_two : (0 : ℝ) ≤ 2) hCg1_nn) hCs1_nn))
            (mul_nonneg hCg_nn (add_nonneg (sq_nonneg Cs1) hCs2_nn))
        exact mul_le_mul
          (h1.trans (add_le_add (h2.trans (add_le_add (hg2_b r U) h2a)) h3))
          (hexp_b r U) (abs_nonneg _) hsum_nn⟩
      hH1_deriv
    have hd0 : HasDerivAt (fun r => ∫ U, H1 r U ∂(configHaar N L)) 0 0 := by
      simp_rw [hH1_zero]; exact hasDerivAt_const 0 (0 : ℝ)
    exact hd2.unique hd0
  let J_int : ℝ → GaugeConfig N L → ℝ := fun t U => g1 t U * Real.exp (-s t U)
  let J1_int : ℝ → GaugeConfig N L → ℝ := fun t U =>
    (g2 t U - g1 t U * s1 t U) * Real.exp (-s t U)
  have hJ_deriv : ∀ U t, HasDerivAt (fun r => J_int r U) (J1_int t U) t := by
    intro U t
    have hexp_d : HasDerivAt (fun r => Real.exp (-s r U)) (Real.exp (-s t U) * -s1 t U) t :=
      HasDerivAt.comp (h₂ := Real.exp) t (Real.hasDerivAt_exp (-s t U)) (hs_deriv U t).fun_neg
    have hd := (hg1_deriv U t).fun_mul hexp_d
    have hval : g2 t U * Real.exp (-s t U) +
        g1 t U * (Real.exp (-s t U) * -s1 t U) = J1_int t U := by dsimp only [J1_int]; ring
    exact hd.congr_deriv hval
  have hJ1_cont0 : Continuous (J1_int 0) :=
    (hg2_cont0.sub ((hg1_cont 0).mul (hs1_cont 0))).mul (hexp_cont 0)
  have hJ1_zero : ∫ U : GaugeConfig N L, J1_int 0 U ∂(configHaar N L) = 0 := by
    have hd1 := hasDerivAt_integral_compact_prob_p20 J_int J1_int 0
      (fun r => (hg1_cont r).mul (hexp_cont r)) hJ1_cont0
      ⟨(Cg2 + Cg1 * Cs1) * B0, fun r U => by
        dsimp only [J1_int]; rw [abs_mul]
        have hgs : |g1 r U * s1 r U| ≤ Cg1 * Cs1 := by
          rw [abs_mul]; exact mul_le_mul (hg1_b r U) (hs1_b r U) (abs_nonneg _) hCg1_nn
        exact mul_le_mul ((abs_sub _ _).trans (add_le_add (hg2_b r U) hgs)) (hexp_b r U)
          (abs_nonneg _) (add_nonneg hCg2_nn (mul_nonneg hCg1_nn hCs1_nn))⟩
      hJ_deriv
    have hd0 : HasDerivAt (fun r => ∫ U, J_int r U ∂(configHaar N L)) 0 0 := by
      simp_rw [show ∀ r, (∫ U, J_int r U ∂(configHaar N L)) = J₀ from hJ_const]
      exact hasDerivAt_const 0 J₀
    exact hd1.unique hd0
  have hint_H2 : Integrable (H2 0) (configHaar N L) :=
    hH2_cont0.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hint_J1 : Integrable (J1_int 0) (configHaar N L) :=
    hJ1_cont0.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hcomb : ∫ U : GaugeConfig N L, (H2 0 U - 2 * J1_int 0 U) ∂(configHaar N L) = 0 := by
    rw [integral_sub hint_H2 (hint_J1.const_mul 2), integral_const_mul, hH2_zero, hJ1_zero]
    ring
  have hpt : (fun U : GaugeConfig N L => H2 0 U - 2 * J1_int 0 U) =
      fun U => (g 0 U * ((s1 0 U) ^ 2 - s2 0 U)) * Real.exp (-s 0 U) -
        g2 0 U * Real.exp (-s 0 U) := by
    funext U; dsimp only [H2, J1_int]; ring
  rw [hpt] at hcomb
  have hint1 : Integrable
      (fun U : GaugeConfig N L => (g 0 U * ((s1 0 U) ^ 2 - s2 0 U)) * Real.exp (-s 0 U))
      (configHaar N L) :=
    (((hg_cont 0).mul (((hs1_cont 0).pow 2).sub hs2_cont0)).mul
      (hexp_cont 0)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hint2 : Integrable
      (fun U : GaugeConfig N L => g2 0 U * Real.exp (-s 0 U))
      (configHaar N L) :=
    (hg2_cont0.mul (hexp_cont 0)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [integral_sub hint1 hint2] at hcomb
  exact (sub_eq_zero.mp hcomb).symm

private noncomputable def dsActionCurve_p20 {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (β : ℝ) (e₀ : Link4D L) (B : Matrix (Fin N) (Fin N) ℂ)
    (hBH : B.IsHermitian) (hBtr : B.trace = 0) (t : ℝ) (U : GaugeConfig N L) : ℝ :=
  wilsonAction β (singleLinkMultiplier e₀ (sunExp B hBH hBtr t) * U)

private noncomputable def dsActionCurve1_p20 {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (β : ℝ) (e₀ : Link4D L) (B : Matrix (Fin N) (Fin N) ℂ)
    (t : ℝ) (U : GaugeConfig N L) : ℝ :=
  (β / (N : ℝ)) * ∑ p ∈ incidentPlaquettes e₀,
    ((B * TruthMines.Core.unitaryExpCurve (rootedIncidentHolonomy U e₀ p).1 B t).trace).im

private noncomputable def dsActionCurve2_p20 {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (β : ℝ) (e₀ : Link4D L) (B : Matrix (Fin N) (Fin N) ℂ)
    (t : ℝ) (U : GaugeConfig N L) : ℝ :=
  (β / (N : ℝ)) * ∑ p ∈ incidentPlaquettes e₀,
    (((B ^ 2) * TruthMines.Core.unitaryExpCurve (rootedIncidentHolonomy U e₀ p).1 B t).trace).re

private noncomputable def dsIndexedPlaqObs_p20 {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    {ι : Type*} [Fintype ι] (ps : ι → Plaquette4D L) (w : ι → ℝ) (c₀ : ℝ)
    (U : GaugeConfig N L) : ℝ :=
  (∑ i : ι, w i * (((plaquetteHolonomy U (ps i)).1.trace.re) / (N : ℝ))) + c₀

private noncomputable def dsObsCurve_p20 {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (β : ℝ) (e₀ : Link4D L) {ι : Type*} [Fintype ι] (ps : ι → Plaquette4D L) (w : ι → ℝ) (c₀ : ℝ)
    (B : Matrix (Fin N) (Fin N) ℂ) (hBH : B.IsHermitian) (hBtr : B.trace = 0)
    (t : ℝ) (U : GaugeConfig N L) : ℝ :=
  dsIndexedPlaqObs_p20 ps w c₀ (singleLinkMultiplier e₀ (sunExp B hBH hBtr t) * U) -
    linkGibbsUpdate e₀ β (dsIndexedPlaqObs_p20 ps w c₀) U

private noncomputable def dsObsCurve1_p20 {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (e₀ : Link4D L) {ι : Type*} [Fintype ι] (ps : ι → Plaquette4D L) (w : ι → ℝ)
    (B : Matrix (Fin N) (Fin N) ℂ) (t : ℝ) (U : GaugeConfig N L) : ℝ :=
  -(1 / (N : ℝ)) *
    ∑ i ∈ (Finset.univ : Finset ι).filter (fun i => e₀ ∈ boundaryFinset (ps i)),
      w i * ((B * TruthMines.Core.unitaryExpCurve
        (rootedIncidentHolonomy U e₀ (ps i)).1 B t).trace).im

private noncomputable def dsObsCurve2_p20 {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (e₀ : Link4D L) {ι : Type*} [Fintype ι] (ps : ι → Plaquette4D L) (w : ι → ℝ)
    (B : Matrix (Fin N) (Fin N) ℂ) (t : ℝ) (U : GaugeConfig N L) : ℝ :=
  -(1 / (N : ℝ)) *
    ∑ i ∈ (Finset.univ : Finset ι).filter (fun i => e₀ ∈ boundaryFinset (ps i)),
      w i * (((B ^ 2) * TruthMines.Core.unitaryExpCurve
        (rootedIncidentHolonomy U e₀ (ps i)).1 B t).trace).re

private theorem hasDerivAt_dsAction_and_dsObs_p20
    {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (hL : ∀ μ, 2 ≤ L μ) (β : ℝ) (e₀ : Link4D L)
    {ι : Type*} [Fintype ι] (ps : ι → Plaquette4D L) (w : ι → ℝ) (c₀ : ℝ)
    (B : Matrix (Fin N) (Fin N) ℂ) (hBH : B.IsHermitian) (hBtr : B.trace = 0) :
    (∀ U t, HasDerivAt (fun r => dsActionCurve_p20 β e₀ B hBH hBtr r U)
      (dsActionCurve1_p20 β e₀ B t U) t) ∧
    (∀ U t, HasDerivAt (fun r => dsActionCurve1_p20 β e₀ B r U)
      (dsActionCurve2_p20 β e₀ B t U) t) ∧
    (∀ U t, HasDerivAt (fun r => dsObsCurve_p20 β e₀ ps w c₀ B hBH hBtr r U)
      (dsObsCurve1_p20 e₀ ps w B t U) t) ∧
    (∀ U t, HasDerivAt (fun r => dsObsCurve1_p20 e₀ ps w B r U)
      (dsObsCurve2_p20 e₀ ps w B t U) t) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro U t
    have hf_eq : ∀ r : ℝ,
        dsActionCurve_p20 β e₀ B hBH hBtr r U =
          β * ((∑ p ∈ (Finset.univ \ incidentPlaquettes e₀),
            (1 - ((plaquetteHolonomy U p).1.trace.re) / (N : ℝ))) +
          ∑ p ∈ incidentPlaquettes e₀,
            (1 - ((TruthMines.Core.unitaryExpCurve
              (rootedIncidentHolonomy U e₀ p).1 B r).trace.re) / (N : ℝ))) := by
      intro r
      unfold dsActionCurve_p20 wilsonAction; congr 1
      rw [← Finset.sum_sdiff (Finset.subset_univ (incidentPlaquettes e₀))]
      congr 1
      · refine Finset.sum_congr rfl fun p hp => ?_
        rw [Finset.mem_sdiff, incidentPlaquettes, Finset.mem_filter] at hp
        have hnot : e₀ ∉ boundaryFinset p := fun hm => hp.2 ⟨Finset.mem_univ p, hm⟩
        rw [re_trace_plaquette_singleLinkMultiplier hL U e₀ _ p]
        simp only [hnot, ↓reduceIte]
      · refine Finset.sum_congr rfl fun p hp => ?_
        rw [incidentPlaquettes, Finset.mem_filter] at hp
        rw [re_trace_plaquette_singleLinkMultiplier hL U e₀ _ p]
        simp only [hp.2, ↓reduceIte]; rfl
    rw [funext hf_eq]
    have hsum : HasDerivAt
        (fun r => ∑ p ∈ incidentPlaquettes e₀,
          (1 - ((TruthMines.Core.unitaryExpCurve
            (rootedIncidentHolonomy U e₀ p).1 B r).trace.re) / (N : ℝ)))
        (∑ p ∈ incidentPlaquettes e₀,
          (((B * TruthMines.Core.unitaryExpCurve
            (rootedIncidentHolonomy U e₀ p).1 B t).trace).im / (N : ℝ))) t := by
      refine HasDerivAt.fun_sum fun p _ => ?_
      have hd := ((hasDerivAt_re_trace_unitaryExpCurve_p20
        (rootedIncidentHolonomy U e₀ p).1 B t).div_const (N : ℝ)).const_sub (1 : ℝ)
      have hvalc : -(-((B * TruthMines.Core.unitaryExpCurve
          (rootedIncidentHolonomy U e₀ p).1 B t).trace).im / (N : ℝ)) =
          ((B * TruthMines.Core.unitaryExpCurve
            (rootedIncidentHolonomy U e₀ p).1 B t).trace).im / (N : ℝ) := by ring
      rwa [hvalc] at hd
    have htot := (hsum.const_add
      (∑ p ∈ (Finset.univ \ incidentPlaquettes e₀),
        (1 - ((plaquetteHolonomy U p).1.trace.re) / (N : ℝ)))).const_mul β
    have hval : β * (∑ p ∈ incidentPlaquettes e₀,
        (((B * TruthMines.Core.unitaryExpCurve
          (rootedIncidentHolonomy U e₀ p).1 B t).trace).im / (N : ℝ))) =
        dsActionCurve1_p20 β e₀ B t U := by
      unfold dsActionCurve1_p20; rw [← Finset.sum_div, mul_div_left_comm]; ring
    rwa [hval] at htot
  · intro U t
    unfold dsActionCurve1_p20 dsActionCurve2_p20
    exact (HasDerivAt.fun_sum fun p _ =>
      hasDerivAt_im_trace_unitaryExpCurve_p20
        (rootedIncidentHolonomy U e₀ p).1 B t).const_mul (β / (N : ℝ))
  · classical
    intro U t
    let S_inc : Finset ι := (Finset.univ : Finset ι).filter (fun i => e₀ ∈ boundaryFinset (ps i))
    have hge : ∀ r : ℝ,
        dsObsCurve_p20 β e₀ ps w c₀ B hBH hBtr r U =
          ((∑ i ∈ Finset.univ \ S_inc,
            w i * (((plaquetteHolonomy U (ps i)).1.trace.re) / (N : ℝ))) +
          ∑ i ∈ S_inc,
            w i * (((TruthMines.Core.unitaryExpCurve
              (rootedIncidentHolonomy U e₀ (ps i)).1 B r).trace.re) / (N : ℝ))) +
          (c₀ - linkGibbsUpdate e₀ β (dsIndexedPlaqObs_p20 ps w c₀) U) := by
      intro r
      unfold dsObsCurve_p20 dsIndexedPlaqObs_p20
      rw [← Finset.sum_sdiff (Finset.subset_univ S_inc)]
      have hs1_eq : (∑ i ∈ Finset.univ \ S_inc,
          w i * (((plaquetteHolonomy (singleLinkMultiplier e₀ (sunExp B hBH hBtr r) * U)
            (ps i)).1.trace.re) / (N : ℝ))) =
          ∑ i ∈ Finset.univ \ S_inc,
            w i * (((plaquetteHolonomy U (ps i)).1.trace.re) / (N : ℝ)) := by
        refine Finset.sum_congr rfl fun i hi => ?_
        rw [Finset.mem_sdiff, Finset.mem_filter] at hi
        have hnot : e₀ ∉ boundaryFinset (ps i) := fun hm => hi.2 ⟨Finset.mem_univ i, hm⟩
        rw [re_trace_plaquette_singleLinkMultiplier hL U e₀ _ (ps i)]
        simp only [hnot, ↓reduceIte]
      have hs2_eq : (∑ i ∈ S_inc,
          w i * (((plaquetteHolonomy (singleLinkMultiplier e₀ (sunExp B hBH hBtr r) * U)
            (ps i)).1.trace.re) / (N : ℝ))) =
          ∑ i ∈ S_inc,
            w i * (((TruthMines.Core.unitaryExpCurve
              (rootedIncidentHolonomy U e₀ (ps i)).1 B r).trace.re) / (N : ℝ)) := by
        refine Finset.sum_congr rfl fun i hi => ?_
        have hmem : e₀ ∈ boundaryFinset (ps i) := (Finset.mem_filter.mp hi).2
        rw [re_trace_plaquette_singleLinkMultiplier hL U e₀ _ (ps i)]
        simp only [hmem, ↓reduceIte]; rfl
      rw [hs1_eq, hs2_eq]; ring
    rw [funext hge]
    have hsum : HasDerivAt
        (fun r => ∑ i ∈ S_inc,
          w i * (((TruthMines.Core.unitaryExpCurve
            (rootedIncidentHolonomy U e₀ (ps i)).1 B r).trace.re) / (N : ℝ)))
        (∑ i ∈ S_inc,
          w i * (-((B * TruthMines.Core.unitaryExpCurve
            (rootedIncidentHolonomy U e₀ (ps i)).1 B t).trace).im / (N : ℝ))) t := by
      refine HasDerivAt.fun_sum fun i _ => ?_
      exact ((hasDerivAt_re_trace_unitaryExpCurve_p20
        (rootedIncidentHolonomy U e₀ (ps i)).1 B t).div_const (N : ℝ)).const_mul (w i)
    have htot := (hsum.const_add
      (∑ i ∈ Finset.univ \ S_inc,
        w i * (((plaquetteHolonomy U (ps i)).1.trace.re) / (N : ℝ)))).add_const
      (c₀ - linkGibbsUpdate e₀ β (dsIndexedPlaqObs_p20 ps w c₀) U)
    have hval : (∑ i ∈ S_inc,
        w i * (-((B * TruthMines.Core.unitaryExpCurve
          (rootedIncidentHolonomy U e₀ (ps i)).1 B t).trace).im / (N : ℝ))) =
        dsObsCurve1_p20 e₀ ps w B t U := by
      unfold dsObsCurve1_p20
      have hfin : (Finset.univ : Finset ι).filter (fun i => e₀ ∈ boundaryFinset (ps i)) = S_inc := by
        ext i; simp [S_inc]
      rw [hfin]
      have hpt : ∀ i ∈ S_inc,
          w i * (-((B * TruthMines.Core.unitaryExpCurve
            (rootedIncidentHolonomy U e₀ (ps i)).1 B t).trace).im / (N : ℝ)) =
          -(1 / (N : ℝ)) * (w i * ((B * TruthMines.Core.unitaryExpCurve
            (rootedIncidentHolonomy U e₀ (ps i)).1 B t).trace).im) := fun _ _ => by ring
      rw [Finset.sum_congr rfl hpt, ← Finset.mul_sum]
    rwa [hval] at htot
  · intro U t
    unfold dsObsCurve1_p20 dsObsCurve2_p20
    exact (HasDerivAt.fun_sum fun i _ =>
      (hasDerivAt_im_trace_unitaryExpCurve_p20
        (rootedIncidentHolonomy U e₀ (ps i)).1 B t).const_mul (w i)).const_mul (-(1 / (N : ℝ)))

private theorem bdd_dsAction_and_dsObs_p20
    {N : ℕ} (hN : 1 ≤ N) {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (β : ℝ) (e₀ : Link4D L)
    {ι : Type*} [Fintype ι] (ps : ι → Plaquette4D L) (w : ι → ℝ) (c₀ : ℝ)
    (hF_cont : Continuous (dsIndexedPlaqObs_p20 (N := N) ps w c₀))
    (B : Matrix (Fin N) (Fin N) ℂ) (hBH : B.IsHermitian) (hBtr : B.trace = 0) :
    (∃ B0 : ℝ, 0 ≤ B0 ∧ ∀ t U, |Real.exp (-dsActionCurve_p20 β e₀ B hBH hBtr t U)| ≤ B0) ∧
    (∃ Cg : ℝ, 0 ≤ Cg ∧ ∀ t U, |dsObsCurve_p20 β e₀ ps w c₀ B hBH hBtr t U| ≤ Cg) ∧
    (∃ Cs1 : ℝ, 0 ≤ Cs1 ∧ ∀ t U, |dsActionCurve1_p20 β e₀ B t U| ≤ Cs1) ∧
    (∃ Cs2 : ℝ, 0 ≤ Cs2 ∧ ∀ t U, |dsActionCurve2_p20 β e₀ B t U| ≤ Cs2) ∧
    (∃ Cg1 : ℝ, 0 ≤ Cg1 ∧ ∀ t U, |dsObsCurve1_p20 (N := N) e₀ ps w B t U| ≤ Cg1) ∧
    (∃ Cg2 : ℝ, 0 ≤ Cg2 ∧ ∀ t U, |dsObsCurve2_p20 (N := N) e₀ ps w B t U| ≤ Cg2) := by
  have hNr_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hexp_bdd : ∃ B0 : ℝ, 0 ≤ B0 ∧
      ∀ t U, |Real.exp (-dsActionCurve_p20 β e₀ B hBH hBtr t U)| ≤ B0 := by
    refine ⟨Real.exp (|β| * (2 * (Fintype.card (Plaquette4D L) : ℝ))),
      le_of_lt (Real.exp_pos _), fun t U => ?_⟩
    rw [abs_of_pos (Real.exp_pos _)]
    apply Real.exp_le_exp.mpr
    calc
      -dsActionCurve_p20 β e₀ B hBH hBtr t U ≤ |dsActionCurve_p20 β e₀ B hBH hBtr t U| :=
            neg_le_abs _
      _ = |β| * |∑ p : Plaquette4D L,
            (1 - ((plaquetteHolonomy
              (singleLinkMultiplier e₀ (sunExp B hBH hBtr t) * U) p).1.trace.re) / (N : ℝ))| := by
            unfold dsActionCurve_p20 wilsonAction; exact abs_mul _ _
      _ ≤ |β| * (2 * (Fintype.card (Plaquette4D L) : ℝ)) := by
            refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg β)
            calc
              |∑ p : Plaquette4D L,
                  (1 - ((plaquetteHolonomy
                    (singleLinkMultiplier e₀ (sunExp B hBH hBtr t) * U) p).1.trace.re) / (N : ℝ))|
                  ≤ ∑ p : Plaquette4D L,
                      |1 - ((plaquetteHolonomy
                        (singleLinkMultiplier e₀ (sunExp B hBH hBtr t) * U) p).1.trace.re) / (N : ℝ)| :=
                    Finset.abs_sum_le_sum_abs _ _
              _ ≤ ∑ _p : Plaquette4D L, (2 : ℝ) := by
                    refine Finset.sum_le_sum fun p _ => ?_
                    have habs : |((plaquetteHolonomy
                        (singleLinkMultiplier e₀ (sunExp B hBH hBtr t) * U) p).1.trace.re) /
                        (N : ℝ)| ≤ 1 := by
                      rw [abs_div, abs_of_pos hNr_pos, div_le_one hNr_pos]
                      exact abs_re_trace_le_dim_of_mem_unitaryGroup
                        ((Matrix.mem_specialUnitaryGroup_iff.mp
                          (plaquetteHolonomy
                            (singleLinkMultiplier e₀ (sunExp B hBH hBtr t) * U) p).2).1)
                    have htri := abs_sub (1 : ℝ)
                      (((plaquetteHolonomy
                        (singleLinkMultiplier e₀ (sunExp B hBH hBtr t) * U) p).1.trace.re) / (N : ℝ))
                    norm_num at htri; linarith
              _ = 2 * (Fintype.card (Plaquette4D L) : ℝ) := by simp [mul_comm (2 : ℝ)]
  have hF_abs : ∀ W : GaugeConfig N L,
      |dsIndexedPlaqObs_p20 ps w c₀ W| ≤ (∑ i : ι, |w i|) + |c₀| := by
    intro W; unfold dsIndexedPlaqObs_p20
    refine le_trans (abs_add_le _ _) (add_le_add ?_ (le_refl _))
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun i _ => ?_)
    rw [abs_mul]
    have habs : |((plaquetteHolonomy W (ps i)).1.trace.re) / (N : ℝ)| ≤ 1 := by
      rw [abs_div, abs_of_pos hNr_pos, div_le_one hNr_pos]
      exact abs_re_trace_le_dim_of_mem_unitaryGroup
        ((Matrix.mem_specialUnitaryGroup_iff.mp (plaquetteHolonomy W (ps i)).2).1)
    exact mul_le_of_le_one_right (abs_nonneg _) habs
  have hQ_abs : ∀ W : GaugeConfig N L,
      |linkGibbsUpdate e₀ β (dsIndexedPlaqObs_p20 ps w c₀) W| ≤ (∑ i : ι, |w i|) + |c₀| := by
    intro W
    set C_F : ℝ := (∑ i : ι, |w i|) + |c₀|
    unfold linkGibbsUpdate
    have hden_pos : 0 < linkLocalDenom e₀ β W := linkLocalDenom_pos e₀ β W
    have hcont_V : Continuous (fun V : SUN N => Function.update W e₀ V) := by
      refine continuous_pi fun e => ?_
      by_cases he : e = e₀
      · subst he
        have hfn : (fun V : SUN N => Function.update W e V e) = id :=
          funext fun V => Function.update_self e V W
        rw [hfn]; exact continuous_id
      · have hfn : (fun V : SUN N => Function.update W e₀ V e) = fun _ => W e :=
          funext fun V => Function.update_of_ne he V W
        rw [hfn]; exact continuous_const
    have hint_F : Integrable
        (fun V : SUN N =>
          dsIndexedPlaqObs_p20 ps w c₀ (Function.update W e₀ V) * linkLocalKernel e₀ β W V)
        (sunHaar N) :=
      ((hF_cont.comp hcont_V).mul
        (continuous_linkLocalKernel_right e₀ β W)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hint_K : ∀ c : ℝ, Integrable (fun V : SUN N => c * linkLocalKernel e₀ β W V) (sunHaar N) :=
      fun _ => (continuous_const.mul
        (continuous_linkLocalKernel_right e₀ β W)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    rw [abs_le]
    constructor
    · rw [le_div_iff₀ hden_pos]
      calc
        -C_F * linkLocalDenom e₀ β W
            = ∫ V : SUN N, (-C_F) * linkLocalKernel e₀ β W V ∂(sunHaar N) := by
              unfold linkLocalDenom; rw [integral_const_mul]
        _ ≤ ∫ V : SUN N, dsIndexedPlaqObs_p20 ps w c₀ (Function.update W e₀ V) *
              linkLocalKernel e₀ β W V ∂(sunHaar N) := by
              refine integral_mono (hint_K (-C_F)) hint_F fun V => ?_
              have hker_nn : 0 ≤ linkLocalKernel e₀ β W V := by
                unfold linkLocalKernel; exact le_of_lt (Real.exp_pos _)
              exact mul_le_mul_of_nonneg_right
                ((abs_le.mp (hF_abs (Function.update W e₀ V))).1) hker_nn
    · rw [div_le_iff₀ hden_pos]
      calc
        ∫ V : SUN N, dsIndexedPlaqObs_p20 ps w c₀ (Function.update W e₀ V) *
            linkLocalKernel e₀ β W V ∂(sunHaar N)
            ≤ ∫ V : SUN N, C_F * linkLocalKernel e₀ β W V ∂(sunHaar N) := by
              refine integral_mono hint_F (hint_K C_F) fun V => ?_
              have hker_nn : 0 ≤ linkLocalKernel e₀ β W V := by
                unfold linkLocalKernel; exact le_of_lt (Real.exp_pos _)
              exact mul_le_mul_of_nonneg_right
                ((abs_le.mp (hF_abs (Function.update W e₀ V))).2) hker_nn
        _ = C_F * linkLocalDenom e₀ β W := by
              unfold linkLocalDenom; rw [integral_const_mul]
  have hg_bdd : ∃ Cg : ℝ, 0 ≤ Cg ∧
      ∀ t U, |dsObsCurve_p20 β e₀ ps w c₀ B hBH hBtr t U| ≤ Cg := by
    set C_F : ℝ := (∑ i : ι, |w i|) + |c₀|
    have hCF_nn : 0 ≤ C_F :=
      add_nonneg (Finset.sum_nonneg fun i _ => abs_nonneg (w i)) (abs_nonneg c₀)
    refine ⟨C_F + C_F, add_nonneg hCF_nn hCF_nn, fun t U => ?_⟩
    unfold dsObsCurve_p20
    exact (abs_sub _ _).trans
      (add_le_add (hF_abs (singleLinkMultiplier e₀ (sunExp B hBH hBtr t) * U)) (hQ_abs U))
  let CB : ℝ := ∑ i : Fin N, ∑ j : Fin N, ‖B i j‖
  have hCB_nn : 0 ≤ CB := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _
  let CB2 : ℝ := ∑ i : Fin N, ∑ j : Fin N, ‖(B ^ 2) i j‖
  have hCB2_nn : 0 ≤ CB2 :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hfac_nn : 0 ≤ |β| / (N : ℝ) := div_nonneg (abs_nonneg β) (le_of_lt hNr_pos)
  have hinv_nn : 0 ≤ 1 / (N : ℝ) := div_nonneg zero_le_one (le_of_lt hNr_pos)
  have h6_nn : (0 : ℝ) ≤ ((6 : ℕ) : ℝ) := Nat.cast_nonneg 6
  have hs1_bdd : ∃ Cs1 : ℝ, 0 ≤ Cs1 ∧
      ∀ t U, |dsActionCurve1_p20 β e₀ B t U| ≤ Cs1 := by
    refine ⟨(|β| / (N : ℝ)) * (((6 : ℕ) : ℝ) * CB),
      mul_nonneg hfac_nn (mul_nonneg h6_nn hCB_nn), fun t U => ?_⟩
    unfold dsActionCurve1_p20
    rw [abs_mul, abs_div, abs_of_pos hNr_pos]
    refine mul_le_mul_of_nonneg_left ?_ hfac_nn
    calc
      |∑ p ∈ incidentPlaquettes e₀,
          ((B * TruthMines.Core.unitaryExpCurve
            (rootedIncidentHolonomy U e₀ p).1 B t).trace).im|
          ≤ ∑ p ∈ incidentPlaquettes e₀,
              |((B * TruthMines.Core.unitaryExpCurve
                (rootedIncidentHolonomy U e₀ p).1 B t).trace).im| :=
            Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _p ∈ incidentPlaquettes e₀, CB := by
            refine Finset.sum_le_sum fun p _ => ?_
            have hW_unit : TruthMines.Core.unitaryExpCurve
                (rootedIncidentHolonomy U e₀ p).1 B t ∈ Matrix.unitaryGroup (Fin N) ℂ :=
              TruthMines.Core.unitaryExpCurve_mem_unitaryGroup
                ((Matrix.mem_specialUnitaryGroup_iff.mp
                  (rootedIncidentHolonomy U e₀ p).2).1) hBH t
            refine (Complex.abs_im_le_norm _).trans ((norm_matrix_trace_mul_le_p20 _ _).trans ?_)
            refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
            exact mul_le_of_le_one_right (norm_nonneg _)
              (entry_norm_le_one_of_mem_unitaryGroup hW_unit j i)
      _ ≤ ((6 : ℕ) : ℝ) * CB := by
            rw [Finset.sum_const, nsmul_eq_mul]
            exact mul_le_mul_of_nonneg_right
              (Nat.cast_le.mpr (card_incidentPlaquettes_le_six e₀)) hCB_nn
  have hs2_bdd : ∃ Cs2 : ℝ, 0 ≤ Cs2 ∧
      ∀ t U, |dsActionCurve2_p20 β e₀ B t U| ≤ Cs2 := by
    refine ⟨(|β| / (N : ℝ)) * (((6 : ℕ) : ℝ) * CB2),
      mul_nonneg hfac_nn (mul_nonneg h6_nn hCB2_nn), fun t U => ?_⟩
    unfold dsActionCurve2_p20
    rw [abs_mul, abs_div, abs_of_pos hNr_pos]
    refine mul_le_mul_of_nonneg_left ?_ hfac_nn
    calc
      |∑ p ∈ incidentPlaquettes e₀,
          (((B ^ 2) * TruthMines.Core.unitaryExpCurve
            (rootedIncidentHolonomy U e₀ p).1 B t).trace).re|
          ≤ ∑ p ∈ incidentPlaquettes e₀,
              |(((B ^ 2) * TruthMines.Core.unitaryExpCurve
                (rootedIncidentHolonomy U e₀ p).1 B t).trace).re| :=
            Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _p ∈ incidentPlaquettes e₀, CB2 := by
            refine Finset.sum_le_sum fun p _ => ?_
            have hW_unit : TruthMines.Core.unitaryExpCurve
                (rootedIncidentHolonomy U e₀ p).1 B t ∈ Matrix.unitaryGroup (Fin N) ℂ :=
              TruthMines.Core.unitaryExpCurve_mem_unitaryGroup
                ((Matrix.mem_specialUnitaryGroup_iff.mp
                  (rootedIncidentHolonomy U e₀ p).2).1) hBH t
            refine (Complex.abs_re_le_norm _).trans ((norm_matrix_trace_mul_le_p20 _ _).trans ?_)
            refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
            exact mul_le_of_le_one_right (norm_nonneg _)
              (entry_norm_le_one_of_mem_unitaryGroup hW_unit j i)
      _ ≤ ((6 : ℕ) : ℝ) * CB2 := by
            rw [Finset.sum_const, nsmul_eq_mul]
            exact mul_le_mul_of_nonneg_right
              (Nat.cast_le.mpr (card_incidentPlaquettes_le_six e₀)) hCB2_nn
  let S_inc : Finset ι := (Finset.univ : Finset ι).filter (fun i => e₀ ∈ boundaryFinset (ps i))
  have hS_nn : 0 ≤ ∑ i ∈ S_inc, |w i| := Finset.sum_nonneg fun i _ => abs_nonneg (w i)
  have hg1_bdd : ∃ Cg1 : ℝ, 0 ≤ Cg1 ∧
      ∀ t U, |dsObsCurve1_p20 e₀ ps w B t U| ≤ Cg1 := by
    refine ⟨(1 / (N : ℝ)) * ((∑ i ∈ S_inc, |w i|) * CB),
      mul_nonneg hinv_nn (mul_nonneg hS_nn hCB_nn), fun t U => ?_⟩
    unfold dsObsCurve1_p20
    rw [abs_mul, abs_neg, abs_of_pos (div_pos zero_lt_one hNr_pos)]
    refine mul_le_mul_of_nonneg_left ?_ hinv_nn
    calc
      |∑ i ∈ S_inc, w i * ((B * TruthMines.Core.unitaryExpCurve
          (rootedIncidentHolonomy U e₀ (ps i)).1 B t).trace).im|
          ≤ ∑ i ∈ S_inc, |w i| * |((B * TruthMines.Core.unitaryExpCurve
              (rootedIncidentHolonomy U e₀ (ps i)).1 B t).trace).im| := by
            refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
            rw [abs_mul]
      _ ≤ ∑ i ∈ S_inc, |w i| * CB := by
            refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
            have hW_unit : TruthMines.Core.unitaryExpCurve
                (rootedIncidentHolonomy U e₀ (ps i)).1 B t ∈ Matrix.unitaryGroup (Fin N) ℂ :=
              TruthMines.Core.unitaryExpCurve_mem_unitaryGroup
                ((Matrix.mem_specialUnitaryGroup_iff.mp
                  (rootedIncidentHolonomy U e₀ (ps i)).2).1) hBH t
            refine (Complex.abs_im_le_norm _).trans ((norm_matrix_trace_mul_le_p20 _ _).trans ?_)
            refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => ?_
            exact mul_le_of_le_one_right (norm_nonneg _)
              (entry_norm_le_one_of_mem_unitaryGroup hW_unit b a)
      _ = (∑ i ∈ S_inc, |w i|) * CB := (Finset.sum_mul _ _ _).symm
  have hg2_bdd : ∃ Cg2 : ℝ, 0 ≤ Cg2 ∧
      ∀ t U, |dsObsCurve2_p20 e₀ ps w B t U| ≤ Cg2 := by
    refine ⟨(1 / (N : ℝ)) * ((∑ i ∈ S_inc, |w i|) * CB2),
      mul_nonneg hinv_nn (mul_nonneg hS_nn hCB2_nn), fun t U => ?_⟩
    unfold dsObsCurve2_p20
    rw [abs_mul, abs_neg, abs_of_pos (div_pos zero_lt_one hNr_pos)]
    refine mul_le_mul_of_nonneg_left ?_ hinv_nn
    calc
      |∑ i ∈ S_inc, w i * (((B ^ 2) * TruthMines.Core.unitaryExpCurve
          (rootedIncidentHolonomy U e₀ (ps i)).1 B t).trace).re|
          ≤ ∑ i ∈ S_inc, |w i| * |(((B ^ 2) * TruthMines.Core.unitaryExpCurve
              (rootedIncidentHolonomy U e₀ (ps i)).1 B t).trace).re| := by
            refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
            rw [abs_mul]
      _ ≤ ∑ i ∈ S_inc, |w i| * CB2 := by
            refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
            have hW_unit : TruthMines.Core.unitaryExpCurve
                (rootedIncidentHolonomy U e₀ (ps i)).1 B t ∈ Matrix.unitaryGroup (Fin N) ℂ :=
              TruthMines.Core.unitaryExpCurve_mem_unitaryGroup
                ((Matrix.mem_specialUnitaryGroup_iff.mp
                  (rootedIncidentHolonomy U e₀ (ps i)).2).1) hBH t
            refine (Complex.abs_re_le_norm _).trans ((norm_matrix_trace_mul_le_p20 _ _).trans ?_)
            refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => ?_
            exact mul_le_of_le_one_right (norm_nonneg _)
              (entry_norm_le_one_of_mem_unitaryGroup hW_unit b a)
      _ = (∑ i ∈ S_inc, |w i|) * CB2 := (Finset.sum_mul _ _ _).symm
  exact ⟨hexp_bdd, hg_bdd, hs1_bdd, hs2_bdd, hg1_bdd, hg2_bdd⟩

private theorem cont_dsAction_and_dsObs_p20
    {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (β : ℝ) (e₀ : Link4D L)
    {ι : Type*} [Fintype ι] (ps : ι → Plaquette4D L) (w : ι → ℝ) (c₀ : ℝ)
    (hF_cont : Continuous (dsIndexedPlaqObs_p20 (N := N) ps w c₀))
    (hQ_cont : Continuous (linkGibbsUpdate e₀ β (dsIndexedPlaqObs_p20 (N := N) ps w c₀)))
    (B : Matrix (Fin N) (Fin N) ℂ) (hBH : B.IsHermitian) (hBtr : B.trace = 0) :
    (∀ t : ℝ, Continuous (fun U => Real.exp (-dsActionCurve_p20 β e₀ B hBH hBtr t U))) ∧
    (∀ t : ℝ, Continuous (dsObsCurve_p20 β e₀ ps w c₀ B hBH hBtr t)) ∧
    (∀ t : ℝ, Continuous (dsActionCurve1_p20 β e₀ B t)) ∧
    Continuous (dsActionCurve2_p20 β e₀ B 0) ∧
    (∀ t : ℝ, Continuous (dsObsCurve1_p20 (N := N) e₀ ps w B t)) ∧
    Continuous (dsObsCurve2_p20 (N := N) e₀ ps w B 0) := by
  have he : ∀ a : Fin N, Continuous (fun M : Matrix (Fin N) (Fin N) ℂ => M a a) := by
    intro a
    change Continuous (fun M : Fin N → Fin N → ℂ => M a a)
    exact (continuous_apply a).comp (continuous_apply a)
  refine ⟨fun _ => (continuous_boltzmannWeight β).comp (continuous_const.mul continuous_id),
    fun _ => (hF_cont.comp (continuous_const.mul continuous_id)).sub hQ_cont,
    ?_, ?_, ?_, ?_⟩
  · intro t; unfold dsActionCurve1_p20
    refine continuous_const.mul (continuous_finsetSum _ fun p _ => ?_)
    have hc : Continuous (fun U : GaugeConfig N L =>
        B * TruthMines.Core.unitaryExpCurve (rootedIncidentHolonomy U e₀ p).1 B t) :=
      continuous_const.matrix_mul
        ((continuous_rootedIncidentHolonomy e₀ p).matrix_mul continuous_const)
    unfold Matrix.trace Matrix.diag
    exact Complex.continuous_im.comp (continuous_finsetSum _ fun a _ => (he a).comp hc)
  · unfold dsActionCurve2_p20
    refine continuous_const.mul (continuous_finsetSum _ fun p _ => ?_)
    have hc : Continuous (fun U : GaugeConfig N L =>
        (B ^ 2) * TruthMines.Core.unitaryExpCurve (rootedIncidentHolonomy U e₀ p).1 B 0) :=
      continuous_const.matrix_mul
        ((continuous_rootedIncidentHolonomy e₀ p).matrix_mul continuous_const)
    unfold Matrix.trace Matrix.diag
    exact Complex.continuous_re.comp (continuous_finsetSum _ fun a _ => (he a).comp hc)
  · intro t; unfold dsObsCurve1_p20
    refine continuous_const.mul (continuous_finsetSum _ fun i _ => continuous_const.mul ?_)
    have hc : Continuous (fun U : GaugeConfig N L =>
        B * TruthMines.Core.unitaryExpCurve (rootedIncidentHolonomy U e₀ (ps i)).1 B t) :=
      continuous_const.matrix_mul
        ((continuous_rootedIncidentHolonomy e₀ (ps i)).matrix_mul continuous_const)
    unfold Matrix.trace Matrix.diag
    exact Complex.continuous_im.comp (continuous_finsetSum _ fun a _ => (he a).comp hc)
  · unfold dsObsCurve2_p20
    refine continuous_const.mul (continuous_finsetSum _ fun i _ => continuous_const.mul ?_)
    have hc : Continuous (fun U : GaugeConfig N L =>
        (B ^ 2) * TruthMines.Core.unitaryExpCurve (rootedIncidentHolonomy U e₀ (ps i)).1 B 0) :=
      continuous_const.matrix_mul
        ((continuous_rootedIncidentHolonomy e₀ (ps i)).matrix_mul continuous_const)
    unfold Matrix.trace Matrix.diag
    exact Complex.continuous_re.comp (continuous_finsetSum _ fun a _ => (he a).comp hc)

private theorem dysonSchwinger_linkGibbsUpdate_singleGen_p20
    {N : ℕ} (hN : 1 ≤ N) {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (hL : ∀ μ, 2 ≤ L μ) (β : ℝ) (e₀ : Link4D L)
    {ι : Type*} [Fintype ι] (ps : ι → Plaquette4D L) (w : ι → ℝ) (c₀ : ℝ)
    (B : Matrix (Fin N) (Fin N) ℂ) (hBH : B.IsHermitian) (hBtr : B.trace = 0) :
    wilsonExpectation N L β
        (fun U => dsObsCurve2_p20 e₀ ps w B 0 U) =
      wilsonExpectation N L β
        (fun U => (dsIndexedPlaqObs_p20 ps w c₀ U -
            linkGibbsUpdate e₀ β (dsIndexedPlaqObs_p20 ps w c₀) U) *
          ((actionFirstVar β e₀ B U) ^ 2 - actionSecondVar β e₀ B U)) := by
  have hF_cont : Continuous (dsIndexedPlaqObs_p20 (N := N) ps w c₀) := by
    unfold dsIndexedPlaqObs_p20
    refine (continuous_finsetSum _ fun i _ => continuous_const.mul ?_).add continuous_const
    exact (Complex.continuous_re.comp
      ((continuous_plaquetteHolonomy (ps i)).subtype_val.matrix_trace)).div_const _
  have hQ_cont : Continuous (linkGibbsUpdate e₀ β (dsIndexedPlaqObs_p20 (N := N) ps w c₀)) :=
    continuous_linkGibbsUpdate e₀ β hF_cont
  have hUt0 : ∀ U : GaugeConfig N L,
      singleLinkMultiplier e₀ (sunExp B hBH hBtr 0) * U = U := by
    intro U
    have hsun0 : sunExp B hBH hBtr 0 = 1 :=
      Subtype.ext (TruthMines.Core.unitaryExp_zero B)
    have h1 : singleLinkMultiplier e₀ (sunExp B hBH hBtr 0) = 1 := by
      rw [hsun0]; funext e; unfold singleLinkMultiplier; split_ifs <;> rfl
    rw [h1, one_mul]
  rcases hasDerivAt_dsAction_and_dsObs_p20 hL β e₀ ps w c₀ B hBH hBtr with
    ⟨hs_deriv, hs1_deriv, hg_deriv, hg1_deriv⟩
  rcases bdd_dsAction_and_dsObs_p20 hN β e₀ ps w c₀ hF_cont B hBH hBtr with
    ⟨hexp_bdd, hg_bdd, hs1_bdd, hs2_bdd, hg1_bdd, hg2_bdd⟩
  rcases cont_dsAction_and_dsObs_p20 β e₀ ps w c₀ hF_cont hQ_cont B hBH hBtr with
    ⟨hexp_cont, hg_cont, hs1_cont, hs2_cont0, hg1_cont, hg2_cont0⟩
  have hI_const : ∀ t : ℝ,
      ∫ U : GaugeConfig N L,
        dsObsCurve_p20 β e₀ ps w c₀ B hBH hBtr t U *
          Real.exp (-dsActionCurve_p20 β e₀ B hBH hBtr t U) ∂(configHaar N L) =
      ∫ U : GaugeConfig N L,
        (dsIndexedPlaqObs_p20 ps w c₀ U -
          linkGibbsUpdate e₀ β (dsIndexedPlaqObs_p20 ps w c₀) U) *
          boltzmannWeight β U ∂(configHaar N L) := by
    intro t
    let Φ_I : GaugeConfig N L → ℝ := fun W =>
      (dsIndexedPlaqObs_p20 ps w c₀ W -
        linkGibbsUpdate e₀ β (dsIndexedPlaqObs_p20 ps w c₀) W) * boltzmannWeight β W
    have hfn : (fun U : GaugeConfig N L =>
        dsObsCurve_p20 β e₀ ps w c₀ B hBH hBtr t U *
          Real.exp (-dsActionCurve_p20 β e₀ B hBH hBtr t U)) =
        fun U => Φ_I (singleLinkMultiplier e₀ (sunExp B hBH hBtr t) * U) := by
      funext U
      dsimp only [Φ_I]
      unfold dsObsCurve_p20 dsActionCurve_p20 boltzmannWeight
      have hupd : singleLinkMultiplier e₀ (sunExp B hBH hBtr t) * U =
          Function.update U e₀ (sunExp B hBH hBtr t * U e₀) := by
        funext e; unfold singleLinkMultiplier
        by_cases h : e = e₀
        · subst h; simp
        · simp [h]
      have hQ : linkGibbsUpdate e₀ β (dsIndexedPlaqObs_p20 ps w c₀)
          (singleLinkMultiplier e₀ (sunExp B hBH hBtr t) * U) =
          linkGibbsUpdate e₀ β (dsIndexedPlaqObs_p20 ps w c₀) U := by
        rw [hupd]; exact linkGibbsUpdate_update_self e₀ β _ U _
      rw [hQ]
    rw [hfn]
    exact integral_mul_left_eq_self (μ := configHaar N L) Φ_I
      (singleLinkMultiplier e₀ (sunExp B hBH hBtr t))
  have hJ_const : ∀ t : ℝ,
      ∫ U : GaugeConfig N L,
        dsObsCurve1_p20 e₀ ps w B t U *
          Real.exp (-dsActionCurve_p20 β e₀ B hBH hBtr t U) ∂(configHaar N L) =
      ∫ U : GaugeConfig N L,
        dsObsCurve1_p20 e₀ ps w B 0 U * boltzmannWeight β U ∂(configHaar N L) := by
    intro t
    let Φ_J : GaugeConfig N L → ℝ := fun W =>
      dsObsCurve1_p20 e₀ ps w B 0 W * boltzmannWeight β W
    have hfn : (fun U : GaugeConfig N L =>
        dsObsCurve1_p20 e₀ ps w B t U *
          Real.exp (-dsActionCurve_p20 β e₀ B hBH hBtr t U)) =
        fun U => Φ_J (singleLinkMultiplier e₀ (sunExp B hBH hBtr t) * U) := by
      funext U
      have hg1_eq : dsObsCurve1_p20 e₀ ps w B t U =
          dsObsCurve1_p20 e₀ ps w B 0 (singleLinkMultiplier e₀ (sunExp B hBH hBtr t) * U) := by
        unfold dsObsCurve1_p20
        refine congrArg (-(1 / (N : ℝ)) * ·) (Finset.sum_congr rfl fun i hi => ?_)
        refine congrArg (w i * ·) (congrArg Complex.im ?_)
        have hmem : e₀ ∈ boundaryFinset (ps i) := (Finset.mem_filter.mp hi).2
        rw [TruthMines.Core.unitaryExpCurve_zero,
          rootedIncidentHolonomy_singleLinkMultiplier_mem hL U e₀ (sunExp B hBH hBtr t) hmem]
        set W := (rootedIncidentHolonomy U e₀ (ps i)).1
        change (B * (W * TruthMines.Core.unitaryExp B t)).trace =
          (B * (TruthMines.Core.unitaryExp B t * W)).trace
        calc
          (B * (W * TruthMines.Core.unitaryExp B t)).trace
              = ((B * W) * TruthMines.Core.unitaryExp B t).trace := by rw [Matrix.mul_assoc]
          _ = (TruthMines.Core.unitaryExp B t * (B * W)).trace := Matrix.trace_mul_comm _ _
          _ = ((TruthMines.Core.unitaryExp B t * B) * W).trace := by rw [Matrix.mul_assoc]
          _ = ((B * TruthMines.Core.unitaryExp B t) * W).trace := by
                rw [unitaryExp_comm_self_p20 B t]
          _ = (B * (TruthMines.Core.unitaryExp B t * W)).trace := by rw [Matrix.mul_assoc]
      dsimp only [Φ_J]
      rw [hg1_eq]
      rfl
    rw [hfn]
    exact integral_mul_left_eq_self (μ := configHaar N L) Φ_J
      (singleLinkMultiplier e₀ (sunExp B hBH hBtr t))
  have hmain := dysonSchwinger_product_second_deriv_p20
    (dsActionCurve_p20 β e₀ B hBH hBtr) (dsActionCurve1_p20 β e₀ B) (dsActionCurve2_p20 β e₀ B)
    (dsObsCurve_p20 β e₀ ps w c₀ B hBH hBtr) (dsObsCurve1_p20 e₀ ps w B) (dsObsCurve2_p20 e₀ ps w B)
    _ _
    hexp_cont hg_cont hs1_cont hs2_cont0 hg1_cont hg2_cont0
    hexp_bdd hg_bdd hs1_bdd hs2_bdd hg1_bdd hg2_bdd
    hs_deriv hs1_deriv hg_deriv hg1_deriv hI_const hJ_const
  have hbw0 : ∀ U : GaugeConfig N L,
      Real.exp (-dsActionCurve_p20 β e₀ B hBH hBtr 0 U) = boltzmannWeight β U := by
    intro U; unfold dsActionCurve_p20 boltzmannWeight; rw [hUt0 U]
  have hg0 : ∀ U : GaugeConfig N L,
      dsObsCurve_p20 β e₀ ps w c₀ B hBH hBtr 0 U =
        dsIndexedPlaqObs_p20 ps w c₀ U -
          linkGibbsUpdate e₀ β (dsIndexedPlaqObs_p20 ps w c₀) U := by
    intro U; unfold dsObsCurve_p20; rw [hUt0 U]
  have hs10 : ∀ U : GaugeConfig N L,
      dsActionCurve1_p20 β e₀ B 0 U = actionFirstVar β e₀ B U := by
    intro U; unfold dsActionCurve1_p20 actionFirstVar
    simp_rw [TruthMines.Core.unitaryExpCurve_zero]
  have hs20 : ∀ U : GaugeConfig N L,
      dsActionCurve2_p20 β e₀ B 0 U = actionSecondVar β e₀ B U := by
    intro U; unfold dsActionCurve2_p20 actionSecondVar
    simp_rw [TruthMines.Core.unitaryExpCurve_zero]
  simp_rw [hbw0, hg0, hs10, hs20] at hmain
  unfold wilsonExpectation
  rw [hmain]

/-- **Exact Non-Perturbative Second-Variation Conditional-Gibbs Dyson–Schwinger Identity**:
For every finite indexed plaquette observable
`F(U) = ∑ i : ι, w(i) * ((1 / N) Re Tr(U_{ps(i)})) + c₀`, link `e₀ : Link4D L`, coupling `β ∈ ℝ`,
and `1 ≤ N` (`∀ μ, 2 ≤ L μ`), differentiating
`∫ (F(U_t) - linkGibbsUpdate e₀ β F U_t) e^{-S_W(β, U_t)} dU` twice at `t = 0` along left `SU(N)`
Haar translations on link `e₀` and summing over all `N²` Casimir generators `suGenerator N α` yields:
`-((N² - 1) / N) * ∑_{i : e₀ ∈ boundaryFinset(ps i)} w(i) * ⟨(1/N) Re Tr(U_{ps i})⟩_β
  = ⟨(F - linkGibbsUpdate e₀ β F) * ∑_α ((actionFirstVar β e₀ T_α)² - actionSecondVar β e₀ T_α)⟩_β`. -/
theorem dysonSchwinger_linkGibbsUpdate_secondVar_indexedPlaquette
    {N : ℕ} (hN : 1 ≤ N) {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (hL : ∀ μ, 2 ≤ L μ) (β : ℝ) (e₀ : Link4D L)
    {ι : Type*} [Fintype ι] (ps : ι → Plaquette4D L) (w : ι → ℝ) (c₀ : ℝ) :
    let F : GaugeConfig N L → ℝ := fun U =>
      (∑ i : ι, w i * (((plaquetteHolonomy U (ps i)).1.trace.re) / (N : ℝ))) + c₀
    let K_ds : GaugeConfig N L → ℝ := fun U =>
      ∑ α : Fin N × Fin N,
        ((actionFirstVar β e₀ (suGenerator N α) U) ^ 2 -
          actionSecondVar β e₀ (suGenerator N α) U);
    (-(((N : ℝ) ^ 2 - 1) / (N : ℝ))) *
        (∑ i ∈ (Finset.univ : Finset ι).filter (fun i => e₀ ∈ boundaryFinset (ps i)),
          w i * wilsonExpectation N L β
            (fun U => ((plaquetteHolonomy U (ps i)).1.trace.re) / (N : ℝ))) =
      wilsonExpectation N L β
        (fun U => (F U - linkGibbsUpdate e₀ β F U) * K_ds U) := by
  intro F K_ds
  classical
  have hNr_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hNr : (N : ℝ) ≠ 0 := ne_of_gt hNr_pos
  have hF_cont : Continuous F := by
    refine (continuous_finsetSum _ fun i _ => continuous_const.mul ?_).add continuous_const
    exact (Complex.continuous_re.comp
      ((continuous_plaquetteHolonomy (ps i)).subtype_val.matrix_trace)).div_const _
  let Q : GaugeConfig N L → ℝ := linkGibbsUpdate e₀ β F
  have hQ_cont : Continuous Q := continuous_linkGibbsUpdate e₀ β hF_cont
  let S_inc : Finset ι := (Finset.univ : Finset ι).filter (fun i => e₀ ∈ boundaryFinset (ps i))
  have hgen : ∀ (B : Matrix (Fin N) (Fin N) ℂ) (hBH : B.IsHermitian) (hBtr : B.trace = 0),
      wilsonExpectation N L β
          (fun U => -(1 / (N : ℝ)) * ∑ i ∈ S_inc,
            w i * (((B ^ 2) * (rootedIncidentHolonomy U e₀ (ps i)).1).trace).re) =
        wilsonExpectation N L β
          (fun U => (F U - Q U) *
            ((actionFirstVar β e₀ B U) ^ 2 - actionSecondVar β e₀ B U)) := by
    intro B hBH hBtr
    have h1 := dysonSchwinger_linkGibbsUpdate_singleGen_p20 hN hL β e₀ ps w c₀ B hBH hBtr
    have hlhs : (fun U : GaugeConfig N L => dsObsCurve2_p20 e₀ ps w B 0 U) =
        fun U => -(1 / (N : ℝ)) * ∑ i ∈ S_inc,
          w i * (((B ^ 2) * (rootedIncidentHolonomy U e₀ (ps i)).1).trace).re := by
      funext U; unfold dsObsCurve2_p20
      have hfin : (Finset.univ : Finset ι).filter (fun i => e₀ ∈ boundaryFinset (ps i)) = S_inc := by
        ext i; simp [S_inc]
      rw [hfin]; simp_rw [TruthMines.Core.unitaryExpCurve_zero]
    have hrhs : dsIndexedPlaqObs_p20 (N := N) ps w c₀ = F := rfl
    rw [hlhs, hrhs] at h1
    exact h1
  -- Sum `hgen` over all `N²` Casimir generators `suGenerator N α`
  have hRHS_sum :
      (∑ α : Fin N × Fin N,
        wilsonExpectation N L β
          (fun U => (F U - Q U) *
            ((actionFirstVar β e₀ (suGenerator N α) U) ^ 2 -
              actionSecondVar β e₀ (suGenerator N α) U))) =
      wilsonExpectation N L β (fun U => (F U - Q U) * K_ds U) := by
    have hcont_term : ∀ α : Fin N × Fin N,
        Continuous (fun U : GaugeConfig N L =>
          (F U - Q U) *
            ((actionFirstVar β e₀ (suGenerator N α) U) ^ 2 -
              actionSecondVar β e₀ (suGenerator N α) U)) := by
      intro α
      have hc1 : Continuous (fun U : GaugeConfig N L =>
          actionFirstVar β e₀ (suGenerator N α) U) := by
        unfold actionFirstVar
        refine continuous_const.mul (continuous_finsetSum _ fun p _ => ?_)
        have hc : Continuous (fun U : GaugeConfig N L =>
            suGenerator N α * (rootedIncidentHolonomy U e₀ p).1) :=
          continuous_const.matrix_mul (continuous_rootedIncidentHolonomy e₀ p)
        unfold Matrix.trace Matrix.diag
        refine Complex.continuous_im.comp (continuous_finsetSum _ fun a _ => ?_)
        have he : Continuous (fun M : Matrix (Fin N) (Fin N) ℂ => M a a) := by
          change Continuous (fun M : Fin N → Fin N → ℂ => M a a)
          exact (continuous_apply a).comp (continuous_apply a)
        exact he.comp hc
      have hc2 : Continuous (fun U : GaugeConfig N L =>
          actionSecondVar β e₀ (suGenerator N α) U) := by
        unfold actionSecondVar
        refine continuous_const.mul (continuous_finsetSum _ fun p _ => ?_)
        have hc : Continuous (fun U : GaugeConfig N L =>
            (suGenerator N α) ^ 2 * (rootedIncidentHolonomy U e₀ p).1) :=
          continuous_const.matrix_mul (continuous_rootedIncidentHolonomy e₀ p)
        unfold Matrix.trace Matrix.diag
        refine Complex.continuous_re.comp (continuous_finsetSum _ fun a _ => ?_)
        have he : Continuous (fun M : Matrix (Fin N) (Fin N) ℂ => M a a) := by
          change Continuous (fun M : Fin N → Fin N → ℂ => M a a)
          exact (continuous_apply a).comp (continuous_apply a)
        exact he.comp hc
      exact (hF_cont.sub hQ_cont).mul ((hc1.pow 2).sub hc2)
    unfold wilsonExpectation
    rw [← Finset.sum_div]
    congr 1
    rw [← integral_finsetSum (f := fun (α : Fin N × Fin N) (U : GaugeConfig N L) =>
        ((F U - Q U) *
          ((actionFirstVar β e₀ (suGenerator N α) U) ^ 2 -
            actionSecondVar β e₀ (suGenerator N α) U)) * boltzmannWeight β U)
      Finset.univ fun α _ =>
      ((hcont_term α).mul (continuous_boltzmannWeight β)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun U => ?_)
    dsimp only [K_ds]
    rw [Finset.mul_sum, Finset.sum_mul]
  have hLHS_sum :
      (∑ α : Fin N × Fin N,
        wilsonExpectation N L β
          (fun U => -(1 / (N : ℝ)) * ∑ i ∈ S_inc,
            w i * ((((suGenerator N α) ^ 2) *
              (rootedIncidentHolonomy U e₀ (ps i)).1).trace).re)) =
      -(((N : ℝ) ^ 2 - 1) / (N : ℝ)) *
        (∑ i ∈ S_inc,
          w i * wilsonExpectation N L β
            (fun U => ((plaquetteHolonomy U (ps i)).1.trace.re) / (N : ℝ))) := by
    have hcont_term : ∀ α : Fin N × Fin N,
        Continuous (fun U : GaugeConfig N L =>
          -(1 / (N : ℝ)) * ∑ i ∈ S_inc,
            w i * ((((suGenerator N α) ^ 2) *
              (rootedIncidentHolonomy U e₀ (ps i)).1).trace).re) := by
      intro α
      refine continuous_const.mul (continuous_finsetSum _ fun i _ => continuous_const.mul ?_)
      have hc : Continuous (fun U : GaugeConfig N L =>
          ((suGenerator N α) ^ 2) * (rootedIncidentHolonomy U e₀ (ps i)).1) :=
        continuous_const.matrix_mul (continuous_rootedIncidentHolonomy e₀ (ps i))
      unfold Matrix.trace Matrix.diag
      refine Complex.continuous_re.comp (continuous_finsetSum _ fun a _ => ?_)
      have he : Continuous (fun M : Matrix (Fin N) (Fin N) ℂ => M a a) := by
        change Continuous (fun M : Fin N → Fin N → ℂ => M a a)
        exact (continuous_apply a).comp (continuous_apply a)
      exact he.comp hc
    have hsum_int :
        (∑ α : Fin N × Fin N,
          wilsonExpectation N L β
            (fun U => -(1 / (N : ℝ)) * ∑ i ∈ S_inc,
              w i * ((((suGenerator N α) ^ 2) *
                (rootedIncidentHolonomy U e₀ (ps i)).1).trace).re)) =
        wilsonExpectation N L β
          (fun U => -(((N : ℝ) ^ 2 - 1) / (N : ℝ)) *
            ∑ i ∈ S_inc, w i * (((plaquetteHolonomy U (ps i)).1.trace.re) / (N : ℝ))) := by
      unfold wilsonExpectation
      rw [← Finset.sum_div]
      congr 1
      rw [← integral_finsetSum (f := fun (α : Fin N × Fin N) (U : GaugeConfig N L) =>
          (-(1 / (N : ℝ)) * ∑ i ∈ S_inc,
            w i * ((((suGenerator N α) ^ 2) *
              (rootedIncidentHolonomy U e₀ (ps i)).1).trace).re) * boltzmannWeight β U)
        Finset.univ fun α _ =>
        ((hcont_term α).mul (continuous_boltzmannWeight β)).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)]
      refine integral_congr_ae (Filter.Eventually.of_forall fun U => ?_)
      dsimp only
      rw [← Finset.sum_mul]
      congr 1
      rw [← Finset.mul_sum, Finset.sum_comm]
      have hinner : (∑ i ∈ S_inc, ∑ α : Fin N × Fin N,
          w i * ((((suGenerator N α) ^ 2) *
            (rootedIncidentHolonomy U e₀ (ps i)).1).trace).re) =
          ∑ i ∈ S_inc,
            w i * (((N : ℝ) - 1 / (N : ℝ)) * ((plaquetteHolonomy U (ps i)).1.trace.re)) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Finset.mul_sum]
        congr 1
        have hre_sum : (∑ α : Fin N × Fin N,
            ((((suGenerator N α) ^ 2) *
              (rootedIncidentHolonomy U e₀ (ps i)).1).trace).re) =
            (((∑ α : Fin N × Fin N, (suGenerator N α) ^ 2) *
              (rootedIncidentHolonomy U e₀ (ps i)).1).trace).re := by
          rw [Finset.sum_mul]
          have htr : ((∑ α : Fin N × Fin N,
              ((suGenerator N α) ^ 2) *
                (rootedIncidentHolonomy U e₀ (ps i)).1).trace).re =
              ∑ α : Fin N × Fin N,
                ((((suGenerator N α) ^ 2) *
                  (rootedIncidentHolonomy U e₀ (ps i)).1).trace).re := by
            rw [Matrix.trace_sum]
            exact map_sum Complex.reAddGroupHom _ _
          exact htr.symm
        rw [hre_sum, sum_suGenerator_sq hN, Matrix.smul_mul, Matrix.one_mul,
          Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul,
          re_trace_rootedIncidentHolonomy]
      rw [hinner]
      have hpt : ∀ i ∈ S_inc,
          w i * (((N : ℝ) - 1 / (N : ℝ)) * ((plaquetteHolonomy U (ps i)).1.trace.re)) =
          ((N : ℝ) ^ 2 - 1) * (w i * (((plaquetteHolonomy U (ps i)).1.trace.re) / (N : ℝ))) := by
        intro i _; field_simp [hNr]
      rw [Finset.sum_congr rfl hpt, ← Finset.mul_sum]
      field_simp [hNr]
    rw [hsum_int, wilsonExpectation_const_mul]
    congr 1
    unfold wilsonExpectation
    have hfn : (fun U : GaugeConfig N L =>
        (∑ i ∈ S_inc, w i * (((plaquetteHolonomy U (ps i)).1.trace.re) / (N : ℝ))) *
          boltzmannWeight β U) =
        fun U => ∑ i ∈ S_inc,
          (w i * (((plaquetteHolonomy U (ps i)).1.trace.re) / (N : ℝ))) *
            boltzmannWeight β U := by
      funext U; exact Finset.sum_mul _ _ _
    rw [hfn,
      integral_finsetSum (f := fun i (U : GaugeConfig N L) =>
          (w i * (((plaquetteHolonomy U (ps i)).1.trace.re) / (N : ℝ))) * boltzmannWeight β U)
        S_inc fun i _ =>
        (((continuous_const.mul
          ((Complex.continuous_re.comp
            ((continuous_plaquetteHolonomy (ps i)).subtype_val.matrix_trace)).div_const _)).mul
          (continuous_boltzmannWeight β)).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _))]
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hi_eq : (fun U : GaugeConfig N L =>
        (w i * (((plaquetteHolonomy U (ps i)).1.trace.re) / (N : ℝ))) *
          boltzmannWeight β U) =
        fun U => w i * ((((plaquetteHolonomy U (ps i)).1.trace.re) / (N : ℝ)) *
          boltzmannWeight β U) := by
      funext U; ring
    rw [hi_eq, integral_const_mul, mul_div_assoc]
  rw [← hLHS_sum, ← hRHS_sum]
  exact Finset.sum_congr rfl fun α _ =>
    hgen (suGenerator N α) (suGenerator_isHermitian N α) (suGenerator_trace_eq_zero hN α)

/-- **All-Coupling (`β > 0`), 4D-Volume-Uniform, `e^{-12β}`-Free Dyson–Schwinger Single-Link
Conditional-Gibbs Fluctuation Lower Bound**:
For every `N ≥ 2`, 4D periodic torus with `∀ μ, 2 ≤ L μ`, coupling `β > 0`, link `e₀ : Link4D L`,
and linear plaquette observable
`F(U) = ∑ i : ι, w(i) * ((1 / N) Re Tr(U_{ps(i)})) + c₀`,
combining `dysonSchwinger_linkGibbsUpdate_secondVar_indexedPlaquette` with Cauchy–Schwarz on the
second-variation Casimir kernel `K_ds` and the exact single-link Dyson–Schwinger balance
`⟨∑_α (actionFirstVar β e₀ T_α)²⟩_β = ⟨∑_α actionSecondVar β e₀ T_α⟩_β` yields:
`(((N : ℝ) ^ 2 - 1) *
  (∑ i ∈ Finset.univ.filter (fun i => e₀ ∈ boundaryFinset (ps i)),
    w i * ⟨(1 / N) Re Tr(U_{ps i})⟩_β) ^ 2) /
  (1728 * β ^ 3 + 72 * ((N : ℝ) ^ 2 - 1) * β ^ 2)
  ≤ ⟨(F - linkGibbsUpdate e₀ β F)²⟩_β`. -/
theorem linkGibbsUpdate_fluct_indexedPlaquette_ge_inv_beta_cube
    {N : ℕ} (hN : 2 ≤ N) {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (hL : ∀ μ, 2 ≤ L μ) {β : ℝ} (hβ : 0 < β) (e₀ : Link4D L)
    {ι : Type*} [Fintype ι] (ps : ι → Plaquette4D L) (w : ι → ℝ) (c₀ : ℝ) :
    let F : GaugeConfig N L → ℝ := fun U =>
      (∑ i : ι, w i * (((plaquetteHolonomy U (ps i)).1.trace.re) / (N : ℝ))) + c₀
    let S_inc : Finset ι := (Finset.univ : Finset ι).filter (fun i => e₀ ∈ boundaryFinset (ps i))
    (((N : ℝ) ^ 2 - 1) *
        (∑ i ∈ S_inc,
          w i * wilsonExpectation N L β
            (fun U => ((plaquetteHolonomy U (ps i)).1.trace.re) / (N : ℝ))) ^ 2) /
      (1728 * β ^ 3 + 72 * ((N : ℝ) ^ 2 - 1) * β ^ 2) ≤
      wilsonExpectation N L β (fun U => (F U - linkGibbsUpdate e₀ β F U) ^ 2) := by
  intro F S_inc
  have hN1 : 1 ≤ N := by omega
  have hNr_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hNr : (N : ℝ) ≠ 0 := ne_of_gt hNr_pos
  have hN2_gt1 : (1 : ℝ) < (N : ℝ) ^ 2 := by
    have h2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    nlinarith
  have hN2_sub_pos : (0 : ℝ) < (N : ℝ) ^ 2 - 1 := by linarith
  let A : GaugeConfig N L → ℝ := fun U =>
    ∑ α : Fin N × Fin N, (actionFirstVar β e₀ (suGenerator N α) U) ^ 2
  let D : GaugeConfig N L → ℝ := fun U =>
    ∑ α : Fin N × Fin N, actionSecondVar β e₀ (suGenerator N α) U
  let K_ds : GaugeConfig N L → ℝ := fun U =>
    ∑ α : Fin N × Fin N,
      ((actionFirstVar β e₀ (suGenerator N α) U) ^ 2 -
        actionSecondVar β e₀ (suGenerator N α) U)
  have hK_eq : ∀ U : GaugeConfig N L, K_ds U = A U - D U := fun _ =>
    Finset.sum_sub_distrib _ _
  have hA_cont : Continuous A := by
    refine continuous_finsetSum _ fun α _ => ?_
    have hc1 : Continuous (fun U : GaugeConfig N L =>
        actionFirstVar β e₀ (suGenerator N α) U) := by
      unfold actionFirstVar
      refine continuous_const.mul (continuous_finsetSum _ fun p _ => ?_)
      have hc : Continuous (fun U : GaugeConfig N L =>
          suGenerator N α * (rootedIncidentHolonomy U e₀ p).1) :=
        continuous_const.matrix_mul (continuous_rootedIncidentHolonomy e₀ p)
      unfold Matrix.trace Matrix.diag
      refine Complex.continuous_im.comp (continuous_finsetSum _ fun a _ => ?_)
      have he : Continuous (fun M : Matrix (Fin N) (Fin N) ℂ => M a a) := by
        change Continuous (fun M : Fin N → Fin N → ℂ => M a a)
        exact (continuous_apply a).comp (continuous_apply a)
      exact he.comp hc
    exact hc1.pow 2
  have hD_cont : Continuous D := by
    refine continuous_finsetSum _ fun α _ => ?_
    unfold actionSecondVar
    refine continuous_const.mul (continuous_finsetSum _ fun p _ => ?_)
    have hc : Continuous (fun U : GaugeConfig N L =>
        (suGenerator N α) ^ 2 * (rootedIncidentHolonomy U e₀ p).1) :=
      continuous_const.matrix_mul (continuous_rootedIncidentHolonomy e₀ p)
    unfold Matrix.trace Matrix.diag
    refine Complex.continuous_re.comp (continuous_finsetSum _ fun a _ => ?_)
    have he : Continuous (fun M : Matrix (Fin N) (Fin N) ℂ => M a a) := by
      change Continuous (fun M : Fin N → Fin N → ℂ => M a a)
      exact (continuous_apply a).comp (continuous_apply a)
    exact he.comp hc
  have hK_cont : Continuous K_ds := by
    have hfn : K_ds = fun U => A U - D U := funext hK_eq
    rw [hfn]; exact hA_cont.sub hD_cont
  have hF_cont : Continuous F := by
    refine (continuous_finsetSum _ fun i _ => continuous_const.mul ?_).add continuous_const
    exact (Complex.continuous_re.comp
      ((continuous_plaquetteHolonomy (ps i)).subtype_val.matrix_trace)).div_const _
  let Δ : GaugeConfig N L → ℝ := fun U => F U - linkGibbsUpdate e₀ β F U
  have hΔ_cont : Continuous Δ := hF_cont.sub (continuous_linkGibbsUpdate e₀ β hF_cont)
  -- Pointwise bounds on `D` and `A`
  have hD_formula : ∀ U : GaugeConfig N L,
      D U = (β * (((N : ℝ) ^ 2 - 1) / (N : ℝ))) *
        ∑ p ∈ incidentPlaquettes e₀, ((plaquetteHolonomy U p).1.trace.re) / (N : ℝ) := by
    intro U
    dsimp only [D]
    unfold actionSecondVar
    rw [← Finset.mul_sum, Finset.sum_comm]
    have hinner : (∑ p ∈ incidentPlaquettes e₀, ∑ α : Fin N × Fin N,
        ((((suGenerator N α) ^ 2) * (rootedIncidentHolonomy U e₀ p).1).trace).re) =
        ∑ p ∈ incidentPlaquettes e₀,
          ((N : ℝ) - 1 / (N : ℝ)) * ((plaquetteHolonomy U p).1.trace.re) := by
      refine Finset.sum_congr rfl fun p _ => ?_
      have hre_sum : (∑ α : Fin N × Fin N,
          ((((suGenerator N α) ^ 2) * (rootedIncidentHolonomy U e₀ p).1).trace).re) =
          (((∑ α : Fin N × Fin N, (suGenerator N α) ^ 2) *
            (rootedIncidentHolonomy U e₀ p).1).trace).re := by
        rw [Finset.sum_mul]
        have htr : ((∑ α : Fin N × Fin N,
            ((suGenerator N α) ^ 2) * (rootedIncidentHolonomy U e₀ p).1).trace).re =
            ∑ α : Fin N × Fin N,
              ((((suGenerator N α) ^ 2) * (rootedIncidentHolonomy U e₀ p).1).trace).re := by
          rw [Matrix.trace_sum]
          exact map_sum Complex.reAddGroupHom _ _
        exact htr.symm
      rw [hre_sum, sum_suGenerator_sq hN1, Matrix.smul_mul, Matrix.one_mul,
        Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul,
        re_trace_rootedIncidentHolonomy]
    rw [hinner, ← Finset.mul_sum, ← Finset.sum_div]
    field_simp [hNr]
  have hD_abs : ∀ U : GaugeConfig N L,
      |D U| ≤ 6 * β * (((N : ℝ) ^ 2 - 1) / (N : ℝ)) := by
    intro U
    rw [hD_formula U, abs_mul, abs_of_pos (by positivity : 0 < β * (((N : ℝ) ^ 2 - 1) / (N : ℝ)))]
    have hsum_le : |∑ p ∈ incidentPlaquettes e₀,
        ((plaquetteHolonomy U p).1.trace.re) / (N : ℝ)| ≤ 6 := by
      calc
        |∑ p ∈ incidentPlaquettes e₀,
            ((plaquetteHolonomy U p).1.trace.re) / (N : ℝ)|
            ≤ ∑ p ∈ incidentPlaquettes e₀,
                |((plaquetteHolonomy U p).1.trace.re) / (N : ℝ)| :=
              Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _p ∈ incidentPlaquettes e₀, (1 : ℝ) := by
              refine Finset.sum_le_sum fun p _ => ?_
              rw [abs_div, abs_of_pos hNr_pos, div_le_one hNr_pos]
              exact abs_re_trace_le_dim_of_mem_unitaryGroup
                ((Matrix.mem_specialUnitaryGroup_iff.mp (plaquetteHolonomy U p).2).1)
        _ ≤ 6 := by
              rw [Finset.sum_const, nsmul_eq_mul, mul_one]
              exact_mod_cast card_incidentPlaquettes_le_six e₀
    nlinarith [show 0 < β * (((N : ℝ) ^ 2 - 1) / (N : ℝ)) by positivity]
  have hA_bounds : ∀ U : GaugeConfig N L, 0 ≤ A U ∧ A U ≤ (144 * β ^ 2) / (N : ℝ) := by
    intro U
    refine ⟨Finset.sum_nonneg fun _ _ => sq_nonneg _, ?_⟩
    have hcs : ∀ α : Fin N × Fin N,
        (actionFirstVar β e₀ (suGenerator N α) U) ^ 2 ≤
          (β / (N : ℝ)) ^ 2 * (6 * ∑ p ∈ incidentPlaquettes e₀,
            (((suGenerator N α * (rootedIncidentHolonomy U e₀ p).1).trace).im) ^ 2) := by
      intro α
      unfold actionFirstVar
      rw [mul_pow]
      refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
      set s := incidentPlaquettes e₀
      set a : Plaquette4D L → ℝ := fun p =>
        ((suGenerator N α * (rootedIncidentHolonomy U e₀ p).1).trace).im
      have h1 : (∑ p ∈ s, a p) ^ 2 ≤ (s.card : ℝ) * ∑ p ∈ s, (a p) ^ 2 := by
        have hnonneg : 0 ≤ ∑ p ∈ s, ∑ q ∈ s, (a p - a q) ^ 2 :=
          Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
        have hexpand : (∑ p ∈ s, ∑ q ∈ s, (a p - a q) ^ 2) =
            2 * ((s.card : ℝ) * ∑ p ∈ s, (a p) ^ 2 - (∑ p ∈ s, a p) ^ 2) := by
          have hsub : ∀ p q : Plaquette4D L,
              (a p - a q) ^ 2 = (a p) ^ 2 - 2 * a p * a q + (a q) ^ 2 := fun _ _ => by ring
          simp_rw [hsub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
          have h1s : (∑ p ∈ s, ∑ _q ∈ s, (a p) ^ 2) = (s.card : ℝ) * ∑ p ∈ s, (a p) ^ 2 := by
            simp [Finset.mul_sum]
          have h2s : (∑ _p ∈ s, ∑ q ∈ s, (a q) ^ 2) = (s.card : ℝ) * ∑ q ∈ s, (a q) ^ 2 := by
            rw [Finset.sum_const, nsmul_eq_mul]
          have hmid : (∑ p ∈ s, ∑ q ∈ s, 2 * a p * a q) = 2 * (∑ p ∈ s, a p) ^ 2 := by
            rw [sq, Finset.sum_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl fun p _ => ?_
            rw [Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun q _ => by ring
          rw [h1s, h2s, hmid]; ring
        linarith
      exact h1.trans (mul_le_mul_of_nonneg_right
        (by exact_mod_cast card_incidentPlaquettes_le_six e₀)
        (Finset.sum_nonneg fun _ _ => sq_nonneg _))
    have hlink_le : A U ≤ ((12 * β ^ 2) / (N : ℝ)) *
        ∑ p ∈ incidentPlaquettes e₀,
          (1 - ((plaquetteHolonomy U p).1.trace.re) / (N : ℝ)) := by
      calc
        A U ≤ ∑ α : Fin N × Fin N,
              (β / (N : ℝ)) ^ 2 * (6 * ∑ p ∈ incidentPlaquettes e₀,
                (((suGenerator N α * (rootedIncidentHolonomy U e₀ p).1).trace).im) ^ 2) :=
              Finset.sum_le_sum fun α _ => hcs α
        _ = (6 * (β / (N : ℝ)) ^ 2) * ∑ p ∈ incidentPlaquettes e₀,
              ∑ α : Fin N × Fin N,
                (((suGenerator N α * (rootedIncidentHolonomy U e₀ p).1).trace).im) ^ 2 := by
              rw [← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_comm]; ring
        _ ≤ (6 * (β / (N : ℝ)) ^ 2) * ∑ p ∈ incidentPlaquettes e₀,
              2 * ((N : ℝ) - ((plaquetteHolonomy U p).1.trace.re)) := by
              refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun p _ => ?_) (by positivity)
              have hsu := sum_im_trace_suGenerator_mul_sq_le
                ((Matrix.mem_specialUnitaryGroup_iff.mp (rootedIncidentHolonomy U e₀ p).2).1)
              rwa [re_trace_rootedIncidentHolonomy] at hsu
        _ = ((12 * β ^ 2) / (N : ℝ)) *
              ∑ p ∈ incidentPlaquettes e₀,
                (1 - ((plaquetteHolonomy U p).1.trace.re) / (N : ℝ)) := by
              have hfactor : ∀ p : Plaquette4D L,
                  2 * ((N : ℝ) - ((plaquetteHolonomy U p).1.trace.re)) =
                  (2 * (N : ℝ)) * (1 - ((plaquetteHolonomy U p).1.trace.re) / (N : ℝ)) := by
                intro p; field_simp [hNr]
              simp_rw [hfactor, ← Finset.mul_sum]
              field_simp [hNr]; ring
    have hsum12 : ∑ p ∈ incidentPlaquettes e₀,
        (1 - ((plaquetteHolonomy U p).1.trace.re) / (N : ℝ)) ≤ 12 := by
      calc
        ∑ p ∈ incidentPlaquettes e₀,
            (1 - ((plaquetteHolonomy U p).1.trace.re) / (N : ℝ))
            ≤ ∑ _p ∈ incidentPlaquettes e₀, (2 : ℝ) := by
              refine Finset.sum_le_sum fun p _ => ?_
              have habs : |((plaquetteHolonomy U p).1.trace.re) / (N : ℝ)| ≤ 1 := by
                rw [abs_div, abs_of_pos hNr_pos, div_le_one hNr_pos]
                exact abs_re_trace_le_dim_of_mem_unitaryGroup
                  ((Matrix.mem_specialUnitaryGroup_iff.mp (plaquetteHolonomy U p).2).1)
              linarith [(abs_le.mp habs).1]
        _ ≤ 12 := by
              rw [Finset.sum_const, nsmul_eq_mul]
              have hc6 : ((incidentPlaquettes e₀).card : ℝ) ≤ 6 := by
                exact_mod_cast card_incidentPlaquettes_le_six e₀
              linarith
    calc
      A U ≤ ((12 * β ^ 2) / (N : ℝ)) * 12 :=
        hlink_le.trans (mul_le_mul_of_nonneg_left hsum12 (by positivity))
      _ = (144 * β ^ 2) / (N : ℝ) := by ring
  have hexp_mono : ∀ {f₁ f₂ : GaugeConfig N L → ℝ},
      Continuous f₁ → Continuous f₂ → (∀ U, f₁ U ≤ f₂ U) →
      wilsonExpectation N L β f₁ ≤ wilsonExpectation N L β f₂ := by
    intro f₁ f₂ hc₁ hc₂ hle
    unfold wilsonExpectation
    refine div_le_div_of_nonneg_right ?_ (le_of_lt (partitionFunction_pos N L β))
    exact integral_mono
      ((hc₁.mul (continuous_boltzmannWeight β)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _))
      ((hc₂.mul (continuous_boltzmannWeight β)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _))
      fun U => mul_le_mul_of_nonneg_right (hle U) (le_of_lt (boltzmannWeight_pos β U))
  have hEA_eq_ED : wilsonExpectation N L β A = wilsonExpectation N L β D := by
    have hc1 : ∀ α : Fin N × Fin N,
        Continuous (fun U : GaugeConfig N L =>
          (actionFirstVar β e₀ (suGenerator N α) U) ^ 2) := by
      intro α
      unfold actionFirstVar
      refine (continuous_const.mul (continuous_finsetSum _ fun p _ => ?_)).pow 2
      have hc : Continuous (fun U : GaugeConfig N L =>
          suGenerator N α * (rootedIncidentHolonomy U e₀ p).1) :=
        continuous_const.matrix_mul (continuous_rootedIncidentHolonomy e₀ p)
      unfold Matrix.trace Matrix.diag
      refine Complex.continuous_im.comp (continuous_finsetSum _ fun a _ => ?_)
      have he : Continuous (fun M : Matrix (Fin N) (Fin N) ℂ => M a a) := by
        change Continuous (fun M : Fin N → Fin N → ℂ => M a a)
        exact (continuous_apply a).comp (continuous_apply a)
      exact he.comp hc
    have hc2 : ∀ α : Fin N × Fin N,
        Continuous (fun U : GaugeConfig N L =>
          actionSecondVar β e₀ (suGenerator N α) U) := by
      intro α
      unfold actionSecondVar
      refine continuous_const.mul (continuous_finsetSum _ fun p _ => ?_)
      have hc : Continuous (fun U : GaugeConfig N L =>
          (suGenerator N α) ^ 2 * (rootedIncidentHolonomy U e₀ p).1) :=
        continuous_const.matrix_mul (continuous_rootedIncidentHolonomy e₀ p)
      unfold Matrix.trace Matrix.diag
      refine Complex.continuous_re.comp (continuous_finsetSum _ fun a _ => ?_)
      have he : Continuous (fun M : Matrix (Fin N) (Fin N) ℂ => M a a) := by
        change Continuous (fun M : Fin N → Fin N → ℂ => M a a)
        exact (continuous_apply a).comp (continuous_apply a)
      exact he.comp hc
    have hZ_ne : partitionFunction N L β ≠ 0 := ne_of_gt (partitionFunction_pos N L β)
    unfold wilsonExpectation
    apply congrArg (· / partitionFunction N L β)
    dsimp only [A, D]
    simp_rw [Finset.sum_mul]
    rw [integral_finsetSum (f := fun (α : Fin N × Fin N) (U : GaugeConfig N L) =>
          (actionFirstVar β e₀ (suGenerator N α) U) ^ 2 * boltzmannWeight β U)
        Finset.univ fun α _ =>
        ((hc1 α).mul (continuous_boltzmannWeight β)).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _),
      integral_finsetSum (f := fun (α : Fin N × Fin N) (U : GaugeConfig N L) =>
          actionSecondVar β e₀ (suGenerator N α) U * boltzmannWeight β U)
        Finset.univ fun α _ =>
        ((hc2 α).mul (continuous_boltzmannWeight β)).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)]
    refine Finset.sum_congr rfl fun α _ => ?_
    have hid := wilsonExpectation_sq_firstVar_eq_secondVar hL β e₀
      (suGenerator_isHermitian N α) (suGenerator_trace_eq_zero hN1 α)
    unfold wilsonExpectation at hid
    exact (div_left_inj' hZ_ne).mp hid
  let W_upper : ℝ := (((N : ℝ) ^ 2 - 1) / ((N : ℝ) ^ 2)) *
    (1728 * β ^ 3 + 72 * ((N : ℝ) ^ 2 - 1) * β ^ 2)
  have hW_pos : 0 < W_upper := by positivity
  have hEK2_le : wilsonExpectation N L β (fun U => (K_ds U) ^ 2) ≤ W_upper := by
    have hA2_cont : Continuous (fun U : GaugeConfig N L => (A U) ^ 2) := hA_cont.pow 2
    have hD2_cont : Continuous (fun U : GaugeConfig N L => (D U) ^ 2) := hD_cont.pow 2
    have hK2_cont : Continuous (fun U : GaugeConfig N L => (K_ds U) ^ 2) := hK_cont.pow 2
    have hED_le : wilsonExpectation N L β D ≤ 6 * β * (((N : ℝ) ^ 2 - 1) / (N : ℝ)) := by
      have h := hexp_mono hD_cont continuous_const
        fun U => (le_abs_self (D U)).trans (hD_abs U)
      rwa [wilsonExpectation_const] at h
    have hED2_le : wilsonExpectation N L β (fun U => (D U) ^ 2) ≤
        36 * β ^ 2 * (((N : ℝ) ^ 2 - 1) / (N : ℝ)) ^ 2 := by
      have h := hexp_mono (f₁ := fun U => (D U) ^ 2)
        (f₂ := fun _ => 36 * β ^ 2 * (((N : ℝ) ^ 2 - 1) / (N : ℝ)) ^ 2)
        hD2_cont continuous_const fun U => by
        have habs := hD_abs U
        have hsq : |D U| ^ 2 ≤ (6 * β * (((N : ℝ) ^ 2 - 1) / (N : ℝ))) ^ 2 :=
          pow_le_pow_left₀ (abs_nonneg _) habs 2
        rw [sq_abs] at hsq
        have hrw : (6 * β * (((N : ℝ) ^ 2 - 1) / (N : ℝ))) ^ 2 =
            36 * β ^ 2 * (((N : ℝ) ^ 2 - 1) / (N : ℝ)) ^ 2 := by ring
        rwa [hrw] at hsq
      rwa [wilsonExpectation_const] at h
    have hEA2_le : wilsonExpectation N L β (fun U => (A U) ^ 2) ≤
        ((864 * ((N : ℝ) ^ 2 - 1)) / ((N : ℝ) ^ 2)) * β ^ 3 := by
      have h1 := hexp_mono (f₁ := fun U => (A U) ^ 2)
        (f₂ := fun U => ((144 * β ^ 2) / (N : ℝ)) * A U)
        hA2_cont (continuous_const.mul hA_cont) fun U => by
        have ⟨hnn, hhi⟩ := hA_bounds U
        calc (A U) ^ 2 = A U * A U := sq _
          _ ≤ ((144 * β ^ 2) / (N : ℝ)) * A U := mul_le_mul_of_nonneg_right hhi hnn
      rw [wilsonExpectation_const_mul, hEA_eq_ED] at h1
      calc
        wilsonExpectation N L β (fun U => (A U) ^ 2)
            ≤ ((144 * β ^ 2) / (N : ℝ)) * (6 * β * (((N : ℝ) ^ 2 - 1) / (N : ℝ))) :=
              h1.trans (mul_le_mul_of_nonneg_left hED_le (by positivity))
        _ = ((864 * ((N : ℝ) ^ 2 - 1)) / ((N : ℝ) ^ 2)) * β ^ 3 := by
              field_simp [hNr]; ring
    have hpt_K2 : ∀ U : GaugeConfig N L, (K_ds U) ^ 2 ≤ 2 * (A U) ^ 2 + 2 * (D U) ^ 2 := by
      intro U
      have hnn : 0 ≤ (A U + D U) ^ 2 := sq_nonneg _
      have hid : 2 * (A U) ^ 2 + 2 * (D U) ^ 2 - (K_ds U) ^ 2 = (A U + D U) ^ 2 := by
        rw [hK_eq U]; ring
      linarith
    have hK2 := hexp_mono (f₁ := fun U => (K_ds U) ^ 2)
      (f₂ := fun U => (2 : ℝ) * (A U) ^ 2 + (2 : ℝ) * (D U) ^ 2)
      hK2_cont
      ((continuous_const.mul hA2_cont).add (continuous_const.mul hD2_cont)) hpt_K2
    rw [wilsonExpectation_add β
        (f := fun U => (2 : ℝ) * (A U) ^ 2) (g := fun U => (2 : ℝ) * (D U) ^ 2)
        (continuous_const.mul hA2_cont) (continuous_const.mul hD2_cont),
      wilsonExpectation_const_mul, wilsonExpectation_const_mul] at hK2
    have hcomb : 2 * (((864 * ((N : ℝ) ^ 2 - 1)) / ((N : ℝ) ^ 2)) * β ^ 3) +
        2 * (36 * β ^ 2 * (((N : ℝ) ^ 2 - 1) / (N : ℝ)) ^ 2) = W_upper := by
      dsimp only [W_upper]; field_simp [hNr]; ring
    exact hK2.trans ((add_le_add
      (mul_le_mul_of_nonneg_left hEA2_le (by norm_num))
      (mul_le_mul_of_nonneg_left hED2_le (by norm_num))).trans (le_of_eq hcomb))
  -- Quadratic Cauchy–Schwarz with `t = -m / W_upper`
  set m_val : ℝ := wilsonExpectation N L β (fun U => Δ U * K_ds U)
  set t₀ : ℝ := -m_val / W_upper
  have hK2_cont' : Continuous (fun U : GaugeConfig N L => (K_ds U) ^ 2) := hK_cont.pow 2
  have hΔ2_cont : Continuous (fun U : GaugeConfig N L => (Δ U) ^ 2) := hΔ_cont.pow 2
  have hquad_nn : 0 ≤ wilsonExpectation N L β (fun U => (t₀ * K_ds U + Δ U) ^ 2) := by
    unfold wilsonExpectation
    exact div_nonneg
      (integral_nonneg fun U =>
        mul_nonneg (sq_nonneg _) (le_of_lt (boltzmannWeight_pos β U)))
      (le_of_lt (partitionFunction_pos N L β))
  have hquad_exp : wilsonExpectation N L β (fun U => (t₀ * K_ds U + Δ U) ^ 2) =
      t₀ ^ 2 * wilsonExpectation N L β (fun U => (K_ds U) ^ 2) +
        (2 * t₀) * m_val + wilsonExpectation N L β (fun U => (Δ U) ^ 2) := by
    have hpt : (fun U : GaugeConfig N L => (t₀ * K_ds U + Δ U) ^ 2) =
        fun U => (t₀ ^ 2 * (K_ds U) ^ 2 + (2 * t₀) * (Δ U * K_ds U)) + (Δ U) ^ 2 := by
      funext U; ring
    rw [hpt,
      wilsonExpectation_add β
        (f := fun U => t₀ ^ 2 * (K_ds U) ^ 2 + (2 * t₀) * (Δ U * K_ds U))
        (g := fun U => (Δ U) ^ 2)
        ((continuous_const.mul hK2_cont').add
          (continuous_const.mul (hΔ_cont.mul hK_cont)))
        hΔ2_cont,
      wilsonExpectation_add β
        (f := fun U => t₀ ^ 2 * (K_ds U) ^ 2)
        (g := fun U => (2 * t₀) * (Δ U * K_ds U))
        (continuous_const.mul hK2_cont')
        (continuous_const.mul (hΔ_cont.mul hK_cont)),
      wilsonExpectation_const_mul, wilsonExpectation_const_mul]
  rw [hquad_exp] at hquad_nn
  have ht2_le : t₀ ^ 2 * wilsonExpectation N L β (fun U => (K_ds U) ^ 2) ≤ t₀ ^ 2 * W_upper :=
    mul_le_mul_of_nonneg_left hEK2_le (sq_nonneg t₀)
  have ht_alg : t₀ ^ 2 * W_upper + (2 * t₀) * m_val = -(m_val ^ 2 / W_upper) := by
    dsimp only [t₀]
    have hW_ne : W_upper ≠ 0 := ne_of_gt hW_pos
    field_simp [hW_ne]; ring
  have hcs_final : m_val ^ 2 / W_upper ≤ wilsonExpectation N L β (fun U => (Δ U) ^ 2) := by
    linarith
  have hm_ds : m_val = -(((N : ℝ) ^ 2 - 1) / (N : ℝ)) *
      (∑ i ∈ S_inc,
        w i * wilsonExpectation N L β
          (fun U => ((plaquetteHolonomy U (ps i)).1.trace.re) / (N : ℝ))) :=
    (dysonSchwinger_linkGibbsUpdate_secondVar_indexedPlaquette hN1 hL β e₀ ps w c₀).symm
  have hratio_eq : m_val ^ 2 / W_upper =
      (((N : ℝ) ^ 2 - 1) *
        (∑ i ∈ S_inc,
          w i * wilsonExpectation N L β
            (fun U => ((plaquetteHolonomy U (ps i)).1.trace.re) / (N : ℝ))) ^ 2) /
      (1728 * β ^ 3 + 72 * ((N : ℝ) ^ 2 - 1) * β ^ 2) := by
    rw [hm_ds]
    dsimp only [W_upper]
    have hden_pos : 0 < 1728 * β ^ 3 + 72 * ((N : ℝ) ^ 2 - 1) * β ^ 2 := by positivity
    have hden_ne : 1728 * β ^ 3 + 72 * ((N : ℝ) ^ 2 - 1) * β ^ 2 ≠ 0 := ne_of_gt hden_pos
    have hN2_sub_ne : (N : ℝ) ^ 2 - 1 ≠ 0 := ne_of_gt hN2_sub_pos
    field_simp [hNr, hden_ne, hN2_sub_ne]
  rwa [hratio_eq] at hcs_final

private theorem wilsonExpectation_sub_linkGibbsUpdate_sq_le_wilsonVariance
    {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (e₀ : Link4D L) (β : ℝ) {F : GaugeConfig N L → ℝ} (hF : Continuous F) :
    wilsonExpectation N L β (fun U => (F U - linkGibbsUpdate e₀ β F U) ^ 2) ≤
      wilsonVariance N L β F := by
  let Q : GaugeConfig N L → ℝ := linkGibbsUpdate e₀ β F
  have hQ : Continuous Q := continuous_linkGibbsUpdate e₀ β hF
  set μ : ℝ := wilsonExpectation N L β F
  have hcross : wilsonExpectation N L β (fun U => Q U * (Q U - μ)) =
      wilsonExpectation N L β (fun U => F U * (Q U - μ)) :=
    wilsonExpectation_linkGibbsUpdate_mul e₀ β hF (hQ.sub continuous_const) fun U V => by
      dsimp only [Q]; rw [linkGibbsUpdate_update_self]
  have hpyth : wilsonVariance N L β F =
      wilsonExpectation N L β (fun U => (F U - Q U) ^ 2) +
        wilsonExpectation N L β (fun U => (Q U - μ) ^ 2) := by
    unfold wilsonVariance
    change wilsonExpectation N L β (fun U => (F U - μ) ^ 2) = _
    have hexp : (fun U : GaugeConfig N L => (F U - μ) ^ 2) =
        fun U => ((F U - Q U) ^ 2 + (Q U - μ) ^ 2) +
          (2 * (F U * (Q U - μ)) + (-2 : ℝ) * (Q U * (Q U - μ))) := by
      funext U; ring
    rw [hexp,
      wilsonExpectation_add β
        (f := fun U => (F U - Q U) ^ 2 + (Q U - μ) ^ 2)
        (g := fun U => 2 * (F U * (Q U - μ)) + (-2 : ℝ) * (Q U * (Q U - μ)))
        (((hF.sub hQ).pow 2).add ((hQ.sub continuous_const).pow 2))
        ((continuous_const.mul (hF.mul (hQ.sub continuous_const))).add
          (continuous_const.mul (hQ.mul (hQ.sub continuous_const)))),
      wilsonExpectation_add β
        (f := fun U => (F U - Q U) ^ 2) (g := fun U => (Q U - μ) ^ 2)
        ((hF.sub hQ).pow 2) ((hQ.sub continuous_const).pow 2),
      wilsonExpectation_add β
        (f := fun U => 2 * (F U * (Q U - μ)))
        (g := fun U => (-2 : ℝ) * (Q U * (Q U - μ)))
        (continuous_const.mul (hF.mul (hQ.sub continuous_const)))
        (continuous_const.mul (hQ.mul (hQ.sub continuous_const))),
      wilsonExpectation_const_mul, wilsonExpectation_const_mul, hcross]
    ring
  have hres_nn : 0 ≤ wilsonExpectation N L β (fun U => (Q U - μ) ^ 2) := by
    unfold wilsonExpectation
    exact div_nonneg
      (integral_nonneg fun U =>
        mul_nonneg (sq_nonneg _) (le_of_lt (boltzmannWeight_pos β U)))
      (le_of_lt (partitionFunction_pos N L β))
  linarith

/-- **Explicit Closed-Form Weak-Coupling (`β ≥ β₀(N)`), 4D-Volume-Uniform, All-`SU(N)` (`N ≥ 2`)
`Ω(β^{-3})` Coercivity of Single-Plaquette Conditional-Gibbs Fluctuation and Variance**:
For every `N ≥ 2`, there exists a threshold `β₀ > 0` depending **only on `N`** (completely
independent of all four 4D torus dimensions `L_0, L_1, L_2, L_3`) such that for every 4D torus
with `∀ μ, 2 ≤ L μ`, every `β ≥ β₀`, every plaquette `p₀ : Plaquette4D L`, and every boundary link
`e₀ ∈ boundaryFinset p₀`:
`((N : ℝ) ^ 2 - 1) / (4 * (1728 * β ^ 3 + 72 * ((N : ℝ) ^ 2 - 1) * β ^ 2))
  ≤ ⟨(P_{p₀} - linkGibbsUpdate e₀ β P_{p₀})²⟩_{N, L, β}
  ≤ wilsonVariance N L β P_{p₀}`
where `P_{p₀}(U) = (1 / N) Re Tr(U_{p₀})`. This removes the `e^{-12β}` local Haar comparison factor
completely and generalizes polynomial weak-coupling plaquette variance lower bounds to arbitrary
`SU(N)` (`N ≥ 2`) while simultaneously lower-bounding the single-link conditional Gibbs fluctuation. -/
theorem weakCoupling_inv_beta_cube_coercivity_singlePlaquette
    {N : ℕ} (hN : 2 ≤ N) :
    ∃ β₀ : ℝ, 0 < β₀ ∧
      ∀ (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)], (∀ μ, 2 ≤ L μ) →
        ∀ {β : ℝ}, β₀ ≤ β →
          ∀ (p₀ : Plaquette4D L) (e₀ : Link4D L), e₀ ∈ boundaryFinset p₀ →
            let P : GaugeConfig N L → ℝ :=
              fun U => ((plaquetteHolonomy U p₀).1.trace.re) / (N : ℝ)
            ((N : ℝ) ^ 2 - 1) /
                (4 * (1728 * β ^ 3 + 72 * ((N : ℝ) ^ 2 - 1) * β ^ 2)) ≤
              wilsonExpectation N L β (fun U => (P U - linkGibbsUpdate e₀ β P U) ^ 2) ∧
            wilsonExpectation N L β (fun U => (P U - linkGibbsUpdate e₀ β P U) ^ 2) ≤
              wilsonVariance N L β P := by
  have hN1 : 1 ≤ N := by omega
  rcases exists_beta_individualPlaquette_ge_half (N := N) hN1 with ⟨β₀, hβ₀_pos, hhalf⟩
  refine ⟨β₀, hβ₀_pos, fun L _ hL {β} hβ p₀ e₀ he₀ => ?_⟩
  intro P
  have hβ_pos : 0 < β := lt_of_lt_of_le hβ₀_pos hβ
  have hP_cont : Continuous P :=
    (Complex.continuous_re.comp
      ((continuous_plaquetteHolonomy p₀).subtype_val.matrix_trace)).div_const _
  refine ⟨?_, wilsonExpectation_sub_linkGibbsUpdate_sq_le_wilsonVariance e₀ β hP_cont⟩
  have hds := linkGibbsUpdate_fluct_indexedPlaquette_ge_inv_beta_cube hN hL hβ_pos e₀
    (fun _ : Unit => p₀) (fun _ : Unit => (1 : ℝ)) 0
  have hF_eq : (fun U : GaugeConfig N L =>
      (∑ _i : Unit, (1 : ℝ) * (((plaquetteHolonomy U p₀).1.trace.re) / (N : ℝ))) + 0) = P := by
    funext U; simp [P]
  have hfilt : (Finset.univ : Finset Unit).filter (fun _ => e₀ ∈ boundaryFinset p₀) =
      {(())} := by
    ext x; cases x; simp [he₀]
  dsimp only at hds
  have hrhs_eq : (fun U : GaugeConfig N L =>
      ((∑ _i : Unit, (1 : ℝ) * (((plaquetteHolonomy U p₀).1.trace.re) / (N : ℝ))) + 0 -
        linkGibbsUpdate e₀ β
          (fun W => (∑ _i : Unit, (1 : ℝ) * (((plaquetteHolonomy W p₀).1.trace.re) / (N : ℝ))) + 0) U) ^ 2) =
      fun U => (P U - linkGibbsUpdate e₀ β P U) ^ 2 := by
    funext U; have hu := congrFun hF_eq U; rw [hu, hF_eq]
  rw [hrhs_eq, hfilt, Finset.sum_singleton, one_mul] at hds
  have hge_half : (1 / 2 : ℝ) ≤ wilsonExpectation N L β P := (hhalf L hβ p₀).1
  have hsq_ge : (1 / 4 : ℝ) ≤ (wilsonExpectation N L β P) ^ 2 := by nlinarith
  have hN2_sub_pos : (0 : ℝ) < (N : ℝ) ^ 2 - 1 := by
    have h2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    nlinarith
  have hden_pos : 0 < 1728 * β ^ 3 + 72 * ((N : ℝ) ^ 2 - 1) * β ^ 2 := by positivity
  calc
    ((N : ℝ) ^ 2 - 1) / (4 * (1728 * β ^ 3 + 72 * ((N : ℝ) ^ 2 - 1) * β ^ 2))
        = (((N : ℝ) ^ 2 - 1) * (1 / 4 : ℝ)) /
            (1728 * β ^ 3 + 72 * ((N : ℝ) ^ 2 - 1) * β ^ 2) := by
          field_simp [ne_of_gt hden_pos]
    _ ≤ (((N : ℝ) ^ 2 - 1) * (wilsonExpectation N L β P) ^ 2) /
          (1728 * β ^ 3 + 72 * ((N : ℝ) ^ 2 - 1) * β ^ 2) :=
          div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left hsq_ge (le_of_lt hN2_sub_pos))
            (le_of_lt hden_pos)
    _ ≤ wilsonExpectation N L β (fun U => (P U - linkGibbsUpdate e₀ β P U) ^ 2) := hds

/-! ### Plaquette-Disjoint Multi-Link Conditional-Gibbs Fluctuation Additivity & All-Coupling
`Ω((1 + β)^{-3})` `O_h`-Clover Coercivity (Super-Exponentially Stronger Than `a(β)^p`, `∀ p > 0`) -/

private def pairListSumObs_p20 {N : ℕ} {L : Fin 4 → ℕ}
    (items : List (Link4D L × (GaugeConfig N L → ℝ)))
    (f₀ : GaugeConfig N L → ℝ) (U : GaugeConfig N L) : ℝ :=
  (items.map (fun p => p.2 U)).sum + f₀ U

private theorem continuous_pairListSumObs_p20 {N : ℕ} {L : Fin 4 → ℕ}
    (items : List (Link4D L × (GaugeConfig N L → ℝ)))
    {f₀ : GaugeConfig N L → ℝ}
    (hcont : ∀ p ∈ items, Continuous p.2) (hf₀ : Continuous f₀) :
    Continuous (pairListSumObs_p20 items f₀) := by
  induction items with
  | nil =>
      have heq : pairListSumObs_p20 ([] : List (Link4D L × (GaugeConfig N L → ℝ))) f₀ = f₀ := by
        funext U; simp [pairListSumObs_p20]
      rw [heq]; exact hf₀
  | cons p rest ih =>
      have hp : Continuous p.2 := hcont p List.mem_cons_self
      have hrest : Continuous (pairListSumObs_p20 rest f₀) :=
        ih (fun q hq => hcont q (List.mem_cons_of_mem p hq))
      have heq : pairListSumObs_p20 (p :: rest) f₀ =
          fun U => p.2 U + pairListSumObs_p20 rest f₀ U := by
        funext U; simp [pairListSumObs_p20, add_assoc]
      rw [heq]; exact hp.add hrest

private theorem pairListSumObs_indep_p20 {N : ℕ} {L : Fin 4 → ℕ}
    (items : List (Link4D L × (GaugeConfig N L → ℝ)))
    (f₀ : GaugeConfig N L → ℝ) (e : Link4D L)
    (hitems : ∀ p ∈ items, ∀ (U : GaugeConfig N L) (V : SUN N),
      p.2 (Function.update U e V) = p.2 U)
    (hf₀ : ∀ (U : GaugeConfig N L) (V : SUN N), f₀ (Function.update U e V) = f₀ U)
    (U : GaugeConfig N L) (V : SUN N) :
    pairListSumObs_p20 items f₀ (Function.update U e V) = pairListSumObs_p20 items f₀ U := by
  induction items with
  | nil => simp [pairListSumObs_p20, hf₀ U V]
  | cons p rest ih =>
      have hp := hitems p List.mem_cons_self U V
      have hr := ih (fun q hq => hitems q (List.mem_cons_of_mem p hq))
      simp only [pairListSumObs_p20, List.map_cons, List.sum_cons] at hr ⊢
      linarith

private theorem pastLinkGibbsFluctSum_pairListSumObs_eq_p20 {N : ℕ}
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
    pastLinkGibbsFluctSum N L (items.map Prod.fst) β (pairListSumObs_p20 items f₀) =
      (items.map (fun p =>
        wilsonExpectation N L β (fun U => (p.2 U - linkGibbsUpdate p.1 β p.2 U) ^ 2))).sum := by
  induction items generalizing f₀ with
  | nil =>
      simp [pastLinkGibbsFluctSum]
  | cons p rest ih =>
      rcases List.pairwise_cons.mp hpair with ⟨hp_rest, hrest_pair⟩
      have hp_cont : Continuous p.2 := hcont p List.mem_cons_self
      have hrest_cont : ∀ q ∈ rest, Continuous q.2 :=
        fun q hq => hcont q (List.mem_cons_of_mem p hq)
      have hrest_obs_cont : Continuous (pairListSumObs_p20 rest f₀) :=
        continuous_pairListSumObs_p20 rest hrest_cont hf₀
      have hrest_indep_p : ∀ (U : GaugeConfig N L) (V : SUN N),
          pairListSumObs_p20 rest f₀ (Function.update U p.1 V) = pairListSumObs_p20 rest f₀ U :=
        pairListSumObs_indep_p20 rest f₀ p.1
          (fun q hq => (hp_rest q hq).2.2.2)
          (hf₀_indep p List.mem_cons_self)
      have hsum_split : pairListSumObs_p20 (p :: rest) f₀ =
          fun U => p.2 U + pairListSumObs_p20 rest f₀ U := by
        funext U; simp [pairListSumObs_p20, add_assoc]
      let f₀' : GaugeConfig N L → ℝ := fun U => f₀ U + linkGibbsUpdate p.1 β p.2 U
      have hf₀'_cont : Continuous f₀' := hf₀.add (continuous_linkGibbsUpdate p.1 β hp_cont)
      have hupd_eq :
          linkGibbsUpdate p.1 β (pairListSumObs_p20 (p :: rest) f₀) =
            pairListSumObs_p20 rest f₀' := by
        funext U
        rw [hsum_split, linkGibbsUpdate_add p.1 β hp_cont hrest_obs_cont U,
          linkGibbsUpdate_of_indep p.1 β hrest_indep_p U]
        dsimp only [pairListSumObs_p20, f₀']
        ring
      have hfluct_eq :
          (fun U : GaugeConfig N L =>
            (pairListSumObs_p20 (p :: rest) f₀ U -
              linkGibbsUpdate p.1 β (pairListSumObs_p20 (p :: rest) f₀) U) ^ 2) =
          fun U => (p.2 U - linkGibbsUpdate p.1 β p.2 U) ^ 2 := by
        funext U
        rw [hupd_eq, hsum_split]
        dsimp only [pairListSumObs_p20, f₀']
        ring
      have hf₀'_indep : ∀ q ∈ rest, ∀ (U : GaugeConfig N L) (V : SUN N),
          f₀' (Function.update U q.1 V) = f₀' U := by
        intro q hq U V
        rcases hp_rest q hq with ⟨hne, hdisj, hp_ind_q, _⟩
        dsimp only [f₀']
        rw [hf₀_indep q (List.mem_cons_of_mem p hq) U V,
          linkGibbsUpdate_indep_of_sharedIncidentPlaquettes_empty hne hdisj β hp_ind_q U V]
      simp only [List.map_cons, pastLinkGibbsFluctSum, List.sum_cons]
      rw [hfluct_eq, hupd_eq, ih hrest_cont hf₀'_cont hrest_pair hf₀'_indep]

/-- **Exact Multi-Link Conditional-Gibbs Fluctuation Additivity Across Plaquette-Disjoint Links**:
For any finite family of pairwise distinct, plaquette-disjoint links `links : Fin r → Link4D L`
and separable observable `h U = (∑ i, fs i U) + f₀ U` where `fs i` is independent of `links j` for
`j ≠ i` and `f₀` is independent of all `links i`, sequential heat-bath conditioning along
`List.ofFn links` decomposes **without distortion** at every coupling `β ∈ ℝ`:
`pastLinkGibbsFluctSum N L (List.ofFn links) β h =
  ∑ i : Fin r, ⟨(fs i - linkGibbsUpdate (links i) β (fs i))²⟩_{N, L, β}`. -/
theorem pastLinkGibbsFluctSum_eq_sum_of_plaquetteDisjoint {N : ℕ}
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
    pastLinkGibbsFluctSum N L (List.ofFn links) β (fun U => (∑ i : Fin r, fs i U) + f₀ U) =
      ∑ i : Fin r,
        wilsonExpectation N L β
          (fun U => (fs i U - linkGibbsUpdate (links i) β (fs i) U) ^ 2) := by
  let items : List (Link4D L × (GaugeConfig N L → ℝ)) :=
    List.ofFn (fun i : Fin r => (links i, fs i))
  have hfst : items.map Prod.fst = List.ofFn links := by
    simp [items, Function.comp_def]
  have hobs : (fun U : GaugeConfig N L => (∑ i : Fin r, fs i U) + f₀ U) =
      pairListSumObs_p20 items f₀ := by
    funext U
    unfold pairListSumObs_p20
    have hmap : items.map (fun p => p.2 U) = List.ofFn (fun i : Fin r => fs i U) := by
      simp [items, Function.comp_def]
    rw [hmap, List.sum_ofFn]
  have hcont_items : ∀ p ∈ items, Continuous p.2 := by
    intro p hp; rcases List.mem_ofFn.mp hp with ⟨i, rfl⟩; exact hfs_cont i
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
    intro p hp; rcases List.mem_ofFn.mp hp with ⟨i, rfl⟩; exact hf₀_indep i
  have hres := pastLinkGibbsFluctSum_pairListSumObs_eq_p20 items β
    hcont_items hf₀_cont hpair_items hf₀_items
  rw [hfst, ← hobs] at hres
  rw [hres]
  have hmap2 : items.map (fun p =>
        wilsonExpectation N L β (fun U => (p.2 U - linkGibbsUpdate p.1 β p.2 U) ^ 2)) =
      List.ofFn (fun i : Fin r =>
        wilsonExpectation N L β
          (fun U => (fs i U - linkGibbsUpdate (links i) β (fs i) U) ^ 2)) := by
    simp [items, Function.comp_def]
  rw [hmap2, List.sum_ofFn]

private def timeShiftPlaquette_p20 {L : Fin 4 → ℕ} (τ : ZMod (L 0)) (p : Plaquette4D L) :
    Plaquette4D L :=
  ⟨(timeShiftSite τ p.1.1, p.1.2.1, p.1.2.2), p.2⟩

private theorem plaquetteHolonomy_timeShiftConfig_p20 {N : ℕ} {L : Fin 4 → ℕ}
    (τ : ZMod (L 0)) (U : GaugeConfig N L) (p : Plaquette4D L) :
    plaquetteHolonomy (timeShiftConfig τ U) p =
      plaquetteHolonomy U (timeShiftPlaquette_p20 τ p) := by
  unfold plaquetteHolonomy timeShiftPlaquette_p20
  simp only [timeShiftConfig_apply, timeShiftSite_shiftSite]

private theorem timeShiftLinkEquiv_mem_boundaryFinset_iff_p20 {L : Fin 4 → ℕ}
    [∀ μ, NeZero (L μ)]
    (τ : ZMod (L 0)) (e₀ : Link4D L) (p : Plaquette4D L) :
    timeShiftLinkEquiv L τ e₀ ∈ boundaryFinset (timeShiftPlaquette_p20 τ p) ↔
      e₀ ∈ boundaryFinset p := by
  have hb : ∀ j : Fin 4,
      plaquetteBoundaryLinks (timeShiftPlaquette_p20 τ p) j =
        timeShiftLinkEquiv L τ (plaquetteBoundaryLinks p j) := by
    intro j
    fin_cases j <;>
      { unfold plaquetteBoundaryLinks timeShiftPlaquette_p20 timeShiftLinkEquiv
        simp [timeShiftSite_shiftSite] }
  constructor
  · intro hm
    rcases Finset.mem_image.mp hm with ⟨j, _, hj⟩
    rw [hb j] at hj
    exact Finset.mem_image.mpr ⟨j, Finset.mem_univ j, (timeShiftLinkEquiv L τ).injective hj⟩
  · intro hm
    rcases Finset.mem_image.mp hm with ⟨j, _, hj⟩
    refine Finset.mem_image.mpr ⟨j, Finset.mem_univ j, ?_⟩
    rw [hb j, hj]

private theorem octahedralCloverAnchorLink_mem_iff_p20 {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (hLs : ∀ i : Fin 3, 3 ≤ L i.succ) (x : Site4D L) (c : CloverIdx) :
    octahedralCloverAnchorLink x ∈ boundaryFinset (zeroSliceCloverPlaquette x c) ↔
      c = (⟨(0, 1), by decide⟩, false, false) := by
  let c0 : CloverIdx := (⟨(0, 1), by decide⟩, false, false)
  constructor
  · intro hmem
    by_contra hne
    rcases c with ⟨⟨⟨a, b⟩, hab⟩, b₁, b₂⟩
    have hz_add1_ne : ∀ (i : Fin 3) (z : ZMod (L i.succ)), z + 1 ≠ z := by
      intro i z hc
      have h10 : (1 : ZMod (L i.succ)) = 0 := by
        have := congrArg (· - z) hc; ring_nf at this; exact this
      have hv := congrArg ZMod.val h10
      have hLi := hLs i
      rw [ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt (by omega), ZMod.val_zero] at hv
      omega
    have hz_sub1_ne_add1 : ∀ (i : Fin 3) (z : ZMod (L i.succ)), z - 1 ≠ z + 1 := by
      intro i z hc
      have h20 : (2 : ZMod (L i.succ)) = 0 := by
        have := congrArg (fun w => (z + 1) - w) hc
        have h1 : (z + 1) - (z - 1) = (2 : ZMod (L i.succ)) := by ring
        have h2 : (z + 1) - (z + 1) = (0 : ZMod (L i.succ)) := by ring
        rw [h1, h2] at this; exact this
      have hv := congrArg ZMod.val h20
      have hLi := hLs i
      have hv2 : ((2 : ℕ) : ZMod (L i.succ)).val = 2 := ZMod.val_natCast_of_lt (by omega)
      rw [ZMod.val_zero] at hv
      exact absurd (hv2.symm.trans hv) (by omega)
    rcases Finset.mem_image.mp hmem with ⟨j, _, hj⟩
    have he₁_def : octahedralCloverAnchorLink x =
        (shiftSite (Function.update x 0 0) 1, (2 : Fin 4)) := rfl
    rw [he₁_def] at hj
    fin_cases a <;> fin_cases b
    · exact absurd hab (by decide)
    · fin_cases j
      · have hd := congrArg Prod.snd hj
        dsimp [plaquetteBoundaryLinks, zeroSliceCloverPlaquette] at hd
        exact absurd hd (by decide)
      · have hs1 := congrArg (fun e : Link4D L => e.1 ((0 : Fin 3).succ)) hj
        have hs2 := congrArg (fun e : Link4D L => e.1 ((1 : Fin 3).succ)) hj
        dsimp [plaquetteBoundaryLinks, zeroSliceCloverPlaquette, shiftSite, unshiftSiteIf] at hs1 hs2
        cases hb1 : b₁
        · cases hb2 : b₂
          · exact hne (by subst hb1 hb2; rfl)
          · subst hb1 hb2
            simp only [↓reduceIte, Bool.false_eq_true, Function.update_self,
              Function.update_of_ne (by decide : (2 : Fin 4) ≠ 1)] at hs2
            have hs2' : (Function.update x 0 0) ((1 : Fin 3).succ) - 1 =
                (Function.update x 0 0) ((1 : Fin 3).succ) := hs2
            exact hz_add1_ne 1 ((Function.update x 0 0) ((1 : Fin 3).succ) - 1) (by
              calc ((Function.update x 0 0) ((1 : Fin 3).succ) - 1) + 1
                  = (Function.update x 0 0) ((1 : Fin 3).succ) := by ring
                _ = (Function.update x 0 0) ((1 : Fin 3).succ) - 1 := hs2'.symm)
        · subst hb1
          cases hb2 : b₂ <;>
            { subst hb2
              simp only [↓reduceIte, Bool.false_eq_true, Function.update_self,
                Function.update_of_ne (by decide : (1 : Fin 4) ≠ 2)] at hs1
              have hsub : ((Function.update x 0 0) 1 - 1) + 1 = (Function.update x 0 0) 1 := by ring
              rw [hsub] at hs1
              exact hz_add1_ne 0 ((Function.update x 0 0) 1) hs1.symm }
      · have hd := congrArg Prod.snd hj
        dsimp [plaquetteBoundaryLinks, zeroSliceCloverPlaquette] at hd
        exact absurd hd (by decide)
      · have hs1 := congrArg (fun e : Link4D L => e.1 ((0 : Fin 3).succ)) hj
        dsimp [plaquetteBoundaryLinks, zeroSliceCloverPlaquette, shiftSite, unshiftSiteIf] at hs1
        cases hb1 : b₁ <;> cases hb2 : b₂ <;>
          { subst hb1 hb2
            simp only [↓reduceIte, Bool.false_eq_true, Function.update_self,
              Function.update_of_ne (by decide : (1 : Fin 4) ≠ 2)] at hs1
            first
            | exact hz_add1_ne 0 ((Function.update x 0 0) 1) hs1.symm
            | exact hz_sub1_ne_add1 0 ((Function.update x 0 0) 1) hs1 }
    · fin_cases j
      · have hd := congrArg Prod.snd hj
        dsimp [plaquetteBoundaryLinks, zeroSliceCloverPlaquette] at hd
        exact absurd hd (by decide)
      · have hd := congrArg Prod.snd hj
        dsimp [plaquetteBoundaryLinks, zeroSliceCloverPlaquette] at hd
        exact absurd hd (by decide)
      · have hd := congrArg Prod.snd hj
        dsimp [plaquetteBoundaryLinks, zeroSliceCloverPlaquette] at hd
        exact absurd hd (by decide)
      · have hs1 := congrArg (fun e : Link4D L => e.1 ((0 : Fin 3).succ)) hj
        dsimp [plaquetteBoundaryLinks, zeroSliceCloverPlaquette, shiftSite, unshiftSiteIf] at hs1
        cases hb1 : b₁ <;> cases hb2 : b₂ <;>
          { subst hb1 hb2
            simp only [↓reduceIte, Bool.false_eq_true, Function.update_self,
              Function.update_of_ne (by decide : (3 : Fin 4) ≠ 1),
              Function.update_of_ne (by decide : (1 : Fin 4) ≠ 3)] at hs1
            first
            | exact hz_add1_ne 0 ((Function.update x 0 0) 1) hs1.symm
            | exact hz_sub1_ne_add1 0 ((Function.update x 0 0) 1) hs1 }
    · exact absurd hab (by decide)
    · exact absurd hab (by decide)
    · fin_cases j
      · have hs1 := congrArg (fun e : Link4D L => e.1 ((0 : Fin 3).succ)) hj
        dsimp [plaquetteBoundaryLinks, zeroSliceCloverPlaquette, shiftSite, unshiftSiteIf] at hs1
        cases hb1 : b₁ <;> cases hb2 : b₂ <;>
          { subst hb1 hb2
            simp only [↓reduceIte, Bool.false_eq_true] at hs1
            exact hz_add1_ne 0 ((Function.update x 0 0) 1) hs1.symm }
      · have hd := congrArg Prod.snd hj
        dsimp [plaquetteBoundaryLinks, zeroSliceCloverPlaquette] at hd
        exact absurd hd (by decide)
      · have hs1 := congrArg (fun e : Link4D L => e.1 ((0 : Fin 3).succ)) hj
        dsimp [plaquetteBoundaryLinks, zeroSliceCloverPlaquette, shiftSite, unshiftSiteIf] at hs1
        cases hb1 : b₁ <;> cases hb2 : b₂ <;>
          { subst hb1 hb2
            simp only [↓reduceIte, Bool.false_eq_true] at hs1
            exact hz_add1_ne 0 ((Function.update x 0 0) 1) hs1.symm }
      · have hd := congrArg Prod.snd hj
        dsimp [plaquetteBoundaryLinks, zeroSliceCloverPlaquette] at hd
        exact absurd hd (by decide)
    · exact absurd hab (by decide)
    · exact absurd hab (by decide)
    · exact absurd hab (by decide)
  · rintro rfl
    exact Finset.mem_image.mpr ⟨1, Finset.mem_univ 1, rfl⟩

private theorem tendsto_twoLoopLatticeSpacing_rpow_div_inv_beta_cube_p20
    {N : ℕ} (hN1 : 1 ≤ N) {c_poly Λ_L p : ℝ}
    (hc_poly_pos : 0 < c_poly) (hΛ : 0 < Λ_L) (hp : 0 < p) :
    Tendsto
      (fun β : ℝ => (twoLoopLatticeSpacing N Λ_L β) ^ p / (c_poly / (2 * (1 + β) ^ 3)))
      atTop (nhds 0) := by
  have hNr_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  set c : ℝ := 2 * (N : ℝ) * betaCoeff0 N with hc_def
  have hb0 : 0 < betaCoeff0 N := betaCoeff0_pos hN1
  have hc_pos : 0 < c := by positivity
  have h2c_pos : 0 < 2 * c := by positivity
  set κ_inv : ℝ := (2 * c) / p
  have hκ_pos : 0 < κ_inv := div_pos h2c_pos hp
  let m : ℕ := Nat.ceil p
  have hm_ge : p ≤ (m : ℝ) := Nat.le_ceil p
  let C_env : ℝ := (2 / c_poly) * ((2 * c) ^ 3 * (Λ_L⁻¹) ^ p * (2 / p) ^ (m + 3))
  have hy_tendsto : Tendsto (fun β : ℝ => β / κ_inv) atTop atTop :=
    Filter.Tendsto.atTop_div_const hκ_pos tendsto_id
  have hpow_exp : Tendsto (fun y : ℝ => y ^ (m + 3) * Real.exp (-y)) atTop (nhds 0) :=
    Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero (m + 3)
  have hupper_tendsto :
      Tendsto (fun β : ℝ => C_env * ((β / κ_inv) ^ (m + 3) * Real.exp (-(β / κ_inv))))
        atTop (nhds 0) := by
    simpa [mul_zero] using (hpow_exp.comp hy_tendsto).const_mul C_env
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper_tendsto ?_ ?_
  · filter_upwards [Filter.eventually_gt_atTop 0] with β hβ
    have ha_pos := twoLoopLatticeSpacing_pos hN1 hΛ hβ
    exact div_nonneg (Real.rpow_nonneg (le_of_lt ha_pos) p) (by positivity)
  · filter_upwards [Filter.eventually_ge_atTop (max 1 c)] with β hβ_max
    have hβ1 : 1 ≤ β := le_trans (le_max_left 1 c) hβ_max
    have hβc : c ≤ β := le_trans (le_max_right 1 c) hβ_max
    have hβ_pos : 0 < β := lt_of_lt_of_le zero_lt_one hβ1
    have hdiv_ge1 : 1 ≤ β / c := (one_le_div hc_pos).mpr hβc
    have hrpow_eq : (c / β) ^ (-(51 : ℝ) / 121) = (β / c) ^ ((51 : ℝ) / 121) := by
      have hneg : (-(51 : ℝ) / 121) = -((51 : ℝ) / 121) := by ring
      rw [hneg, Real.rpow_neg (by positivity), ← Real.inv_rpow (by positivity), inv_div]
    have hrpow_le : (β / c) ^ ((51 : ℝ) / 121) ≤ β / c := by
      calc (β / c) ^ ((51 : ℝ) / 121)
          ≤ (β / c) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hdiv_ge1 (by norm_num)
        _ = β / c := Real.rpow_one _
    have hexp_arg : -β / (4 * (N : ℝ) * betaCoeff0 N) = -(β / (2 * c)) := by
      rw [hc_def]; ring
    have ha_pos : 0 < twoLoopLatticeSpacing N Λ_L β := twoLoopLatticeSpacing_pos hN1 hΛ hβ_pos
    have ha_le : twoLoopLatticeSpacing N Λ_L β ≤
        (Λ_L⁻¹ * (β / c)) * Real.exp (-(β / (2 * c))) := by
      unfold twoLoopLatticeSpacing
      rw [hexp_arg, ← hc_def, hrpow_eq]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hrpow_le (inv_nonneg.mpr (le_of_lt hΛ)))
        (le_of_lt (Real.exp_pos _))
    have hap_le : (twoLoopLatticeSpacing N Λ_L β) ^ p ≤
        (Λ_L⁻¹) ^ p * (β / c) ^ m * Real.exp (-(β / κ_inv)) := by
      have h1 := Real.rpow_le_rpow (le_of_lt ha_pos) ha_le (le_of_lt hp)
      rw [Real.mul_rpow (by positivity) (le_of_lt (Real.exp_pos _)),
        Real.mul_rpow (by positivity) (by positivity)] at h1
      have hexp_p : (Real.exp (-(β / (2 * c)))) ^ p = Real.exp (-(β / κ_inv)) := by
        rw [Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp]
        congr 1; dsimp only [κ_inv]; field_simp [ne_of_gt hc_pos, ne_of_gt hp]
      rw [hexp_p] at h1
      have hpow_m : (β / c) ^ p ≤ (β / c) ^ m := by
        rw [← Real.rpow_natCast]
        exact Real.rpow_le_rpow_of_exponent_le hdiv_ge1 hm_ge
      exact h1.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hpow_m (Real.rpow_nonneg (by positivity) p))
        (le_of_lt (Real.exp_pos _)))
    have h1β3_le : (1 + β) ^ 3 ≤ (2 * c) ^ 3 * (β / c) ^ 3 := by
      have h1b : 1 + β ≤ (2 * c) * (β / c) := by
        have : (2 * c) * (β / c) = 2 * β := by field_simp [ne_of_gt hc_pos]
        linarith
      calc (1 + β) ^ 3 ≤ ((2 * c) * (β / c)) ^ 3 :=
            pow_le_pow_left₀ (by positivity) h1b 3
        _ = (2 * c) ^ 3 * (β / c) ^ 3 := mul_pow _ _ 3
    have hy_rel : β / c = (2 / p) * (β / κ_inv) := by
      dsimp only [κ_inv]; field_simp [ne_of_gt hc_pos, ne_of_gt hp]
    have hdiv_rw : (twoLoopLatticeSpacing N Λ_L β) ^ p / (c_poly / (2 * (1 + β) ^ 3)) =
        (2 / c_poly) * ((1 + β) ^ 3 * (twoLoopLatticeSpacing N Λ_L β) ^ p) := by
      have hc_ne : c_poly ≠ 0 := ne_of_gt hc_poly_pos
      have hb3_ne : (1 + β) ^ 3 ≠ 0 := by positivity
      field_simp [hc_ne, hb3_ne]
    rw [hdiv_rw]
    calc
      (2 / c_poly) * ((1 + β) ^ 3 * (twoLoopLatticeSpacing N Λ_L β) ^ p)
          ≤ (2 / c_poly) * (((2 * c) ^ 3 * (β / c) ^ 3) *
              ((Λ_L⁻¹) ^ p * (β / c) ^ m * Real.exp (-(β / κ_inv)))) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul h1β3_le hap_le
                (Real.rpow_nonneg (le_of_lt ha_pos) p) (by positivity))
              (by positivity)
      _ = C_env * ((β / κ_inv) ^ (m + 3) * Real.exp (-(β / κ_inv))) := by
            dsimp only [C_env]
            rw [hy_rel, mul_pow, mul_pow]
            ring_nf

private theorem singleClover_allCoupling_inv_beta_cube_p20
    {N : ℕ} (hN : 2 ≤ N) {β₀ c_poly : ℝ} (hβ₀_pos : 0 < β₀) (hc_poly_pos : 0 < c_poly)
    (hhalf : ∀ (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)] {β : ℝ}, β₀ ≤ β →
      ∀ p : Plaquette4D L,
        (1 / 2 : ℝ) ≤ wilsonExpectation N L β
            (fun U => ((plaquetteHolonomy U p).1.trace.re) / (N : ℝ)) ∧
          wilsonExpectation N L β
            (fun U => ((plaquetteHolonomy U p).1.trace.re) / (N : ℝ)) ≤ 1)
    (hc_le_low : c_poly ≤ (1 / 144 : ℝ) * Real.exp (-12 * β₀) * haarTraceVariance N)
    (hc_le_high : c_poly ≤ ((N : ℝ) ^ 2 - 1) / (576 * (1728 + 72 * ((N : ℝ) ^ 2 - 1))))
    (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)] (hL0 : 2 ≤ L 0) (hLs : ∀ i : Fin 3, 3 ≤ L i.succ)
    {β : ℝ} (hβ : 0 ≤ β) (τ : ZMod (L 0)) (x : Site4D L) (c_coeff : ℝ) :
    let F : GaugeConfig N L → ℝ := fun U => c_coeff * sliceOctahedralScalarPlaquette τ x U
    let e₀ : Link4D L := sliceOctahedralCloverAnchorLink τ x
    (c_poly / (1 + β) ^ 3) * c_coeff ^ 2 ≤
        wilsonExpectation N L β (fun U => (F U - linkGibbsUpdate e₀ β F U) ^ 2) ∧
      (c_poly / (1 + β) ^ 3) * wilsonVariance N L β F ≤
        wilsonExpectation N L β (fun U => (F U - linkGibbsUpdate e₀ β F U) ^ 2) := by
  intro F e₀
  have hN1 : 1 ≤ N := by omega
  have hNr_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hNr : (N : ℝ) ≠ 0 := ne_of_gt hNr_pos
  have hN2_sub_pos : (0 : ℝ) < (N : ℝ) ^ 2 - 1 := by
    have h2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    nlinarith
  have hL : ∀ μ : Fin 4, 2 ≤ L μ :=
    fun μ => Fin.cases hL0 (fun i => le_trans (by decide : 2 ≤ 3) (hLs i)) μ
  have h1β_ge1 : (1 : ℝ) ≤ (1 + β) ^ 3 := by
    simpa using pow_le_pow_left₀ zero_le_one (by linarith : (1 : ℝ) ≤ 1 + β) 3
  have h1β_pos : (0 : ℝ) < (1 + β) ^ 3 := by positivity
  have hfluct_c2 :
      (c_poly / (1 + β) ^ 3) * c_coeff ^ 2 ≤
        wilsonExpectation N L β (fun U => (F U - linkGibbsUpdate e₀ β F U) ^ 2) := by
    by_cases hβ_case : β < β₀
    · have hF_cont : Continuous F :=
        continuous_const.mul
          ((continuous_zeroSliceOctahedralScalarPlaquette x).comp (continuous_timeShiftConfig τ))
      have hhaar := exp_neg_twelve_mul_linkHaarVariance_le_linkGibbsUpdate hN1 e₀ hβ hF_cont
      have hpt_hv : ∀ U : GaugeConfig N L,
          (1 / 144 : ℝ) * haarTraceVariance N * c_coeff ^ 2 ≤ linkHaarVariance e₀ F U := by
        intro U
        dsimp only [F, e₀, sliceOctahedralCloverAnchorLink]
        rw [linkHaarVariance_const_mul_twoSlice]
        unfold sliceOctahedralScalarPlaquette
        rw [linkHaarVariance_timeShiftLinkEquiv]
        have hge := linkHaarVariance_zeroSliceOctahedralScalarPlaquette_ge hL0 hLs x
          (timeShiftConfig τ U)
        calc
          (1 / 144 : ℝ) * haarTraceVariance N * c_coeff ^ 2
              = c_coeff ^ 2 * ((1 / 144 : ℝ) * haarTraceVariance N) := by ring
          _ ≤ c_coeff ^ 2 * linkHaarVariance (octahedralCloverAnchorLink x)
                (zeroSliceOctahedralScalarPlaquette x) (timeShiftConfig τ U) :=
                mul_le_mul_of_nonneg_left hge (sq_nonneg c_coeff)
      have hcont_hv : Continuous (linkHaarVariance e₀ F) := by
        have hfn : linkHaarVariance e₀ F =
            fun U => c_coeff ^ 2 * linkHaarVariance (octahedralCloverAnchorLink x)
              (zeroSliceOctahedralScalarPlaquette x) (timeShiftConfig τ U) := by
          funext U
          dsimp only [F, e₀, sliceOctahedralCloverAnchorLink]
          rw [linkHaarVariance_const_mul_twoSlice]
          unfold sliceOctahedralScalarPlaquette
          rw [linkHaarVariance_timeShiftLinkEquiv]
        rw [hfn]
        exact continuous_const.mul
          ((continuous_linkHaarVariance _
            (continuous_zeroSliceOctahedralScalarPlaquette x)).comp
            (continuous_timeShiftConfig τ))
      have hexp_hv :
          (1 / 144 : ℝ) * haarTraceVariance N * c_coeff ^ 2 ≤
            wilsonExpectation N L β (linkHaarVariance e₀ F) := by
        have hle : wilsonExpectation N L β
            (fun _ => (1 / 144 : ℝ) * haarTraceVariance N * c_coeff ^ 2) ≤
            wilsonExpectation N L β (linkHaarVariance e₀ F) := by
          unfold wilsonExpectation
          refine div_le_div_of_nonneg_right ?_ (le_of_lt (partitionFunction_pos N L β))
          exact integral_mono
            ((continuous_const.mul (continuous_boltzmannWeight β)).integrable_of_hasCompactSupport
              (HasCompactSupport.of_compactSpace _))
            ((hcont_hv.mul (continuous_boltzmannWeight β)).integrable_of_hasCompactSupport
              (HasCompactSupport.of_compactSpace _))
            fun U => mul_le_mul_of_nonneg_right (hpt_hv U) (le_of_lt (boltzmannWeight_pos β U))
        rwa [wilsonExpectation_const] at hle
      have hexp_ge : Real.exp (-12 * β₀) ≤ Real.exp (-12 * β) :=
        Real.exp_le_exp.mpr (by linarith)
      have hratio_le : c_poly / (1 + β) ^ 3 ≤
          (1 / 144 : ℝ) * Real.exp (-12 * β₀) * haarTraceVariance N := by
        calc
          c_poly / (1 + β) ^ 3 ≤ c_poly / 1 :=
            div_le_div_of_nonneg_left (le_of_lt hc_poly_pos) zero_lt_one h1β_ge1
          _ = c_poly := div_one _
          _ ≤ (1 / 144 : ℝ) * Real.exp (-12 * β₀) * haarTraceVariance N := hc_le_low
      have hhv_c2_nn : 0 ≤ (1 / 144 : ℝ) * haarTraceVariance N * c_coeff ^ 2 :=
        mul_nonneg
          (mul_nonneg (by norm_num) (le_of_lt (haarTraceVariance_pos hN)))
          (sq_nonneg c_coeff)
      calc
        (c_poly / (1 + β) ^ 3) * c_coeff ^ 2
            ≤ ((1 / 144 : ℝ) * Real.exp (-12 * β₀) * haarTraceVariance N) * c_coeff ^ 2 :=
              mul_le_mul_of_nonneg_right hratio_le (sq_nonneg c_coeff)
        _ = Real.exp (-12 * β₀) * ((1 / 144 : ℝ) * haarTraceVariance N * c_coeff ^ 2) := by ring
        _ ≤ Real.exp (-12 * β) * wilsonExpectation N L β (linkHaarVariance e₀ F) :=
              mul_le_mul hexp_ge hexp_hv hhv_c2_nn (le_of_lt (Real.exp_pos _))
        _ ≤ wilsonExpectation N L β (fun U => (F U - linkGibbsUpdate e₀ β F U) ^ 2) := by
              have hsq_cont : Continuous (fun W : GaugeConfig N L =>
                  (F W - linkGibbsUpdate e₀ β F W) ^ 2) :=
                (hF_cont.sub (continuous_linkGibbsUpdate e₀ β hF_cont)).pow 2
              have hupd_sq_cont : Continuous
                  (linkGibbsUpdate e₀ β (fun W => (F W - linkGibbsUpdate e₀ β F W) ^ 2)) :=
                continuous_linkGibbsUpdate e₀ β hsq_cont
              have hle : wilsonExpectation N L β
                  (fun U => Real.exp (-12 * β) * linkHaarVariance e₀ F U) ≤
                  wilsonExpectation N L β
                    (linkGibbsUpdate e₀ β (fun W => (F W - linkGibbsUpdate e₀ β F W) ^ 2)) := by
                unfold wilsonExpectation
                refine div_le_div_of_nonneg_right ?_ (le_of_lt (partitionFunction_pos N L β))
                exact integral_mono
                  (((continuous_const.mul hcont_hv).mul
                    (continuous_boltzmannWeight β)).integrable_of_hasCompactSupport
                    (HasCompactSupport.of_compactSpace _))
                  ((hupd_sq_cont.mul
                    (continuous_boltzmannWeight β)).integrable_of_hasCompactSupport
                    (HasCompactSupport.of_compactSpace _))
                  fun U => mul_le_mul_of_nonneg_right (hhaar U)
                    (le_of_lt (boltzmannWeight_pos β U))
              rw [wilsonExpectation_const_mul,
                wilsonExpectation_linkGibbsUpdate e₀ β hsq_cont] at hle
              exact hle
    · have hβ_ge : β₀ ≤ β := not_lt.mp hβ_case
      have hβ_pos : 0 < β := lt_of_lt_of_le hβ₀_pos hβ_ge
      let ps : CloverIdx → Plaquette4D L :=
        fun c => timeShiftPlaquette_p20 τ (zeroSliceCloverPlaquette x c)
      let w : CloverIdx → ℝ := fun _ => c_coeff / 12
      have hF_idx : (fun U : GaugeConfig N L =>
          (∑ c : CloverIdx, w c * (((plaquetteHolonomy U (ps c)).1.trace.re) / (N : ℝ))) + 0) =
          F := by
        funext U
        dsimp only [F, w, ps, sliceOctahedralScalarPlaquette, zeroSliceOctahedralScalarPlaquette]
        simp_rw [← plaquetteHolonomy_timeShiftConfig_p20]
        rw [add_zero, ← Finset.mul_sum, ← Finset.sum_div]
        field_simp [hNr]
      let c0 : CloverIdx := (⟨(0, 1), by decide⟩, false, false)
      have hS_inc : (Finset.univ : Finset CloverIdx).filter
          (fun c => e₀ ∈ boundaryFinset (ps c)) = {c0} := by
        ext c
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
          e₀, ps, sliceOctahedralCloverAnchorLink]
        rw [timeShiftLinkEquiv_mem_boundaryFinset_iff_p20,
          octahedralCloverAnchorLink_mem_iff_p20 hLs x c]
      have hds := linkGibbsUpdate_fluct_indexedPlaquette_ge_inv_beta_cube
        hN hL hβ_pos e₀ ps w 0
      dsimp only at hds
      have hrhs_idx : (fun U : GaugeConfig N L =>
          ((∑ c : CloverIdx, w c * (((plaquetteHolonomy U (ps c)).1.trace.re) / (N : ℝ))) + 0 -
            linkGibbsUpdate e₀ β
              (fun W => (∑ c : CloverIdx,
                w c * (((plaquetteHolonomy W (ps c)).1.trace.re) / (N : ℝ))) + 0) U) ^ 2) =
          fun U => (F U - linkGibbsUpdate e₀ β F U) ^ 2 := by
        funext U; have hu := congrFun hF_idx U; rw [hu, hF_idx]
      rw [hrhs_idx, hS_inc, Finset.sum_singleton] at hds
      set μ_p : ℝ := wilsonExpectation N L β
        (fun U => ((plaquetteHolonomy U (ps c0)).1.trace.re) / (N : ℝ))
      have hμ_ge : (1 / 2 : ℝ) ≤ μ_p := (hhalf L hβ_ge (ps c0)).1
      have hwμ_sq : c_coeff ^ 2 / 576 ≤ (w c0 * μ_p) ^ 2 := by
        dsimp only [w]
        have hμ2 : (1 / 4 : ℝ) ≤ μ_p ^ 2 := by nlinarith
        have h1 : (c_coeff / 12) ^ 2 * (1 / 4 : ℝ) ≤ (c_coeff / 12) ^ 2 * μ_p ^ 2 :=
          mul_le_mul_of_nonneg_left hμ2 (sq_nonneg _)
        linarith
      have hden_pos : 0 < 1728 * β ^ 3 + 72 * ((N : ℝ) ^ 2 - 1) * β ^ 2 := by positivity
      have hden_le : 576 * (1728 * β ^ 3 + 72 * ((N : ℝ) ^ 2 - 1) * β ^ 2) ≤
          576 * (1728 + 72 * ((N : ℝ) ^ 2 - 1)) * (1 + β) ^ 3 := by
        have hb3 : β ^ 3 ≤ (1 + β) ^ 3 :=
          pow_le_pow_left₀ (le_of_lt hβ_pos) (by linarith) 3
        have hb2 : β ^ 2 ≤ (1 + β) ^ 3 := by
          calc β ^ 2 ≤ (1 + β) ^ 2 := pow_le_pow_left₀ (le_of_lt hβ_pos) (by linarith) 2
            _ ≤ (1 + β) ^ 2 * (1 + β) :=
                le_mul_of_one_le_right (sq_nonneg _) (by linarith)
            _ = (1 + β) ^ 3 := by ring
        have h1 : 1728 * β ^ 3 ≤ 1728 * (1 + β) ^ 3 :=
          mul_le_mul_of_nonneg_left hb3 (by norm_num)
        have h2 : (72 * ((N : ℝ) ^ 2 - 1)) * β ^ 2 ≤ (72 * ((N : ℝ) ^ 2 - 1)) * (1 + β) ^ 3 :=
          mul_le_mul_of_nonneg_left hb2 (by positivity)
        linarith
      have hcoef_le : c_poly / (1 + β) ^ 3 ≤
          ((N : ℝ) ^ 2 - 1) / (576 * (1728 * β ^ 3 + 72 * ((N : ℝ) ^ 2 - 1) * β ^ 2)) := by
        calc
          c_poly / (1 + β) ^ 3 ≤
              (((N : ℝ) ^ 2 - 1) / (576 * (1728 + 72 * ((N : ℝ) ^ 2 - 1)))) / (1 + β) ^ 3 :=
            div_le_div_of_nonneg_right hc_le_high (le_of_lt h1β_pos)
          _ = ((N : ℝ) ^ 2 - 1) /
                (576 * (1728 + 72 * ((N : ℝ) ^ 2 - 1)) * (1 + β) ^ 3) := by
            rw [div_div]
          _ ≤ ((N : ℝ) ^ 2 - 1) /
                (576 * (1728 * β ^ 3 + 72 * ((N : ℝ) ^ 2 - 1) * β ^ 2)) :=
            div_le_div_of_nonneg_left (le_of_lt hN2_sub_pos) (by positivity) hden_le
      calc
        (c_poly / (1 + β) ^ 3) * c_coeff ^ 2
            ≤ (((N : ℝ) ^ 2 - 1) /
                (576 * (1728 * β ^ 3 + 72 * ((N : ℝ) ^ 2 - 1) * β ^ 2))) * c_coeff ^ 2 :=
              mul_le_mul_of_nonneg_right hcoef_le (sq_nonneg c_coeff)
        _ = (((N : ℝ) ^ 2 - 1) * (c_coeff ^ 2 / 576)) /
              (1728 * β ^ 3 + 72 * ((N : ℝ) ^ 2 - 1) * β ^ 2) := by
            field_simp [ne_of_gt hden_pos]
        _ ≤ (((N : ℝ) ^ 2 - 1) * (w c0 * μ_p) ^ 2) /
              (1728 * β ^ 3 + 72 * ((N : ℝ) ^ 2 - 1) * β ^ 2) :=
            div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_left hwμ_sq (le_of_lt hN2_sub_pos))
              (le_of_lt hden_pos)
        _ ≤ wilsonExpectation N L β (fun U => (F U - linkGibbsUpdate e₀ β F U) ^ 2) := hds
  have hvar_le : wilsonVariance N L β F ≤ c_coeff ^ 2 := by
    let P : GaugeConfig N L → ℝ := sliceOctahedralScalarPlaquette τ x
    have hmeanF : wilsonExpectation N L β F = c_coeff * wilsonExpectation N L β P := by
      dsimp only [F, P]; exact wilsonExpectation_const_mul β c_coeff P
    have hvarF_eq : wilsonVariance N L β F = c_coeff ^ 2 * wilsonVariance N L β P := by
      unfold wilsonVariance
      rw [hmeanF]
      have hpt : (fun U : GaugeConfig N L =>
          (F U - c_coeff * wilsonExpectation N L β P) ^ 2) =
          fun U => c_coeff ^ 2 * (P U - wilsonExpectation N L β P) ^ 2 := by
        funext U; dsimp only [F, P]; ring
      rw [hpt, wilsonExpectation_const_mul]
    have hvarP_eq : wilsonVariance N L β P =
        wilsonVariance N L β (zeroSliceOctahedralScalarPlaquette x) :=
      wilsonVariance_timeShiftConfig β τ (zeroSliceOctahedralScalarPlaquette x)
    have hvarP_le1 : wilsonVariance N L β (zeroSliceOctahedralScalarPlaquette x) ≤ 1 := by
      have hv_eq : wilsonVariance N L β (zeroSliceOctahedralScalarPlaquette x) =
          sliceConnectedCorrelator N L β (zeroSliceOctahedralScalarPlaquette x) 0 := by
        unfold wilsonVariance sliceConnectedCorrelator
        congr 1; funext U
        have h0 : timeShiftConfig ((0 : ℕ) : ZMod (L 0)) U = U := by
          rw [Nat.cast_zero, timeShiftConfig_zero]
        rw [h0, sq]
      rw [hv_eq]
      exact (zeroSliceOctahedralScalarPlaquette_correlator_zero_ge_volumeUniform
        hN hL0 hLs hβ x).2
    rw [hvarF_eq, hvarP_eq]
    exact mul_le_of_le_one_right (sq_nonneg c_coeff) hvarP_le1
  refine ⟨hfluct_c2, ?_⟩
  exact le_trans
    (mul_le_mul_of_nonneg_left hvar_le (by positivity : 0 ≤ c_poly / (1 + β) ^ 3))
    hfluct_c2

private theorem twoSliceLinear_allCoupling_inv_beta_cube_p20
    {N : ℕ} (hN : 2 ≤ N) {c_poly : ℝ} (hc_poly_pos : 0 < c_poly)
    (hsingle : ∀ (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)], 2 ≤ L 0 → (∀ i : Fin 3, 3 ≤ L i.succ) →
      ∀ {β : ℝ}, 0 ≤ β → ∀ (τ : ZMod (L 0)) (x : Site4D L) (c_coeff : ℝ),
        let F : GaugeConfig N L → ℝ := fun U => c_coeff * sliceOctahedralScalarPlaquette τ x U
        let e₀ : Link4D L := sliceOctahedralCloverAnchorLink τ x
        (c_poly / (1 + β) ^ 3) * c_coeff ^ 2 ≤
            wilsonExpectation N L β (fun U => (F U - linkGibbsUpdate e₀ β F U) ^ 2) ∧
          (c_poly / (1 + β) ^ 3) * wilsonVariance N L β F ≤
            wilsonExpectation N L β (fun U => (F U - linkGibbsUpdate e₀ β F U) ^ 2))
    (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)] {M k ℓ : ℕ}
    (heven : L 0 = 2 * M) (hk1 : 1 ≤ k) (hℓ : 1 ≤ ℓ) (hkℓ : k + ℓ ≤ M)
    (hLs : ∀ i : Fin 3, 3 ≤ L i.succ) {β : ℝ} (hβ : 0 ≤ β)
    (x_pos x_neg : Site4D L) (c_pos c_neg c₀ : ℝ) :
    let τ_pos : ZMod (L 0) := ((k : ℕ) : ZMod (L 0))
    let τ_neg : ZMod (L 0) := ((2 * M - k : ℕ) : ZMod (L 0))
    let e_pos : Link4D L := sliceOctahedralCloverAnchorLink τ_pos x_pos
    let e_neg : Link4D L := sliceOctahedralCloverAnchorLink τ_neg x_neg
    let H : GaugeConfig N L → ℝ := fun U =>
      c_pos * sliceOctahedralScalarPlaquette τ_pos x_pos U +
        c_neg * sliceOctahedralScalarPlaquette τ_neg x_neg U + c₀
    (c_poly / (1 + β) ^ 3) * (c_pos ^ 2 + c_neg ^ 2) ≤
        pastLinkGibbsFluctSum N L [e_pos, e_neg] β H ∧
      (c_poly / (2 * (1 + β) ^ 3)) * wilsonVariance N L β H ≤
        pastLinkGibbsFluctSum N L [e_pos, e_neg] β H ∧
      pastLinkGibbsFluctSum N L [e_pos, e_neg] β H ≤
        wilsonExpectation N L β
          (fun U => (H U - blockFoldedTransfer M k β ℓ H U) ^ 2) ∧
      wilsonVariance N L β (blockFoldedTransfer M k β ℓ H) ≤
        (1 - c_poly / (2 * (1 + β) ^ 3)) * wilsonVariance N L β H := by
  intro τ_pos τ_neg e_pos e_neg H
  have hkM : k < M := by omega
  have hL0 : 2 ≤ L 0 := by omega
  have hval_pos : τ_pos.val = k := ZMod.val_natCast_of_lt (by omega : k < L 0)
  have hval_neg : τ_neg.val = 2 * M - k :=
    ZMod.val_natCast_of_lt (by omega : 2 * M - k < L 0)
  have hP_pos_cont : Continuous (sliceOctahedralScalarPlaquette (N := N) τ_pos x_pos) :=
    (continuous_zeroSliceOctahedralScalarPlaquette x_pos).comp (continuous_timeShiftConfig τ_pos)
  have hP_neg_cont : Continuous (sliceOctahedralScalarPlaquette (N := N) τ_neg x_neg) :=
    (continuous_zeroSliceOctahedralScalarPlaquette x_neg).comp (continuous_timeShiftConfig τ_neg)
  have hH_cont : Continuous H :=
    ((continuous_const.mul hP_pos_cont).add (continuous_const.mul hP_neg_cont)).add
      continuous_const
  have hanch_zero : ∀ x : Site4D L,
      (octahedralCloverAnchorLink x).2 ≠ 0 ∧ (octahedralCloverAnchorLink x).1 0 = 0 := by
    intro x
    have hdef : octahedralCloverAnchorLink x =
        (shiftSite (Function.update x 0 0) 1, (2 : Fin 4)) := rfl
    rw [hdef]
    exact ⟨show (2 : Fin 4) ≠ 0 by decide, by simp [shiftSite]⟩
  have he_pos_bd : IsFoldedBoundarySpatialLink M k e_pos ∧ (e_pos.1 0).val = k := by
    rcases hanch_zero x_pos with ⟨hsp, h0⟩
    have ht : e_pos.1 0 = τ_pos := by
      change timeShiftSite τ_pos (octahedralCloverAnchorLink x_pos).1 0 = τ_pos
      simp [timeShiftSite, h0]
    have hvt : (e_pos.1 0).val = k := by rw [ht, hval_pos]
    exact ⟨⟨hsp, Or.inl hvt⟩, hvt⟩
  have he_neg_bd : IsFoldedBoundarySpatialLink M k e_neg ∧ (e_neg.1 0).val + k = 2 * M := by
    rcases hanch_zero x_neg with ⟨hsp, h0⟩
    have ht : e_neg.1 0 = τ_neg := by
      change timeShiftSite τ_neg (octahedralCloverAnchorLink x_neg).1 0 = τ_neg
      simp [timeShiftSite, h0]
    have hvt : (e_neg.1 0).val + k = 2 * M := by rw [ht, hval_neg]; omega
    exact ⟨⟨hsp, Or.inr hvt⟩, hvt⟩
  have hdisj_pn : e_pos ≠ e_neg ∧ sharedIncidentPlaquettes e_pos e_neg = ∅ :=
    sharedIncidentPlaquettes_empty_of_foldedBoundarySlices heven hk1 hkM
      he_pos_bd.2 he_neg_bd.2
  have hdisj_np : e_neg ≠ e_pos ∧ sharedIncidentPlaquettes e_neg e_pos = ∅ := by
    refine ⟨hdisj_pn.1.symm, Finset.eq_empty_iff_forall_notMem.mpr fun p hp => ?_⟩
    rw [sharedIncidentPlaquettes, Finset.mem_filter, incidentPlaquettes, Finset.mem_filter] at hp
    have hp' : p ∈ sharedIncidentPlaquettes e_pos e_neg := by
      rw [sharedIncidentPlaquettes, Finset.mem_filter, incidentPlaquettes, Finset.mem_filter]
      exact ⟨⟨Finset.mem_univ p, hp.2⟩, hp.1.2⟩
    rw [hdisj_pn.2] at hp'
    exact Finset.notMem_empty p hp'
  let links : Fin 2 → Link4D L := fun i => if i = 0 then e_pos else e_neg
  let fs : Fin 2 → GaugeConfig N L → ℝ := fun i =>
    if i = 0 then fun U => c_pos * sliceOctahedralScalarPlaquette τ_pos x_pos U
    else fun U => c_neg * sliceOctahedralScalarPlaquette τ_neg x_neg U
  let f₀ : GaugeConfig N L → ℝ := fun _ => c₀
  have hfin2 : ∀ i : Fin 2, i = 0 ∨ i = 1 := fun i => by
    by_cases h0 : i.val = 0
    · left; exact Fin.ext h0
    · right; exact Fin.ext (by have := i.2; omega)
  have hfs_cont : ∀ i : Fin 2, Continuous (fs i) := by
    intro i; rcases hfin2 i with rfl | rfl
    · exact continuous_const.mul hP_pos_cont
    · exact continuous_const.mul hP_neg_cont
  have hdisj : ∀ i j : Fin 2, i ≠ j →
      links i ≠ links j ∧ sharedIncidentPlaquettes (links i) (links j) = ∅ := by
    intro i j hij
    rcases hfin2 i with rfl | rfl <;> rcases hfin2 j with rfl | rfl
    · exact absurd rfl hij
    · exact hdisj_pn
    · exact hdisj_np
    · exact absurd rfl hij
  have hfs_indep : ∀ i j : Fin 2, i ≠ j →
      ∀ (U : GaugeConfig N L) (V : SUN N), fs i (Function.update U (links j) V) = fs i U := by
    intro i j hij U V
    rcases hfin2 i with rfl | rfl <;> rcases hfin2 j with rfl | rfl
    · exact absurd rfl hij
    · dsimp only [fs, links, ↓reduceIte]
      apply congrArg (c_pos * ·)
      unfold sliceOctahedralScalarPlaquette
      refine isZeroSliceSpatialObservable_zeroSliceOctahedralScalarPlaquette x_pos _ _ ?_
      intro ⟨y, μ⟩ _ hy0
      dsimp only at hy0
      rw [timeShiftConfig_apply, timeShiftConfig_apply]
      have hne_link : (timeShiftSite τ_pos y, μ) ≠ e_neg := by
        intro heq
        have hv0 : ((timeShiftSite τ_pos y, μ).1 0).val = k := by
          dsimp only; simp [timeShiftSite, hy0, hval_pos]
        rw [heq] at hv0; have := he_neg_bd.2; omega
      exact Function.update_of_ne hne_link V U
    · dsimp only [fs, links, show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte]
      apply congrArg (c_neg * ·)
      unfold sliceOctahedralScalarPlaquette
      refine isZeroSliceSpatialObservable_zeroSliceOctahedralScalarPlaquette x_neg _ _ ?_
      intro ⟨y, μ⟩ _ hy0
      dsimp only at hy0
      rw [timeShiftConfig_apply, timeShiftConfig_apply]
      have hne_link : (timeShiftSite τ_neg y, μ) ≠ e_pos := by
        intro heq
        have hv0 : ((timeShiftSite τ_neg y, μ).1 0).val = 2 * M - k := by
          dsimp only; simp [timeShiftSite, hy0, hval_neg]
        rw [heq] at hv0; have := he_pos_bd.2; omega
      exact Function.update_of_ne hne_link V U
    · exact absurd rfl hij
  have hlist_eq : List.ofFn links = [e_pos, e_neg] := by
    rw [List.ofFn_succ, List.ofFn_succ, List.ofFn_zero]; rfl
  have hH_sum : (fun U : GaugeConfig N L => (∑ i : Fin 2, fs i U) + f₀ U) = H := by
    funext U; rw [Fin.sum_univ_two]; dsimp only [fs, f₀, H]; simp
  have hadd := pastLinkGibbsFluctSum_eq_sum_of_plaquetteDisjoint links fs f₀ β
    hfs_cont continuous_const hdisj hfs_indep (fun _ _ _ => rfl)
  rw [hlist_eq, hH_sum, Fin.sum_univ_two] at hadd
  have hs0 : (c_poly / (1 + β) ^ 3) * c_pos ^ 2 ≤
      wilsonExpectation N L β
        (fun U => (fs 0 U - linkGibbsUpdate (links 0) β (fs 0) U) ^ 2) :=
    (hsingle L hL0 hLs hβ τ_pos x_pos c_pos).1
  have hs1 : (c_poly / (1 + β) ^ 3) * c_neg ^ 2 ≤
      wilsonExpectation N L β
        (fun U => (fs 1 U - linkGibbsUpdate (links 1) β (fs 1) U) ^ 2) :=
    (hsingle L hL0 hLs hβ τ_neg x_neg c_neg).1
  have hfluct_ge :
      (c_poly / (1 + β) ^ 3) * (c_pos ^ 2 + c_neg ^ 2) ≤
        pastLinkGibbsFluctSum N L [e_pos, e_neg] β H := by
    rw [hadd]
    calc
      (c_poly / (1 + β) ^ 3) * (c_pos ^ 2 + c_neg ^ 2)
          = (c_poly / (1 + β) ^ 3) * c_pos ^ 2 + (c_poly / (1 + β) ^ 3) * c_neg ^ 2 := by ring
      _ ≤ _ := add_le_add hs0 hs1
  let H₀ : GaugeConfig N L → ℝ := fun U =>
    c_pos * sliceOctahedralScalarPlaquette τ_pos x_pos U +
      c_neg * sliceOctahedralScalarPlaquette τ_neg x_neg U
  have hH₀_cont : Continuous H₀ :=
    (continuous_const.mul hP_pos_cont).add (continuous_const.mul hP_neg_cont)
  have hvar_shift : wilsonVariance N L β H = wilsonVariance N L β H₀ := by
    have hmean : wilsonExpectation N L β H = wilsonExpectation N L β H₀ + c₀ := by
      have hfn : H = fun U => H₀ U + c₀ := rfl
      rw [hfn, wilsonExpectation_add β (f := H₀) (g := fun _ => c₀) hH₀_cont continuous_const,
        wilsonExpectation_const]
    unfold wilsonVariance; rw [hmean]; congr 1; funext U; dsimp only [H, H₀]; ring
  have hvar_le : wilsonVariance N L β H ≤ 2 * (c_pos ^ 2 + c_neg ^ 2) := by
    rw [hvar_shift]
    let P_p : GaugeConfig N L → ℝ := sliceOctahedralScalarPlaquette τ_pos x_pos
    let P_n : GaugeConfig N L → ℝ := sliceOctahedralScalarPlaquette τ_neg x_neg
    set μ_p : ℝ := wilsonExpectation N L β P_p
    set μ_n : ℝ := wilsonExpectation N L β P_n
    have hmeanH₀ : wilsonExpectation N L β H₀ = c_pos * μ_p + c_neg * μ_n := by
      have hH₀_def : H₀ = fun U => c_pos * P_p U + c_neg * P_n U := rfl
      rw [hH₀_def,
        wilsonExpectation_add β (f := fun U => c_pos * P_p U) (g := fun U => c_neg * P_n U)
          (continuous_const.mul hP_pos_cont) (continuous_const.mul hP_neg_cont),
        wilsonExpectation_const_mul, wilsonExpectation_const_mul]
    have hpt_sq : ∀ U : GaugeConfig N L,
        (H₀ U - wilsonExpectation N L β H₀) ^ 2 ≤
          (2 * c_pos ^ 2) * (P_p U - μ_p) ^ 2 + (2 * c_neg ^ 2) * (P_n U - μ_n) ^ 2 := by
      intro U; rw [hmeanH₀]
      have hdiff : H₀ U - (c_pos * μ_p + c_neg * μ_n) =
          c_pos * (P_p U - μ_p) + c_neg * (P_n U - μ_n) := by dsimp [H₀, P_p, P_n]; ring
      rw [hdiff]; linarith [sq_nonneg (c_pos * (P_p U - μ_p) - c_neg * (P_n U - μ_n))]
    have hcont_p : Continuous (fun U : GaugeConfig N L => (P_p U - μ_p) ^ 2) :=
      (hP_pos_cont.sub continuous_const).pow 2
    have hcont_n : Continuous (fun U : GaugeConfig N L => (P_n U - μ_n) ^ 2) :=
      (hP_neg_cont.sub continuous_const).pow 2
    have hcont_H0_sq : Continuous (fun U : GaugeConfig N L =>
        (H₀ U - wilsonExpectation N L β H₀) ^ 2) :=
      (hH₀_cont.sub continuous_const).pow 2
    have hle_var : wilsonVariance N L β H₀ ≤
        wilsonExpectation N L β (fun U =>
          (2 * c_pos ^ 2) * (P_p U - μ_p) ^ 2 + (2 * c_neg ^ 2) * (P_n U - μ_n) ^ 2) := by
      unfold wilsonVariance wilsonExpectation
      refine div_le_div_of_nonneg_right ?_ (le_of_lt (partitionFunction_pos N L β))
      exact integral_mono
        ((hcont_H0_sq.mul
          (continuous_boltzmannWeight β)).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _))
        ((((continuous_const.mul hcont_p).add (continuous_const.mul hcont_n)).mul
          (continuous_boltzmannWeight β)).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _))
        fun U => mul_le_mul_of_nonneg_right (hpt_sq U) (le_of_lt (boltzmannWeight_pos β U))
    rw [wilsonExpectation_add β
        (f := fun U => (2 * c_pos ^ 2) * (P_p U - μ_p) ^ 2)
        (g := fun U => (2 * c_neg ^ 2) * (P_n U - μ_n) ^ 2)
        (continuous_const.mul hcont_p) (continuous_const.mul hcont_n),
      wilsonExpectation_const_mul, wilsonExpectation_const_mul] at hle_var
    have hVp1 : wilsonExpectation N L β (fun U => (P_p U - μ_p) ^ 2) ≤ 1 := by
      rw [show wilsonExpectation N L β (fun U => (P_p U - μ_p) ^ 2) =
        wilsonVariance N L β (zeroSliceOctahedralScalarPlaquette x_pos) from
        wilsonVariance_timeShiftConfig β τ_pos (zeroSliceOctahedralScalarPlaquette x_pos)]
      have hv_eq : wilsonVariance N L β (zeroSliceOctahedralScalarPlaquette x_pos) =
          sliceConnectedCorrelator N L β (zeroSliceOctahedralScalarPlaquette x_pos) 0 := by
        unfold wilsonVariance sliceConnectedCorrelator
        congr 1; funext U
        have h0 : timeShiftConfig ((0 : ℕ) : ZMod (L 0)) U = U := by
          rw [Nat.cast_zero, timeShiftConfig_zero]
        rw [h0, sq]
      rw [hv_eq]
      exact (zeroSliceOctahedralScalarPlaquette_correlator_zero_ge_volumeUniform
        hN hL0 hLs hβ x_pos).2
    have hVn1 : wilsonExpectation N L β (fun U => (P_n U - μ_n) ^ 2) ≤ 1 := by
      rw [show wilsonExpectation N L β (fun U => (P_n U - μ_n) ^ 2) =
        wilsonVariance N L β (zeroSliceOctahedralScalarPlaquette x_neg) from
        wilsonVariance_timeShiftConfig β τ_neg (zeroSliceOctahedralScalarPlaquette x_neg)]
      have hv_eq : wilsonVariance N L β (zeroSliceOctahedralScalarPlaquette x_neg) =
          sliceConnectedCorrelator N L β (zeroSliceOctahedralScalarPlaquette x_neg) 0 := by
        unfold wilsonVariance sliceConnectedCorrelator
        congr 1; funext U
        have h0 : timeShiftConfig ((0 : ℕ) : ZMod (L 0)) U = U := by
          rw [Nat.cast_zero, timeShiftConfig_zero]
        rw [h0, sq]
      rw [hv_eq]
      exact (zeroSliceOctahedralScalarPlaquette_correlator_zero_ge_volumeUniform
        hN hL0 hLs hβ x_neg).2
    nlinarith [sq_nonneg c_pos, sq_nonneg c_neg]
  have hfluct_var :
      (c_poly / (2 * (1 + β) ^ 3)) * wilsonVariance N L β H ≤
        pastLinkGibbsFluctSum N L [e_pos, e_neg] β H := by
    calc
      (c_poly / (2 * (1 + β) ^ 3)) * wilsonVariance N L β H
          ≤ (c_poly / (2 * (1 + β) ^ 3)) * (2 * (c_pos ^ 2 + c_neg ^ 2)) :=
            mul_le_mul_of_nonneg_left hvar_le (by positivity)
      _ = (c_poly / (1 + β) ^ 3) * (c_pos ^ 2 + c_neg ^ 2) := by
            have hb3_ne : (1 + β) ^ 3 ≠ 0 := by positivity
            field_simp [hb3_ne]
      _ ≤ pastLinkGibbsFluctSum N L [e_pos, e_neg] β H := hfluct_ge
  have hslice_bd : ∀ (τ : ZMod (L 0)) (x : Site4D L),
      (τ.val = k ∨ τ.val + k = 2 * M) →
      ∀ U₁ U₂ : GaugeConfig N L,
        (∀ e : Link4D L, IsFoldedBoundarySpatialLink M k e → U₁ e = U₂ e) →
        sliceOctahedralScalarPlaquette (N := N) τ x U₁ =
          sliceOctahedralScalarPlaquette (N := N) τ x U₂ := by
    intro τ x hτ U₁ U₂ heq
    unfold sliceOctahedralScalarPlaquette
    refine isZeroSliceSpatialObservable_zeroSliceOctahedralScalarPlaquette x _ _ ?_
    intro ⟨y, μ⟩ hμ hy0
    dsimp only at hμ hy0
    rw [timeShiftConfig_apply, timeShiftConfig_apply]
    refine heq (timeShiftSite τ y, μ) ⟨hμ, ?_⟩
    have ht0 : timeShiftSite τ y 0 = τ := by simp [timeShiftSite, hy0]
    dsimp only; rw [ht0]; exact hτ
  have hH_past : ∀ U₁ U₂ : GaugeConfig N L,
      (∀ e : Link4D L, IsPastFoldedLink M k e → U₁ e = U₂ e) → H U₁ = H U₂ := by
    intro U₁ U₂ heq
    have hbd : ∀ e : Link4D L, IsFoldedBoundarySpatialLink M k e → U₁ e = U₂ e :=
      fun e he => heq e he.isPastFoldedLink
    dsimp only [H]
    rw [hslice_bd τ_pos x_pos (Or.inl hval_pos) U₁ U₂ hbd,
      hslice_bd τ_neg x_neg (Or.inr (by rw [hval_neg]; omega)) U₁ U₂ hbd]
  set m : ℕ := k + ℓ - 1
  have hm_lt : m < M := by omega
  have hH_suppm : ∀ U₁ U₂ : GaugeConfig N L,
      (∀ e : Link4D L, IsPastFoldedLink M m e → U₁ e = U₂ e) → H U₁ = H U₂ :=
    fun _ _ heq => hH_past _ _ fun e he => heq e (IsPastFoldedLink.mono (by omega : k ≤ m) he)
  have hes_m : ∀ e ∈ ([e_pos, e_neg] : List (Link4D L)), IsPastFoldedLink M m e := by
    intro e he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl
    · exact IsPastFoldedLink.mono (by omega : k ≤ m) he_pos_bd.1.isPastFoldedLink
    · exact IsPastFoldedLink.mono (by omega : k ≤ m) he_neg_bd.1.isPastFoldedLink
  have hdecomp := wilsonExpectation_foldedCondVariance_eq_pastLinkGibbsFluctSum
    heven hm_lt [e_pos, e_neg] hes_m β hH_cont hH_suppm
  rw [wilsonExpectation_foldedCondVariance_eq heven hm_lt β hH_cont hH_suppm,
    ← blockFoldedTransfer_eq_foldedTransfer_last heven hℓ hkℓ β hH_cont hH_past] at hdecomp
  have hres_nn : 0 ≤ wilsonExpectation N L β
      (fun U => (pastLinkGibbsSweep [e_pos, e_neg] β H U -
        blockFoldedTransfer M k β ℓ H U) ^ 2) := by
    unfold wilsonExpectation
    exact div_nonneg
      (integral_nonneg fun U =>
        mul_nonneg (sq_nonneg _) (le_of_lt (boltzmannWeight_pos β U)))
      (le_of_lt (partitionFunction_pos N L β))
  have hfluct_le_block :
      pastLinkGibbsFluctSum N L [e_pos, e_neg] β H ≤
        wilsonExpectation N L β (fun U => (H U - blockFoldedTransfer M k β ℓ H U) ^ 2) := by
    rw [hdecomp]; exact le_add_of_nonneg_right hres_nn
  have hpyth : wilsonExpectation N L β (fun U => (H U - blockFoldedTransfer M k β ℓ H U) ^ 2) +
      wilsonVariance N L β (blockFoldedTransfer M k β ℓ H) =
      wilsonVariance N L β H := by
    rw [blockFoldedTransfer_eq_foldedTransfer_last heven hℓ hkℓ β hH_cont hH_past]
    exact wilsonVariance_foldedTransfer_pythagoras heven hm_lt β hH_cont hH_suppm
  refine ⟨hfluct_ge, hfluct_var, hfluct_le_block, ?_⟩
  linarith

private theorem zeroSliceLinear_allCoupling_inv_beta_cube_p20
    {N : ℕ} (hN : 2 ≤ N) {c_poly : ℝ} (hc_poly_pos : 0 < c_poly)
    (hsingle : ∀ (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)], 2 ≤ L 0 → (∀ i : Fin 3, 3 ≤ L i.succ) →
      ∀ {β : ℝ}, 0 ≤ β → ∀ (τ : ZMod (L 0)) (x : Site4D L) (c_coeff : ℝ),
        let F : GaugeConfig N L → ℝ := fun U => c_coeff * sliceOctahedralScalarPlaquette τ x U
        let e₀ : Link4D L := sliceOctahedralCloverAnchorLink τ x
        (c_poly / (1 + β) ^ 3) * c_coeff ^ 2 ≤
            wilsonExpectation N L β (fun U => (F U - linkGibbsUpdate e₀ β F U) ^ 2) ∧
          (c_poly / (1 + β) ^ 3) * wilsonVariance N L β F ≤
            wilsonExpectation N L β (fun U => (F U - linkGibbsUpdate e₀ β F U) ^ 2))
    (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)] {M ℓ : ℕ}
    (heven : L 0 = 2 * M) (hℓ : 1 ≤ ℓ) (hℓM : ℓ ≤ M)
    (hLs : ∀ i : Fin 3, 3 ≤ L i.succ) (hL3 : 4 ≤ L 3) {β : ℝ} (hβ : 0 ≤ β)
    (x₁ : Site4D L) (c₁ c₂ c₀ : ℝ) :
    let x₂ : Site4D L := Function.update x₁ 3 (x₁ 3 + 2)
    let e₁ : Link4D L := octahedralCloverAnchorLink x₁
    let e₂ : Link4D L := octahedralCloverAnchorLink x₂
    let H : GaugeConfig N L → ℝ := fun U =>
      c₁ * zeroSliceOctahedralScalarPlaquette x₁ U +
        c₂ * zeroSliceOctahedralScalarPlaquette x₂ U + c₀
    (c_poly / (1 + β) ^ 3) * (c₁ ^ 2 + c₂ ^ 2) ≤
        pastLinkGibbsFluctSum N L [e₁, e₂] β H ∧
      (c_poly / (2 * (1 + β) ^ 3)) * wilsonVariance N L β H ≤
        pastLinkGibbsFluctSum N L [e₁, e₂] β H ∧
      pastLinkGibbsFluctSum N L [e₁, e₂] β H ≤
        wilsonExpectation N L β
          (fun U => (H U - blockFoldedTransfer M 0 β ℓ H U) ^ 2) ∧
      wilsonVariance N L β (blockFoldedTransfer M 0 β ℓ H) ≤
        (1 - c_poly / (2 * (1 + β) ^ 3)) * wilsonVariance N L β H := by
  intro x₂ e₁ e₂ H
  have hL0 : 2 ≤ L 0 := by omega
  rcases zeroSliceClover_coord3_shift_two_sep hL3 x₁ with ⟨hne0, hne1, hne2⟩
  rcases zeroSliceClover_disjoint_and_indep_of_coord3_sep (N := N) hne0 hne1 hne2 with
    ⟨hne_e, hdisj_e, hsep₁₂, hsep₂₁⟩
  have hdisj_21 : e₂ ≠ e₁ ∧ sharedIncidentPlaquettes e₂ e₁ = ∅ := by
    refine ⟨hne_e.symm, Finset.eq_empty_iff_forall_notMem.mpr fun p hp => ?_⟩
    rw [sharedIncidentPlaquettes, Finset.mem_filter, incidentPlaquettes, Finset.mem_filter] at hp
    have hp' : p ∈ sharedIncidentPlaquettes e₁ e₂ := by
      rw [sharedIncidentPlaquettes, Finset.mem_filter, incidentPlaquettes, Finset.mem_filter]
      exact ⟨⟨Finset.mem_univ p, hp.2⟩, hp.1.2⟩
    rw [hdisj_e] at hp'
    exact Finset.notMem_empty p hp'
  have hP₁_cont : Continuous (zeroSliceOctahedralScalarPlaquette (N := N) x₁) :=
    continuous_zeroSliceOctahedralScalarPlaquette x₁
  have hP₂_cont : Continuous (zeroSliceOctahedralScalarPlaquette (N := N) x₂) :=
    continuous_zeroSliceOctahedralScalarPlaquette x₂
  have hH_cont : Continuous H :=
    ((continuous_const.mul hP₁_cont).add (continuous_const.mul hP₂_cont)).add continuous_const
  let links : Fin 2 → Link4D L := fun i => if i = 0 then e₁ else e₂
  let fs : Fin 2 → GaugeConfig N L → ℝ := fun i =>
    if i = 0 then fun U => c₁ * zeroSliceOctahedralScalarPlaquette x₁ U
    else fun U => c₂ * zeroSliceOctahedralScalarPlaquette x₂ U
  let f₀ : GaugeConfig N L → ℝ := fun _ => c₀
  have hfin2 : ∀ i : Fin 2, i = 0 ∨ i = 1 := fun i => by
    by_cases h0 : i.val = 0
    · left; exact Fin.ext h0
    · right; exact Fin.ext (by have := i.2; omega)
  have hfs_cont : ∀ i : Fin 2, Continuous (fs i) := by
    intro i; rcases hfin2 i with rfl | rfl
    · exact continuous_const.mul hP₁_cont
    · exact continuous_const.mul hP₂_cont
  have hdisj : ∀ i j : Fin 2, i ≠ j →
      links i ≠ links j ∧ sharedIncidentPlaquettes (links i) (links j) = ∅ := by
    intro i j hij
    rcases hfin2 i with rfl | rfl <;> rcases hfin2 j with rfl | rfl
    · exact absurd rfl hij
    · exact ⟨hne_e, hdisj_e⟩
    · exact hdisj_21
    · exact absurd rfl hij
  have hfs_indep : ∀ i j : Fin 2, i ≠ j →
      ∀ (U : GaugeConfig N L) (V : SUN N), fs i (Function.update U (links j) V) = fs i U := by
    intro i j hij U V
    rcases hfin2 i with rfl | rfl <;> rcases hfin2 j with rfl | rfl
    · exact absurd rfl hij
    · change c₁ * zeroSliceOctahedralScalarPlaquette x₁ (Function.update U e₂ V) =
        c₁ * zeroSliceOctahedralScalarPlaquette x₁ U
      rw [hsep₁₂]
    · change c₂ * zeroSliceOctahedralScalarPlaquette x₂ (Function.update U e₁ V) =
        c₂ * zeroSliceOctahedralScalarPlaquette x₂ U
      rw [hsep₂₁]
    · exact absurd rfl hij
  have hlist_eq : List.ofFn links = [e₁, e₂] := by
    rw [List.ofFn_succ, List.ofFn_succ, List.ofFn_zero]; rfl
  have hH_sum : (fun U : GaugeConfig N L => (∑ i : Fin 2, fs i U) + f₀ U) = H := by
    funext U; rw [Fin.sum_univ_two]; dsimp only [fs, f₀, H]; simp
  have hadd := pastLinkGibbsFluctSum_eq_sum_of_plaquetteDisjoint links fs f₀ β
    hfs_cont continuous_const hdisj hfs_indep (fun _ _ _ => rfl)
  rw [hlist_eq, hH_sum, Fin.sum_univ_two] at hadd
  have hslice0 : ∀ (x : Site4D L),
      (sliceOctahedralScalarPlaquette (N := N) (0 : ZMod (L 0)) x =
        zeroSliceOctahedralScalarPlaquette x) ∧
      (sliceOctahedralCloverAnchorLink (0 : ZMod (L 0)) x = octahedralCloverAnchorLink x) := by
    intro x
    constructor
    · funext U; unfold sliceOctahedralScalarPlaquette; rw [timeShiftConfig_zero]
    · unfold sliceOctahedralCloverAnchorLink
      change (timeShiftSite 0 (octahedralCloverAnchorLink x).1,
        (octahedralCloverAnchorLink x).2) = octahedralCloverAnchorLink x
      rw [timeShiftSite_zero]
  have hs0 : (c_poly / (1 + β) ^ 3) * c₁ ^ 2 ≤
      wilsonExpectation N L β
        (fun U => (fs 0 U - linkGibbsUpdate (links 0) β (fs 0) U) ^ 2) := by
    have h0 := (hsingle L hL0 hLs hβ 0 x₁ c₁).1
    change (c_poly / (1 + β) ^ 3) * c₁ ^ 2 ≤
      wilsonExpectation N L β
        (fun U => (c₁ * sliceOctahedralScalarPlaquette 0 x₁ U -
          linkGibbsUpdate (sliceOctahedralCloverAnchorLink 0 x₁) β
            (fun W => c₁ * sliceOctahedralScalarPlaquette 0 x₁ W) U) ^ 2) at h0
    rw [(hslice0 x₁).1, (hslice0 x₁).2] at h0
    exact h0
  have hs1 : (c_poly / (1 + β) ^ 3) * c₂ ^ 2 ≤
      wilsonExpectation N L β
        (fun U => (fs 1 U - linkGibbsUpdate (links 1) β (fs 1) U) ^ 2) := by
    have h1 := (hsingle L hL0 hLs hβ 0 x₂ c₂).1
    change (c_poly / (1 + β) ^ 3) * c₂ ^ 2 ≤
      wilsonExpectation N L β
        (fun U => (c₂ * sliceOctahedralScalarPlaquette 0 x₂ U -
          linkGibbsUpdate (sliceOctahedralCloverAnchorLink 0 x₂) β
            (fun W => c₂ * sliceOctahedralScalarPlaquette 0 x₂ W) U) ^ 2) at h1
    rw [(hslice0 x₂).1, (hslice0 x₂).2] at h1
    exact h1
  have hfluct_ge :
      (c_poly / (1 + β) ^ 3) * (c₁ ^ 2 + c₂ ^ 2) ≤
        pastLinkGibbsFluctSum N L [e₁, e₂] β H := by
    rw [hadd]
    calc
      (c_poly / (1 + β) ^ 3) * (c₁ ^ 2 + c₂ ^ 2)
          = (c_poly / (1 + β) ^ 3) * c₁ ^ 2 + (c_poly / (1 + β) ^ 3) * c₂ ^ 2 := by ring
      _ ≤ _ := add_le_add hs0 hs1
  let H₀ : GaugeConfig N L → ℝ := fun U =>
    c₁ * zeroSliceOctahedralScalarPlaquette x₁ U +
      c₂ * zeroSliceOctahedralScalarPlaquette x₂ U
  have hH₀_cont : Continuous H₀ :=
    (continuous_const.mul hP₁_cont).add (continuous_const.mul hP₂_cont)
  have hvar_shift : wilsonVariance N L β H = wilsonVariance N L β H₀ := by
    have hmean : wilsonExpectation N L β H = wilsonExpectation N L β H₀ + c₀ := by
      have hfn : H = fun U => H₀ U + c₀ := rfl
      rw [hfn, wilsonExpectation_add β (f := H₀) (g := fun _ => c₀) hH₀_cont continuous_const,
        wilsonExpectation_const]
    unfold wilsonVariance; rw [hmean]; congr 1; funext U; dsimp only [H, H₀]; ring
  have hvar_le : wilsonVariance N L β H ≤ 2 * (c₁ ^ 2 + c₂ ^ 2) := by
    rw [hvar_shift]
    let P₁ : GaugeConfig N L → ℝ := zeroSliceOctahedralScalarPlaquette x₁
    let P₂ : GaugeConfig N L → ℝ := zeroSliceOctahedralScalarPlaquette x₂
    set μ₁ : ℝ := wilsonExpectation N L β P₁
    set μ₂ : ℝ := wilsonExpectation N L β P₂
    have hmeanH₀ : wilsonExpectation N L β H₀ = c₁ * μ₁ + c₂ * μ₂ := by
      have hH₀_def : H₀ = fun U => c₁ * P₁ U + c₂ * P₂ U := rfl
      rw [hH₀_def,
        wilsonExpectation_add β (f := fun U => c₁ * P₁ U) (g := fun U => c₂ * P₂ U)
          (continuous_const.mul hP₁_cont) (continuous_const.mul hP₂_cont),
        wilsonExpectation_const_mul, wilsonExpectation_const_mul]
    have hpt_sq : ∀ U : GaugeConfig N L,
        (H₀ U - wilsonExpectation N L β H₀) ^ 2 ≤
          (2 * c₁ ^ 2) * (P₁ U - μ₁) ^ 2 + (2 * c₂ ^ 2) * (P₂ U - μ₂) ^ 2 := by
      intro U; rw [hmeanH₀]
      have hdiff : H₀ U - (c₁ * μ₁ + c₂ * μ₂) =
          c₁ * (P₁ U - μ₁) + c₂ * (P₂ U - μ₂) := by dsimp [H₀, P₁, P₂]; ring
      rw [hdiff]; linarith [sq_nonneg (c₁ * (P₁ U - μ₁) - c₂ * (P₂ U - μ₂))]
    have hcont_1 : Continuous (fun U : GaugeConfig N L => (P₁ U - μ₁) ^ 2) :=
      (hP₁_cont.sub continuous_const).pow 2
    have hcont_2 : Continuous (fun U : GaugeConfig N L => (P₂ U - μ₂) ^ 2) :=
      (hP₂_cont.sub continuous_const).pow 2
    have hcont_H0_sq : Continuous (fun U : GaugeConfig N L =>
        (H₀ U - wilsonExpectation N L β H₀) ^ 2) :=
      (hH₀_cont.sub continuous_const).pow 2
    have hle_var : wilsonVariance N L β H₀ ≤
        wilsonExpectation N L β (fun U =>
          (2 * c₁ ^ 2) * (P₁ U - μ₁) ^ 2 + (2 * c₂ ^ 2) * (P₂ U - μ₂) ^ 2) := by
      unfold wilsonVariance wilsonExpectation
      refine div_le_div_of_nonneg_right ?_ (le_of_lt (partitionFunction_pos N L β))
      exact integral_mono
        ((hcont_H0_sq.mul
          (continuous_boltzmannWeight β)).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _))
        ((((continuous_const.mul hcont_1).add (continuous_const.mul hcont_2)).mul
          (continuous_boltzmannWeight β)).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _))
        fun U => mul_le_mul_of_nonneg_right (hpt_sq U) (le_of_lt (boltzmannWeight_pos β U))
    rw [wilsonExpectation_add β
        (f := fun U => (2 * c₁ ^ 2) * (P₁ U - μ₁) ^ 2)
        (g := fun U => (2 * c₂ ^ 2) * (P₂ U - μ₂) ^ 2)
        (continuous_const.mul hcont_1) (continuous_const.mul hcont_2),
      wilsonExpectation_const_mul, wilsonExpectation_const_mul] at hle_var
    have hV1 : wilsonExpectation N L β (fun U => (P₁ U - μ₁) ^ 2) ≤ 1 := by
      have hv_eq : wilsonExpectation N L β (fun U => (P₁ U - μ₁) ^ 2) =
          sliceConnectedCorrelator N L β P₁ 0 := by
        unfold sliceConnectedCorrelator
        congr 1; funext U
        have h0 : timeShiftConfig ((0 : ℕ) : ZMod (L 0)) U = U := by
          rw [Nat.cast_zero, timeShiftConfig_zero]
        rw [h0, sq]
      rw [hv_eq]
      exact (zeroSliceOctahedralScalarPlaquette_correlator_zero_ge_volumeUniform
        hN hL0 hLs hβ x₁).2
    have hV2 : wilsonExpectation N L β (fun U => (P₂ U - μ₂) ^ 2) ≤ 1 := by
      have hv_eq : wilsonExpectation N L β (fun U => (P₂ U - μ₂) ^ 2) =
          sliceConnectedCorrelator N L β P₂ 0 := by
        unfold sliceConnectedCorrelator
        congr 1; funext U
        have h0 : timeShiftConfig ((0 : ℕ) : ZMod (L 0)) U = U := by
          rw [Nat.cast_zero, timeShiftConfig_zero]
        rw [h0, sq]
      rw [hv_eq]
      exact (zeroSliceOctahedralScalarPlaquette_correlator_zero_ge_volumeUniform
        hN hL0 hLs hβ x₂).2
    nlinarith [sq_nonneg c₁, sq_nonneg c₂]
  have hfluct_var :
      (c_poly / (2 * (1 + β) ^ 3)) * wilsonVariance N L β H ≤
        pastLinkGibbsFluctSum N L [e₁, e₂] β H := by
    calc
      (c_poly / (2 * (1 + β) ^ 3)) * wilsonVariance N L β H
          ≤ (c_poly / (2 * (1 + β) ^ 3)) * (2 * (c₁ ^ 2 + c₂ ^ 2)) :=
            mul_le_mul_of_nonneg_left hvar_le (by positivity)
      _ = (c_poly / (1 + β) ^ 3) * (c₁ ^ 2 + c₂ ^ 2) := by
            have hb3_ne : (1 + β) ^ 3 ≠ 0 := by positivity
            field_simp [hb3_ne]
      _ ≤ pastLinkGibbsFluctSum N L [e₁, e₂] β H := hfluct_ge
  have hH_past0 : ∀ U₁ U₂ : GaugeConfig N L,
      (∀ e : Link4D L, IsPastFoldedLink M 0 e → U₁ e = U₂ e) → H U₁ = H U₂ := by
    intro U₁ U₂ heq
    have hzero : ∀ (x : Site4D L),
        zeroSliceOctahedralScalarPlaquette (N := N) x U₁ =
          zeroSliceOctahedralScalarPlaquette (N := N) x U₂ := by
      intro x
      refine isZeroSliceSpatialObservable_zeroSliceOctahedralScalarPlaquette x _ _ ?_
      intro ⟨y, μ⟩ hμ hy0
      dsimp only at hμ hy0
      refine heq (y, μ) (IsFoldedBoundarySpatialLink.isPastFoldedLink ⟨hμ, Or.inl ?_⟩)
      dsimp only; rw [hy0, ZMod.val_zero]
    dsimp only [H]; rw [hzero x₁, hzero x₂]
  set m : ℕ := 0 + ℓ - 1
  have hm_lt : m < M := by omega
  have hkℓ0 : 0 + ℓ ≤ M := by omega
  have hH_suppm : ∀ U₁ U₂ : GaugeConfig N L,
      (∀ e : Link4D L, IsPastFoldedLink M m e → U₁ e = U₂ e) → H U₁ = H U₂ :=
    fun _ _ heq => hH_past0 _ _ fun e he => heq e (IsPastFoldedLink.mono (by omega : 0 ≤ m) he)
  have hanch_past0 : ∀ x : Site4D L, IsPastFoldedLink M 0 (octahedralCloverAnchorLink x) := by
    intro x
    have hdef : octahedralCloverAnchorLink x =
        (shiftSite (Function.update x 0 0) 1, (2 : Fin 4)) := rfl
    refine IsFoldedBoundarySpatialLink.isPastFoldedLink ⟨?_, Or.inl ?_⟩
    · rw [hdef]; dsimp only; decide
    · rw [hdef]; simp [shiftSite]
  have hes_m : ∀ e ∈ ([e₁, e₂] : List (Link4D L)), IsPastFoldedLink M m e := by
    intro e he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl
    · exact IsPastFoldedLink.mono (by omega : 0 ≤ m) (hanch_past0 x₁)
    · exact IsPastFoldedLink.mono (by omega : 0 ≤ m) (hanch_past0 x₂)
  have hdecomp := wilsonExpectation_foldedCondVariance_eq_pastLinkGibbsFluctSum
    heven hm_lt [e₁, e₂] hes_m β hH_cont hH_suppm
  rw [wilsonExpectation_foldedCondVariance_eq heven hm_lt β hH_cont hH_suppm,
    ← blockFoldedTransfer_eq_foldedTransfer_last heven hℓ hkℓ0 β hH_cont hH_past0] at hdecomp
  have hres_nn : 0 ≤ wilsonExpectation N L β
      (fun U => (pastLinkGibbsSweep [e₁, e₂] β H U -
        blockFoldedTransfer M 0 β ℓ H U) ^ 2) := by
    unfold wilsonExpectation
    exact div_nonneg
      (integral_nonneg fun U =>
        mul_nonneg (sq_nonneg _) (le_of_lt (boltzmannWeight_pos β U)))
      (le_of_lt (partitionFunction_pos N L β))
  have hfluct_le_block :
      pastLinkGibbsFluctSum N L [e₁, e₂] β H ≤
        wilsonExpectation N L β (fun U => (H U - blockFoldedTransfer M 0 β ℓ H U) ^ 2) := by
    rw [hdecomp]; exact le_add_of_nonneg_right hres_nn
  have hpyth : wilsonExpectation N L β (fun U => (H U - blockFoldedTransfer M 0 β ℓ H U) ^ 2) +
      wilsonVariance N L β (blockFoldedTransfer M 0 β ℓ H) =
      wilsonVariance N L β H := by
    rw [blockFoldedTransfer_eq_foldedTransfer_last heven hℓ hkℓ0 β hH_cont hH_past0]
    exact wilsonVariance_foldedTransfer_pythagoras heven hm_lt β hH_cont hH_suppm
  refine ⟨hfluct_ge, hfluct_var, hfluct_le_block, ?_⟩
  linarith

/-- **Unified All-Coupling (`∀ β ≥ 0`), 4D-Volume-Uniform, All-`SU(N)` (`N ≥ 2`) Polynomial
`Ω((1 + β)^{-3})` Conditional-Gibbs and One- and Multi-Rung Folded-Transfer Coercivity for
Single-Slice, Joint Two-Slice (`1 ≤ k`), and Separated Zero-Slice (`k = 0`) `O_h`-Clover Channels**:
Combines `linkGibbsUpdate_fluct_indexedPlaquette_ge_inv_beta_cube` and
`exists_beta_individualPlaquette_ge_half` at weak coupling (`β ≥ β₀(N)`) with
`exp_neg_twelve_mul_linkHaarVariance_le_linkGibbsUpdate` on `[0, β₀(N)]` and
`pastLinkGibbsFluctSum_eq_sum_of_plaquetteDisjoint` to yield a single color-dependent constant
`c_poly > 0` (independent of `β`, independent of all four torus dimensions `L_0, L_1, L_2, L_3`,
and independent of `(M, k, ℓ)`) such that:
1. **Super-exponential dominance over `a(β)^p` (`∀ p > 0`)**: for every `Λ_L > 0` and every `p > 0`,
   `(twoLoopLatticeSpacing N Λ_L β) ^ p / (c_poly / (2 * (1 + β) ^ 3)) → 0` as `β → ∞`;
2. **Single-slice `O_h` clover (`∀ β ≥ 0`)**:
   `(c_poly / (1 + β) ^ 3) * c_coeff ^ 2 ≤ ⟨(F - linkGibbsUpdate e₀ β F)²⟩_β` and
   `(c_poly / (1 + β) ^ 3) * Var_β(F) ≤ ⟨(F - linkGibbsUpdate e₀ β F)²⟩_β`;
3. **Joint two-slice (`1 ≤ k`, `1 ≤ ℓ`, `k + ℓ ≤ M`, including one rung `ℓ = 1`) linear `O_h`-clover
   family `H = c_+ P_oct(k, x_+) + c_- P_oct(2M - k, x_-) + c₀`**:
   `(c_poly / (2 * (1 + β) ^ 3)) * Var_β(H) ≤ pastLinkGibbsFluctSum N L [e_+, e_-] β H
    ≤ ⟨(H - blockFoldedTransfer M k β ℓ H)²⟩_β` and
   `Var_β(blockFoldedTransfer M k β ℓ H) ≤ (1 - c_poly / (2 * (1 + β) ^ 3)) * Var_β(H)`;
4. **Separated zero-slice (`k = 0`, `1 ≤ ℓ ≤ M`, `4 ≤ L 3`, including one rung `ℓ = 1`) linear
   `O_h`-clover family `H = c₁ P_oct(0, x₁) + c₂ P_oct(0, update x₁ 3 (x₁ 3 + 2)) + c₀`**:
   `(c_poly / (2 * (1 + β) ^ 3)) * Var_β(H) ≤ pastLinkGibbsFluctSum N L [e₁, e₂] β H
    ≤ ⟨(H - blockFoldedTransfer M 0 β ℓ H)²⟩_β` and
   `Var_β(blockFoldedTransfer M 0 β ℓ H) ≤ (1 - c_poly / (2 * (1 + β) ^ 3)) * Var_β(H)`. -/
theorem allCoupling_polynomial_coercivity_octahedralClover_and_twoSliceLinear
    {N : ℕ} (hN : 2 ≤ N) :
    ∃ c_poly : ℝ, 0 < c_poly ∧ c_poly < 1 ∧
      (∀ {Λ_L p : ℝ}, 0 < Λ_L → 0 < p →
        Tendsto
          (fun β : ℝ => (twoLoopLatticeSpacing N Λ_L β) ^ p / (c_poly / (2 * (1 + β) ^ 3)))
          atTop (nhds 0)) ∧
      (∀ (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)], 2 ≤ L 0 → (∀ i : Fin 3, 3 ≤ L i.succ) →
        ∀ {β : ℝ}, 0 ≤ β →
          ∀ (τ : ZMod (L 0)) (x : Site4D L) (c_coeff : ℝ),
            let F : GaugeConfig N L → ℝ :=
              fun U => c_coeff * sliceOctahedralScalarPlaquette τ x U
            let e₀ : Link4D L := sliceOctahedralCloverAnchorLink τ x
            (c_poly / (1 + β) ^ 3) * c_coeff ^ 2 ≤
                wilsonExpectation N L β (fun U => (F U - linkGibbsUpdate e₀ β F U) ^ 2) ∧
              (c_poly / (1 + β) ^ 3) * wilsonVariance N L β F ≤
                wilsonExpectation N L β (fun U => (F U - linkGibbsUpdate e₀ β F U) ^ 2)) ∧
      (∀ (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)] {M k ℓ : ℕ},
        L 0 = 2 * M → 1 ≤ k → 1 ≤ ℓ → k + ℓ ≤ M →
          (∀ i : Fin 3, 3 ≤ L i.succ) →
          ∀ {β : ℝ}, 0 ≤ β →
            ∀ (x_pos x_neg : Site4D L) (c_pos c_neg c₀ : ℝ),
              let τ_pos : ZMod (L 0) := ((k : ℕ) : ZMod (L 0))
              let τ_neg : ZMod (L 0) := ((2 * M - k : ℕ) : ZMod (L 0))
              let e_pos : Link4D L := sliceOctahedralCloverAnchorLink τ_pos x_pos
              let e_neg : Link4D L := sliceOctahedralCloverAnchorLink τ_neg x_neg
              let H : GaugeConfig N L → ℝ := fun U =>
                c_pos * sliceOctahedralScalarPlaquette τ_pos x_pos U +
                  c_neg * sliceOctahedralScalarPlaquette τ_neg x_neg U + c₀
              (c_poly / (1 + β) ^ 3) * (c_pos ^ 2 + c_neg ^ 2) ≤
                  pastLinkGibbsFluctSum N L [e_pos, e_neg] β H ∧
                (c_poly / (2 * (1 + β) ^ 3)) * wilsonVariance N L β H ≤
                  pastLinkGibbsFluctSum N L [e_pos, e_neg] β H ∧
                pastLinkGibbsFluctSum N L [e_pos, e_neg] β H ≤
                  wilsonExpectation N L β
                    (fun U => (H U - blockFoldedTransfer M k β ℓ H U) ^ 2) ∧
                wilsonVariance N L β (blockFoldedTransfer M k β ℓ H) ≤
                  (1 - c_poly / (2 * (1 + β) ^ 3)) * wilsonVariance N L β H) ∧
      (∀ (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)] {M ℓ : ℕ},
        L 0 = 2 * M → 1 ≤ ℓ → ℓ ≤ M →
          (∀ i : Fin 3, 3 ≤ L i.succ) → 4 ≤ L 3 →
          ∀ {β : ℝ}, 0 ≤ β →
            ∀ (x₁ : Site4D L) (c₁ c₂ c₀ : ℝ),
              let x₂ : Site4D L := Function.update x₁ 3 (x₁ 3 + 2)
              let e₁ : Link4D L := octahedralCloverAnchorLink x₁
              let e₂ : Link4D L := octahedralCloverAnchorLink x₂
              let H : GaugeConfig N L → ℝ := fun U =>
                c₁ * zeroSliceOctahedralScalarPlaquette x₁ U +
                  c₂ * zeroSliceOctahedralScalarPlaquette x₂ U + c₀
              (c_poly / (1 + β) ^ 3) * (c₁ ^ 2 + c₂ ^ 2) ≤
                  pastLinkGibbsFluctSum N L [e₁, e₂] β H ∧
                (c_poly / (2 * (1 + β) ^ 3)) * wilsonVariance N L β H ≤
                  pastLinkGibbsFluctSum N L [e₁, e₂] β H ∧
                pastLinkGibbsFluctSum N L [e₁, e₂] β H ≤
                  wilsonExpectation N L β
                    (fun U => (H U - blockFoldedTransfer M 0 β ℓ H U) ^ 2) ∧
                wilsonVariance N L β (blockFoldedTransfer M 0 β ℓ H) ≤
                  (1 - c_poly / (2 * (1 + β) ^ 3)) * wilsonVariance N L β H) := by
  have hN1 : 1 ≤ N := by omega
  have hN2_sub_pos : (0 : ℝ) < (N : ℝ) ^ 2 - 1 := by
    have h2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    nlinarith
  rcases exists_beta_individualPlaquette_ge_half (N := N) hN1 with ⟨β₀, hβ₀_pos, hhalf⟩
  let c_low : ℝ := (1 / 144 : ℝ) * Real.exp (-12 * β₀) * haarTraceVariance N
  let c_high : ℝ := ((N : ℝ) ^ 2 - 1) / (576 * (1728 + 72 * ((N : ℝ) ^ 2 - 1)))
  let c_poly : ℝ := min (1 / 2 : ℝ) (min c_low c_high)
  have hc_low_pos : 0 < c_low := mul_pos (by positivity) (haarTraceVariance_pos hN)
  have hc_high_pos : 0 < c_high := by dsimp only [c_high]; positivity
  have hc_poly_pos : 0 < c_poly := lt_min (by norm_num) (lt_min hc_low_pos hc_high_pos)
  have hc_poly_lt1 : c_poly < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hc_le_low : c_poly ≤ c_low := le_trans (min_le_right _ _) (min_le_left _ _)
  have hc_le_high : c_poly ≤ c_high := le_trans (min_le_right _ _) (min_le_right _ _)
  have hsingle := fun (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)]
      (hL0 : 2 ≤ L 0) (hLs : ∀ i : Fin 3, 3 ≤ L i.succ)
      {β : ℝ} (hβ : 0 ≤ β) (τ : ZMod (L 0)) (x : Site4D L) (c_coeff : ℝ) =>
    singleClover_allCoupling_inv_beta_cube_p20 hN hβ₀_pos hc_poly_pos hhalf
      hc_le_low hc_le_high L hL0 hLs hβ τ x c_coeff
  exact ⟨c_poly, hc_poly_pos, hc_poly_lt1,
    fun hΛ hp => tendsto_twoLoopLatticeSpacing_rpow_div_inv_beta_cube_p20 hN1 hc_poly_pos hΛ hp,
    hsingle,
    twoSliceLinear_allCoupling_inv_beta_cube_p20 hN hc_poly_pos hsingle,
    zeroSliceLinear_allCoupling_inv_beta_cube_p20 hN hc_poly_pos hsingle⟩

private def timeShiftPlaquette_zm {L : Fin 4 → ℕ} (τ : ZMod (L 0)) (p : Plaquette4D L) :
    Plaquette4D L :=
  ⟨(timeShiftSite τ p.1.1, p.1.2.1, p.1.2.2), p.2⟩

private theorem plaquetteHolonomy_timeShiftConfig_zm {N : ℕ} {L : Fin 4 → ℕ}
    (τ : ZMod (L 0)) (U : GaugeConfig N L) (p : Plaquette4D L) :
    plaquetteHolonomy (timeShiftConfig τ U) p =
      plaquetteHolonomy U (timeShiftPlaquette_zm τ p) := by
  unfold plaquetteHolonomy timeShiftPlaquette_zm
  simp only [timeShiftConfig_apply, timeShiftSite_shiftSite]

private theorem anchor_mem_c0_zm {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (τ : ZMod (L 0)) (x : Site4D L) :
    let c0 : CloverIdx := (⟨(0, 1), by decide⟩, false, false)
    sliceOctahedralCloverAnchorLink τ x ∈
      boundaryFinset (timeShiftPlaquette_zm τ (zeroSliceCloverPlaquette x c0)) := by
  intro c0
  refine Finset.mem_image.mpr ⟨1, Finset.mem_univ 1, ?_⟩
  unfold plaquetteBoundaryLinks timeShiftPlaquette_zm sliceOctahedralCloverAnchorLink
    octahedralCloverAnchorLink zeroSliceCloverPlaquette unshiftSiteIf
  dsimp only [c0, timeShiftLinkEquiv]
  simp only [Bool.false_eq_true, ↓reduceIte, Fin.succ_zero_eq_one]
  exact Prod.ext (timeShiftSite_shiftSite τ (Function.update x 0 0) 1).symm rfl

/-- Canonical embedding of a 3D spatial torus coordinate `(y₁, y₂, y₃)` onto Euclidean time slice
`τ : ZMod (L 0)` of the 4D periodic torus `Site4D L`. -/
def embedZeroSliceSite {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (y : ZMod (L 1) × ZMod (L 2) × ZMod (L 3)) : Site4D L :=
  fun μ =>
    match μ with
    | 0 => 0
    | 1 => y.1
    | 2 => y.2.1
    | 3 => y.2.2

/-- **Spatial-Volume-Normalized (`1 / √(L_1 L_2 L_3)`) Zero-Momentum (`p = 0`) `O_h`-Clover Slice
Observable**:
Sums the 12-plaquette spatial octahedral clover `sliceOctahedralScalarPlaquette τ` with equal
weights across all `L_1 L_2 L_3` spatial sites on Euclidean time slice `τ : ZMod (L 0)`, normalized
by `1 / √(L_1 L_2 L_3)` so its variance `wilsonVariance N L β (sliceZeroMomentumOctahedralClover τ)`
is the 3D zero-momentum `A_1^{++}` spatial susceptibility `χ_{A_1^{++}}(N, L, β)`. -/
noncomputable def sliceZeroMomentumOctahedralClover {N : ℕ} {L : Fin 4 → ℕ}
    [∀ μ, NeZero (L μ)] (τ : ZMod (L 0)) (U : GaugeConfig N L) : ℝ :=
  (1 / Real.sqrt ((L 1 * L 2 * L 3 : ℕ) : ℝ)) *
    ∑ y : ZMod (L 1) × ZMod (L 2) × ZMod (L 3),
      sliceOctahedralScalarPlaquette τ (embedZeroSliceSite y) U

private abbrev Spatial3D (L : Fin 4 → ℕ) : Type :=
  ZMod (L 1) × ZMod (L 2) × ZMod (L 3)

private abbrev SubGrid3D (L : Fin 4 → ℕ) : Type :=
  Fin (L 1 / 2) × Fin (L 2) × Fin (L 3 / 2)

private def subGridToSpatial3D {L : Fin 4 → ℕ} (q : SubGrid3D L) : Spatial3D L :=
  (((2 * q.1.1 : ℕ) : ZMod (L 1)), ((q.2.1.1 : ℕ) : ZMod (L 2)), ((2 * q.2.2.1 : ℕ) : ZMod (L 3)))

private def subGridAnchorLink {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] (τ : ZMod (L 0)) (q : SubGrid3D L) : Link4D L :=
  sliceOctahedralCloverAnchorLink τ (embedZeroSliceSite (subGridToSpatial3D q))

private theorem subGridAnchorLink_apply {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] (τ : ZMod (L 0)) (q : SubGrid3D L) :
    (subGridAnchorLink τ q).2 = (2 : Fin 4) ∧
    (subGridAnchorLink τ q).1 0 = τ ∧
    (subGridAnchorLink τ q).1 1 = ((2 * q.1.1 : ℕ) : ZMod (L 1)) + 1 ∧
    (subGridAnchorLink τ q).1 2 = ((q.2.1.1 : ℕ) : ZMod (L 2)) ∧
    (subGridAnchorLink τ q).1 3 = ((2 * q.2.2.1 : ℕ) : ZMod (L 3)) := by
  have hdef : subGridAnchorLink τ q =
      timeShiftLinkEquiv L τ
        (shiftSite (Function.update (embedZeroSliceSite (subGridToSpatial3D q)) 0 0) 1,
          (2 : Fin 4)) := rfl
  rw [hdef]
  unfold timeShiftLinkEquiv
  refine ⟨rfl, ?_, ?_, ?_, ?_⟩
  · change timeShiftSite τ _ 0 = τ
    simp [timeShiftSite, shiftSite]
  · change timeShiftSite τ _ 1 = _
    simp [timeShiftSite, shiftSite, embedZeroSliceSite, subGridToSpatial3D]
  · change timeShiftSite τ _ 2 = _
    simp [timeShiftSite, shiftSite, embedZeroSliceSite, subGridToSpatial3D]
  · change timeShiftSite τ _ 3 = _
    simp [timeShiftSite, shiftSite, embedZeroSliceSite, subGridToSpatial3D]

private theorem two_mul_zmod_ne_add_one {m : ℕ} [NeZero m]
    {a b : ℕ} (ha : a < m / 2) (hb : b < m / 2) :
    ((2 * a : ℕ) : ZMod m) ≠ ((2 * b : ℕ) : ZMod m) + 1 := by
  intro heq
  have ha_lt : 2 * a < m := by omega
  have hb1_lt : 2 * b + 1 < m := by omega
  have hrw : (((2 * b : ℕ) : ZMod m) + 1) = ((2 * b + 1 : ℕ) : ZMod m) := by push_cast; rfl
  rw [hrw] at heq
  have hv := congrArg ZMod.val heq
  rw [ZMod.val_natCast_of_lt ha_lt, ZMod.val_natCast_of_lt hb1_lt] at hv
  omega

private theorem two_mul_zmod_inj {m : ℕ} [NeZero m]
    {a b : ℕ} (ha : a < m / 2) (hb : b < m / 2)
    (heq : ((2 * a : ℕ) : ZMod m) = ((2 * b : ℕ) : ZMod m)) :
    a = b := by
  have ha_lt : 2 * a < m := by omega
  have hb_lt : 2 * b < m := by omega
  have hv := congrArg ZMod.val heq
  rw [ZMod.val_natCast_of_lt ha_lt, ZMod.val_natCast_of_lt hb_lt] at hv
  omega

private theorem dir2_mem_boundaryFinset_coords {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    {e : Link4D L} (he2 : e.2 = (2 : Fin 4)) (p : Plaquette4D L)
    (hmem : e ∈ boundaryFinset p) :
    e.1 2 = p.1.1 2 ∧
      ((p.1.2.1 = 2 ∧ p.1.2.2 = 3 ∧ e.1 1 = p.1.1 1 ∧
          (e.1 3 = p.1.1 3 ∨ e.1 3 = p.1.1 3 + 1)) ∨
       (p.1.2.1 = 0 ∧ p.1.2.2 = 2 ∧ e.1 1 = p.1.1 1 ∧ e.1 3 = p.1.1 3 ∧
          (e.1 0 = p.1.1 0 ∨ e.1 0 = p.1.1 0 + 1)) ∨
       (p.1.2.1 = 1 ∧ p.1.2.2 = 2 ∧ e.1 3 = p.1.1 3 ∧
          (e.1 1 = p.1.1 1 ∨ e.1 1 = p.1.1 1 + 1))) := by
  rcases p with ⟨⟨b, μ, ν⟩, hlt⟩
  have hlt_val : μ.val < ν.val := hlt
  rcases Finset.mem_image.mp hmem with ⟨idx, _, hidx⟩
  have hdir := (congrArg Prod.snd hidx).trans he2
  have hsite := congrArg Prod.fst hidx
  fin_cases idx
  · dsimp only [plaquetteBoundaryLinks] at hdir hsite
    subst hdir
    have hν3 : ν = 3 := Fin.ext (by have := ν.isLt; change 2 < ν.val at hlt_val; omega)
    subst hν3
    rw [← hsite]
    exact ⟨rfl, Or.inl ⟨rfl, rfl, rfl, Or.inl rfl⟩⟩
  · dsimp only [plaquetteBoundaryLinks] at hdir hsite
    subst hdir
    rw [← hsite]
    change μ.val < 2 at hlt_val
    have hμ01 : μ = 0 ∨ μ = 1 := by
      by_cases h0 : μ.val = 0
      · left; exact Fin.ext h0
      · right; exact Fin.ext (by omega)
    rcases hμ01 with rfl | rfl
    · exact ⟨by simp [shiftSite], Or.inr (Or.inl ⟨rfl, rfl, by simp [shiftSite],
        by simp [shiftSite], Or.inr (by simp [shiftSite])⟩)⟩
    · exact ⟨by simp [shiftSite], Or.inr (Or.inr ⟨rfl, rfl, by simp [shiftSite],
        Or.inr (by simp [shiftSite])⟩)⟩
  · dsimp only [plaquetteBoundaryLinks] at hdir hsite
    subst hdir
    have hν3 : ν = 3 := Fin.ext (by have := ν.isLt; change 2 < ν.val at hlt_val; omega)
    subst hν3
    rw [← hsite]
    exact ⟨by simp [shiftSite], Or.inl ⟨rfl, rfl, by simp [shiftSite],
      Or.inr (by simp [shiftSite])⟩⟩
  · dsimp only [plaquetteBoundaryLinks] at hdir hsite
    subst hdir
    rw [← hsite]
    change μ.val < 2 at hlt_val
    have hμ01 : μ = 0 ∨ μ = 1 := by
      by_cases h0 : μ.val = 0
      · left; exact Fin.ext h0
      · right; exact Fin.ext (by omega)
    rcases hμ01 with rfl | rfl
    · exact ⟨rfl, Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl, Or.inl rfl⟩)⟩
    · exact ⟨rfl, Or.inr (Or.inr ⟨rfl, rfl, rfl, Or.inl rfl⟩)⟩

private theorem subGridAnchorLink_plaquetteDisjoint {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (τ : ZMod (L 0)) {q₁ q₂ : SubGrid3D L} (hne : q₁ ≠ q₂) :
    subGridAnchorLink τ q₁ ≠ subGridAnchorLink τ q₂ ∧
      sharedIncidentPlaquettes (subGridAnchorLink τ q₁) (subGridAnchorLink τ q₂) = ∅ := by
  rcases subGridAnchorLink_apply τ q₁ with ⟨hd₁, _, h1₁, h2₁, h3₁⟩
  rcases subGridAnchorLink_apply τ q₂ with ⟨hd₂, _, h1₂, h2₂, h3₂⟩
  have heq_of_coords :
      (subGridAnchorLink τ q₁).1 1 = (subGridAnchorLink τ q₂).1 1 →
      (subGridAnchorLink τ q₁).1 2 = (subGridAnchorLink τ q₂).1 2 →
      (subGridAnchorLink τ q₁).1 3 = (subGridAnchorLink τ q₂).1 3 → False := by
    intro hc1 hc2 hc3
    rw [h1₁, h1₂] at hc1
    have hc1' : ((2 * q₁.1.1 : ℕ) : ZMod (L 1)) = ((2 * q₂.1.1 : ℕ) : ZMod (L 1)) :=
      add_right_cancel hc1
    have hi1 : q₁.1 = q₂.1 := Fin.ext (two_mul_zmod_inj q₁.1.2 q₂.1.2 hc1')
    rw [h2₁, h2₂] at hc2
    have hv2 := congrArg ZMod.val hc2
    rw [ZMod.val_natCast_of_lt q₁.2.1.2, ZMod.val_natCast_of_lt q₂.2.1.2] at hv2
    have hi2 : q₁.2.1 = q₂.2.1 := Fin.ext hv2
    rw [h3₁, h3₂] at hc3
    have hi3 : q₁.2.2 = q₂.2.2 := Fin.ext (two_mul_zmod_inj q₁.2.2.2 q₂.2.2.2 hc3)
    exact hne (Prod.ext hi1 (Prod.ext hi2 hi3))
  refine ⟨fun heq => heq_of_coords (congrArg (fun e => e.1 1) heq)
    (congrArg (fun e => e.1 2) heq) (congrArg (fun e => e.1 3) heq), ?_⟩
  refine Finset.eq_empty_iff_forall_notMem.mpr fun p hp => ?_
  rw [sharedIncidentPlaquettes, Finset.mem_filter, incidentPlaquettes, Finset.mem_filter] at hp
  rcases dir2_mem_boundaryFinset_coords hd₁ p hp.1.2 with ⟨hc2_1, hcases1⟩
  rcases dir2_mem_boundaryFinset_coords hd₂ p hp.2 with ⟨hc2_2, hcases2⟩
  have hc2 : (subGridAnchorLink τ q₁).1 2 = (subGridAnchorLink τ q₂).1 2 :=
    hc2_1.trans hc2_2.symm
  rcases hcases1 with ⟨hμ1, _, hc1_1, h3_1⟩ | ⟨hμ1, _, hc1_1, hc3_1, _⟩ |
      ⟨hμ1, _, hc3_1, h1_1⟩
  · rcases hcases2 with ⟨_, _, hc1_2, h3_2⟩ | ⟨hμ2, _, _, _, _⟩ | ⟨hμ2, _, _, _⟩
    · have hc1 := hc1_1.trans hc1_2.symm
      rcases h3_1 with ha | ha <;> rcases h3_2 with hb | hb
      · exact heq_of_coords hc1 hc2 (ha.trans hb.symm)
      · have hdiff : ((2 * q₂.2.2.1 : ℕ) : ZMod (L 3)) =
            ((2 * q₁.2.2.1 : ℕ) : ZMod (L 3)) + 1 := by
          rw [← h3₁, ← h3₂, ha, hb]
        exact two_mul_zmod_ne_add_one q₂.2.2.2 q₁.2.2.2 hdiff
      · have hdiff : ((2 * q₁.2.2.1 : ℕ) : ZMod (L 3)) =
            ((2 * q₂.2.2.1 : ℕ) : ZMod (L 3)) + 1 := by
          rw [← h3₁, ← h3₂, ha, hb]
        exact two_mul_zmod_ne_add_one q₁.2.2.2 q₂.2.2.2 hdiff
      · exact heq_of_coords hc1 hc2 (ha.trans hb.symm)
    · rw [hμ1] at hμ2; exact absurd hμ2 (by decide)
    · rw [hμ1] at hμ2; exact absurd hμ2 (by decide)
  · rcases hcases2 with ⟨hμ2, _, _, _⟩ | ⟨_, _, hc1_2, hc3_2, _⟩ | ⟨hμ2, _, _, _⟩
    · rw [hμ1] at hμ2; exact absurd hμ2 (by decide)
    · exact heq_of_coords (hc1_1.trans hc1_2.symm) hc2 (hc3_1.trans hc3_2.symm)
    · rw [hμ1] at hμ2; exact absurd hμ2 (by decide)
  · rcases hcases2 with ⟨hμ2, _, _, _⟩ | ⟨hμ2, _, _, _, _⟩ | ⟨_, _, hc3_2, h1_2⟩
    · rw [hμ1] at hμ2; exact absurd hμ2 (by decide)
    · rw [hμ1] at hμ2; exact absurd hμ2 (by decide)
    · have hc3 := hc3_1.trans hc3_2.symm
      rcases h1_1 with ha | ha <;> rcases h1_2 with hb | hb
      · exact heq_of_coords (ha.trans hb.symm) hc2 hc3
      · have hdiff : ((2 * q₂.1.1 : ℕ) : ZMod (L 1)) =
            ((2 * q₁.1.1 : ℕ) : ZMod (L 1)) + 1 := by
          have hsh : (subGridAnchorLink τ q₂).1 1 = (subGridAnchorLink τ q₁).1 1 + 1 := by
            rw [ha, hb]
          rw [h1₁, h1₂] at hsh
          exact add_right_cancel (by ring_nf at hsh ⊢; linear_combination hsh)
        exact two_mul_zmod_ne_add_one q₂.1.2 q₁.1.2 hdiff
      · have hdiff : ((2 * q₁.1.1 : ℕ) : ZMod (L 1)) =
            ((2 * q₂.1.1 : ℕ) : ZMod (L 1)) + 1 := by
          have hsh : (subGridAnchorLink τ q₁).1 1 = (subGridAnchorLink τ q₂).1 1 + 1 := by
            rw [ha, hb]
          rw [h1₁, h1₂] at hsh
          exact add_right_cancel (by ring_nf at hsh ⊢; linear_combination hsh)
        exact two_mul_zmod_ne_add_one q₁.1.2 q₂.1.2 hdiff
      · exact heq_of_coords (ha.trans hb.symm) hc2 hc3

private theorem subGrid_fluct_zeroMomentum_ge_p20
    {N : ℕ} (hN : 2 ≤ N) {β₀ : ℝ}
    (hhalf : ∀ (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)] {β : ℝ}, β₀ ≤ β →
      ∀ p : Plaquette4D L,
        (1 / 2 : ℝ) ≤ wilsonExpectation N L β
            (fun U => ((plaquetteHolonomy U p).1.trace.re) / (N : ℝ)) ∧
          wilsonExpectation N L β
            (fun U => ((plaquetteHolonomy U p).1.trace.re) / (N : ℝ)) ≤ 1)
    {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] (hL0 : 2 ≤ L 0) (hLs : ∀ i : Fin 3, 3 ≤ L i.succ)
    {β : ℝ} (hβ_pos : 0 < β) (hβ : β₀ ≤ β) (τ : ZMod (L 0)) (c_zm c₀ : ℝ) :
    let eqSub : SubGrid3D L ≃ Fin (Fintype.card (SubGrid3D L)) := Fintype.equivFin (SubGrid3D L)
    let links : Fin (Fintype.card (SubGrid3D L)) → Link4D L :=
      fun a => subGridAnchorLink τ (eqSub.symm a)
    let H : GaugeConfig N L → ℝ := fun U => c_zm * sliceZeroMomentumOctahedralClover τ U + c₀
    (((N : ℝ) ^ 2 - 1) * c_zm ^ 2) /
        (5184 * (1728 * β ^ 3 + 72 * ((N : ℝ) ^ 2 - 1) * β ^ 2)) ≤
      pastLinkGibbsFluctSum N L (List.ofFn links) β H := by
  intro eqSub links H
  have hNr_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hNr : (N : ℝ) ≠ 0 := ne_of_gt hNr_pos
  have hN2_sub_pos : (0 : ℝ) < (N : ℝ) ^ 2 - 1 := by
    have h2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    nlinarith
  have hL : ∀ μ : Fin 4, 2 ≤ L μ :=
    fun μ => Fin.cases hL0 (fun i => le_trans (by decide : 2 ≤ 3) (hLs i)) μ
  let r : ℕ := Fintype.card (SubGrid3D L)
  let es_sub : List (Link4D L) := List.ofFn links
  have hes_len : es_sub.length = r := List.length_ofFn
  have hL1_ge : 3 ≤ L 1 := hLs 0
  have hL3_ge : 3 ≤ L 3 := hLs 2
  have hcard_r : r = (L 1 / 2) * (L 2 * (L 3 / 2)) := by
    dsimp only [r, SubGrid3D]; simp [Fintype.card_prod]
  have hvol_le : L 1 * L 2 * L 3 ≤ 9 * es_sub.length := by
    rw [hes_len, hcard_r]
    have h1 : L 1 ≤ 3 * (L 1 / 2) := by omega
    have h3 : L 3 ≤ 3 * (L 3 / 2) := by omega
    calc
      L 1 * L 2 * L 3 ≤ (3 * (L 1 / 2)) * L 2 * (3 * (L 3 / 2)) :=
        Nat.mul_le_mul (Nat.mul_le_mul_right (L 2) h1) h3
      _ = 9 * ((L 1 / 2) * (L 2 * (L 3 / 2))) := by ring
  -- Decompose `H` across the `r` pairwise plaquette-disjoint sublattice links
  let Idx : Type := Spatial3D L × CloverIdx
  let ps : Idx → Plaquette4D L := fun yc =>
    timeShiftPlaquette_zm τ (zeroSliceCloverPlaquette (embedZeroSliceSite yc.1) yc.2)
  let V3_nat : ℕ := L 1 * L 2 * L 3
  have hL2_ge : 3 ≤ L 2 := hLs 1
  have hV3_pos_nat : 0 < V3_nat := Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)
  let V3 : ℝ := (V3_nat : ℝ)
  have hV3_pos : 0 < V3 := Nat.cast_pos.mpr hV3_pos_nat
  have hsqrt_pos : 0 < Real.sqrt V3 := Real.sqrt_pos.mpr hV3_pos
  let w₀ : ℝ := 1 / (12 * Real.sqrt V3)
  let S : Fin r → Finset Idx := fun a =>
    Finset.univ.filter (fun yc => links a ∈ boundaryFinset (ps yc))
  have hlinks_disj : ∀ a b : Fin r, a ≠ b →
      links a ≠ links b ∧ sharedIncidentPlaquettes (links a) (links b) = ∅ := by
    intro a b hab
    exact subGridAnchorLink_plaquetteDisjoint τ (fun heq => hab (eqSub.symm.injective heq))
  have hS_disj : ∀ a b : Fin r, a ≠ b → Disjoint (S a) (S b) := by
    intro a b hab
    rw [Finset.disjoint_left]
    intro yc hyca hycb
    rw [Finset.mem_filter] at hyca hycb
    have hmem : ps yc ∈ sharedIncidentPlaquettes (links a) (links b) := by
      rw [sharedIncidentPlaquettes, Finset.mem_filter, incidentPlaquettes, Finset.mem_filter]
      exact ⟨⟨Finset.mem_univ _, hyca.2⟩, hycb.2⟩
    rw [(hlinks_disj a b hab).2] at hmem
    exact Finset.notMem_empty _ hmem
  let fs : Fin r → GaugeConfig N L → ℝ := fun a U =>
    c_zm * ∑ yc ∈ S a, w₀ * (((plaquetteHolonomy U (ps yc)).1.trace.re) / (N : ℝ))
  let S_rem : Finset Idx := Finset.univ \ (Finset.univ.biUnion S)
  let f₀ : GaugeConfig N L → ℝ := fun U =>
    c_zm * (∑ yc ∈ S_rem, w₀ * (((plaquetteHolonomy U (ps yc)).1.trace.re) / (N : ℝ))) + c₀
  have hplaq_cont : ∀ yc : Idx,
      Continuous (fun U : GaugeConfig N L =>
        ((plaquetteHolonomy U (ps yc)).1.trace.re) / (N : ℝ)) :=
    fun yc => (Complex.continuous_re.comp
      ((continuous_plaquetteHolonomy (ps yc)).subtype_val.matrix_trace)).div_const _
  have hfs_cont : ∀ a : Fin r, Continuous (fs a) :=
    fun a => continuous_const.mul (continuous_finsetSum _ fun yc _ => continuous_const.mul (hplaq_cont yc))
  have hf₀_cont : Continuous f₀ :=
    (continuous_const.mul (continuous_finsetSum _ fun yc _ => continuous_const.mul (hplaq_cont yc))).add
      continuous_const
  have hplaq_upd_notMem : ∀ (p : Plaquette4D L) (e : Link4D L),
      e ∉ boundaryFinset p → ∀ (U : GaugeConfig N L) (V : SUN N),
        plaquetteHolonomy (Function.update U e V) p = plaquetteHolonomy U p := by
    intro p e hnot U V
    have hnot0 : (p.1.1, p.1.2.1) ≠ e := fun h =>
      hnot (Finset.mem_image.mpr ⟨0, Finset.mem_univ 0, h⟩)
    have hnot1 : (shiftSite p.1.1 p.1.2.1, p.1.2.2) ≠ e := fun h =>
      hnot (Finset.mem_image.mpr ⟨1, Finset.mem_univ 1, h⟩)
    have hnot2 : (shiftSite p.1.1 p.1.2.2, p.1.2.1) ≠ e := fun h =>
      hnot (Finset.mem_image.mpr ⟨2, Finset.mem_univ 2, h⟩)
    have hnot3 : (p.1.1, p.1.2.2) ≠ e := fun h =>
      hnot (Finset.mem_image.mpr ⟨3, Finset.mem_univ 3, h⟩)
    unfold plaquetteHolonomy
    rw [Function.update_of_ne hnot0, Function.update_of_ne hnot1,
      Function.update_of_ne hnot2, Function.update_of_ne hnot3]
  have hfs_indep : ∀ a b : Fin r, a ≠ b →
      ∀ (U : GaugeConfig N L) (V : SUN N), fs a (Function.update U (links b) V) = fs a U := by
    intro a b hab U V
    dsimp only [fs]; refine congrArg (c_zm * ·) (Finset.sum_congr rfl fun yc hyc => ?_)
    have hnotb : yc ∉ S b := Finset.disjoint_left.mp (hS_disj a b hab) hyc
    have hnot_mem : links b ∉ boundaryFinset (ps yc) :=
      fun hm => hnotb (Finset.mem_filter.mpr ⟨Finset.mem_univ yc, hm⟩)
    rw [hplaq_upd_notMem (ps yc) (links b) hnot_mem U V]
  have hf₀_indep : ∀ b : Fin r,
      ∀ (U : GaugeConfig N L) (V : SUN N), f₀ (Function.update U (links b) V) = f₀ U := by
    intro b U V
    dsimp only [f₀]; refine congrArg (fun t => c_zm * t + c₀) (Finset.sum_congr rfl fun yc hyc => ?_)
    rw [Finset.mem_sdiff, Finset.mem_biUnion] at hyc
    have hnot_mem : links b ∉ boundaryFinset (ps yc) := fun hm =>
      hyc.2 ⟨b, Finset.mem_univ b, Finset.mem_filter.mpr ⟨Finset.mem_univ yc, hm⟩⟩
    rw [hplaq_upd_notMem (ps yc) (links b) hnot_mem U V]
  have hH_sum : (fun U : GaugeConfig N L => (∑ a : Fin r, fs a U) + f₀ U) = H := by
    funext U
    dsimp only [fs, f₀, H, sliceZeroMomentumOctahedralClover, sliceOctahedralScalarPlaquette,
      zeroSliceOctahedralScalarPlaquette]
    have hbi : (∑ a : Fin r,
        ∑ yc ∈ S a, w₀ * (((plaquetteHolonomy U (ps yc)).1.trace.re) / (N : ℝ))) =
        ∑ yc ∈ Finset.univ.biUnion S,
          w₀ * (((plaquetteHolonomy U (ps yc)).1.trace.re) / (N : ℝ)) :=
      (Finset.sum_biUnion fun a _ b _ hab => hS_disj a b hab).symm
    rw [← Finset.mul_sum, hbi]
    have htot : (∑ yc ∈ Finset.univ.biUnion S,
          w₀ * (((plaquetteHolonomy U (ps yc)).1.trace.re) / (N : ℝ))) +
        (∑ yc ∈ S_rem,
          w₀ * (((plaquetteHolonomy U (ps yc)).1.trace.re) / (N : ℝ))) =
        ∑ yc : Idx, w₀ * (((plaquetteHolonomy U (ps yc)).1.trace.re) / (N : ℝ)) := by
      dsimp only [S_rem]
      rw [add_comm]
      exact Finset.sum_sdiff (Finset.subset_univ _)
    have hlin : c_zm * (∑ yc ∈ Finset.univ.biUnion S,
          w₀ * (((plaquetteHolonomy U (ps yc)).1.trace.re) / (N : ℝ))) +
        (c_zm * (∑ yc ∈ S_rem,
          w₀ * (((plaquetteHolonomy U (ps yc)).1.trace.re) / (N : ℝ))) + c₀) =
        c_zm * (∑ yc : Idx, w₀ * (((plaquetteHolonomy U (ps yc)).1.trace.re) / (N : ℝ))) + c₀ := by
      rw [← htot]; ring
    rw [hlin]
    refine congrArg (fun t => c_zm * t + c₀) ?_
    rw [Fintype.sum_prod_type]
    dsimp only [ps]
    simp_rw [← plaquetteHolonomy_timeShiftConfig_zm]
    have hpt : ∀ y : Spatial3D L,
        (∑ x : CloverIdx, w₀ *
          (((plaquetteHolonomy (timeShiftConfig τ U)
            (zeroSliceCloverPlaquette (embedZeroSliceSite y) x)).1.trace.re) / (N : ℝ))) =
        (1 / Real.sqrt V3) *
          ((∑ c : CloverIdx,
            ((plaquetteHolonomy (timeShiftConfig τ U)
              (zeroSliceCloverPlaquette (embedZeroSliceSite y) c)).1.trace.re)) /
            (12 * (N : ℝ))) := by
      intro y
      rw [← Finset.mul_sum, ← Finset.sum_div]
      dsimp only [w₀]
      have hsqrt_ne : Real.sqrt V3 ≠ 0 := ne_of_gt hsqrt_pos
      field_simp [hNr, hsqrt_ne]
    rw [Finset.sum_congr rfl (fun y _ => hpt y), ← Finset.mul_sum]
  have hadd := pastLinkGibbsFluctSum_eq_sum_of_plaquetteDisjoint links fs f₀ β
    hfs_cont hf₀_cont hlinks_disj hfs_indep hf₀_indep
  rw [hH_sum] at hadd
  -- Lower bound each link `a : Fin r` via `linkGibbsUpdate_fluct_indexedPlaquette_ge_inv_beta_cube`
  let den_β : ℝ := 1728 * β ^ 3 + 72 * ((N : ℝ) ^ 2 - 1) * β ^ 2
  have hden_pos : 0 < den_β := by dsimp only [den_β]; positivity
  have hlink_ge : ∀ a : Fin r,
      (((N : ℝ) ^ 2 - 1) * c_zm ^ 2) / (576 * V3 * den_β) ≤
        wilsonExpectation N L β
          (fun U => (fs a U - linkGibbsUpdate (links a) β (fs a) U) ^ 2) := by
    intro a
    let w_a : Idx → ℝ := fun yc => if links a ∈ boundaryFinset (ps yc) then c_zm * w₀ else 0
    have hfs_eq : (fun U : GaugeConfig N L =>
        (∑ yc : Idx, w_a yc * (((plaquetteHolonomy U (ps yc)).1.trace.re) / (N : ℝ))) + 0) =
        fs a := by
      funext U
      dsimp only [w_a, fs]
      rw [add_zero, Finset.mul_sum]
      simp_rw [ite_mul, zero_mul]
      rw [← Finset.sum_filter]
      exact Finset.sum_congr rfl fun _ _ => mul_assoc _ _ _
    have hds := linkGibbsUpdate_fluct_indexedPlaquette_ge_inv_beta_cube
      hN hL hβ_pos (links a) ps w_a 0
    dsimp only at hds
    have hrhs_eq : (fun U : GaugeConfig N L =>
        ((∑ yc : Idx, w_a yc * (((plaquetteHolonomy U (ps yc)).1.trace.re) / (N : ℝ))) + 0 -
          linkGibbsUpdate (links a) β
            (fun W => (∑ yc : Idx,
              w_a yc * (((plaquetteHolonomy W (ps yc)).1.trace.re) / (N : ℝ))) + 0) U) ^ 2) =
        fun U => (fs a U - linkGibbsUpdate (links a) β (fs a) U) ^ 2 := by
      funext U; have hu := congrFun hfs_eq U; rw [hu, hfs_eq]
    rw [hrhs_eq] at hds
    -- Factor `c_zm` out of the sum over `S a`
    have hsum_w :
        (∑ yc ∈ (Finset.univ : Finset Idx).filter (fun yc => links a ∈ boundaryFinset (ps yc)),
          w_a yc * wilsonExpectation N L β
            (fun U => ((plaquetteHolonomy U (ps yc)).1.trace.re) / (N : ℝ))) =
        c_zm * (∑ yc ∈ S a,
          w₀ * wilsonExpectation N L β
            (fun U => ((plaquetteHolonomy U (ps yc)).1.trace.re) / (N : ℝ))) := by
      change (∑ yc ∈ S a, w_a yc * _) = _
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun yc hyc => ?_
      have hm : links a ∈ boundaryFinset (ps yc) := (Finset.mem_filter.mp hyc).2
      dsimp only [w_a]; simp only [hm, ↓reduceIte, mul_assoc]
    rw [hsum_w] at hds
    let c0 : CloverIdx := (⟨(0, 1), by decide⟩, false, false)
    let yc0 : Idx := (subGridToSpatial3D (eqSub.symm a), c0)
    have hyc0_mem : yc0 ∈ S a := by
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ _, anchor_mem_c0_zm τ (embedZeroSliceSite (subGridToSpatial3D (eqSub.symm a)))⟩
    have hw₀_nn : 0 ≤ w₀ := by dsimp only [w₀]; positivity
    have hsum_ge : 1 / (24 * Real.sqrt V3) ≤
        ∑ yc ∈ S a,
          w₀ * wilsonExpectation N L β
            (fun U => ((plaquetteHolonomy U (ps yc)).1.trace.re) / (N : ℝ)) := by
      have hsingle := Finset.single_le_sum
        (f := fun yc : Idx => w₀ * wilsonExpectation N L β
          (fun U => ((plaquetteHolonomy U (ps yc)).1.trace.re) / (N : ℝ)))
        (fun yc _ => mul_nonneg hw₀_nn (le_trans (by norm_num) (hhalf L hβ (ps yc)).1))
        hyc0_mem
      have h0_ge : 1 / (24 * Real.sqrt V3) ≤
          w₀ * wilsonExpectation N L β
            (fun U => ((plaquetteHolonomy U (ps yc0)).1.trace.re) / (N : ℝ)) := by
        have hhalf0 := (hhalf L hβ (ps yc0)).1
        calc
          1 / (24 * Real.sqrt V3) = w₀ * (1 / 2 : ℝ) := by
            dsimp only [w₀]
            have hsq_ne : Real.sqrt V3 ≠ 0 := ne_of_gt hsqrt_pos
            field_simp [hsq_ne]; ring
          _ ≤ w₀ * wilsonExpectation N L β
                (fun U => ((plaquetteHolonomy U (ps yc0)).1.trace.re) / (N : ℝ)) :=
            mul_le_mul_of_nonneg_left hhalf0 hw₀_nn
      exact h0_ge.trans hsingle
    have hsq_ge : c_zm ^ 2 / (576 * V3) ≤
        (c_zm * ∑ yc ∈ S a,
          w₀ * wilsonExpectation N L β
            (fun U => ((plaquetteHolonomy U (ps yc)).1.trace.re) / (N : ℝ))) ^ 2 := by
      rw [mul_pow]
      have h1 : (1 / (24 * Real.sqrt V3)) ^ 2 ≤
          (∑ yc ∈ S a,
            w₀ * wilsonExpectation N L β
              (fun U => ((plaquetteHolonomy U (ps yc)).1.trace.re) / (N : ℝ))) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hsum_ge 2
      have hsqV : (1 / (24 * Real.sqrt V3)) ^ 2 = 1 / (576 * V3) := by
        have hsq_ne : Real.sqrt V3 ≠ 0 := ne_of_gt hsqrt_pos
        rw [one_div, inv_pow, mul_pow, Real.sq_sqrt (le_of_lt hV3_pos)]
        norm_num
      rw [hsqV] at h1
      calc
        c_zm ^ 2 / (576 * V3) = c_zm ^ 2 * (1 / (576 * V3)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left h1 (sq_nonneg c_zm)
    have hfrac_le :
        (((N : ℝ) ^ 2 - 1) * c_zm ^ 2) / (576 * V3 * den_β) ≤
          (((N : ℝ) ^ 2 - 1) *
            (c_zm * ∑ yc ∈ S a,
              w₀ * wilsonExpectation N L β
                (fun U => ((plaquetteHolonomy U (ps yc)).1.trace.re) / (N : ℝ))) ^ 2) / den_β := by
      have h1 : (((N : ℝ) ^ 2 - 1) * c_zm ^ 2) / (576 * V3 * den_β) =
          (((N : ℝ) ^ 2 - 1) * (c_zm ^ 2 / (576 * V3))) / den_β := by
        field_simp [ne_of_gt hV3_pos, ne_of_gt hden_pos]
      rw [h1]
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hsq_ge (le_of_lt hN2_sub_pos))
        (le_of_lt hden_pos)
    exact hfrac_le.trans hds
  have hfluct_ge :
      (((N : ℝ) ^ 2 - 1) * c_zm ^ 2) / (5184 * den_β) ≤
        pastLinkGibbsFluctSum N L es_sub β H := by
    dsimp only [es_sub]
    rw [hadd]
    have hsum_r : (r : ℝ) * ((((N : ℝ) ^ 2 - 1) * c_zm ^ 2) / (576 * V3 * den_β)) ≤
        ∑ a : Fin r,
          wilsonExpectation N L β
            (fun U => (fs a U - linkGibbsUpdate (links a) β (fs a) U) ^ 2) := by
      simpa [nsmul_eq_mul] using Finset.sum_le_sum fun a (_ : a ∈ Finset.univ) => hlink_ge a
    have hv_real : V3 ≤ 9 * (r : ℝ) := by
      dsimp only [V3, V3_nat]; rw [← hes_len]; exact_mod_cast hvol_le
    have hr_pos : (0 : ℝ) < (r : ℝ) := by linarith
    have hcancel : (((N : ℝ) ^ 2 - 1) * c_zm ^ 2) / (5184 * den_β) ≤
        (r : ℝ) * ((((N : ℝ) ^ 2 - 1) * c_zm ^ 2) / (576 * V3 * den_β)) := by
      have hnum_nn : 0 ≤ ((N : ℝ) ^ 2 - 1) * c_zm ^ 2 :=
        mul_nonneg (le_of_lt hN2_sub_pos) (sq_nonneg c_zm)
      have h1 : (((N : ℝ) ^ 2 - 1) * c_zm ^ 2) / (576 * (9 * (r : ℝ)) * den_β) ≤
          (((N : ℝ) ^ 2 - 1) * c_zm ^ 2) / (576 * V3 * den_β) := by
        by_cases hcz : c_zm = 0
        · subst hcz; simp
        · have hnum_pos : 0 < ((N : ℝ) ^ 2 - 1) * c_zm ^ 2 :=
            mul_pos hN2_sub_pos (sq_pos_of_ne_zero hcz)
          exact div_le_div_of_nonneg_left (le_of_lt hnum_pos)
            (by positivity)
            (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hv_real (by norm_num))
              (le_of_lt hden_pos))
      calc
        (((N : ℝ) ^ 2 - 1) * c_zm ^ 2) / (5184 * den_β)
            = (r : ℝ) * ((((N : ℝ) ^ 2 - 1) * c_zm ^ 2) / (576 * (9 * (r : ℝ)) * den_β)) := by
              field_simp [ne_of_gt hr_pos, ne_of_gt hden_pos]; ring
        _ ≤ (r : ℝ) * ((((N : ℝ) ^ 2 - 1) * c_zm ^ 2) / (576 * V3 * den_β)) :=
              mul_le_mul_of_nonneg_left h1 (le_of_lt hr_pos)
    exact hcancel.trans hsum_r
  exact hfluct_ge

/-- **4D-Volume-Uniform (`L_0, L_1, L_2, L_3`-Independent), All-`SU(N)` (`N ≥ 2`), `e^{-12β}`-Free
Polynomial `Ω(β^{-3})` Conditional-Gibbs, One- and Multi-Rung Folded-Transfer, and Susceptibility
Coercivity for the Full 3D Zero-Momentum (`p = 0`) `O_h`-Clover Slice Observable**:
Eliminates `1 / (L_1 L_2 L_3)` spatial-volume dilution on extensive zero-momentum sums by pairing
the second-variation Dyson–Schwinger inequality `linkGibbsUpdate_fluct_indexedPlaquette_ge_inv_beta_cube`
with an explicit pairwise plaquette-disjoint 3D boundary-collar sublattice `es_sub` of size
`(L_1 / 2) * L_2 * (L_3 / 2) ≥ (L_1 L_2 L_3) / 9` via `pastLinkGibbsFluctSum_eq_sum_of_plaquetteDisjoint`.
For every `N ≥ 2`, there exists `β₀ > 0` (independent of `L`) such that across all `β ≥ β₀`, all
even-time 4D tori (`L_0 = 2M`, `L_1, L_2, L_3 ≥ 3`), and all `0 ≤ k`, `1 ≤ ℓ`, `k + ℓ ≤ M`
(including one rung `ℓ = 1` and the merged zero-slice `k = 0`):
1. `((N² - 1) * c_zm²) / (5184 * (1728 β³ + 72 (N² - 1) β²)) ≤ pastLinkGibbsFluctSum N L es_sub β H
    ≤ ⟨(H - blockFoldedTransfer M k β ℓ H)²⟩_β ≤ Var_β(H)` for
   `H = c_zm * sliceZeroMomentumOctahedralClover k + c₀` (in particular lower-bounding the 3D
   zero-momentum `A_1^{++}` spatial susceptibility `χ_{A_1^{++}}(N, L, β) = Var_β(O_zm(0))`
   uniformly across all 4D volumes);
2. Whenever `Var_β(sliceZeroMomentumOctahedralClover 0) ≤ χ_max` (`χ_max > 0`), the variance-
   normalized one- and multi-rung contraction satisfies
   `((N² - 1) / (5184 * χ_max * (1728 β³ + 72 (N² - 1) β²))) * Var_β(H) ≤ pastLinkGibbsFluctSum N L es_sub β H
    ≤ ⟨(H - blockFoldedTransfer M k β ℓ H)²⟩_β`. -/
theorem weakCoupling_extensive_zeroMomentum_octahedralClover_inv_beta_cube
    {N : ℕ} (hN : 2 ≤ N) :
    ∃ β₀ : ℝ, 0 < β₀ ∧
      ∀ (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)] {M k ℓ : ℕ},
        L 0 = 2 * M → 1 ≤ ℓ → k + ℓ ≤ M → (∀ i : Fin 3, 3 ≤ L i.succ) →
          ∀ {β : ℝ}, β₀ ≤ β →
            ∀ (c_zm c₀ : ℝ),
              let τ : ZMod (L 0) := ((k : ℕ) : ZMod (L 0))
              let H : GaugeConfig N L → ℝ :=
                fun U => c_zm * sliceZeroMomentumOctahedralClover τ U + c₀
              ∃ es_sub : List (Link4D L),
                (∀ e ∈ es_sub, IsFoldedBoundarySpatialLink M k e) ∧
                L 1 * L 2 * L 3 ≤ 9 * es_sub.length ∧
                (((N : ℝ) ^ 2 - 1) * c_zm ^ 2) /
                    (5184 * (1728 * β ^ 3 + 72 * ((N : ℝ) ^ 2 - 1) * β ^ 2)) ≤
                  pastLinkGibbsFluctSum N L es_sub β H ∧
                pastLinkGibbsFluctSum N L es_sub β H ≤
                  wilsonExpectation N L β
                    (fun U => (H U - blockFoldedTransfer M k β ℓ H U) ^ 2) ∧
                wilsonExpectation N L β
                    (fun U => (H U - blockFoldedTransfer M k β ℓ H U) ^ 2) ≤
                  wilsonVariance N L β H ∧
                (∀ {χ_max : ℝ}, 0 < χ_max →
                  wilsonVariance N L β (sliceZeroMomentumOctahedralClover (0 : ZMod (L 0))) ≤ χ_max →
                    (((N : ℝ) ^ 2 - 1) /
                        (5184 * χ_max * (1728 * β ^ 3 + 72 * ((N : ℝ) ^ 2 - 1) * β ^ 2))) *
                      wilsonVariance N L β H ≤
                        pastLinkGibbsFluctSum N L es_sub β H ∧
                    wilsonVariance N L β (blockFoldedTransfer M k β ℓ H) ≤
                      (1 - ((N : ℝ) ^ 2 - 1) /
                        (5184 * χ_max * (1728 * β ^ 3 + 72 * ((N : ℝ) ^ 2 - 1) * β ^ 2))) *
                        wilsonVariance N L β H) := by
  have hN1 : 1 ≤ N := by omega
  have hNr_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hNr : (N : ℝ) ≠ 0 := ne_of_gt hNr_pos
  have hN2_sub_pos : (0 : ℝ) < (N : ℝ) ^ 2 - 1 := by
    have h2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    nlinarith
  rcases exists_beta_individualPlaquette_ge_half (N := N) hN1 with ⟨β₀, hβ₀_pos, hhalf⟩
  refine ⟨β₀, hβ₀_pos, ?_⟩
  intro L _ M k ℓ heven hℓ hkℓ hLs β hβ c_zm c₀ τ H
  have hkM : k < M := by omega
  have hL0 : 2 ≤ L 0 := by omega
  have hL : ∀ μ : Fin 4, 2 ≤ L μ :=
    fun μ => Fin.cases hL0 (fun i => le_trans (by decide : 2 ≤ 3) (hLs i)) μ
  have hβ_pos : 0 < β := lt_of_lt_of_le hβ₀_pos hβ
  have hτ_val : τ.val = k := ZMod.val_natCast_of_lt (by omega)
  let eqSub : SubGrid3D L ≃ Fin (Fintype.card (SubGrid3D L)) := Fintype.equivFin (SubGrid3D L)
  let r : ℕ := Fintype.card (SubGrid3D L)
  let links : Fin r → Link4D L := fun a => subGridAnchorLink τ (eqSub.symm a)
  let es_sub : List (Link4D L) := List.ofFn links
  have hes_len : es_sub.length = r := List.length_ofFn
  have hL1_ge : 3 ≤ L 1 := hLs 0
  have hL2_ge : 3 ≤ L 2 := hLs 1
  have hL3_ge : 3 ≤ L 3 := hLs 2
  have hcard_r : r = (L 1 / 2) * (L 2 * (L 3 / 2)) := by
    dsimp only [r, SubGrid3D]
    simp [Fintype.card_prod]
  have hvol_le : L 1 * L 2 * L 3 ≤ 9 * es_sub.length := by
    rw [hes_len, hcard_r]
    have h1 : L 1 ≤ 3 * (L 1 / 2) := by omega
    have h3 : L 3 ≤ 3 * (L 3 / 2) := by omega
    calc
      L 1 * L 2 * L 3 ≤ (3 * (L 1 / 2)) * L 2 * (3 * (L 3 / 2)) :=
        Nat.mul_le_mul (Nat.mul_le_mul_right (L 2) h1) h3
      _ = 9 * ((L 1 / 2) * (L 2 * (L 3 / 2))) := by ring
  have hes_bd : ∀ e ∈ es_sub, IsFoldedBoundarySpatialLink M k e := by
    intro e he
    rcases List.mem_ofFn.mp he with ⟨a, rfl⟩
    rcases subGridAnchorLink_apply τ (eqSub.symm a) with ⟨hd, h0, _, _, _⟩
    refine ⟨by rw [hd]; decide, Or.inl ?_⟩
    rw [h0, hτ_val]
  let den_β : ℝ := 1728 * β ^ 3 + 72 * ((N : ℝ) ^ 2 - 1) * β ^ 2
  have hden_pos : 0 < den_β := by dsimp only [den_β]; positivity
  have hfluct_ge :
      (((N : ℝ) ^ 2 - 1) * c_zm ^ 2) / (5184 * den_β) ≤
        pastLinkGibbsFluctSum N L es_sub β H :=
    subGrid_fluct_zeroMomentum_ge_p20 hN hhalf hL0 hLs hβ_pos hβ τ c_zm c₀
  -- Continuity and `IsPastFoldedLink M k` support of `H`
  have hO_cont : ∀ σ : ZMod (L 0), Continuous (sliceZeroMomentumOctahedralClover (N := N) σ) := by
    intro σ
    unfold sliceZeroMomentumOctahedralClover
    refine continuous_const.mul (continuous_finsetSum _ fun y _ => ?_)
    exact (continuous_zeroSliceOctahedralScalarPlaquette _).comp (continuous_timeShiftConfig σ)
  have hH_cont : Continuous H := (continuous_const.mul (hO_cont τ)).add continuous_const
  have hH_past : ∀ U₁ U₂ : GaugeConfig N L,
      (∀ e : Link4D L, IsPastFoldedLink M k e → U₁ e = U₂ e) → H U₁ = H U₂ := by
    intro U₁ U₂ heq
    dsimp only [H]
    refine congrArg (fun t => c_zm * t + c₀) ?_
    unfold sliceZeroMomentumOctahedralClover
    refine congrArg ((1 / Real.sqrt ((L 1 * L 2 * L 3 : ℕ) : ℝ)) * ·)
      (Finset.sum_congr rfl fun y _ => ?_)
    unfold sliceOctahedralScalarPlaquette
    refine isZeroSliceSpatialObservable_zeroSliceOctahedralScalarPlaquette _ _ _ ?_
    intro ⟨z, μ⟩ hμ hz0
    dsimp only at hμ hz0
    rw [timeShiftConfig_apply, timeShiftConfig_apply]
    refine heq (timeShiftSite τ z, μ) (IsFoldedBoundarySpatialLink.isPastFoldedLink ⟨hμ, Or.inl ?_⟩)
    dsimp only; simp [timeShiftSite, hz0, hτ_val]
  set m : ℕ := k + ℓ - 1
  have hm_lt : m < M := by omega
  have hH_suppm : ∀ U₁ U₂ : GaugeConfig N L,
      (∀ e : Link4D L, IsPastFoldedLink M m e → U₁ e = U₂ e) → H U₁ = H U₂ :=
    fun _ _ heq => hH_past _ _ fun e he => heq e (IsPastFoldedLink.mono (by omega : k ≤ m) he)
  have hes_m : ∀ e ∈ es_sub, IsPastFoldedLink M m e :=
    fun e he => IsPastFoldedLink.mono (by omega : k ≤ m) (hes_bd e he).isPastFoldedLink
  have hdecomp := wilsonExpectation_foldedCondVariance_eq_pastLinkGibbsFluctSum
    heven hm_lt es_sub hes_m β hH_cont hH_suppm
  rw [wilsonExpectation_foldedCondVariance_eq heven hm_lt β hH_cont hH_suppm,
    ← blockFoldedTransfer_eq_foldedTransfer_last heven hℓ hkℓ β hH_cont hH_past] at hdecomp
  have hres_nn : 0 ≤ wilsonExpectation N L β
      (fun U => (pastLinkGibbsSweep es_sub β H U - blockFoldedTransfer M k β ℓ H U) ^ 2) := by
    unfold wilsonExpectation
    exact div_nonneg
      (integral_nonneg fun U =>
        mul_nonneg (sq_nonneg _) (le_of_lt (boltzmannWeight_pos β U)))
      (le_of_lt (partitionFunction_pos N L β))
  have hfluct_le_block :
      pastLinkGibbsFluctSum N L es_sub β H ≤
        wilsonExpectation N L β (fun U => (H U - blockFoldedTransfer M k β ℓ H U) ^ 2) := by
    rw [hdecomp]; exact le_add_of_nonneg_right hres_nn
  have hpyth : wilsonExpectation N L β (fun U => (H U - blockFoldedTransfer M k β ℓ H U) ^ 2) +
      wilsonVariance N L β (blockFoldedTransfer M k β ℓ H) =
      wilsonVariance N L β H := by
    rw [blockFoldedTransfer_eq_foldedTransfer_last heven hℓ hkℓ β hH_cont hH_past]
    exact wilsonVariance_foldedTransfer_pythagoras heven hm_lt β hH_cont hH_suppm
  have hvar_T_nn : 0 ≤ wilsonVariance N L β (blockFoldedTransfer M k β ℓ H) := by
    unfold wilsonVariance wilsonExpectation
    exact div_nonneg
      (integral_nonneg fun U =>
        mul_nonneg (sq_nonneg _) (le_of_lt (boltzmannWeight_pos β U)))
      (le_of_lt (partitionFunction_pos N L β))
  have hblock_le_var :
      wilsonExpectation N L β (fun U => (H U - blockFoldedTransfer M k β ℓ H U) ^ 2) ≤
        wilsonVariance N L β H := by linarith
  -- Time-shift invariance of `wilsonVariance` for `sliceZeroMomentumOctahedralClover`
  have hO_shift : sliceZeroMomentumOctahedralClover (N := N) τ =
      fun U => sliceZeroMomentumOctahedralClover (0 : ZMod (L 0)) (timeShiftConfig τ U) := by
    funext U
    unfold sliceZeroMomentumOctahedralClover sliceOctahedralScalarPlaquette
    simp only [timeShiftConfig_zero]
  refine ⟨es_sub, hes_bd, hvol_le, hfluct_ge, hfluct_le_block, hblock_le_var, ?_⟩
  intro χ_max hχ_pos hχ_bd
  have hvar_Oτ : wilsonVariance N L β (sliceZeroMomentumOctahedralClover τ) =
      wilsonVariance N L β (sliceZeroMomentumOctahedralClover (0 : ZMod (L 0))) := by
    rw [hO_shift]
    exact wilsonVariance_timeShiftConfig β τ (sliceZeroMomentumOctahedralClover (0 : ZMod (L 0)))
  have hvar_H_eq : wilsonVariance N L β H =
      c_zm ^ 2 * wilsonVariance N L β (sliceZeroMomentumOctahedralClover τ) := by
    have hmeanH : wilsonExpectation N L β H =
        c_zm * wilsonExpectation N L β (sliceZeroMomentumOctahedralClover τ) + c₀ := by
      have hfn : H = fun U => c_zm * sliceZeroMomentumOctahedralClover τ U + c₀ := rfl
      rw [hfn, wilsonExpectation_add β
          (f := fun U => c_zm * sliceZeroMomentumOctahedralClover τ U) (g := fun _ => c₀)
          (continuous_const.mul (hO_cont τ)) continuous_const,
        wilsonExpectation_const_mul, wilsonExpectation_const]
    unfold wilsonVariance
    rw [hmeanH, ← wilsonExpectation_const_mul (c := c_zm ^ 2)]
    refine congrArg (wilsonExpectation N L β) (funext fun U => ?_)
    dsimp only [H]; ring
  have hvar_H_le : wilsonVariance N L β H ≤ χ_max * c_zm ^ 2 := by
    rw [hvar_H_eq, hvar_Oτ, mul_comm]
    exact mul_le_mul_of_nonneg_right hχ_bd (sq_nonneg c_zm)
  have hratio_var :
      (((N : ℝ) ^ 2 - 1) / (5184 * χ_max * den_β)) * wilsonVariance N L β H ≤
        pastLinkGibbsFluctSum N L es_sub β H := by
    calc
      (((N : ℝ) ^ 2 - 1) / (5184 * χ_max * den_β)) * wilsonVariance N L β H
          ≤ (((N : ℝ) ^ 2 - 1) / (5184 * χ_max * den_β)) * (χ_max * c_zm ^ 2) :=
            mul_le_mul_of_nonneg_left hvar_H_le (by positivity)
      _ = (((N : ℝ) ^ 2 - 1) * c_zm ^ 2) / (5184 * den_β) := by
            field_simp [ne_of_gt hχ_pos, ne_of_gt hden_pos]
      _ ≤ pastLinkGibbsFluctSum N L es_sub β H := hfluct_ge
  refine ⟨hratio_var, ?_⟩
  have h1 := hratio_var.trans hfluct_le_block
  linarith

/-! ## Section 5: Sharp `Ω(β⁻²)` Fourth-Moment Dyson–Schwinger Coercivity, Zero-Momentum
Susceptibility Spatial-Sum Identity, and Time-Evolved Per-Rung Variance-Loss Tracking -/

/-- **Exact Non-Perturbative Fourth-Moment Dyson–Schwinger Identity**:
At every inverse coupling `β ∈ ℝ`, link `e₀ : Link4D L`, and traceless Hermitian generator
`B ∈ 𝔰𝔲(N)`, applying first-variation Haar integration by parts to
`(actionFirstVar β e₀ B)³ · exp(-S_W(β, U))` yields:
`⟨(actionFirstVar β e₀ B)⁴⟩_{N, L, β} = 3 · ⟨(actionFirstVar β e₀ B)² · actionSecondVar β e₀ B⟩_{N, L, β}`. -/
theorem wilsonExpectation_pow_four_firstVar_eq_three_mul
    {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (hL : ∀ μ, 2 ≤ L μ) (β : ℝ) (e₀ : Link4D L)
    {B : Matrix (Fin N) (Fin N) ℂ} (hBH : B.IsHermitian) (hBtr : B.trace = 0) :
    wilsonExpectation N L β (fun U => (actionFirstVar β e₀ B U) ^ 4) =
      3 * wilsonExpectation N L β
        (fun U => (actionFirstVar β e₀ B U) ^ 2 * actionSecondVar β e₀ B U) := by
  let S : ℝ → GaugeConfig N L → ℝ := dsActionCurve_p20 β e₀ B hBH hBtr
  let S1 : ℝ → GaugeConfig N L → ℝ := dsActionCurve1_p20 β e₀ B
  let S2 : ℝ → GaugeConfig N L → ℝ := dsActionCurve2_p20 β e₀ B
  let G : ℝ → GaugeConfig N L → ℝ := fun t U => (S1 t U) ^ 3 * Real.exp (-S t U)
  let G' : ℝ → GaugeConfig N L → ℝ := fun t U =>
    (3 * (S1 t U) ^ 2 * S2 t U - (S1 t U) ^ 4) * Real.exp (-S t U)
  have hexp_cont : ∀ t : ℝ, Continuous (fun U : GaugeConfig N L => Real.exp (-S t U)) :=
    fun t => (continuous_boltzmannWeight β).comp (continuous_const.mul continuous_id)
  have hs1_cont : ∀ t : ℝ, Continuous (S1 t) := by
    intro t; unfold S1 dsActionCurve1_p20
    refine continuous_const.mul (continuous_finsetSum _ fun p _ => ?_)
    have hc : Continuous (fun U : GaugeConfig N L =>
        B * TruthMines.Core.unitaryExpCurve (rootedIncidentHolonomy U e₀ p).1 B t) :=
      continuous_const.matrix_mul
        ((continuous_rootedIncidentHolonomy e₀ p).matrix_mul continuous_const)
    unfold Matrix.trace Matrix.diag
    refine Complex.continuous_im.comp (continuous_finsetSum _ fun a _ => ?_)
    have he : Continuous (fun M : Matrix (Fin N) (Fin N) ℂ => M a a) := by
      change Continuous (fun M : Fin N → Fin N → ℂ => M a a)
      exact (continuous_apply a).comp (continuous_apply a)
    exact he.comp hc
  have hs2_cont0 : Continuous (S2 0) := by
    unfold S2 dsActionCurve2_p20
    refine continuous_const.mul (continuous_finsetSum _ fun p _ => ?_)
    have hc : Continuous (fun U : GaugeConfig N L =>
        B ^ 2 * TruthMines.Core.unitaryExpCurve (rootedIncidentHolonomy U e₀ p).1 B 0) :=
      continuous_const.matrix_mul
        ((continuous_rootedIncidentHolonomy e₀ p).matrix_mul continuous_const)
    unfold Matrix.trace Matrix.diag
    refine Complex.continuous_re.comp (continuous_finsetSum _ fun a _ => ?_)
    have he : Continuous (fun M : Matrix (Fin N) (Fin N) ℂ => M a a) := by
      change Continuous (fun M : Fin N → Fin N → ℂ => M a a)
      exact (continuous_apply a).comp (continuous_apply a)
    exact he.comp hc
  have hG_cont : ∀ t : ℝ, Continuous (G t) := fun t => ((hs1_cont t).pow 3).mul (hexp_cont t)
  have hG'_cont0 : Continuous (G' 0) :=
    (((continuous_const.mul ((hs1_cont 0).pow 2)).mul hs2_cont0).sub
      ((hs1_cont 0).pow 4)).mul (hexp_cont 0)
  have hexp_bdd : ∃ B0 : ℝ, 0 ≤ B0 ∧ ∀ (t : ℝ) (U : GaugeConfig N L),
      |Real.exp (-S t U)| ≤ B0 := by
    refine ⟨Real.exp (|β| * (2 * (Fintype.card (Plaquette4D L) : ℝ))),
      le_of_lt (Real.exp_pos _), fun t U => ?_⟩
    rw [abs_of_pos (Real.exp_pos _)]
    apply Real.exp_le_exp.mpr
    let Ut := singleLinkMultiplier e₀ (sunExp B hBH hBtr t) * U
    calc
      -S t U ≤ |S t U| := neg_le_abs _
      _ = |β| * |∑ p : Plaquette4D L,
            (1 - ((plaquetteHolonomy Ut p).1.trace.re) / (N : ℝ))| := by
            unfold S dsActionCurve_p20 wilsonAction; exact abs_mul _ _
      _ ≤ |β| * (2 * (Fintype.card (Plaquette4D L) : ℝ)) := by
            refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg β)
            calc
              |∑ p : Plaquette4D L, (1 - ((plaquetteHolonomy Ut p).1.trace.re) / (N : ℝ))|
                  ≤ ∑ p : Plaquette4D L,
                      |1 - ((plaquetteHolonomy Ut p).1.trace.re) / (N : ℝ)| :=
                    Finset.abs_sum_le_sum_abs _ _
              _ ≤ ∑ _p : Plaquette4D L, (2 : ℝ) := by
                    refine Finset.sum_le_sum fun p _ => ?_
                    by_cases hN0 : N = 0
                    · subst hN0; norm_num
                    · have hNr : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN0)
                      have habs : |((plaquetteHolonomy Ut p).1.trace.re) / (N : ℝ)| ≤ 1 := by
                        rw [abs_div, abs_of_pos hNr, div_le_one hNr]
                        exact abs_re_trace_le_dim_of_mem_unitaryGroup
                          ((Matrix.mem_specialUnitaryGroup_iff.mp (plaquetteHolonomy Ut p).2).1)
                      have htri := abs_sub (1 : ℝ) (((plaquetteHolonomy Ut p).1.trace.re) / (N : ℝ))
                      norm_num at htri; linarith
              _ = 2 * (Fintype.card (Plaquette4D L) : ℝ) := by simp [mul_comm (2 : ℝ)]
  have hs1_bdd : ∃ C1 : ℝ, 0 ≤ C1 ∧ ∀ (t : ℝ) (U : GaugeConfig N L), |S1 t U| ≤ C1 := by
    let CB : ℝ := ∑ i : Fin N, ∑ j : Fin N, ‖B i j‖
    have hCB : 0 ≤ CB := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _
    refine ⟨(|β| / (N : ℝ)) * (6 * CB), by positivity, fun t U => ?_⟩
    unfold S1 dsActionCurve1_p20
    rw [abs_mul, abs_div, show |(N : ℝ)| = (N : ℝ) from abs_of_nonneg (Nat.cast_nonneg N)]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    calc
      |∑ p ∈ incidentPlaquettes e₀,
          ((B * TruthMines.Core.unitaryExpCurve (rootedIncidentHolonomy U e₀ p).1 B t).trace).im|
          ≤ ∑ p ∈ incidentPlaquettes e₀,
              |((B * TruthMines.Core.unitaryExpCurve (rootedIncidentHolonomy U e₀ p).1 B t).trace).im| :=
            Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _p ∈ incidentPlaquettes e₀, CB := by
            refine Finset.sum_le_sum fun p _ => ?_
            have hW := TruthMines.Core.unitaryExpCurve_mem_unitaryGroup
              ((Matrix.mem_specialUnitaryGroup_iff.mp (rootedIncidentHolonomy U e₀ p).2).1) hBH t
            refine (Complex.abs_im_le_norm _).trans ((norm_matrix_trace_mul_le_p20 _ _).trans ?_)
            dsimp only [CB]
            exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
              mul_le_of_le_one_right (norm_nonneg _) (entry_norm_le_one_of_mem_unitaryGroup hW j i)
      _ ≤ 6 * CB := by
            rw [Finset.sum_const, nsmul_eq_mul]
            exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_incidentPlaquettes_le_six e₀) hCB
  have hs2_bdd : ∃ C2 : ℝ, 0 ≤ C2 ∧ ∀ (t : ℝ) (U : GaugeConfig N L), |S2 t U| ≤ C2 := by
    let CB2 : ℝ := ∑ i : Fin N, ∑ j : Fin N, ‖(B ^ 2) i j‖
    have hCB2 : 0 ≤ CB2 := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _
    refine ⟨(|β| / (N : ℝ)) * (6 * CB2), by positivity, fun t U => ?_⟩
    unfold S2 dsActionCurve2_p20
    rw [abs_mul, abs_div, show |(N : ℝ)| = (N : ℝ) from abs_of_nonneg (Nat.cast_nonneg N)]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    calc
      |∑ p ∈ incidentPlaquettes e₀,
          (((B ^ 2) * TruthMines.Core.unitaryExpCurve (rootedIncidentHolonomy U e₀ p).1 B t).trace).re|
          ≤ ∑ p ∈ incidentPlaquettes e₀,
              |(((B ^ 2) * TruthMines.Core.unitaryExpCurve (rootedIncidentHolonomy U e₀ p).1 B t).trace).re| :=
            Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _p ∈ incidentPlaquettes e₀, CB2 := by
            refine Finset.sum_le_sum fun p _ => ?_
            have hW := TruthMines.Core.unitaryExpCurve_mem_unitaryGroup
              ((Matrix.mem_specialUnitaryGroup_iff.mp (rootedIncidentHolonomy U e₀ p).2).1) hBH t
            refine (Complex.abs_re_le_norm _).trans ((norm_matrix_trace_mul_le_p20 _ _).trans ?_)
            dsimp only [CB2]
            exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
              mul_le_of_le_one_right (norm_nonneg _) (entry_norm_le_one_of_mem_unitaryGroup hW j i)
      _ ≤ 6 * CB2 := by
            rw [Finset.sum_const, nsmul_eq_mul]
            exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_incidentPlaquettes_le_six e₀) hCB2
  rcases hexp_bdd with ⟨B0, hB0_nn, hB0⟩
  rcases hs1_bdd with ⟨C1, hC1_nn, hC1⟩
  rcases hs2_bdd with ⟨C2, hC2_nn, hC2⟩
  have hG'_bdd : ∃ C : ℝ, ∀ (t : ℝ) (U : GaugeConfig N L), |G' t U| ≤ C := by
    refine ⟨(3 * C1 ^ 2 * C2 + C1 ^ 4) * B0, fun t U => ?_⟩
    dsimp only [G']
    rw [abs_mul]
    refine mul_le_mul ?_ (hB0 t U) (abs_nonneg _) (by positivity)
    calc
      |3 * (S1 t U) ^ 2 * S2 t U - (S1 t U) ^ 4|
          ≤ |3 * (S1 t U) ^ 2 * S2 t U| + |(S1 t U) ^ 4| := abs_sub _ _
      _ = 3 * |S1 t U| ^ 2 * |S2 t U| + |S1 t U| ^ 4 := by
            rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3), abs_pow, abs_pow]
      _ ≤ 3 * C1 ^ 2 * C2 + C1 ^ 4 := by
            refine add_le_add ?_ (pow_le_pow_left₀ (abs_nonneg _) (hC1 t U) 4)
            have hsq := pow_le_pow_left₀ (abs_nonneg _) (hC1 t U) 2
            exact mul_le_mul (mul_le_mul_of_nonneg_left hsq (by norm_num))
              (hC2 t U) (abs_nonneg _) (by positivity)
  have hG_deriv : ∀ (U : GaugeConfig N L) (t : ℝ),
      HasDerivAt (fun r => G r U) (G' t U) t := by
    intro U t
    have hds := hasDerivAt_dsAction_and_dsObs_p20 hL β e₀
      (ι := Empty) Empty.elim Empty.elim 0 B hBH hBtr
    have hS : HasDerivAt (fun r => S r U) (S1 t U) t := hds.1 U t
    have hS1 : HasDerivAt (fun r => S1 r U) (S2 t U) t := hds.2.1 U t
    have hpow : HasDerivAt (fun r => (S1 r U) ^ 3) (3 * (S1 t U) ^ 2 * S2 t U) t := by
      have hd := hS1.pow 3
      exact hd.congr_deriv (by ring)
    have hexp : HasDerivAt (fun r => Real.exp (-S r U)) (-(S1 t U) * Real.exp (-S t U)) t := by
      have hd := (Real.hasDerivAt_exp (-S t U)).comp t hS.fun_neg
      exact hd.congr_deriv (by ring)
    exact (hpow.mul hexp).congr_deriv (by dsimp only [G']; ring)
  have hI_const : ∀ t : ℝ,
      ∫ U : GaugeConfig N L, G t U ∂(configHaar N L) =
        ∫ U : GaugeConfig N L, (actionFirstVar β e₀ B U) ^ 3 * boltzmannWeight β U ∂(configHaar N L) := by
    intro t
    let Φ : GaugeConfig N L → ℝ := fun W => (actionFirstVar β e₀ B W) ^ 3 * boltzmannWeight β W
    have hfn : (fun U : GaugeConfig N L => G t U) =
        fun U => Φ (singleLinkMultiplier e₀ (sunExp B hBH hBtr t) * U) := by
      funext U
      have hs1_eq : S1 t U =
          actionFirstVar β e₀ B (singleLinkMultiplier e₀ (sunExp B hBH hBtr t) * U) := by
        unfold S1 dsActionCurve1_p20 actionFirstVar
        refine congrArg ((β / (N : ℝ)) * ·) (Finset.sum_congr rfl fun p hp => ?_)
        have hmem : e₀ ∈ boundaryFinset p := (Finset.mem_filter.mp hp).2
        refine congrArg Complex.im ?_
        rw [rootedIncidentHolonomy_singleLinkMultiplier_mem hL U e₀ (sunExp B hBH hBtr t) hmem]
        set W := (rootedIncidentHolonomy U e₀ p).1
        change (B * (W * TruthMines.Core.unitaryExp B t)).trace =
          (B * (TruthMines.Core.unitaryExp B t * W)).trace
        calc
          (B * (W * TruthMines.Core.unitaryExp B t)).trace
              = ((B * W) * TruthMines.Core.unitaryExp B t).trace := by rw [Matrix.mul_assoc]
          _ = (TruthMines.Core.unitaryExp B t * (B * W)).trace := Matrix.trace_mul_comm _ _
          _ = ((TruthMines.Core.unitaryExp B t * B) * W).trace := by rw [Matrix.mul_assoc]
          _ = ((B * TruthMines.Core.unitaryExp B t) * W).trace := by
                rw [unitaryExp_comm_self_p20 B t]
          _ = (B * (TruthMines.Core.unitaryExp B t * W)).trace := by rw [Matrix.mul_assoc]
      dsimp only [G, Φ]
      rw [hs1_eq]
      rfl
    rw [hfn]
    exact integral_mul_left_eq_self (μ := configHaar N L) Φ
      (singleLinkMultiplier e₀ (sunExp B hBH hBtr t))
  have hd_val := hasDerivAt_integral_compact_prob_p20 G G' 0 hG_cont hG'_cont0 hG'_bdd hG_deriv
  have hd_zero : HasDerivAt
      (fun t => ∫ U : GaugeConfig N L, G t U ∂(configHaar N L)) 0 0 := by
    simp_rw [hI_const]
    exact hasDerivAt_const 0 _
  have hzero : ∫ U : GaugeConfig N L, G' 0 U ∂(configHaar N L) = 0 := hd_val.unique hd_zero
  have hUt0 : ∀ U : GaugeConfig N L,
      singleLinkMultiplier e₀ (sunExp B hBH hBtr 0) * U = U := by
    intro U
    have hsun0 : sunExp B hBH hBtr 0 = 1 := Subtype.ext (TruthMines.Core.unitaryExp_zero B)
    have h1 : singleLinkMultiplier e₀ (sunExp B hBH hBtr 0) = 1 := by
      rw [hsun0]; funext e; unfold singleLinkMultiplier; split_ifs <;> rfl
    rw [h1, one_mul]
  have hG'0 : ∀ U : GaugeConfig N L,
      G' 0 U = (3 * ((actionFirstVar β e₀ B U) ^ 2 * actionSecondVar β e₀ B U) -
          (actionFirstVar β e₀ B U) ^ 4) * boltzmannWeight β U := by
    intro U
    dsimp only [G', S, S1, S2]
    unfold dsActionCurve_p20 dsActionCurve1_p20 dsActionCurve2_p20
      actionFirstVar actionSecondVar boltzmannWeight
    rw [hUt0 U]
    simp_rw [TruthMines.Core.unitaryExpCurve_zero]
    ring
  simp_rw [hG'0] at hzero
  have hc_a : Continuous (fun U : GaugeConfig N L =>
      3 * ((actionFirstVar β e₀ B U) ^ 2 * actionSecondVar β e₀ B U) * boltzmannWeight β U) := by
    have h1 : ∀ U, actionFirstVar β e₀ B U = S1 0 U := fun U => by
      unfold S1 dsActionCurve1_p20 actionFirstVar
      simp_rw [TruthMines.Core.unitaryExpCurve_zero]
    have h2 : ∀ U, actionSecondVar β e₀ B U = S2 0 U := fun U => by
      unfold S2 dsActionCurve2_p20 actionSecondVar
      simp_rw [TruthMines.Core.unitaryExpCurve_zero]
    simp_rw [h1, h2]
    exact ((continuous_const.mul (((hs1_cont 0).pow 2).mul hs2_cont0)).mul
      (continuous_boltzmannWeight β))
  have hc_b : Continuous (fun U : GaugeConfig N L =>
      (actionFirstVar β e₀ B U) ^ 4 * boltzmannWeight β U) := by
    have h1 : ∀ U, actionFirstVar β e₀ B U = S1 0 U := fun U => by
      unfold S1 dsActionCurve1_p20 actionFirstVar
      simp_rw [TruthMines.Core.unitaryExpCurve_zero]
    simp_rw [h1]
    exact ((hs1_cont 0).pow 4).mul (continuous_boltzmannWeight β)
  have hsub_eq : (fun U : GaugeConfig N L =>
      (3 * ((actionFirstVar β e₀ B U) ^ 2 * actionSecondVar β e₀ B U) -
          (actionFirstVar β e₀ B U) ^ 4) * boltzmannWeight β U) =
      fun U =>
        3 * ((actionFirstVar β e₀ B U) ^ 2 * actionSecondVar β e₀ B U) * boltzmannWeight β U -
          (actionFirstVar β e₀ B U) ^ 4 * boltzmannWeight β U := by
    funext U; ring
  rw [hsub_eq, integral_sub
      (hc_a.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      (hc_b.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))] at hzero
  have heq_int : ∫ U : GaugeConfig N L,
      (actionFirstVar β e₀ B U) ^ 4 * boltzmannWeight β U ∂(configHaar N L) =
      3 * ∫ U : GaugeConfig N L,
        ((actionFirstVar β e₀ B U) ^ 2 * actionSecondVar β e₀ B U) * boltzmannWeight β U
          ∂(configHaar N L) := by
    have hmul3 : ∫ U : GaugeConfig N L,
        3 * ((actionFirstVar β e₀ B U) ^ 2 * actionSecondVar β e₀ B U) * boltzmannWeight β U
          ∂(configHaar N L) =
        3 * ∫ U : GaugeConfig N L,
          ((actionFirstVar β e₀ B U) ^ 2 * actionSecondVar β e₀ B U) * boltzmannWeight β U
            ∂(configHaar N L) := by
      rw [← integral_const_mul]
      refine integral_congr_ae (Filter.Eventually.of_forall fun U => by ring)
    linarith
  unfold wilsonExpectation
  rw [heq_int, mul_div_assoc]

private theorem trace_re_suGenerator_sq_le_one {N : ℕ} (hN : 1 ≤ N) (α : Fin N × Fin N) :
    (((suGenerator N α) ^ 2).trace).re ≤ 1 := by
  set E := TruthMines.Core.hermitianBasis N α
  have hE_herm : E.IsHermitian := TruthMines.Core.hermitianBasis_isHermitian N α
  have hE2_tr : (E ^ 2).trace = 1 := by
    have hhs := TruthMines.Core.hsInner_hermitianBasis N α α
    unfold TruthMines.Core.hsInner at hhs
    rw [hE_herm.eq, ← sq] at hhs
    simpa [E] using hhs
  have hB2_eq : (suGenerator N α) ^ 2 =
      E ^ 2 - ((2 * E.trace / (N : ℂ))) • E + ((E.trace ^ 2 / ((N : ℂ) ^ 2))) • (1 : Matrix (Fin N) (Fin N) ℂ) := by
    have hdef : suGenerator N α = E - (E.trace / (N : ℂ)) • (1 : Matrix (Fin N) (Fin N) ℂ) := rfl
    rw [hdef, sq, sub_mul, mul_sub, mul_sub, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
      Matrix.one_mul, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul]
    ext i j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, sq]
    ring
  rw [hB2_eq, Matrix.trace_add, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_smul,
    hE2_tr, Matrix.trace_one, Fintype.card_fin, smul_eq_mul, smul_eq_mul]
  have hNc : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have htrE : E.trace = if α.1 = α.2 then 1 else 0 := trace_hermitianBasis N α
  rw [htrE]
  split_ifs
  · have hsimp : (1 : ℂ) - 2 * 1 / (N : ℂ) * 1 + 1 ^ 2 / (N : ℂ) ^ 2 * (N : ℂ) =
        1 - 1 / (N : ℂ) := by field_simp [hNc]; ring
    rw [hsimp]
    simp only [Complex.sub_re, Complex.one_re]
    have hre : (1 / (N : ℂ)).re = 1 / (N : ℝ) := by
      rw [one_div, one_div, ← Complex.ofReal_natCast, ← Complex.ofReal_inv, Complex.ofReal_re]
    rw [hre]
    have hpos : (0 : ℝ) ≤ 1 / (N : ℝ) := by positivity
    linarith
  · simp

private theorem abs_re_trace_suGenerator_sq_mul_le_one {N : ℕ} (hN : 1 ≤ N)
    (α : Fin N × Fin N) {W : Matrix (Fin N) (Fin N) ℂ}
    (hW : W ∈ Matrix.unitaryGroup (Fin N) ℂ) :
    |(((suGenerator N α) ^ 2 * W).trace).re| ≤ 1 := by
  set B := suGenerator N α
  have hBH : B.IsHermitian := suGenerator_isHermitian N α
  let U : Matrix (Fin N) (Fin N) ℂ := (hBH.eigenvectorUnitary : Matrix (Fin N) (Fin N) ℂ)
  have hU_mem : U ∈ Matrix.unitaryGroup (Fin N) ℂ := hBH.eigenvectorUnitary.2
  have hUhU : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hU_mem
  let lam : Fin N → ℝ := hBH.eigenvalues
  have hB_spec : B = U * Matrix.diagonal (Complex.ofReal ∘ lam) * Uᴴ := by
    simpa [U, lam, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using hBH.spectral_theorem
  have hB2_spec : B ^ 2 = U * Matrix.diagonal (fun k => ((lam k ^ 2 : ℝ) : ℂ)) * Uᴴ := by
    rw [sq, hB_spec]
    calc
      U * Matrix.diagonal (Complex.ofReal ∘ lam) * Uᴴ *
          (U * Matrix.diagonal (Complex.ofReal ∘ lam) * Uᴴ)
          = U * Matrix.diagonal (Complex.ofReal ∘ lam) * (Uᴴ * U) *
              Matrix.diagonal (Complex.ofReal ∘ lam) * Uᴴ := by simp only [Matrix.mul_assoc]
      _ = U * (Matrix.diagonal (Complex.ofReal ∘ lam) *
              Matrix.diagonal (Complex.ofReal ∘ lam)) * Uᴴ := by
            rw [hUhU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = U * Matrix.diagonal (fun k => ((lam k ^ 2 : ℝ) : ℂ)) * Uᴴ := by
            rw [Matrix.diagonal_mul_diagonal]
            congr 2; ext k; simp [sq]
  let V : Matrix (Fin N) (Fin N) ℂ := Uᴴ * W * U
  have hV_mem : V ∈ Matrix.unitaryGroup (Fin N) ℂ := by
    have hUh_mem : Uᴴ ∈ Matrix.unitaryGroup (Fin N) ℂ :=
      Matrix.mem_unitaryGroup_iff.mpr
        (by rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_conjTranspose]; exact hUhU)
    exact Submonoid.mul_mem _ (Submonoid.mul_mem _ hUh_mem hW) hU_mem
  have htr_eq : (B ^ 2 * W).trace = ∑ k : Fin N, ((lam k ^ 2 : ℝ) : ℂ) * V k k := by
    rw [hB2_spec]
    calc
      (U * Matrix.diagonal (fun k => ((lam k ^ 2 : ℝ) : ℂ)) * Uᴴ * W).trace
          = (U * (Matrix.diagonal (fun k => ((lam k ^ 2 : ℝ) : ℂ)) * (Uᴴ * W))).trace := by
              simp only [Matrix.mul_assoc]
      _ = (Matrix.diagonal (fun k => ((lam k ^ 2 : ℝ) : ℂ)) * (Uᴴ * W) * U).trace :=
            Matrix.trace_mul_comm _ _
      _ = (Matrix.diagonal (fun k => ((lam k ^ 2 : ℝ) : ℂ)) * V).trace := by
            dsimp only [V]; simp only [Matrix.mul_assoc]
      _ = ∑ k : Fin N, ((lam k ^ 2 : ℝ) : ℂ) * V k k := by
            unfold Matrix.trace Matrix.diag
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [Matrix.diagonal_mul]
  have hsum_lam2 : (∑ k : Fin N, lam k ^ 2) = ((B ^ 2).trace).re := by
    have htrB2 : (B ^ 2).trace = ∑ k : Fin N, ((lam k ^ 2 : ℝ) : ℂ) := by
      rw [hB2_spec]
      calc
        (U * Matrix.diagonal (fun k => ((lam k ^ 2 : ℝ) : ℂ)) * Uᴴ).trace
            = (Uᴴ * (U * Matrix.diagonal (fun k => ((lam k ^ 2 : ℝ) : ℂ)))).trace :=
                Matrix.trace_mul_comm _ _
        _ = ((Uᴴ * U) * Matrix.diagonal (fun k => ((lam k ^ 2 : ℝ) : ℂ))).trace := by
              simp only [Matrix.mul_assoc]
        _ = (Matrix.diagonal (fun k => ((lam k ^ 2 : ℝ) : ℂ))).trace := by
              rw [hUhU, Matrix.one_mul]
        _ = ∑ k : Fin N, ((lam k ^ 2 : ℝ) : ℂ) := Matrix.trace_diagonal _
    rw [htrB2]
    change _ = Complex.reAddGroupHom (∑ k : Fin N, ((lam k ^ 2 : ℝ) : ℂ))
    rw [map_sum Complex.reAddGroupHom]
    refine Finset.sum_congr rfl fun k _ => ?_
    exact (Complex.ofReal_re (lam k ^ 2)).symm
  calc
    |((B ^ 2 * W).trace).re| ≤ ‖(B ^ 2 * W).trace‖ := Complex.abs_re_le_norm _
    _ = ‖∑ k : Fin N, ((lam k ^ 2 : ℝ) : ℂ) * V k k‖ := by rw [htr_eq]
    _ ≤ ∑ k : Fin N, ‖((lam k ^ 2 : ℝ) : ℂ) * V k k‖ := norm_sum_le _ _
    _ ≤ ∑ k : Fin N, lam k ^ 2 := by
          refine Finset.sum_le_sum fun k _ => ?_
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
          exact mul_le_of_le_one_right (sq_nonneg _)
            (entry_norm_le_one_of_mem_unitaryGroup hV_mem k k)
    _ = ((B ^ 2).trace).re := hsum_lam2
    _ ≤ 1 := trace_re_suGenerator_sq_le_one hN α

/-- **Sharp Pointwise Second-Variation Bound Along Individual `𝔰𝔲(N)` Generators**:
For every `N ≥ 1`, `β ≥ 0`, link `e₀`, and generator `α : Fin N × Fin N`,
`|actionSecondVar β e₀ (suGenerator N α) U| ≤ 6 * β / N` uniformly in `U` and `L`. -/
theorem abs_actionSecondVar_suGenerator_le
    {N : ℕ} (hN : 1 ≤ N) {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    {β : ℝ} (hβ : 0 ≤ β) (e₀ : Link4D L) (α : Fin N × Fin N) (U : GaugeConfig N L) :
    |actionSecondVar β e₀ (suGenerator N α) U| ≤ 6 * β / (N : ℝ) := by
  unfold actionSecondVar
  have hNr_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [abs_mul, abs_of_nonneg (div_nonneg hβ (le_of_lt hNr_pos))]
  calc
    (β / (N : ℝ)) * |∑ p ∈ incidentPlaquettes e₀,
        (((suGenerator N α) ^ 2 * (rootedIncidentHolonomy U e₀ p).1).trace).re|
        ≤ (β / (N : ℝ)) * ∑ p ∈ incidentPlaquettes e₀,
            |(((suGenerator N α) ^ 2 * (rootedIncidentHolonomy U e₀ p).1).trace).re| :=
          mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
    _ ≤ (β / (N : ℝ)) * ∑ _p ∈ incidentPlaquettes e₀, (1 : ℝ) :=
          mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun p _ =>
              abs_re_trace_suGenerator_sq_mul_le_one hN α
                ((Matrix.mem_specialUnitaryGroup_iff.mp (rootedIncidentHolonomy U e₀ p).2).1))
            (by positivity)
    _ ≤ (β / (N : ℝ)) * 6 := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_one]
          exact mul_le_mul_of_nonneg_left
            (by exact_mod_cast card_incidentPlaquettes_le_six e₀) (by positivity)
    _ = 6 * β / (N : ℝ) := by ring

/-- **Sharp `Ω(β⁻²)` All-`SU(N)` (`N ≥ 2`), 4D-Volume-Uniform, `N`-Uniform Conditional-Gibbs
Dyson–Schwinger Coercivity Bound**:
Upgrades `linkGibbsUpdate_fluct_indexedPlaquette_ge_inv_beta_cube` from `Ω(β⁻³)` to sharp
**`Ω(β⁻²)`** (matching Lee `10.5281/zenodo.24150425`'s `SU(2)` exponent across all `SU(N)` and
directly on conditional Gibbs variance) by bounding `⟨(∑_α X_α²)²⟩_β ≤ N² ∑_α ⟨X_α⁴⟩_β = 3 N² ∑_α ⟨X_α² Y_α⟩_β ≤ 108 (N² - 1) β²`
via `wilsonExpectation_pow_four_firstVar_eq_three_mul` and `abs_actionSecondVar_suGenerator_le`.
For every `N ≥ 2`, `β > 0`, `∀ μ, 2 ≤ L μ`, link `e₀`, and finite linear plaquette functional
`F(U) = ∑ i : ι, w(i) * ((1 / N) Re Tr(U_{ps(i)})) + c₀`:
`((N² - 1) * (∑_{i : e₀ ∈ boundaryFinset(ps i)} w(i) * ⟨P_{ps(i)}⟩_β)²) / (288 * N² * β²)
  ≤ ⟨(F - linkGibbsUpdate e₀ β F)²⟩_{N, L, β}`. -/
theorem linkGibbsUpdate_fluct_indexedPlaquette_ge_inv_beta_sq
    {N : ℕ} (hN : 2 ≤ N) {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (hL : ∀ μ, 2 ≤ L μ) {β : ℝ} (hβ : 0 < β) (e₀ : Link4D L)
    {ι : Type*} [Fintype ι] (ps : ι → Plaquette4D L) (w : ι → ℝ) (c₀ : ℝ) :
    let F : GaugeConfig N L → ℝ := fun U =>
      (∑ i : ι, w i * (((plaquetteHolonomy U (ps i)).1.trace.re) / (N : ℝ))) + c₀
    (((N : ℝ) ^ 2 - 1) *
        (∑ i ∈ Finset.univ.filter (fun i => e₀ ∈ boundaryFinset (ps i)),
          w i * wilsonExpectation N L β
            (fun U => ((plaquetteHolonomy U (ps i)).1.trace.re) / (N : ℝ))) ^ 2) /
        (288 * (N : ℝ) ^ 2 * β ^ 2) ≤
      wilsonExpectation N L β (fun U => (F U - linkGibbsUpdate e₀ β F U) ^ 2) := by
  intro F
  have hN1 : 1 ≤ N := by omega
  have hNr_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hNr : (N : ℝ) ≠ 0 := ne_of_gt hNr_pos
  have hN2_sub_pos : (0 : ℝ) < (N : ℝ) ^ 2 - 1 := by
    have h2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    nlinarith
  let A : GaugeConfig N L → ℝ := fun U =>
    ∑ α : Fin N × Fin N, (actionFirstVar β e₀ (suGenerator N α) U) ^ 2
  let D : GaugeConfig N L → ℝ := fun U =>
    ∑ α : Fin N × Fin N, actionSecondVar β e₀ (suGenerator N α) U
  let K_ds : GaugeConfig N L → ℝ := fun U =>
    ∑ α : Fin N × Fin N,
      ((actionFirstVar β e₀ (suGenerator N α) U) ^ 2 -
        actionSecondVar β e₀ (suGenerator N α) U)
  let Δ : GaugeConfig N L → ℝ := fun U => F U - linkGibbsUpdate e₀ β F U
  have hK_eq : ∀ U : GaugeConfig N L, K_ds U = A U - D U := fun U =>
    Finset.sum_sub_distrib _ _
  have hc1 : ∀ α : Fin N × Fin N,
      Continuous (fun U : GaugeConfig N L => actionFirstVar β e₀ (suGenerator N α) U) := by
    intro α; unfold actionFirstVar
    refine continuous_const.mul (continuous_finsetSum _ fun p _ => ?_)
    have hc : Continuous (fun U : GaugeConfig N L =>
        suGenerator N α * (rootedIncidentHolonomy U e₀ p).1) :=
      continuous_const.matrix_mul (continuous_rootedIncidentHolonomy e₀ p)
    unfold Matrix.trace Matrix.diag
    refine Complex.continuous_im.comp (continuous_finsetSum _ fun a _ => ?_)
    have he : Continuous (fun M : Matrix (Fin N) (Fin N) ℂ => M a a) := by
      change Continuous (fun M : Fin N → Fin N → ℂ => M a a)
      exact (continuous_apply a).comp (continuous_apply a)
    exact he.comp hc
  have hc2 : ∀ α : Fin N × Fin N,
      Continuous (fun U : GaugeConfig N L => actionSecondVar β e₀ (suGenerator N α) U) := by
    intro α; unfold actionSecondVar
    refine continuous_const.mul (continuous_finsetSum _ fun p _ => ?_)
    have hc : Continuous (fun U : GaugeConfig N L =>
        (suGenerator N α) ^ 2 * (rootedIncidentHolonomy U e₀ p).1) :=
      continuous_const.matrix_mul (continuous_rootedIncidentHolonomy e₀ p)
    unfold Matrix.trace Matrix.diag
    refine Complex.continuous_re.comp (continuous_finsetSum _ fun a _ => ?_)
    have he : Continuous (fun M : Matrix (Fin N) (Fin N) ℂ => M a a) := by
      change Continuous (fun M : Fin N → Fin N → ℂ => M a a)
      exact (continuous_apply a).comp (continuous_apply a)
    exact he.comp hc
  have hA_cont : Continuous A := continuous_finsetSum _ fun α _ => (hc1 α).pow 2
  have hD_cont : Continuous D := continuous_finsetSum _ fun α _ => hc2 α
  have hK_cont : Continuous K_ds := by
    have hfn : K_ds = fun U => A U - D U := funext hK_eq
    rw [hfn]; exact hA_cont.sub hD_cont
  have hF_cont : Continuous F :=
    (continuous_finsetSum _ fun i _ =>
      continuous_const.mul
        ((Complex.continuous_re.comp
          ((continuous_plaquetteHolonomy (ps i)).subtype_val.matrix_trace)).div_const _)).add
      continuous_const
  have hΔ_cont : Continuous Δ := hF_cont.sub (continuous_linkGibbsUpdate e₀ β hF_cont)
  have hexp_mono : ∀ {f₁ f₂ : GaugeConfig N L → ℝ},
      Continuous f₁ → Continuous f₂ → (∀ U, f₁ U ≤ f₂ U) →
      wilsonExpectation N L β f₁ ≤ wilsonExpectation N L β f₂ := by
    intro f₁ f₂ hf₁ hf₂ hle
    unfold wilsonExpectation
    refine div_le_div_of_nonneg_right ?_ (le_of_lt (partitionFunction_pos N L β))
    exact integral_mono
      ((hf₁.mul (continuous_boltzmannWeight β)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _))
      ((hf₂.mul (continuous_boltzmannWeight β)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _))
      fun U => mul_le_mul_of_nonneg_right (hle U) (le_of_lt (boltzmannWeight_pos β U))
  have hD_abs : ∀ U : GaugeConfig N L, |D U| ≤ 6 * β * (((N : ℝ) ^ 2 - 1) / (N : ℝ)) := by
    intro U
    have hD_val : D U = β * (((N : ℝ) ^ 2 - 1) / (N : ℝ)) *
        ∑ p ∈ incidentPlaquettes e₀, (((plaquetteHolonomy U p).1.trace.re) / (N : ℝ)) := by
      dsimp only [D]
      unfold actionSecondVar
      rw [← Finset.mul_sum, Finset.sum_comm]
      have hterm : ∀ p ∈ incidentPlaquettes e₀,
          (∑ α : Fin N × Fin N,
            (((suGenerator N α) ^ 2 * (rootedIncidentHolonomy U e₀ p).1).trace).re) =
            ((N : ℝ) - 1 / (N : ℝ)) * ((plaquetteHolonomy U p).1.trace.re) := by
        intro p _
        have hsum_re : (∑ α : Fin N × Fin N,
            (((suGenerator N α) ^ 2 * (rootedIncidentHolonomy U e₀ p).1).trace).re) =
            ((∑ α : Fin N × Fin N,
              ((suGenerator N α) ^ 2 * (rootedIncidentHolonomy U e₀ p).1).trace)).re := by
          change _ = Complex.reAddGroupHom (∑ α : Fin N × Fin N, _)
          exact (map_sum Complex.reAddGroupHom _ _).symm
        rw [hsum_re, ← Matrix.trace_sum, ← Finset.sum_mul, sum_suGenerator_sq hN1,
          Matrix.smul_mul, Matrix.one_mul, Matrix.trace_smul, smul_eq_mul]
        have hre_mul : (((((N : ℝ) - 1 / (N : ℝ) : ℝ) : ℂ) *
            (rootedIncidentHolonomy U e₀ p).1.trace).re) =
            ((N : ℝ) - 1 / (N : ℝ)) * ((rootedIncidentHolonomy U e₀ p).1.trace).re := by
          rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
        rw [hre_mul, re_trace_rootedIncidentHolonomy]
      rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
      have hsd : (∑ p ∈ incidentPlaquettes e₀, ((plaquetteHolonomy U p).1.trace.re) / (N : ℝ)) =
          (∑ p ∈ incidentPlaquettes e₀, (plaquetteHolonomy U p).1.trace.re) / (N : ℝ) :=
        (Finset.sum_div (incidentPlaquettes e₀)
          (fun p => (plaquetteHolonomy U p).1.trace.re) (N : ℝ)).symm
      rw [hsd]
      field_simp [hNr]
    have hcoeff_nn : 0 ≤ β * (((N : ℝ) ^ 2 - 1) / (N : ℝ)) := by positivity
    rw [hD_val, abs_mul, abs_of_nonneg hcoeff_nn,
      show 6 * β * (((N : ℝ) ^ 2 - 1) / (N : ℝ)) = β * (((N : ℝ) ^ 2 - 1) / (N : ℝ)) * 6 by ring]
    refine mul_le_mul_of_nonneg_left ?_ hcoeff_nn
    calc
      |∑ p ∈ incidentPlaquettes e₀, ((plaquetteHolonomy U p).1.trace.re) / (N : ℝ)|
          ≤ ∑ p ∈ incidentPlaquettes e₀, |((plaquetteHolonomy U p).1.trace.re) / (N : ℝ)| :=
            Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _p ∈ incidentPlaquettes e₀, (1 : ℝ) := by
            refine Finset.sum_le_sum fun p _ => ?_
            rw [abs_div, abs_of_pos hNr_pos, div_le_one hNr_pos]
            exact abs_re_trace_le_dim_of_mem_unitaryGroup
              ((Matrix.mem_specialUnitaryGroup_iff.mp (plaquetteHolonomy U p).2).1)
      _ ≤ 6 := by
            rw [Finset.sum_const, nsmul_eq_mul, mul_one]
            exact_mod_cast card_incidentPlaquettes_le_six e₀
  have hED_le : wilsonExpectation N L β D ≤ 6 * β * (((N : ℝ) ^ 2 - 1) / (N : ℝ)) := by
    have h := hexp_mono hD_cont continuous_const fun U => (le_abs_self (D U)).trans (hD_abs U)
    rwa [wilsonExpectation_const] at h
  have hED2_le : wilsonExpectation N L β (fun U => (D U) ^ 2) ≤
      36 * ((N : ℝ) ^ 2 - 1) * β ^ 2 := by
    have h := hexp_mono (hD_cont.pow 2) continuous_const fun U => by
      have habs := hD_abs U
      have hsq : |D U| ^ 2 ≤ (6 * β * (((N : ℝ) ^ 2 - 1) / (N : ℝ))) ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg _) habs 2
      rw [sq_abs] at hsq
      have hrat : (((N : ℝ) ^ 2 - 1) / (N : ℝ)) ^ 2 ≤ (N : ℝ) ^ 2 - 1 := by
        have h1 : (N : ℝ) ^ 2 - 1 ≤ (N : ℝ) ^ 2 := by linarith
        have h2 : ((N : ℝ) ^ 2 - 1) / (N : ℝ) ^ 2 ≤ 1 :=
          (div_le_one (sq_pos_of_pos hNr_pos)).mpr h1
        calc
          (((N : ℝ) ^ 2 - 1) / (N : ℝ)) ^ 2
              = ((N : ℝ) ^ 2 - 1) * (((N : ℝ) ^ 2 - 1) / (N : ℝ) ^ 2) := by ring
          _ ≤ ((N : ℝ) ^ 2 - 1) * 1 :=
                mul_le_mul_of_nonneg_left h2 (le_of_lt hN2_sub_pos)
          _ = (N : ℝ) ^ 2 - 1 := mul_one _
      calc
        (D U) ^ 2 ≤ (6 * β * (((N : ℝ) ^ 2 - 1) / (N : ℝ))) ^ 2 := hsq
        _ = 36 * β ^ 2 * (((N : ℝ) ^ 2 - 1) / (N : ℝ)) ^ 2 := by ring
        _ ≤ 36 * β ^ 2 * ((N : ℝ) ^ 2 - 1) :=
              mul_le_mul_of_nonneg_left hrat (by positivity)
        _ = 36 * ((N : ℝ) ^ 2 - 1) * β ^ 2 := by ring
    rwa [wilsonExpectation_const] at h
  -- Fourth-moment Casimir bound: `E[A²] ≤ N² ∑_α E[X_α⁴] ≤ 108 (N² - 1) β²`
  have hEA2_le : wilsonExpectation N L β (fun U => (A U) ^ 2) ≤
      108 * ((N : ℝ) ^ 2 - 1) * β ^ 2 := by
    have hpt_cs : ∀ U : GaugeConfig N L,
        (A U) ^ 2 ≤ ((N : ℝ) ^ 2) *
          ∑ α : Fin N × Fin N, (actionFirstVar β e₀ (suGenerator N α) U) ^ 4 := by
      intro U
      dsimp only [A]
      set s : Finset (Fin N × Fin N) := Finset.univ
      set a : Fin N × Fin N → ℝ := fun α => (actionFirstVar β e₀ (suGenerator N α) U) ^ 2
      have hcard : (s.card : ℝ) = (N : ℝ) ^ 2 := by
        simp [s, Fintype.card_prod, sq]
      have hnn : 0 ≤ ∑ α ∈ s, ∑ γ ∈ s, (a α - a γ) ^ 2 :=
        Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
      have hexp : (∑ α ∈ s, ∑ γ ∈ s, (a α - a γ) ^ 2) =
          2 * ((s.card : ℝ) * ∑ α ∈ s, (a α) ^ 2 - (∑ α ∈ s, a α) ^ 2) := by
        have hsub : ∀ α γ : Fin N × Fin N,
            (a α - a γ) ^ 2 = (a α) ^ 2 - 2 * a α * a γ + (a γ) ^ 2 := fun _ _ => by ring
        simp_rw [hsub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
        have h1 : (∑ α ∈ s, ∑ _γ ∈ s, (a α) ^ 2) = (s.card : ℝ) * ∑ α ∈ s, (a α) ^ 2 := by
          simp [Finset.mul_sum]
        have h2 : (∑ _α ∈ s, ∑ γ ∈ s, (a γ) ^ 2) = (s.card : ℝ) * ∑ γ ∈ s, (a γ) ^ 2 := by
          rw [Finset.sum_const, nsmul_eq_mul]
        have hmid : (∑ α ∈ s, ∑ γ ∈ s, 2 * a α * a γ) = 2 * (∑ α ∈ s, a α) ^ 2 := by
          rw [sq, Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun α _ => ?_
          rw [Finset.mul_sum, Finset.mul_sum]
          exact Finset.sum_congr rfl fun γ _ => by ring
        rw [h1, h2, hmid]; ring
      have hpow4 : ∀ α : Fin N × Fin N, (a α) ^ 2 = (actionFirstVar β e₀ (suGenerator N α) U) ^ 4 :=
        fun α => by dsimp only [a]; ring
      simp_rw [hpow4] at hexp
      rw [hcard] at hexp
      linarith
    have hE_le_sum4 : wilsonExpectation N L β (fun U => (A U) ^ 2) ≤
        ((N : ℝ) ^ 2) * ∑ α : Fin N × Fin N,
          wilsonExpectation N L β (fun U => (actionFirstVar β e₀ (suGenerator N α) U) ^ 4) := by
      have h1 := hexp_mono (f₁ := fun U => (A U) ^ 2)
        (f₂ := fun U => ((N : ℝ) ^ 2) *
          ∑ α : Fin N × Fin N, (actionFirstVar β e₀ (suGenerator N α) U) ^ 4)
        (hA_cont.pow 2)
        (continuous_const.mul (continuous_finsetSum _ fun α _ => (hc1 α).pow 4)) hpt_cs
      rw [wilsonExpectation_const_mul] at h1
      have hsum_eq : wilsonExpectation N L β
          (fun U => ∑ α : Fin N × Fin N, (actionFirstVar β e₀ (suGenerator N α) U) ^ 4) =
          ∑ α : Fin N × Fin N,
            wilsonExpectation N L β (fun U => (actionFirstVar β e₀ (suGenerator N α) U) ^ 4) := by
        unfold wilsonExpectation
        rw [← Finset.sum_div]
        apply congrArg (· / partitionFunction N L β)
        simp_rw [Finset.sum_mul]
        exact integral_finsetSum (f := fun (α : Fin N × Fin N) (U : GaugeConfig N L) =>
            (actionFirstVar β e₀ (suGenerator N α) U) ^ 4 * boltzmannWeight β U)
          Finset.univ fun α _ =>
          (((hc1 α).pow 4).mul (continuous_boltzmannWeight β)).integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _)
      rwa [hsum_eq] at h1
    have h4_le_2 : ∀ α : Fin N × Fin N,
        wilsonExpectation N L β (fun U => (actionFirstVar β e₀ (suGenerator N α) U) ^ 4) ≤
          (18 * β / (N : ℝ)) *
            wilsonExpectation N L β (fun U => (actionFirstVar β e₀ (suGenerator N α) U) ^ 2) := by
      intro α
      rw [wilsonExpectation_pow_four_firstVar_eq_three_mul hL β e₀
          (suGenerator_isHermitian N α) (suGenerator_trace_eq_zero hN1 α)]
      have hle := hexp_mono
        (f₁ := fun U => (actionFirstVar β e₀ (suGenerator N α) U) ^ 2 *
          actionSecondVar β e₀ (suGenerator N α) U)
        (f₂ := fun U => (6 * β / (N : ℝ)) * (actionFirstVar β e₀ (suGenerator N α) U) ^ 2)
        (((hc1 α).pow 2).mul (hc2 α))
        (continuous_const.mul ((hc1 α).pow 2)) fun U => by
        have hY := (le_abs_self _).trans
          (abs_actionSecondVar_suGenerator_le hN1 (le_of_lt hβ) e₀ α U)
        have h := mul_le_mul_of_nonneg_left hY (sq_nonneg (actionFirstVar β e₀ (suGenerator N α) U))
        linarith
      rw [wilsonExpectation_const_mul] at hle
      have hmul := mul_le_mul_of_nonneg_left hle (by norm_num : (0 : ℝ) ≤ 3)
      exact hmul.trans (le_of_eq (by ring))
    have hsum_sq_eq_ED : (∑ α : Fin N × Fin N,
        wilsonExpectation N L β (fun U => (actionFirstVar β e₀ (suGenerator N α) U) ^ 2)) =
        wilsonExpectation N L β D := by
      have hstep : ∀ α : Fin N × Fin N,
          wilsonExpectation N L β (fun U => (actionFirstVar β e₀ (suGenerator N α) U) ^ 2) =
          wilsonExpectation N L β (fun U => actionSecondVar β e₀ (suGenerator N α) U) :=
        fun α => wilsonExpectation_sq_firstVar_eq_secondVar hL β e₀
          (suGenerator_isHermitian N α) (suGenerator_trace_eq_zero hN1 α)
      simp_rw [hstep]
      unfold wilsonExpectation D
      rw [← Finset.sum_div]
      apply congrArg (· / partitionFunction N L β)
      simp_rw [Finset.sum_mul]
      exact (integral_finsetSum (f := fun (α : Fin N × Fin N) (U : GaugeConfig N L) =>
          actionSecondVar β e₀ (suGenerator N α) U * boltzmannWeight β U)
        Finset.univ fun α _ =>
        ((hc2 α).mul (continuous_boltzmannWeight β)).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)).symm
    calc
      wilsonExpectation N L β (fun U => (A U) ^ 2)
          ≤ ((N : ℝ) ^ 2) * ∑ α : Fin N × Fin N,
              (18 * β / (N : ℝ)) *
                wilsonExpectation N L β (fun U => (actionFirstVar β e₀ (suGenerator N α) U) ^ 2) :=
            hE_le_sum4.trans (mul_le_mul_of_nonneg_left
              (Finset.sum_le_sum fun α _ => h4_le_2 α) (sq_nonneg _))
      _ = ((N : ℝ) ^ 2) * ((18 * β / (N : ℝ)) * wilsonExpectation N L β D) := by
            rw [← Finset.mul_sum, hsum_sq_eq_ED]
      _ ≤ ((N : ℝ) ^ 2) * ((18 * β / (N : ℝ)) * (6 * β * (((N : ℝ) ^ 2 - 1) / (N : ℝ)))) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hED_le (by positivity)) (sq_nonneg _)
      _ = 108 * ((N : ℝ) ^ 2 - 1) * β ^ 2 := by field_simp [hNr]; ring
  let W_upper : ℝ := 288 * ((N : ℝ) ^ 2 - 1) * β ^ 2
  have hW_pos : 0 < W_upper := by positivity
  have hEK2_le : wilsonExpectation N L β (fun U => (K_ds U) ^ 2) ≤ W_upper := by
    have hpt_K2 : ∀ U : GaugeConfig N L, (K_ds U) ^ 2 ≤ 2 * (A U) ^ 2 + 2 * (D U) ^ 2 := by
      intro U
      have hnn : 0 ≤ (A U + D U) ^ 2 := sq_nonneg _
      have hid : 2 * (A U) ^ 2 + 2 * (D U) ^ 2 - (K_ds U) ^ 2 = (A U + D U) ^ 2 := by
        rw [hK_eq U]; ring
      linarith
    have hK2 := hexp_mono (f₁ := fun U => (K_ds U) ^ 2)
      (f₂ := fun U => (2 : ℝ) * (A U) ^ 2 + (2 : ℝ) * (D U) ^ 2)
      (hK_cont.pow 2)
      ((continuous_const.mul (hA_cont.pow 2)).add (continuous_const.mul (hD_cont.pow 2))) hpt_K2
    rw [wilsonExpectation_add β
        (f := fun U => (2 : ℝ) * (A U) ^ 2) (g := fun U => (2 : ℝ) * (D U) ^ 2)
        (continuous_const.mul (hA_cont.pow 2)) (continuous_const.mul (hD_cont.pow 2)),
      wilsonExpectation_const_mul, wilsonExpectation_const_mul] at hK2
    have hcomb : 2 * (108 * ((N : ℝ) ^ 2 - 1) * β ^ 2) +
        2 * (36 * ((N : ℝ) ^ 2 - 1) * β ^ 2) = W_upper := by dsimp only [W_upper]; ring
    exact hK2.trans ((add_le_add
      (mul_le_mul_of_nonneg_left hEA2_le (by norm_num))
      (mul_le_mul_of_nonneg_left hED2_le (by norm_num))).trans (le_of_eq hcomb))
  -- Quadratic Cauchy–Schwarz with `t₀ = -m_val / W_upper`
  set m_val : ℝ := wilsonExpectation N L β (fun U => Δ U * K_ds U)
  set t₀ : ℝ := -m_val / W_upper
  have hquad_nn : 0 ≤ wilsonExpectation N L β (fun U => (t₀ * K_ds U + Δ U) ^ 2) := by
    unfold wilsonExpectation
    exact div_nonneg
      (integral_nonneg fun U => mul_nonneg (sq_nonneg _) (le_of_lt (boltzmannWeight_pos β U)))
      (le_of_lt (partitionFunction_pos N L β))
  have hquad_exp : wilsonExpectation N L β (fun U => (t₀ * K_ds U + Δ U) ^ 2) =
      t₀ ^ 2 * wilsonExpectation N L β (fun U => (K_ds U) ^ 2) +
        (2 * t₀) * m_val + wilsonExpectation N L β (fun U => (Δ U) ^ 2) := by
    have hpt : (fun U : GaugeConfig N L => (t₀ * K_ds U + Δ U) ^ 2) =
        fun U => (t₀ ^ 2 * (K_ds U) ^ 2 + (2 * t₀) * (Δ U * K_ds U)) + (Δ U) ^ 2 := by
      funext U; ring
    rw [hpt,
      wilsonExpectation_add β
        (f := fun U => t₀ ^ 2 * (K_ds U) ^ 2 + (2 * t₀) * (Δ U * K_ds U))
        (g := fun U => (Δ U) ^ 2)
        ((continuous_const.mul (hK_cont.pow 2)).add
          (continuous_const.mul (hΔ_cont.mul hK_cont)))
        (hΔ_cont.pow 2),
      wilsonExpectation_add β
        (f := fun U => t₀ ^ 2 * (K_ds U) ^ 2)
        (g := fun U => (2 * t₀) * (Δ U * K_ds U))
        (continuous_const.mul (hK_cont.pow 2))
        (continuous_const.mul (hΔ_cont.mul hK_cont)),
      wilsonExpectation_const_mul, wilsonExpectation_const_mul]
  rw [hquad_exp] at hquad_nn
  have ht2_le : t₀ ^ 2 * wilsonExpectation N L β (fun U => (K_ds U) ^ 2) ≤ t₀ ^ 2 * W_upper :=
    mul_le_mul_of_nonneg_left hEK2_le (sq_nonneg t₀)
  have ht_alg : t₀ ^ 2 * W_upper + (2 * t₀) * m_val = -(m_val ^ 2 / W_upper) := by
    dsimp only [t₀]; field_simp [ne_of_gt hW_pos]; ring
  have hcs_final : m_val ^ 2 / W_upper ≤ wilsonExpectation N L β (fun U => (Δ U) ^ 2) := by
    linarith
  have hm_eq : m_val = -(((N : ℝ) ^ 2 - 1) / (N : ℝ)) *
      ∑ i ∈ Finset.univ.filter (fun i => e₀ ∈ boundaryFinset (ps i)),
        w i * wilsonExpectation N L β
          (fun U => ((plaquetteHolonomy U (ps i)).1.trace.re) / (N : ℝ)) :=
    (dysonSchwinger_linkGibbsUpdate_secondVar_indexedPlaquette hN1 hL β e₀ ps w c₀).symm
  have hrat_eq : m_val ^ 2 / W_upper =
      (((N : ℝ) ^ 2 - 1) *
        (∑ i ∈ Finset.univ.filter (fun i => e₀ ∈ boundaryFinset (ps i)),
          w i * wilsonExpectation N L β
            (fun U => ((plaquetteHolonomy U (ps i)).1.trace.re) / (N : ℝ))) ^ 2) /
        (288 * (N : ℝ) ^ 2 * β ^ 2) := by
    rw [hm_eq]
    dsimp only [W_upper]
    have hN2_ne : ((N : ℝ) ^ 2 - 1) ≠ 0 := ne_of_gt hN2_sub_pos
    have hβ_ne : β ≠ 0 := ne_of_gt hβ
    field_simp [hNr, hN2_ne, hβ_ne]
  rwa [hrat_eq] at hcs_final

/-- **Sharp `Ω(β⁻²)` All-`SU(N)` (`N ≥ 2`), 4D-Volume-Uniform, `N`-Uniform Single-Plaquette
Conditional-Gibbs & Variance Coercivity**:
For every `N ≥ 2`, there exists `β₀ > 0` (independent of `L`) such that for all `β ≥ β₀`, all
4D tori `L` (`∀ μ, 2 ≤ L μ`), every plaquette `p₀`, and every boundary link `e₀ ∈ boundaryFinset p₀`:
`((N² - 1) / (1152 * N² * β²)) ≤ ⟨(P_{p₀} - linkGibbsUpdate e₀ β P_{p₀})²⟩_{N, L, β} ≤ wilsonVariance N L β P_{p₀}`.
Matches Lee (`10.5281/zenodo.24150425`)'s sharp `Ω(β⁻²)` exponent across **all `SU(N)` (`N ≥ 2`)**
with an `N`-uniform prefactor `(N² - 1) / (1152 N²) ≥ 1 / 1536` and directly bounds the conditional
Gibbs fluctuation variance. -/
theorem weakCoupling_inv_beta_sq_coercivity_singlePlaquette
    {N : ℕ} (hN : 2 ≤ N) :
    ∃ β₀ : ℝ, 0 < β₀ ∧
      ∀ (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)],
        (∀ μ, 2 ≤ L μ) →
          ∀ {β : ℝ}, β₀ ≤ β →
            ∀ (p₀ : Plaquette4D L) (e₀ : Link4D L),
              e₀ ∈ boundaryFinset p₀ →
                let P : GaugeConfig N L → ℝ :=
                  fun U => ((plaquetteHolonomy U p₀).1.trace.re) / (N : ℝ)
                ((N : ℝ) ^ 2 - 1) / (1152 * (N : ℝ) ^ 2 * β ^ 2) ≤
                  wilsonExpectation N L β (fun U => (P U - linkGibbsUpdate e₀ β P U) ^ 2) ∧
                wilsonExpectation N L β (fun U => (P U - linkGibbsUpdate e₀ β P U) ^ 2) ≤
                  wilsonVariance N L β P := by
  have hN1 : 1 ≤ N := by omega
  rcases exists_beta_individualPlaquette_ge_half (N := N) hN1 with ⟨β₀, hβ₀_pos, hhalf⟩
  refine ⟨β₀, hβ₀_pos, fun L _ hL β hβ p₀ e₀ hmem => ?_⟩
  dsimp only
  let P : GaugeConfig N L → ℝ :=
    fun U => ((plaquetteHolonomy U p₀).1.trace.re) / (N : ℝ)
  have hβ_pos : 0 < β := lt_of_lt_of_le hβ₀_pos hβ
  have hNr_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hN2_pos : (0 : ℝ) < (N : ℝ) ^ 2 - 1 := by
    have h2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    nlinarith
  have hds := linkGibbsUpdate_fluct_indexedPlaquette_ge_inv_beta_sq hN hL hβ_pos e₀
    (ι := Unit) (fun _ => p₀) (fun _ => (1 : ℝ)) 0
  have hF_eq : (fun U : GaugeConfig N L =>
      (∑ _ : Unit, (1 : ℝ) * (((plaquetteHolonomy U p₀).1.trace.re) / (N : ℝ))) + 0) = P := by
    funext U; simp [P]
  rw [hF_eq] at hds
  have hfilt : (Finset.univ.filter (fun _ : Unit => e₀ ∈ boundaryFinset p₀)) = {()} := by
    ext u; simp [hmem]
  rw [hfilt, Finset.sum_singleton, one_mul] at hds
  have hP_ge : (1 / 2 : ℝ) ≤ wilsonExpectation N L β P := (hhalf L hβ p₀).1
  have hsq : (1 / 4 : ℝ) ≤ (wilsonExpectation N L β P) ^ 2 := by nlinarith
  have hlb : ((N : ℝ) ^ 2 - 1) / (1152 * (N : ℝ) ^ 2 * β ^ 2) ≤
      wilsonExpectation N L β (fun U => (P U - linkGibbsUpdate e₀ β P U) ^ 2) := by
    calc
      ((N : ℝ) ^ 2 - 1) / (1152 * (N : ℝ) ^ 2 * β ^ 2)
          = (((N : ℝ) ^ 2 - 1) * (1 / 4 : ℝ)) / (288 * (N : ℝ) ^ 2 * β ^ 2) := by ring
      _ ≤ (((N : ℝ) ^ 2 - 1) * (wilsonExpectation N L β P) ^ 2) /
            (288 * (N : ℝ) ^ 2 * β ^ 2) :=
          div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left hsq (le_of_lt hN2_pos)) (by positivity)
      _ ≤ wilsonExpectation N L β (fun U => (P U - linkGibbsUpdate e₀ β P U) ^ 2) := hds
  have hP_cont : Continuous P :=
    (Complex.continuous_re.comp
      ((continuous_plaquetteHolonomy p₀).subtype_val.matrix_trace)).div_const _
  have hub : wilsonExpectation N L β (fun U => (P U - linkGibbsUpdate e₀ β P U) ^ 2) ≤
      wilsonVariance N L β P :=
    wilsonExpectation_sub_linkGibbsUpdate_sq_le_wilsonVariance e₀ β hP_cont
  exact ⟨hlb, hub⟩

/-- **Exact 3D Spatial-Translation Identity for the Zero-Momentum `A_1^{++}` Susceptibility**:
By 3D spatial translation invariance of the 4D periodic Wilson measure, the variance of the
spatial-volume-normalized zero-momentum `O_h`-clover slice observable
`O_zm(τ) = (L_1 L_2 L_3)^{-1/2} ∑_{y ∈ Λ_3} P_oct(τ, y)` equals the exact 3D spatial sum of
equal-time connected `O_h`-clover correlators:
`wilsonVariance N L β (sliceZeroMomentumOctahedralClover τ) =
  ∑ y : ZMod (L 1) × ZMod (L 2) × ZMod (L 3),
    wilsonCovariance N L β (sliceOctahedralScalarPlaquette τ (embedZeroSliceSite 0))
      (sliceOctahedralScalarPlaquette τ (embedZeroSliceSite y))`. -/
theorem wilsonVariance_sliceZeroMomentumOctahedralClover_eq_sum_spatialCov
    {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (β : ℝ) (τ : ZMod (L 0)) :
    wilsonVariance N L β (sliceZeroMomentumOctahedralClover τ) =
      ∑ y : ZMod (L 1) × ZMod (L 2) × ZMod (L 3),
        wilsonCovariance N L β
          (sliceOctahedralScalarPlaquette τ (embedZeroSliceSite 0))
          (sliceOctahedralScalarPlaquette τ (embedZeroSliceSite y)) := by
  let V3 : ℕ := L 1 * L 2 * L 3
  have hV3_pos : (0 : ℝ) < (V3 : ℝ) := by
    have h1 : 0 < L 1 := NeZero.pos (L 1)
    have h2 : 0 < L 2 := NeZero.pos (L 2)
    have h3 : 0 < L 3 := NeZero.pos (L 3)
    exact_mod_cast Nat.mul_pos (Nat.mul_pos h1 h2) h3
  have hcard3 : (Fintype.card (Spatial3D L) : ℝ) = (V3 : ℝ) := by
    simp [Spatial3D, V3, Fintype.card_prod, ZMod.card, Nat.mul_assoc]
  let P : Spatial3D L → GaugeConfig N L → ℝ :=
    fun y => sliceOctahedralScalarPlaquette τ (embedZeroSliceSite y)
  have hP_cont : ∀ y : Spatial3D L, Continuous (P y) := fun y =>
    (continuous_zeroSliceOctahedralScalarPlaquette (N := N) (embedZeroSliceSite y)).comp
      (continuous_timeShiftConfig τ)
  have hP_shift : ∀ (x y : Spatial3D L) (U : GaugeConfig N L),
      P (x + y) U = P y (configTranslate4D (embedZeroSliceSite x) U) := by
    intro x y U
    dsimp only [P]
    unfold sliceOctahedralScalarPlaquette zeroSliceOctahedralScalarPlaquette
    apply congrArg (· / (12 * (N : ℝ)))
    refine Finset.sum_congr rfl fun c _ => ?_
    apply congrArg Complex.re
    apply congrArg Matrix.trace
    apply congrArg Subtype.val
    rw [plaquetteHolonomy_timeShiftConfig_zm, plaquetteHolonomy_timeShiftConfig_zm,
      plaquetteHolonomy_configTranslate4D]
    congr 1
    apply Subtype.ext
    refine Prod.ext ?_ rfl
    have hupd_tr : ∀ (a s : Site4D L) (ν : Fin 4) (b : Bool),
        unshiftSiteIf (siteTranslate4D a s) ν b = siteTranslate4D a (unshiftSiteIf s ν b) := by
      intro a s ν b
      cases b
      · rfl
      · funext ρ
        unfold unshiftSiteIf siteTranslate4D
        by_cases hρ : ρ = ν
        · subst hρ; simp [Function.update_self]; ring
        · simp [Function.update_of_ne hρ]
    have hemb_add : embedZeroSliceSite (x + y) =
        siteTranslate4D (embedZeroSliceSite x) (embedZeroSliceSite y) := by
      funext ρ; fin_cases ρ <;> simp [embedZeroSliceSite, siteTranslate4D, add_comm]
    have hzero_tr : ∀ s : Site4D L,
        Function.update (siteTranslate4D (embedZeroSliceSite x) s) 0 0 =
        siteTranslate4D (embedZeroSliceSite x) (Function.update s 0 0) := by
      intro s; funext ρ
      by_cases hρ : ρ = 0
      · subst hρ; simp [Function.update_self, siteTranslate4D, embedZeroSliceSite]
      · simp [Function.update_of_ne hρ, siteTranslate4D]
    have hts_tr : ∀ s : Site4D L,
        timeShiftSite τ (siteTranslate4D (embedZeroSliceSite x) s) =
        siteTranslate4D (embedZeroSliceSite x) (timeShiftSite τ s) := by
      intro s; funext ρ
      by_cases hρ : ρ = 0
      · subst hρ; simp [timeShiftSite, siteTranslate4D, embedZeroSliceSite]
      · simp [timeShiftSite, siteTranslate4D, hρ]
    change timeShiftSite τ
        (unshiftSiteIf (unshiftSiteIf (Function.update (embedZeroSliceSite (x + y)) 0 0)
          c.1.1.1.succ c.2.1) c.1.1.2.succ c.2.2) =
      siteTranslate4D (embedZeroSliceSite x)
        (timeShiftSite τ (unshiftSiteIf (unshiftSiteIf (Function.update (embedZeroSliceSite y) 0 0)
          c.1.1.1.succ c.2.1) c.1.1.2.succ c.2.2))
    rw [hemb_add, hzero_tr, hupd_tr, hupd_tr, hts_tr]
  have hcov_shift : ∀ (x y : Spatial3D L),
      wilsonCovariance N L β (P x) (P (x + y)) = wilsonCovariance N L β (P 0) (P y) := by
    intro x y
    have hx_eq : P x = fun U => P 0 (configTranslate4D (embedZeroSliceSite x) U) := by
      funext U; simpa [add_zero] using hP_shift x 0 U
    have hxy_eq : P (x + y) = fun U => P y (configTranslate4D (embedZeroSliceSite x) U) := by
      funext U; exact hP_shift x y U
    have h2 : wilsonExpectation N L β (P x) = wilsonExpectation N L β (P 0) := by
      rw [hx_eq]; exact wilsonExpectation_configTranslate4D (embedZeroSliceSite x) β (P 0)
    have h3 : wilsonExpectation N L β (P (x + y)) = wilsonExpectation N L β (P y) := by
      rw [hxy_eq]; exact wilsonExpectation_configTranslate4D (embedZeroSliceSite x) β (P y)
    unfold wilsonCovariance
    rw [h2, h3]
    have hfn : (fun U : GaugeConfig N L =>
        (P x U - wilsonExpectation N L β (P 0)) * (P (x + y) U - wilsonExpectation N L β (P y))) =
        fun U =>
          (P 0 (configTranslate4D (embedZeroSliceSite x) U) - wilsonExpectation N L β (P 0)) *
            (P y (configTranslate4D (embedZeroSliceSite x) U) - wilsonExpectation N L β (P y)) := by
      funext U; rw [hx_eq, hxy_eq]
    rw [hfn]
    exact wilsonExpectation_configTranslate4D (embedZeroSliceSite x) β
      (fun U => (P 0 U - wilsonExpectation N L β (P 0)) *
        (P y U - wilsonExpectation N L β (P y)))
  -- Expand `wilsonVariance` of `(1 / √V3) * ∑_x P x`
  let S : GaugeConfig N L → ℝ := fun U => ∑ x : Spatial3D L, P x U
  have hS_cont : Continuous S := continuous_finsetSum _ fun x _ => hP_cont x
  have hO_eq : sliceZeroMomentumOctahedralClover (N := N) τ =
      fun U => (1 / Real.sqrt (V3 : ℝ)) * S U := rfl
  have hvar_scale : wilsonVariance N L β (sliceZeroMomentumOctahedralClover τ) =
      (1 / (V3 : ℝ)) * wilsonVariance N L β S := by
    rw [hO_eq]
    unfold wilsonVariance
    rw [wilsonExpectation_const_mul]
    have hsq_eq : (fun U : GaugeConfig N L =>
        ((1 / Real.sqrt (V3 : ℝ)) * S U -
          (1 / Real.sqrt (V3 : ℝ)) * wilsonExpectation N L β S) ^ 2) =
        fun U => (1 / (V3 : ℝ)) * (S U - wilsonExpectation N L β S) ^ 2 := by
      funext U
      have hsq : (1 / Real.sqrt (V3 : ℝ)) ^ 2 = 1 / (V3 : ℝ) := by
        rw [div_pow, one_pow, Real.sq_sqrt (le_of_lt hV3_pos)]
      calc
        ((1 / Real.sqrt (V3 : ℝ)) * S U -
            (1 / Real.sqrt (V3 : ℝ)) * wilsonExpectation N L β S) ^ 2
            = (1 / Real.sqrt (V3 : ℝ)) ^ 2 * (S U - wilsonExpectation N L β S) ^ 2 := by ring
        _ = (1 / (V3 : ℝ)) * (S U - wilsonExpectation N L β S) ^ 2 := by rw [hsq]
    rw [hsq_eq, wilsonExpectation_const_mul]
  have hES : wilsonExpectation N L β S = ∑ x : Spatial3D L, wilsonExpectation N L β (P x) := by
    unfold wilsonExpectation S
    rw [← Finset.sum_div]
    apply congrArg (· / partitionFunction N L β)
    simp_rw [Finset.sum_mul]
    exact integral_finsetSum (f := fun (x : Spatial3D L) (U : GaugeConfig N L) =>
        P x U * boltzmannWeight β U)
      Finset.univ fun x _ =>
      ((hP_cont x).mul (continuous_boltzmannWeight β)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
  have hvarS : wilsonVariance N L β S =
      ∑ x : Spatial3D L, ∑ z : Spatial3D L, wilsonCovariance N L β (P x) (P z) := by
    unfold wilsonVariance
    have hpt : (fun U : GaugeConfig N L => (S U - wilsonExpectation N L β S) ^ 2) =
        fun U => ∑ x : Spatial3D L, ∑ z : Spatial3D L,
          (P x U - wilsonExpectation N L β (P x)) *
            (P z U - wilsonExpectation N L β (P z)) := by
      funext U
      dsimp only [S]
      rw [hES, ← Finset.sum_sub_distrib, sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.mul_sum]
    rw [hpt]
    have hint_term : ∀ x z : Spatial3D L,
        Integrable (fun U : GaugeConfig N L =>
          (P x U - wilsonExpectation N L β (P x)) *
            (P z U - wilsonExpectation N L β (P z)) * boltzmannWeight β U) (configHaar N L) := by
      intro x z
      exact ((((hP_cont x).sub continuous_const).mul
        ((hP_cont z).sub continuous_const)).mul
        (continuous_boltzmannWeight β)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hterm_cov : ∀ x z : Spatial3D L,
        wilsonExpectation N L β (fun U =>
          (P x U - wilsonExpectation N L β (P x)) *
            (P z U - wilsonExpectation N L β (P z))) =
        wilsonCovariance N L β (P x) (P z) := fun _ _ => rfl
    simp_rw [← hterm_cov]
    let g : Spatial3D L → Spatial3D L → GaugeConfig N L → ℝ := fun x z U =>
      (P x U - wilsonExpectation N L β (P x)) *
        (P z U - wilsonExpectation N L β (P z)) * boltzmannWeight β U
    change (∫ U : GaugeConfig N L,
        (∑ x : Spatial3D L, ∑ z : Spatial3D L,
          (P x U - wilsonExpectation N L β (P x)) *
            (P z U - wilsonExpectation N L β (P z))) * boltzmannWeight β U ∂(configHaar N L)) /
          partitionFunction N L β =
        ∑ x : Spatial3D L, ∑ z : Spatial3D L,
          (∫ U : GaugeConfig N L, g x z U ∂(configHaar N L)) / partitionFunction N L β
    simp_rw [← Finset.sum_div]
    apply congrArg (· / partitionFunction N L β)
    have hfn_g : (fun U : GaugeConfig N L =>
        (∑ x : Spatial3D L, ∑ z : Spatial3D L,
          (P x U - wilsonExpectation N L β (P x)) *
            (P z U - wilsonExpectation N L β (P z))) * boltzmannWeight β U) =
        fun U => ∑ x : Spatial3D L, ∑ z : Spatial3D L, g x z U := by
      funext U; simp_rw [Finset.sum_mul]; rfl
    rw [hfn_g, integral_finsetSum (f := fun x U => ∑ z : Spatial3D L, g x z U)
      Finset.univ fun x _ => integrable_finsetSum Finset.univ fun z _ => hint_term x z]
    refine Finset.sum_congr rfl fun x _ =>
      integral_finsetSum (f := fun z U => g x z U) Finset.univ fun z _ => hint_term x z
  rw [hvar_scale, hvarS]
  have hreindex : ∀ x : Spatial3D L,
      (∑ z : Spatial3D L, wilsonCovariance N L β (P x) (P z)) =
        ∑ y : Spatial3D L, wilsonCovariance N L β (P 0) (P y) := by
    intro x
    rw [← Equiv.sum_comp (Equiv.addLeft x)]
    refine Finset.sum_congr rfl fun y _ => hcov_shift x y
  simp_rw [hreindex, Finset.sum_const, nsmul_eq_mul, Finset.card_univ, hcard3]
  have hcancel : (1 / (V3 : ℝ)) * ((V3 : ℝ) *
      ∑ y : Spatial3D L, wilsonCovariance N L β (P 0) (P y)) =
      ∑ y : Spatial3D L, wilsonCovariance N L β (P 0) (P y) := by
    field_simp [ne_of_gt hV3_pos]
  exact hcancel

private theorem subGrid_fluct_zeroMomentum_inv_beta_sq_p21 {N : ℕ} (hN : 2 ≤ N)
    {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] {β₀ β : ℝ}
    (hhalf : ∀ (L' : Fin 4 → ℕ) [∀ μ, NeZero (L' μ)] {β' : ℝ}, β₀ ≤ β' →
      ∀ (p : Plaquette4D L'),
        (1 / 2 : ℝ) ≤ wilsonExpectation N L' β'
          (fun U => ((plaquetteHolonomy U p).1.trace.re) / (N : ℝ)) ∧
        wilsonExpectation N L' β'
          (fun U => ((plaquetteHolonomy U p).1.trace.re) / (N : ℝ)) ≤ 1)
    (hL0 : 2 ≤ L 0) (hLs : ∀ i : Fin 3, 3 ≤ L i.succ)
    (hβ_pos : 0 < β) (hβ : β₀ ≤ β) (τ : ZMod (L 0)) (c_zm c₀ : ℝ) :
    let eqSub : SubGrid3D L ≃ Fin (Fintype.card (SubGrid3D L)) := Fintype.equivFin (SubGrid3D L)
    let links : Fin (Fintype.card (SubGrid3D L)) → Link4D L :=
      fun a => subGridAnchorLink τ (eqSub.symm a)
    let H : GaugeConfig N L → ℝ :=
      fun U => c_zm * sliceZeroMomentumOctahedralClover τ U + c₀
    (((N : ℝ) ^ 2 - 1) * c_zm ^ 2) / (1492992 * (N : ℝ) ^ 2 * β ^ 2) ≤
      pastLinkGibbsFluctSum N L (List.ofFn links) β H := by
  intro eqSub links H
  have hNr_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hNr : (N : ℝ) ≠ 0 := ne_of_gt hNr_pos
  have hN2_sub_pos : (0 : ℝ) < (N : ℝ) ^ 2 - 1 := by
    have h2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    nlinarith
  have hL : ∀ μ : Fin 4, 2 ≤ L μ :=
    fun μ => Fin.cases hL0 (fun i => le_trans (by decide : 2 ≤ 3) (hLs i)) μ
  let r : ℕ := Fintype.card (SubGrid3D L)
  have hL1_ge : 3 ≤ L 1 := hLs 0
  have hL2_ge : 3 ≤ L 2 := hLs 1
  have hL3_ge : 3 ≤ L 3 := hLs 2
  have hcard_r : r = (L 1 / 2) * (L 2 * (L 3 / 2)) := by
    dsimp only [r, SubGrid3D]; simp [Fintype.card_prod]
  have hvol_le : L 1 * L 2 * L 3 ≤ 9 * r := by
    rw [hcard_r]
    have h1 : L 1 ≤ 3 * (L 1 / 2) := by omega
    have h3 : L 3 ≤ 3 * (L 3 / 2) := by omega
    calc
      L 1 * L 2 * L 3 ≤ (3 * (L 1 / 2)) * L 2 * (3 * (L 3 / 2)) :=
        Nat.mul_le_mul (Nat.mul_le_mul_right (L 2) h1) h3
      _ = 9 * ((L 1 / 2) * (L 2 * (L 3 / 2))) := by ring
  let V3_nat : ℕ := L 1 * L 2 * L 3
  let V3 : ℝ := (V3_nat : ℝ)
  have hV3_pos : 0 < V3 := by
    dsimp only [V3, V3_nat]; positivity
  have hsqrt_pos : 0 < Real.sqrt V3 := Real.sqrt_pos.mpr hV3_pos
  have hlinks_disj : ∀ a b : Fin r, a ≠ b →
      links a ≠ links b ∧ sharedIncidentPlaquettes (links a) (links b) = ∅ := by
    intro a b hab
    exact subGridAnchorLink_plaquetteDisjoint τ (fun h => hab (eqSub.symm.injective h))
  let Idx := Spatial3D L × CloverIdx
  let ps : Idx → Plaquette4D L := fun yc =>
    timeShiftPlaquette_zm τ (zeroSliceCloverPlaquette (embedZeroSliceSite yc.1) yc.2)
  let w₀ : ℝ := 1 / (12 * Real.sqrt V3)
  let S : Fin r → Finset Idx := fun a =>
    Finset.univ.filter (fun yc : Idx => links a ∈ boundaryFinset (ps yc))
  have hS_disj : ∀ a b : Fin r, a ≠ b → Disjoint (S a) (S b) := by
    intro a b hab
    rw [Finset.disjoint_left]
    intro yc hyca hycb
    rw [Finset.mem_filter] at hyca hycb
    have hmem : ps yc ∈ sharedIncidentPlaquettes (links a) (links b) := by
      rw [sharedIncidentPlaquettes, Finset.mem_filter, incidentPlaquettes, Finset.mem_filter]
      exact ⟨⟨Finset.mem_univ _, hyca.2⟩, hycb.2⟩
    rw [(hlinks_disj a b hab).2] at hmem
    exact Finset.notMem_empty _ hmem
  let S_rem : Finset Idx := Finset.univ \ (Finset.univ.biUnion S)
  let fs : Fin r → GaugeConfig N L → ℝ := fun a U =>
    c_zm * ∑ yc ∈ S a, w₀ * (((plaquetteHolonomy U (ps yc)).1.trace.re) / (N : ℝ))
  let f₀ : GaugeConfig N L → ℝ := fun U =>
    c_zm * (∑ yc ∈ S_rem, w₀ * (((plaquetteHolonomy U (ps yc)).1.trace.re) / (N : ℝ))) + c₀
  have hfs_cont : ∀ a : Fin r, Continuous (fs a) := fun a =>
    continuous_const.mul (continuous_finsetSum _ fun yc _ =>
      continuous_const.mul
        ((Complex.continuous_re.comp
          ((continuous_plaquetteHolonomy (ps yc)).subtype_val.matrix_trace)).div_const _))
  have hf₀_cont : Continuous f₀ :=
    (continuous_const.mul (continuous_finsetSum _ fun yc _ =>
      continuous_const.mul
        ((Complex.continuous_re.comp
          ((continuous_plaquetteHolonomy (ps yc)).subtype_val.matrix_trace)).div_const _))).add
      continuous_const
  have hplaq_upd_notMem : ∀ (p : Plaquette4D L) (e : Link4D L), e ∉ boundaryFinset p →
      ∀ (U : GaugeConfig N L) (V : SUN N),
        plaquetteHolonomy (Function.update U e V) p = plaquetteHolonomy U p := by
    intro p e hnot U V
    have hnot0 : (p.1.1, p.1.2.1) ≠ e := fun h =>
      hnot (Finset.mem_image.mpr ⟨0, Finset.mem_univ 0, h⟩)
    have hnot1 : (shiftSite p.1.1 p.1.2.1, p.1.2.2) ≠ e := fun h =>
      hnot (Finset.mem_image.mpr ⟨1, Finset.mem_univ 1, h⟩)
    have hnot2 : (shiftSite p.1.1 p.1.2.2, p.1.2.1) ≠ e := fun h =>
      hnot (Finset.mem_image.mpr ⟨2, Finset.mem_univ 2, h⟩)
    have hnot3 : (p.1.1, p.1.2.2) ≠ e := fun h =>
      hnot (Finset.mem_image.mpr ⟨3, Finset.mem_univ 3, h⟩)
    unfold plaquetteHolonomy
    rw [Function.update_of_ne hnot0, Function.update_of_ne hnot1,
      Function.update_of_ne hnot2, Function.update_of_ne hnot3]
  have hfs_indep : ∀ a b : Fin r, a ≠ b →
      ∀ (U : GaugeConfig N L) (V : SUN N), fs a (Function.update U (links b) V) = fs a U := by
    intro a b hab U V
    dsimp only [fs]; refine congrArg (c_zm * ·) (Finset.sum_congr rfl fun yc hyc => ?_)
    have hnotb : yc ∉ S b := Finset.disjoint_left.mp (hS_disj a b hab) hyc
    have hnot_mem : links b ∉ boundaryFinset (ps yc) :=
      fun hm => hnotb (Finset.mem_filter.mpr ⟨Finset.mem_univ yc, hm⟩)
    rw [hplaq_upd_notMem (ps yc) (links b) hnot_mem U V]
  have hf₀_indep : ∀ b : Fin r,
      ∀ (U : GaugeConfig N L) (V : SUN N), f₀ (Function.update U (links b) V) = f₀ U := by
    intro b U V
    dsimp only [f₀]; refine congrArg (fun t => c_zm * t + c₀) (Finset.sum_congr rfl fun yc hyc => ?_)
    rw [Finset.mem_sdiff, Finset.mem_biUnion] at hyc
    have hnot_mem : links b ∉ boundaryFinset (ps yc) := fun hm =>
      hyc.2 ⟨b, Finset.mem_univ b, Finset.mem_filter.mpr ⟨Finset.mem_univ yc, hm⟩⟩
    rw [hplaq_upd_notMem (ps yc) (links b) hnot_mem U V]
  have hH_sum : (fun U : GaugeConfig N L => (∑ a : Fin r, fs a U) + f₀ U) = H := by
    funext U
    dsimp only [fs, f₀, H, sliceZeroMomentumOctahedralClover, sliceOctahedralScalarPlaquette,
      zeroSliceOctahedralScalarPlaquette]
    have hbi : (∑ a : Fin r,
        ∑ yc ∈ S a, w₀ * (((plaquetteHolonomy U (ps yc)).1.trace.re) / (N : ℝ))) =
        ∑ yc ∈ Finset.univ.biUnion S,
          w₀ * (((plaquetteHolonomy U (ps yc)).1.trace.re) / (N : ℝ)) :=
      (Finset.sum_biUnion fun a _ b _ hab => hS_disj a b hab).symm
    rw [← Finset.mul_sum, hbi]
    have htot : (∑ yc ∈ Finset.univ.biUnion S,
          w₀ * (((plaquetteHolonomy U (ps yc)).1.trace.re) / (N : ℝ))) +
        (∑ yc ∈ S_rem,
          w₀ * (((plaquetteHolonomy U (ps yc)).1.trace.re) / (N : ℝ))) =
        ∑ yc : Idx, w₀ * (((plaquetteHolonomy U (ps yc)).1.trace.re) / (N : ℝ)) := by
      dsimp only [S_rem]; rw [add_comm]; exact Finset.sum_sdiff (Finset.subset_univ _)
    have hlin : c_zm * (∑ yc ∈ Finset.univ.biUnion S,
          w₀ * (((plaquetteHolonomy U (ps yc)).1.trace.re) / (N : ℝ))) +
        (c_zm * (∑ yc ∈ S_rem,
          w₀ * (((plaquetteHolonomy U (ps yc)).1.trace.re) / (N : ℝ))) + c₀) =
        c_zm * (∑ yc : Idx, w₀ * (((plaquetteHolonomy U (ps yc)).1.trace.re) / (N : ℝ))) + c₀ := by
      rw [← htot]; ring
    rw [hlin]
    refine congrArg (fun t => c_zm * t + c₀) ?_
    rw [Fintype.sum_prod_type]
    dsimp only [ps]
    simp_rw [← plaquetteHolonomy_timeShiftConfig_zm]
    have hpt : ∀ y : Spatial3D L,
        (∑ x : CloverIdx, w₀ *
          (((plaquetteHolonomy (timeShiftConfig τ U)
            (zeroSliceCloverPlaquette (embedZeroSliceSite y) x)).1.trace.re) / (N : ℝ))) =
        (1 / Real.sqrt V3) *
          ((∑ c : CloverIdx,
            ((plaquetteHolonomy (timeShiftConfig τ U)
              (zeroSliceCloverPlaquette (embedZeroSliceSite y) c)).1.trace.re)) /
            (12 * (N : ℝ))) := by
      intro y
      rw [← Finset.mul_sum, ← Finset.sum_div]
      dsimp only [w₀]
      field_simp [hNr, ne_of_gt hsqrt_pos]
    rw [Finset.sum_congr rfl (fun y _ => hpt y), ← Finset.mul_sum]
  have hadd := pastLinkGibbsFluctSum_eq_sum_of_plaquetteDisjoint links fs f₀ β
    hfs_cont hf₀_cont hlinks_disj hfs_indep hf₀_indep
  rw [hH_sum] at hadd
  let den_β : ℝ := 288 * (N : ℝ) ^ 2 * β ^ 2
  have hden_pos : 0 < den_β := by dsimp only [den_β]; positivity
  have hlink_ge : ∀ a : Fin r,
      (((N : ℝ) ^ 2 - 1) * c_zm ^ 2) / (576 * V3 * den_β) ≤
        wilsonExpectation N L β
          (fun U => (fs a U - linkGibbsUpdate (links a) β (fs a) U) ^ 2) := by
    intro a
    let w_a : Idx → ℝ := fun yc => if links a ∈ boundaryFinset (ps yc) then c_zm * w₀ else 0
    have hfs_eq : (fun U : GaugeConfig N L =>
        (∑ yc : Idx, w_a yc * (((plaquetteHolonomy U (ps yc)).1.trace.re) / (N : ℝ))) + 0) =
        fs a := by
      funext U
      dsimp only [w_a, fs]
      rw [add_zero, Finset.mul_sum]
      simp_rw [ite_mul, zero_mul]
      rw [← Finset.sum_filter]
      exact Finset.sum_congr rfl fun _ _ => mul_assoc _ _ _
    have hds := linkGibbsUpdate_fluct_indexedPlaquette_ge_inv_beta_sq
      hN hL hβ_pos (links a) ps w_a 0
    dsimp only at hds
    have hrhs_eq : (fun U : GaugeConfig N L =>
        ((∑ yc : Idx, w_a yc * (((plaquetteHolonomy U (ps yc)).1.trace.re) / (N : ℝ))) + 0 -
          linkGibbsUpdate (links a) β
            (fun W => (∑ yc : Idx,
              w_a yc * (((plaquetteHolonomy W (ps yc)).1.trace.re) / (N : ℝ))) + 0) U) ^ 2) =
        fun U => (fs a U - linkGibbsUpdate (links a) β (fs a) U) ^ 2 := by
      funext U
      rw [hfs_eq, ← congrFun hfs_eq U]
    rw [hrhs_eq] at hds
    let y₀ : Spatial3D L := subGridToSpatial3D (eqSub.symm a)
    let c₀_cl : CloverIdx := (⟨(0, 1), by decide⟩, false, false)
    let yc₀ : Idx := (y₀, c₀_cl)
    have hyc₀_mem : yc₀ ∈ S a := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      exact anchor_mem_c0_zm τ (embedZeroSliceSite y₀)
    have hsum_w : (∑ yc ∈ Finset.univ.filter (fun yc : Idx => links a ∈ boundaryFinset (ps yc)),
        w_a yc * wilsonExpectation N L β
          (fun U => ((plaquetteHolonomy U (ps yc)).1.trace.re) / (N : ℝ))) =
        (c_zm * w₀) * ∑ yc ∈ S a,
          wilsonExpectation N L β
            (fun U => ((plaquetteHolonomy U (ps yc)).1.trace.re) / (N : ℝ)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun yc hyc => ?_
      have hm : links a ∈ boundaryFinset (ps yc) := (Finset.mem_filter.mp hyc).2
      simp [w_a, hm]
    have hsum_ge_half : (1 / 2 : ℝ) ≤ ∑ yc ∈ S a,
        wilsonExpectation N L β
          (fun U => ((plaquetteHolonomy U (ps yc)).1.trace.re) / (N : ℝ)) := by
      calc
        (1 / 2 : ℝ) ≤ wilsonExpectation N L β
            (fun U => ((plaquetteHolonomy U (ps yc₀)).1.trace.re) / (N : ℝ)) :=
          (hhalf L hβ (ps yc₀)).1
        _ ≤ ∑ yc ∈ S a, wilsonExpectation N L β
            (fun U => ((plaquetteHolonomy U (ps yc)).1.trace.re) / (N : ℝ)) :=
          Finset.single_le_sum
            (f := fun yc => wilsonExpectation N L β
              (fun U => ((plaquetteHolonomy U (ps yc)).1.trace.re) / (N : ℝ)))
            (fun yc _ => le_trans (by norm_num : (0 : ℝ) ≤ 1 / 2) (hhalf L hβ (ps yc)).1)
            hyc₀_mem
    have hsq_ge : c_zm ^ 2 / (576 * V3) ≤
        (∑ yc ∈ Finset.univ.filter (fun yc : Idx => links a ∈ boundaryFinset (ps yc)),
          w_a yc * wilsonExpectation N L β
            (fun U => ((plaquetteHolonomy U (ps yc)).1.trace.re) / (N : ℝ))) ^ 2 := by
      rw [hsum_w, mul_pow]
      have hw0_sq : (c_zm * w₀) ^ 2 = c_zm ^ 2 / (144 * V3) := by
        dsimp only [w₀]; rw [mul_pow, div_pow, one_pow, mul_pow, Real.sq_sqrt (le_of_lt hV3_pos)]
        ring
      rw [hw0_sq]
      have hhalf_sq : (1 / 4 : ℝ) ≤
          (∑ yc ∈ S a, wilsonExpectation N L β
            (fun U => ((plaquetteHolonomy U (ps yc)).1.trace.re) / (N : ℝ))) ^ 2 := by
        nlinarith
      calc
        c_zm ^ 2 / (576 * V3) = (c_zm ^ 2 / (144 * V3)) * (1 / 4 : ℝ) := by ring
        _ ≤ (c_zm ^ 2 / (144 * V3)) * (∑ yc ∈ S a, wilsonExpectation N L β
              (fun U => ((plaquetteHolonomy U (ps yc)).1.trace.re) / (N : ℝ))) ^ 2 :=
            mul_le_mul_of_nonneg_left hhalf_sq (by positivity)
    have hfrac_le :
        (((N : ℝ) ^ 2 - 1) * c_zm ^ 2) / (576 * V3 * den_β) ≤
          (((N : ℝ) ^ 2 - 1) *
            (∑ yc ∈ Finset.univ.filter (fun yc : Idx => links a ∈ boundaryFinset (ps yc)),
              w_a yc * wilsonExpectation N L β
                (fun U => ((plaquetteHolonomy U (ps yc)).1.trace.re) / (N : ℝ))) ^ 2) / den_β := by
      have h1 : (((N : ℝ) ^ 2 - 1) * c_zm ^ 2) / (576 * V3 * den_β) =
          (((N : ℝ) ^ 2 - 1) * (c_zm ^ 2 / (576 * V3))) / den_β := by
        field_simp [ne_of_gt hV3_pos, ne_of_gt hden_pos]
      rw [h1]
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hsq_ge (le_of_lt hN2_sub_pos)) (le_of_lt hden_pos)
    exact hfrac_le.trans hds
  rw [hadd]
  have hsum_r : (r : ℝ) * ((((N : ℝ) ^ 2 - 1) * c_zm ^ 2) / (576 * V3 * den_β)) ≤
      ∑ a : Fin r,
        wilsonExpectation N L β
          (fun U => (fs a U - linkGibbsUpdate (links a) β (fs a) U) ^ 2) := by
    simpa [nsmul_eq_mul] using Finset.sum_le_sum fun a (_ : a ∈ Finset.univ) => hlink_ge a
  have hv_real : V3 ≤ 9 * (r : ℝ) := by
    dsimp only [V3, V3_nat]; exact_mod_cast hvol_le
  have hr_pos : (0 : ℝ) < (r : ℝ) := by linarith
  have hcancel : (((N : ℝ) ^ 2 - 1) * c_zm ^ 2) / (1492992 * (N : ℝ) ^ 2 * β ^ 2) ≤
      (r : ℝ) * ((((N : ℝ) ^ 2 - 1) * c_zm ^ 2) / (576 * V3 * den_β)) := by
    have h1 : (((N : ℝ) ^ 2 - 1) * c_zm ^ 2) / (576 * (9 * (r : ℝ)) * den_β) ≤
        (((N : ℝ) ^ 2 - 1) * c_zm ^ 2) / (576 * V3 * den_β) := by
      by_cases hcz : c_zm = 0
      · subst hcz; simp
      · have hnum_pos : 0 < ((N : ℝ) ^ 2 - 1) * c_zm ^ 2 :=
          mul_pos hN2_sub_pos (sq_pos_of_ne_zero hcz)
        exact div_le_div_of_nonneg_left (le_of_lt hnum_pos) (by positivity)
          (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hv_real (by norm_num)) (le_of_lt hden_pos))
    calc
      (((N : ℝ) ^ 2 - 1) * c_zm ^ 2) / (1492992 * (N : ℝ) ^ 2 * β ^ 2)
          = (r : ℝ) * ((((N : ℝ) ^ 2 - 1) * c_zm ^ 2) / (576 * (9 * (r : ℝ)) * den_β)) := by
            dsimp only [den_β]; field_simp [ne_of_gt hr_pos, hNr, ne_of_gt hβ_pos]; ring
      _ ≤ (r : ℝ) * ((((N : ℝ) ^ 2 - 1) * c_zm ^ 2) / (576 * V3 * den_β)) :=
            mul_le_mul_of_nonneg_left h1 (le_of_lt hr_pos)
  exact hcancel.trans hsum_r

/-- **Sharp `Ω(β⁻²)` All-`SU(N)` (`N ≥ 2`), 4D-Volume-Uniform, `N`-Uniform, `1 / (L_1 L_2 L_3)`-Free
Conditional-Gibbs, One- and Multi-Rung Folded-Transfer, and Equal-Time Spatial Connected-Correlator
Susceptibility Coercivity for the Zero-Momentum (`p = 0`, `A_1^{++}`) `O_h`-Clover Slice Observable**:
Upgrades `weakCoupling_extensive_zeroMomentum_octahedralClover_inv_beta_cube` from `Ω(β⁻³)` to
sharp **`Ω(β⁻²)`** via `linkGibbsUpdate_fluct_indexedPlaquette_ge_inv_beta_sq` and expresses the
required susceptibility upper bound explicitly via
`wilsonVariance_sliceZeroMomentumOctahedralClover_eq_sum_spatialCov` as the 3D spatial sum of
equal-time connected `O_h`-clover correlators
`χ_{A_1^{++}}(N, L, β) = ∑_{y ∈ Λ_3} Cov_β(P_oct(0, 0), P_oct(0, y))`:
1. Unconditional absolute lower bound (no `e^{-12β}`, no `1 / V_3`, `N`-uniform prefactor):
   `((N² - 1) * c_zm²) / (1492992 * N² * β²) ≤ pastLinkGibbsFluctSum N L es_sub β H ≤
    ⟨(H - blockFoldedTransfer M k β ℓ H)²⟩_β ≤ Var_β(H) = c_zm² * ∑_y Cov_β(P_oct(0, 0), P_oct(0, y))`;
2. Conditional variance-ratio contraction: whenever the equal-time connected-correlator sum obeys
   `∑_y Cov_β(P_oct(0, 0), P_oct(0, y)) ≤ χ_max` (`χ_max > 0`),
   `((N² - 1) / (1492992 * N² * χ_max * β²)) * Var_β(H) ≤ pastLinkGibbsFluctSum N L es_sub β H ≤
    ⟨(H - blockFoldedTransfer M k β ℓ H)²⟩_β`. -/
theorem weakCoupling_extensive_zeroMomentum_octahedralClover_inv_beta_sq
    {N : ℕ} (hN : 2 ≤ N) :
    ∃ β₀ : ℝ, 0 < β₀ ∧
      ∀ (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)] {M k ℓ : ℕ},
        L 0 = 2 * M → 1 ≤ ℓ → k + ℓ ≤ M → (∀ i : Fin 3, 3 ≤ L i.succ) →
          ∀ {β : ℝ}, β₀ ≤ β →
            ∀ (c_zm c₀ : ℝ),
              let τ : ZMod (L 0) := ((k : ℕ) : ZMod (L 0))
              let H : GaugeConfig N L → ℝ :=
                fun U => c_zm * sliceZeroMomentumOctahedralClover τ U + c₀
              ∃ es_sub : List (Link4D L),
                (∀ e ∈ es_sub, IsFoldedBoundarySpatialLink M k e) ∧
                L 1 * L 2 * L 3 ≤ 9 * es_sub.length ∧
                (((N : ℝ) ^ 2 - 1) * c_zm ^ 2) / (1492992 * (N : ℝ) ^ 2 * β ^ 2) ≤
                  pastLinkGibbsFluctSum N L es_sub β H ∧
                pastLinkGibbsFluctSum N L es_sub β H ≤
                  wilsonExpectation N L β
                    (fun U => (H U - blockFoldedTransfer M k β ℓ H U) ^ 2) ∧
                wilsonExpectation N L β
                    (fun U => (H U - blockFoldedTransfer M k β ℓ H U) ^ 2) ≤
                  wilsonVariance N L β H ∧
                wilsonVariance N L β H =
                  c_zm ^ 2 * ∑ y : ZMod (L 1) × ZMod (L 2) × ZMod (L 3),
                    wilsonCovariance N L β
                      (sliceOctahedralScalarPlaquette (0 : ZMod (L 0)) (embedZeroSliceSite 0))
                      (sliceOctahedralScalarPlaquette (0 : ZMod (L 0)) (embedZeroSliceSite y)) ∧
                (∀ {χ_max : ℝ}, 0 < χ_max →
                  (∑ y : ZMod (L 1) × ZMod (L 2) × ZMod (L 3),
                    wilsonCovariance N L β
                      (sliceOctahedralScalarPlaquette (0 : ZMod (L 0)) (embedZeroSliceSite 0))
                      (sliceOctahedralScalarPlaquette (0 : ZMod (L 0)) (embedZeroSliceSite y))) ≤ χ_max →
                    (((N : ℝ) ^ 2 - 1) / (1492992 * (N : ℝ) ^ 2 * χ_max * β ^ 2)) *
                      wilsonVariance N L β H ≤
                        pastLinkGibbsFluctSum N L es_sub β H ∧
                    wilsonVariance N L β (blockFoldedTransfer M k β ℓ H) ≤
                      (1 - ((N : ℝ) ^ 2 - 1) / (1492992 * (N : ℝ) ^ 2 * χ_max * β ^ 2)) *
                        wilsonVariance N L β H) := by
  have hN1 : 1 ≤ N := by omega
  have hNr_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hN2_sub_pos : (0 : ℝ) < (N : ℝ) ^ 2 - 1 := by
    have h2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    nlinarith
  rcases exists_beta_individualPlaquette_ge_half (N := N) hN1 with ⟨β₀, hβ₀_pos, hhalf⟩
  refine ⟨β₀, hβ₀_pos, ?_⟩
  intro L _ M k ℓ heven hℓ hkℓ hLs β hβ c_zm c₀ τ H
  have hL0 : 2 ≤ L 0 := by omega
  have hβ_pos : 0 < β := lt_of_lt_of_le hβ₀_pos hβ
  have hτ_val : τ.val = k := ZMod.val_natCast_of_lt (by omega)
  let eqSub : SubGrid3D L ≃ Fin (Fintype.card (SubGrid3D L)) := Fintype.equivFin (SubGrid3D L)
  let r : ℕ := Fintype.card (SubGrid3D L)
  let links : Fin r → Link4D L := fun a => subGridAnchorLink τ (eqSub.symm a)
  let es_sub : List (Link4D L) := List.ofFn links
  have hes_len : es_sub.length = r := List.length_ofFn
  have hL1_ge : 3 ≤ L 1 := hLs 0
  have hL2_ge : 3 ≤ L 2 := hLs 1
  have hL3_ge : 3 ≤ L 3 := hLs 2
  have hcard_r : r = (L 1 / 2) * (L 2 * (L 3 / 2)) := by
    dsimp only [r, SubGrid3D]; simp [Fintype.card_prod]
  have hvol_le : L 1 * L 2 * L 3 ≤ 9 * es_sub.length := by
    rw [hes_len, hcard_r]
    have h1 : L 1 ≤ 3 * (L 1 / 2) := by omega
    have h3 : L 3 ≤ 3 * (L 3 / 2) := by omega
    calc
      L 1 * L 2 * L 3 ≤ (3 * (L 1 / 2)) * L 2 * (3 * (L 3 / 2)) :=
        Nat.mul_le_mul (Nat.mul_le_mul_right (L 2) h1) h3
      _ = 9 * ((L 1 / 2) * (L 2 * (L 3 / 2))) := by ring
  have hes_bd : ∀ e ∈ es_sub, IsFoldedBoundarySpatialLink M k e := by
    intro e he
    rcases List.mem_ofFn.mp he with ⟨a, rfl⟩
    rcases subGridAnchorLink_apply τ (eqSub.symm a) with ⟨hd, h0, _, _, _⟩
    refine ⟨by rw [hd]; decide, Or.inl ?_⟩
    rw [h0, hτ_val]
  have hfluct_ge :
      (((N : ℝ) ^ 2 - 1) * c_zm ^ 2) / (1492992 * (N : ℝ) ^ 2 * β ^ 2) ≤
        pastLinkGibbsFluctSum N L es_sub β H :=
    subGrid_fluct_zeroMomentum_inv_beta_sq_p21 hN hhalf hL0 hLs hβ_pos hβ τ c_zm c₀
  have hO_cont : ∀ σ : ZMod (L 0), Continuous (sliceZeroMomentumOctahedralClover (N := N) σ) := by
    intro σ
    unfold sliceZeroMomentumOctahedralClover
    refine continuous_const.mul (continuous_finsetSum _ fun y _ => ?_)
    exact (continuous_zeroSliceOctahedralScalarPlaquette _).comp (continuous_timeShiftConfig σ)
  have hH_cont : Continuous H := (continuous_const.mul (hO_cont τ)).add continuous_const
  have hH_past : ∀ U₁ U₂ : GaugeConfig N L,
      (∀ e : Link4D L, IsPastFoldedLink M k e → U₁ e = U₂ e) → H U₁ = H U₂ := by
    intro U₁ U₂ heq
    dsimp only [H]
    refine congrArg (fun t => c_zm * t + c₀) ?_
    unfold sliceZeroMomentumOctahedralClover
    refine congrArg ((1 / Real.sqrt ((L 1 * L 2 * L 3 : ℕ) : ℝ)) * ·)
      (Finset.sum_congr rfl fun y _ => ?_)
    unfold sliceOctahedralScalarPlaquette
    refine isZeroSliceSpatialObservable_zeroSliceOctahedralScalarPlaquette _ _ _ ?_
    intro ⟨z, μ⟩ hμ hz0
    dsimp only at hμ hz0
    rw [timeShiftConfig_apply, timeShiftConfig_apply]
    refine heq (timeShiftSite τ z, μ) (IsFoldedBoundarySpatialLink.isPastFoldedLink ⟨hμ, Or.inl ?_⟩)
    dsimp only; simp [timeShiftSite, hz0, hτ_val]
  set m : ℕ := k + ℓ - 1
  have hm_lt : m < M := by omega
  have hH_suppm : ∀ U₁ U₂ : GaugeConfig N L,
      (∀ e : Link4D L, IsPastFoldedLink M m e → U₁ e = U₂ e) → H U₁ = H U₂ :=
    fun _ _ heq => hH_past _ _ fun e he => heq e (IsPastFoldedLink.mono (by omega : k ≤ m) he)
  have hes_m : ∀ e ∈ es_sub, IsPastFoldedLink M m e :=
    fun e he => IsPastFoldedLink.mono (by omega : k ≤ m) (hes_bd e he).isPastFoldedLink
  have hdecomp := wilsonExpectation_foldedCondVariance_eq_pastLinkGibbsFluctSum
    heven hm_lt es_sub hes_m β hH_cont hH_suppm
  rw [wilsonExpectation_foldedCondVariance_eq heven hm_lt β hH_cont hH_suppm,
    ← blockFoldedTransfer_eq_foldedTransfer_last heven hℓ hkℓ β hH_cont hH_past] at hdecomp
  have hres_nn : 0 ≤ wilsonExpectation N L β
      (fun U => (pastLinkGibbsSweep es_sub β H U - blockFoldedTransfer M k β ℓ H U) ^ 2) := by
    unfold wilsonExpectation
    exact div_nonneg
      (integral_nonneg fun U =>
        mul_nonneg (sq_nonneg _) (le_of_lt (boltzmannWeight_pos β U)))
      (le_of_lt (partitionFunction_pos N L β))
  have hfluct_le_block :
      pastLinkGibbsFluctSum N L es_sub β H ≤
        wilsonExpectation N L β (fun U => (H U - blockFoldedTransfer M k β ℓ H U) ^ 2) := by
    rw [hdecomp]; exact le_add_of_nonneg_right hres_nn
  have hpyth : wilsonExpectation N L β (fun U => (H U - blockFoldedTransfer M k β ℓ H U) ^ 2) +
      wilsonVariance N L β (blockFoldedTransfer M k β ℓ H) =
      wilsonVariance N L β H := by
    rw [blockFoldedTransfer_eq_foldedTransfer_last heven hℓ hkℓ β hH_cont hH_past]
    exact wilsonVariance_foldedTransfer_pythagoras heven hm_lt β hH_cont hH_suppm
  have hvar_T_nn : 0 ≤ wilsonVariance N L β (blockFoldedTransfer M k β ℓ H) := by
    unfold wilsonVariance wilsonExpectation
    exact div_nonneg
      (integral_nonneg fun U => mul_nonneg (sq_nonneg _) (le_of_lt (boltzmannWeight_pos β U)))
      (le_of_lt (partitionFunction_pos N L β))
  have hblock_le_var :
      wilsonExpectation N L β (fun U => (H U - blockFoldedTransfer M k β ℓ H U) ^ 2) ≤
        wilsonVariance N L β H := by linarith
  have hO_shift : sliceZeroMomentumOctahedralClover (N := N) τ =
      fun U => sliceZeroMomentumOctahedralClover (0 : ZMod (L 0)) (timeShiftConfig τ U) := by
    funext U
    unfold sliceZeroMomentumOctahedralClover sliceOctahedralScalarPlaquette
    simp only [timeShiftConfig_zero]
  have hvar_Oτ : wilsonVariance N L β (sliceZeroMomentumOctahedralClover τ) =
      wilsonVariance N L β (sliceZeroMomentumOctahedralClover (0 : ZMod (L 0))) := by
    rw [hO_shift]
    exact wilsonVariance_timeShiftConfig β τ (sliceZeroMomentumOctahedralClover (0 : ZMod (L 0)))
  have hvar_H_eq : wilsonVariance N L β H =
      c_zm ^ 2 * ∑ y : ZMod (L 1) × ZMod (L 2) × ZMod (L 3),
        wilsonCovariance N L β
          (sliceOctahedralScalarPlaquette (0 : ZMod (L 0)) (embedZeroSliceSite 0))
          (sliceOctahedralScalarPlaquette (0 : ZMod (L 0)) (embedZeroSliceSite y)) := by
    have hmeanH : wilsonExpectation N L β H =
        c_zm * wilsonExpectation N L β (sliceZeroMomentumOctahedralClover τ) + c₀ := by
      have hfn : H = fun U => c_zm * sliceZeroMomentumOctahedralClover τ U + c₀ := rfl
      rw [hfn, wilsonExpectation_add β
          (f := fun U => c_zm * sliceZeroMomentumOctahedralClover τ U) (g := fun _ => c₀)
          (continuous_const.mul (hO_cont τ)) continuous_const,
        wilsonExpectation_const_mul, wilsonExpectation_const]
    have hbase : wilsonVariance N L β H =
        c_zm ^ 2 * wilsonVariance N L β (sliceZeroMomentumOctahedralClover τ) := by
      unfold wilsonVariance
      rw [hmeanH, ← wilsonExpectation_const_mul (c := c_zm ^ 2)]
      refine congrArg (wilsonExpectation N L β) (funext fun U => ?_)
      dsimp only [H]; ring
    rw [hbase, hvar_Oτ, wilsonVariance_sliceZeroMomentumOctahedralClover_eq_sum_spatialCov β 0]
  refine ⟨es_sub, hes_bd, hvol_le, hfluct_ge, hfluct_le_block, hblock_le_var, hvar_H_eq, ?_⟩
  intro χ_max hχ_pos hχ_bd
  have hvar_H_le : wilsonVariance N L β H ≤ χ_max * c_zm ^ 2 := by
    rw [hvar_H_eq, mul_comm]
    exact mul_le_mul_of_nonneg_right hχ_bd (sq_nonneg c_zm)
  have hratio_var :
      (((N : ℝ) ^ 2 - 1) / (1492992 * (N : ℝ) ^ 2 * χ_max * β ^ 2)) * wilsonVariance N L β H ≤
        pastLinkGibbsFluctSum N L es_sub β H := by
    calc
      (((N : ℝ) ^ 2 - 1) / (1492992 * (N : ℝ) ^ 2 * χ_max * β ^ 2)) * wilsonVariance N L β H
          ≤ (((N : ℝ) ^ 2 - 1) / (1492992 * (N : ℝ) ^ 2 * χ_max * β ^ 2)) * (χ_max * c_zm ^ 2) :=
            mul_le_mul_of_nonneg_left hvar_H_le (by positivity)
      _ = (((N : ℝ) ^ 2 - 1) * c_zm ^ 2) / (1492992 * (N : ℝ) ^ 2 * β ^ 2) := by
            field_simp [ne_of_gt hχ_pos, ne_of_gt hNr_pos, ne_of_gt hβ_pos]
      _ ≤ pastLinkGibbsFluctSum N L es_sub β H := hfluct_ge
  refine ⟨hratio_var, ?_⟩
  have h1 := hratio_var.trans hfluct_le_block
  linarith

/-- **Time-Evolved Iterated-Rung Variance-Loss Product & Exact UV-vs-IR Per-Rung Retention**:
Tracks the variance of `blockFoldedTransfer M k β j h` across rungs `0 ≤ j < ℓ` using the
orthogonal rung decomposition and one-step Pythagoras identity:
1. Exact additive variance-drop telescoping:
   `Var_β(T_ℓ h) + ∑_{j=0}^{ℓ-1} ⟨(T_j h - T_{j+1} h)²⟩_β = Var_β(h)`, with each rung loss
   lower-bounded with prefactor `1` by `pastLinkGibbsFluctSum N L (es_j) β (T_j h)` for any
   `es_j ⊆ IsPastFoldedLink M (k + j)`;
2. Rung-dependent multiplicative contraction: if each rung `j < ℓ` obeys a (possibly rung-dependent)
   floor `η j * Var_β(T_j h) ≤ pastLinkGibbsFluctSum N L (es_j) β (T_j h)` (`0 ≤ η j ≤ 1`), then
   `Var_β(T_ℓ h) ≤ (∏_{j=0}^{ℓ-1} (1 - η j)) * Var_β(h)`, cleanly separating the `j = 0` equal-time
   UV rung (`η 0 = Ω((1 + β)⁻²)`) from the `j ≥ 1` time-evolved IR rungs `T_j h`. -/
theorem blockFoldedTransfer_iterated_rungLoss_product
    {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] {M k ℓ : ℕ}
    (heven : L 0 = 2 * M) (hkℓ : k + ℓ ≤ M) (β : ℝ)
    {h : GaugeConfig N L → ℝ} (hh_cont : Continuous h)
    (hh_past : ∀ U₁ U₂ : GaugeConfig N L,
      (∀ e : Link4D L, IsPastFoldedLink M k e → U₁ e = U₂ e) → h U₁ = h U₂)
    (es_rung : ℕ → List (Link4D L))
    (hes_rung : ∀ j < ℓ, ∀ e ∈ es_rung j, IsPastFoldedLink M (k + j) e) :
    let T : ℕ → GaugeConfig N L → ℝ := fun j => blockFoldedTransfer M k β j h
    wilsonVariance N L β (T ℓ) +
        ∑ j ∈ Finset.range ℓ, wilsonExpectation N L β (fun U => (T j U - T (j + 1) U) ^ 2) =
      wilsonVariance N L β h ∧
    (∀ j < ℓ,
      pastLinkGibbsFluctSum N L (es_rung j) β (T j) ≤
        wilsonExpectation N L β (fun U => (T j U - T (j + 1) U) ^ 2)) ∧
    (∀ η : ℕ → ℝ,
      (∀ j < ℓ, 0 ≤ η j ∧ η j ≤ 1 ∧
        η j * wilsonVariance N L β (T j) ≤ pastLinkGibbsFluctSum N L (es_rung j) β (T j)) →
      wilsonVariance N L β (T ℓ) ≤
        (∏ j ∈ Finset.range ℓ, (1 - η j)) * wilsonVariance N L β h) := by
  intro T
  have hT_struct : ∀ j : ℕ, k + j ≤ M →
      Continuous (T j) ∧
      (k + j < M → ∀ U₁ U₂ : GaugeConfig N L,
        (∀ e : Link4D L, IsPastFoldedLink M (k + j) e → U₁ e = U₂ e) → T j U₁ = T j U₂) := by
    intro j
    induction j with
    | zero =>
      intro _
      exact ⟨hh_cont, fun _ U₁ U₂ heq => hh_past U₁ U₂ (by simpa using heq)⟩
    | succ r ih =>
      intro hkr1
      have hkr : k + r < M := by omega
      obtain ⟨hcont_r, _⟩ := ih (le_of_lt hkr)
      refine ⟨continuous_foldedTransfer M (k + r) β hcont_r, fun _ U₁ U₂ heq => ?_⟩
      exact foldedTransfer_congr_succ heven hkr β _ (by simpa only [Nat.add_assoc] using heq)
  have hT_cont : ∀ j ≤ ℓ, Continuous (T j) := fun j hj => (hT_struct j (by omega)).1
  have hT_past : ∀ j < ℓ, ∀ U₁ U₂ : GaugeConfig N L,
      (∀ e : Link4D L, IsPastFoldedLink M (k + j) e → U₁ e = U₂ e) → T j U₁ = T j U₂ :=
    fun j hj => (hT_struct j (by omega)).2 (by omega)
  have hstep_pyth : ∀ j < ℓ,
      wilsonExpectation N L β (fun U => (T j U - T (j + 1) U) ^ 2) +
          wilsonVariance N L β (T (j + 1)) =
        wilsonVariance N L β (T j) := fun j hj =>
    wilsonVariance_foldedTransfer_pythagoras heven (by omega) β
      (hT_cont j (le_of_lt hj)) (hT_past j hj)
  have htele : ∀ n ≤ ℓ,
      wilsonVariance N L β (T n) +
        ∑ j ∈ Finset.range n, wilsonExpectation N L β (fun U => (T j U - T (j + 1) U) ^ 2) =
      wilsonVariance N L β h := by
    intro n hn
    induction n with
    | zero => simp [T, blockFoldedTransfer]
    | succ m ih =>
      have hp := hstep_pyth m (by omega)
      have hih := ih (by omega)
      rw [Finset.sum_range_succ]
      linarith
  have hrung_lb : ∀ j < ℓ,
      pastLinkGibbsFluctSum N L (es_rung j) β (T j) ≤
        wilsonExpectation N L β (fun U => (T j U - T (j + 1) U) ^ 2) := by
    intro j hj
    have hdecomp := wilsonExpectation_foldedCondVariance_eq_pastLinkGibbsFluctSum
      heven (by omega : k + j < M) (es_rung j) (hes_rung j hj) β
      (hT_cont j (le_of_lt hj)) (hT_past j hj)
    rw [wilsonExpectation_foldedCondVariance_eq heven (by omega : k + j < M) β
      (hT_cont j (le_of_lt hj)) (hT_past j hj)] at hdecomp
    have hres_nn : 0 ≤ wilsonExpectation N L β
        (fun U => (pastLinkGibbsSweep (es_rung j) β (T j) U - T (j + 1) U) ^ 2) := by
      unfold wilsonExpectation
      exact div_nonneg
        (integral_nonneg fun U => mul_nonneg (sq_nonneg _) (le_of_lt (boltzmannWeight_pos β U)))
        (le_of_lt (partitionFunction_pos N L β))
    change pastLinkGibbsFluctSum N L (es_rung j) β (T j) ≤
      wilsonExpectation N L β (fun U => (T j U - foldedTransfer M (k + j) β (T j) U) ^ 2)
    rw [hdecomp]
    exact le_add_of_nonneg_right hres_nn
  refine ⟨htele ℓ le_rfl, hrung_lb, ?_⟩
  intro η hη
  have hprod : ∀ n ≤ ℓ,
      wilsonVariance N L β (T n) ≤
        (∏ j ∈ Finset.range n, (1 - η j)) * wilsonVariance N L β h := by
    intro n hn
    induction n with
    | zero => simp [T, blockFoldedTransfer]
    | succ m ih =>
      have hm : m < ℓ := by omega
      rcases hη m hm with ⟨_, hη_le1, hη_lb⟩
      have hfluct := hη_lb.trans (hrung_lb m hm)
      have hstep_le : wilsonVariance N L β (T (m + 1)) ≤
          (1 - η m) * wilsonVariance N L β (T m) := by
        have hp := hstep_pyth m hm
        linarith
      rw [Finset.prod_range_succ, mul_comm (∏ j ∈ Finset.range m, (1 - η j)), mul_assoc]
      exact hstep_le.trans (mul_le_mul_of_nonneg_left (ih (by omega)) (by linarith))
  exact hprod ℓ le_rfl


/-! ## Section 6: `L²`-Self-Adjointness of `foldedTransfer`, Exact Midpoint Reflection Identity
`Var_β(T_j O) = C_O(2j)`, UV-vs-IR Rung-`j` Hankel-Defect Balance, and Unconditional `Ω(β⁻²)`
Positive-Time Glueball Correlator Drops -/

private theorem foldedTransfer_congr_comp_p22 {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (M k : ℕ) (β : ℝ) (h : GaugeConfig N L → ℝ) {U₁ U₂ : GaugeConfig N L}
    (heq : ∀ e : Link4D L, ¬IsPastFoldedLink M k e → U₁ e = U₂ e) :
    foldedTransfer M k β h U₁ = foldedTransfer M k β h U₂ := by
  have hext : extractCompCfg (M := M) (k := k) U₁ = extractCompCfg (M := M) (k := k) U₂ := by
    funext ec; exact heq ec.1 ec.2
  unfold foldedTransfer
  rw [hext]

private theorem wilsonExpectation_sub_p22 {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (β : ℝ) {f g : GaugeConfig N L → ℝ} (hf : Continuous f) (hg : Continuous g) :
    wilsonExpectation N L β (fun U => f U - g U) =
      wilsonExpectation N L β f - wilsonExpectation N L β g := by
  unfold wilsonExpectation
  have hfi : Integrable (fun U => f U * boltzmannWeight β U) (configHaar N L) :=
    (hf.mul (continuous_boltzmannWeight β)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hgi : Integrable (fun U => g U * boltzmannWeight β U) (configHaar N L) :=
    (hg.mul (continuous_boltzmannWeight β)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hpt : (fun U => (f U - g U) * boltzmannWeight β U) =
      fun U => f U * boltzmannWeight β U - g U * boltzmannWeight β U := by
    funext U; ring
  rw [hpt, integral_sub hfi hgi, sub_div]

private theorem wilsonExpectation_nonneg_p22 {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (β : ℝ) {f : GaugeConfig N L → ℝ} (hf : ∀ U, 0 ≤ f U) :
    0 ≤ wilsonExpectation N L β f := by
  unfold wilsonExpectation
  exact div_nonneg
    (integral_nonneg fun U => mul_nonneg (hf U) (le_of_lt (boltzmannWeight_pos β U)))
    (le_of_lt (partitionFunction_pos N L β))

private theorem wilsonCovariance_eq_mul_sub_p22 {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (β : ℝ) {f g : GaugeConfig N L → ℝ} (hf : Continuous f) (hg : Continuous g) :
    wilsonCovariance N L β f g =
      wilsonExpectation N L β (fun U => f U * g U) -
        wilsonExpectation N L β f * wilsonExpectation N L β g := by
  set μf := wilsonExpectation N L β f
  set μg := wilsonExpectation N L β g
  unfold wilsonCovariance
  have hpt : (fun U : GaugeConfig N L => (f U - μf) * (g U - μg)) =
      fun U => (f U * g U - μf * g U) - (μg * f U - μf * μg) := by
    funext U; ring
  rw [hpt,
    wilsonExpectation_sub_p22 β
      (f := fun U => f U * g U - μf * g U)
      (g := fun U => μg * f U - μf * μg)
      ((hf.mul hg).sub (continuous_const.mul hg))
      ((continuous_const.mul hf).sub continuous_const),
    wilsonExpectation_sub_p22 β (f := fun U => f U * g U) (g := fun U => μf * g U)
      (hf.mul hg) (continuous_const.mul hg),
    wilsonExpectation_sub_p22 β (f := fun U => μg * f U) (g := fun _ => μf * μg)
      (continuous_const.mul hf) continuous_const,
    wilsonExpectation_const_mul, wilsonExpectation_const_mul, wilsonExpectation_const]
  ring

private theorem wilsonExpectation_mul_sq_le_p22 {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (β : ℝ) {f g : GaugeConfig N L → ℝ} (hf : Continuous f) (hg : Continuous g) :
    (wilsonExpectation N L β (fun U => f U * g U)) ^ 2 ≤
      wilsonExpectation N L β (fun U => (f U) ^ 2) *
        wilsonExpectation N L β (fun U => (g U) ^ 2) := by
  set a := wilsonExpectation N L β (fun U => (f U) ^ 2)
  set b := wilsonExpectation N L β (fun U => f U * g U)
  set c := wilsonExpectation N L β (fun U => (g U) ^ 2)
  have ha : 0 ≤ a := wilsonExpectation_nonneg_p22 β (fun U => sq_nonneg (f U))
  have hc : 0 ≤ c := wilsonExpectation_nonneg_p22 β (fun U => sq_nonneg (g U))
  have hquad : ∀ w₀ w₁ : ℝ, 0 ≤ w₀ ^ 2 * a + 2 * w₀ * w₁ * b + w₁ ^ 2 * c := by
    intro w₀ w₁
    have hnn : 0 ≤ wilsonExpectation N L β (fun U => (w₀ * f U + w₁ * g U) ^ 2) :=
      wilsonExpectation_nonneg_p22 β (fun U => sq_nonneg _)
    have hexp : (fun U : GaugeConfig N L => (w₀ * f U + w₁ * g U) ^ 2) =
        fun U => (w₀ ^ 2 * (f U) ^ 2 + (2 * w₀ * w₁) * (f U * g U)) + w₁ ^ 2 * (g U) ^ 2 := by
      funext U; ring
    rw [hexp,
      wilsonExpectation_add β
        (f := fun U => w₀ ^ 2 * (f U) ^ 2 + (2 * w₀ * w₁) * (f U * g U))
        (g := fun U => w₁ ^ 2 * (g U) ^ 2)
        ((continuous_const.mul (hf.pow 2)).add (continuous_const.mul (hf.mul hg)))
        (continuous_const.mul (hg.pow 2)),
      wilsonExpectation_add β
        (f := fun U => w₀ ^ 2 * (f U) ^ 2)
        (g := fun U => (2 * w₀ * w₁) * (f U * g U))
        (continuous_const.mul (hf.pow 2))
        (continuous_const.mul (hf.mul hg)),
      wilsonExpectation_const_mul, wilsonExpectation_const_mul, wilsonExpectation_const_mul] at hnn
    linarith
  by_cases ha0 : a = 0
  · have h1 := hquad (-b) 1
    by_cases hb0 : b = 0
    · rw [ha0, hb0]; norm_num
    · have h3 := hquad (-(c + 1)) (2 * b)
      rw [ha0] at h1 h3
      nlinarith
  · have ha_pos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
    have h := hquad (-b) a
    have hrew : (-b) ^ 2 * a + 2 * (-b) * a * b + a ^ 2 * c = a * (a * c - b ^ 2) := by ring
    rw [hrew] at h
    nlinarith [hc]

private theorem wilsonCovariance_sq_le_p22 {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (β : ℝ) {f g : GaugeConfig N L → ℝ} (hf : Continuous f) (hg : Continuous g) :
    (wilsonCovariance N L β f g) ^ 2 ≤ wilsonVariance N L β f * wilsonVariance N L β g := by
  unfold wilsonCovariance wilsonVariance
  exact wilsonExpectation_mul_sq_le_p22 β (hf.sub continuous_const) (hg.sub continuous_const)

private theorem wilsonExpectation_siteReflectConfig_p22 {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (β : ℝ) (f : GaugeConfig N L → ℝ) :
    wilsonExpectation N L β (fun U => f (siteReflectConfig U)) =
      wilsonExpectation N L β f := by
  unfold wilsonExpectation
  rw [← (measurePreserving_siteReflectConfig N L).integral_comp'
    (fun U => f U * boltzmannWeight β U)]
  refine congrArg (· / partitionFunction N L β) (integral_congr_ae (Filter.Eventually.of_forall fun U => ?_))
  change f (siteReflectConfig U) * boltzmannWeight β U =
    f (siteReflectConfig U) * boltzmannWeight β (siteReflectConfig U)
  unfold boltzmannWeight
  rw [wilsonAction_siteReflectConfig]

/-- **Exact `L²(μ_β)` Self-Adjoint Orthogonal-Projection Structure of `foldedTransfer`**:
On any even-time 4D periodic torus `L 0 = 2 * M` (`m < M`), `foldedTransfer M m β` acts as a
self-adjoint orthogonal projection in `L²(wilsonExpectation N L β)` on continuous observables `f, g`
supported on `IsPastFoldedLink M m`:
1. `⟨(P_m f) * g⟩_β = ⟨(P_m f) * (P_m g)⟩_β = ⟨f * (P_m g)⟩_β`;
2. `⟨(f - P_m f) * (g - P_m g)⟩_β = ⟨(f - P_m f) * g⟩_β = ⟨f * (g - P_m g)⟩_β`;
3. `Cov_β(P_m f, g) = Cov_β(P_m f, P_m g) = Cov_β(f, P_m g)`. -/
theorem foldedTransfer_selfAdjoint_and_orthProj_past
    {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] {M m : ℕ}
    (heven : L 0 = 2 * M) (hm : m < M) (β : ℝ)
    {f g : GaugeConfig N L → ℝ} (hf : Continuous f) (hg : Continuous g)
    (hf_supp : ∀ U₁ U₂ : GaugeConfig N L,
      (∀ e : Link4D L, IsPastFoldedLink M m e → U₁ e = U₂ e) → f U₁ = f U₂)
    (hg_supp : ∀ U₁ U₂ : GaugeConfig N L,
      (∀ e : Link4D L, IsPastFoldedLink M m e → U₁ e = U₂ e) → g U₁ = g U₂) :
    let Pf := foldedTransfer M m β f
    let Pg := foldedTransfer M m β g
    wilsonExpectation N L β (fun U => Pf U * g U) =
        wilsonExpectation N L β (fun U => Pf U * Pg U) ∧
      wilsonExpectation N L β (fun U => Pf U * Pg U) =
        wilsonExpectation N L β (fun U => f U * Pg U) ∧
      wilsonExpectation N L β (fun U => (f U - Pf U) * (g U - Pg U)) =
        wilsonExpectation N L β (fun U => (f U - Pf U) * g U) ∧
      wilsonExpectation N L β (fun U => (f U - Pf U) * (g U - Pg U)) =
        wilsonExpectation N L β (fun U => f U * (g U - Pg U)) ∧
      wilsonCovariance N L β Pf g = wilsonCovariance N L β Pf Pg ∧
      wilsonCovariance N L β Pf Pg = wilsonCovariance N L β f Pg := by
  intro Pf Pg
  have hPf_cont : Continuous Pf := continuous_foldedTransfer M m β hf
  have hPg_cont : Continuous Pg := continuous_foldedTransfer M m β hg
  have hPf_comp : ∀ U₁ U₂ : GaugeConfig N L,
      (∀ e : Link4D L, ¬IsPastFoldedLink M m e → U₁ e = U₂ e) → Pf U₁ = Pf U₂ :=
    fun _ _ heq => foldedTransfer_congr_comp_p22 M m β f heq
  have hPg_comp : ∀ U₁ U₂ : GaugeConfig N L,
      (∀ e : Link4D L, ¬IsPastFoldedLink M m e → U₁ e = U₂ e) → Pg U₁ = Pg U₂ :=
    fun _ _ heq => foldedTransfer_congr_comp_p22 M m β g heq
  have h1 : wilsonExpectation N L β (fun U => Pf U * g U) =
      wilsonExpectation N L β (fun U => Pf U * Pg U) := by
    have ht := wilsonExpectation_foldedTransfer_mul heven hm β hg hPf_cont hg_supp hPf_comp
    have hcomm1 : (fun U : GaugeConfig N L => Pf U * g U) = fun U => g U * Pf U := by
      funext U; ring
    have hcomm2 : (fun U : GaugeConfig N L => Pf U * Pg U) = fun U => Pg U * Pf U := by
      funext U; ring
    rw [hcomm1, hcomm2]
    exact ht.symm
  have h2 : wilsonExpectation N L β (fun U => Pf U * Pg U) =
      wilsonExpectation N L β (fun U => f U * Pg U) :=
    wilsonExpectation_foldedTransfer_mul heven hm β hf hPg_cont hf_supp hPg_comp
  have h3 : wilsonExpectation N L β (fun U => (f U - Pf U) * (g U - Pg U)) =
      wilsonExpectation N L β (fun U => (f U - Pf U) * g U) := by
    have hfn : (fun U : GaugeConfig N L => (f U - Pf U) * (g U - Pg U)) =
        fun U => (f U - Pf U) * g U - (f U * Pg U - Pf U * Pg U) := by
      funext U; ring
    rw [hfn,
      wilsonExpectation_sub_p22 β
        (f := fun U => (f U - Pf U) * g U)
        (g := fun U => f U * Pg U - Pf U * Pg U)
        ((hf.sub hPf_cont).mul hg)
        ((hf.mul hPg_cont).sub (hPf_cont.mul hPg_cont)),
      wilsonExpectation_sub_p22 β
        (f := fun U => f U * Pg U) (g := fun U => Pf U * Pg U)
        (hf.mul hPg_cont) (hPf_cont.mul hPg_cont),
      ← h2]
    ring
  have h4 : wilsonExpectation N L β (fun U => (f U - Pf U) * (g U - Pg U)) =
      wilsonExpectation N L β (fun U => f U * (g U - Pg U)) := by
    have hfn : (fun U : GaugeConfig N L => (f U - Pf U) * (g U - Pg U)) =
        fun U => f U * (g U - Pg U) - (Pf U * g U - Pf U * Pg U) := by
      funext U; ring
    rw [hfn,
      wilsonExpectation_sub_p22 β
        (f := fun U => f U * (g U - Pg U))
        (g := fun U => Pf U * g U - Pf U * Pg U)
        (hf.mul (hg.sub hPg_cont))
        ((hPf_cont.mul hg).sub (hPf_cont.mul hPg_cont)),
      wilsonExpectation_sub_p22 β
        (f := fun U => Pf U * g U) (g := fun U => Pf U * Pg U)
        (hPf_cont.mul hg) (hPf_cont.mul hPg_cont),
      h1]
    ring
  have hmean_f : wilsonExpectation N L β Pf = wilsonExpectation N L β f :=
    wilsonExpectation_foldedTransfer heven hm β hf hf_supp
  have hmean_g : wilsonExpectation N L β Pg = wilsonExpectation N L β g :=
    wilsonExpectation_foldedTransfer heven hm β hg hg_supp
  have h5 : wilsonCovariance N L β Pf g = wilsonCovariance N L β Pf Pg := by
    rw [wilsonCovariance_eq_mul_sub_p22 β hPf_cont hg,
      wilsonCovariance_eq_mul_sub_p22 β hPf_cont hPg_cont, h1, hmean_g]
  have h6 : wilsonCovariance N L β Pf Pg = wilsonCovariance N L β f Pg := by
    rw [wilsonCovariance_eq_mul_sub_p22 β hPf_cont hPg_cont,
      wilsonCovariance_eq_mul_sub_p22 β hf hPg_cont, h2, hmean_f]
  exact ⟨h1, h2, h3, h4, h5, h6⟩

/-- **Exact Non-Perturbative Rung-`j` Time-Evolved Inner-Product Identity & Variational Lower Bound**:
For any continuous observable `h` supported on `IsPastFoldedLink M k`, any intermediate rung
`1 ≤ j` (`k + j < M`, `L 0 = 2 * M`), and any continuous test observable `ψ` supported on
`IsPastFoldedLink M (k + j) ∩ ¬IsPastFoldedLink M (k + j - 1)` (in particular, any `ψ` supported on
the pure 3D spatial collar `IsFoldedBoundarySpatialLink M (k + j)`), the time-evolved state
`T_j h = blockFoldedTransfer M k β j h` and its next step `T_{j+1} h` obey:
1. `Cov_β(T_j h, ψ) = Cov_β(h, ψ)` and `Cov_β(h, ψ)² ≤ Var_β(T_j h) * Var_β(ψ)`;
2. `⟨(T_j h - T_{j+1} h) * (ψ - foldedTransfer M (k + j) β ψ)⟩_β =
    Cov_β(h, ψ) - Cov_β(h, foldedTransfer M (k + j) β ψ)`;
3. `(Cov_β(h, ψ) - Cov_β(h, foldedTransfer M (k + j) β ψ))² ≤
    ⟨(T_j h - T_{j+1} h)²⟩_β * ⟨(ψ - foldedTransfer M (k + j) β ψ)²⟩_β`. -/
theorem blockFoldedTransfer_rungFluct_inner_eq_cov_diff
    {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] {M k j : ℕ}
    (heven : L 0 = 2 * M) (hj : 1 ≤ j) (hkj : k + j < M) (β : ℝ)
    {h ψ : GaugeConfig N L → ℝ} (hh : Continuous h) (hψ : Continuous ψ)
    (hh_past : ∀ U₁ U₂ : GaugeConfig N L,
      (∀ e : Link4D L, IsPastFoldedLink M k e → U₁ e = U₂ e) → h U₁ = h U₂)
    (hψ_past : ∀ U₁ U₂ : GaugeConfig N L,
      (∀ e : Link4D L, IsPastFoldedLink M (k + j) e → U₁ e = U₂ e) → ψ U₁ = ψ U₂)
    (hψ_not_prev : ∀ U₁ U₂ : GaugeConfig N L,
      (∀ e : Link4D L, ¬IsPastFoldedLink M (k + j - 1) e → U₁ e = U₂ e) → ψ U₁ = ψ U₂) :
    let T_j := blockFoldedTransfer M k β j h
    let T_j1 := blockFoldedTransfer M k β (j + 1) h
    let Pψ := foldedTransfer M (k + j) β ψ
    wilsonCovariance N L β T_j ψ = wilsonCovariance N L β h ψ ∧
      (wilsonCovariance N L β h ψ) ^ 2 ≤
        wilsonVariance N L β T_j * wilsonVariance N L β ψ ∧
      wilsonExpectation N L β (fun U => (T_j U - T_j1 U) * (ψ U - Pψ U)) =
        wilsonCovariance N L β h ψ - wilsonCovariance N L β h Pψ ∧
      (wilsonCovariance N L β h ψ - wilsonCovariance N L β h Pψ) ^ 2 ≤
        wilsonExpectation N L β (fun U => (T_j U - T_j1 U) ^ 2) *
          wilsonExpectation N L β (fun U => (ψ U - Pψ U) ^ 2) := by
  intro T_j T_j1 Pψ
  set m_prev : ℕ := k + j - 1
  have hm_prev_lt : m_prev < M := by omega
  have hm_prev_succ : m_prev + 1 = k + j := by omega
  have hcollapse : T_j = foldedTransfer M m_prev β h :=
    blockFoldedTransfer_eq_foldedTransfer_last heven hj (by omega : k + j ≤ M) β hh hh_past
  have hh_supp_prev : ∀ U₁ U₂ : GaugeConfig N L,
      (∀ e : Link4D L, IsPastFoldedLink M m_prev e → U₁ e = U₂ e) → h U₁ = h U₂ :=
    fun _ _ heq => hh_past _ _ fun e he0 =>
      heq e (IsPastFoldedLink.mono (by omega : k ≤ m_prev) he0)
  have hTj_cont : Continuous T_j := by
    rw [hcollapse]; exact continuous_foldedTransfer M m_prev β hh
  have hTj_past : ∀ U₁ U₂ : GaugeConfig N L,
      (∀ e : Link4D L, IsPastFoldedLink M (k + j) e → U₁ e = U₂ e) → T_j U₁ = T_j U₂ := by
    intro U₁ U₂ heq
    rw [hcollapse]
    exact foldedTransfer_congr_succ heven hm_prev_lt β h (by rwa [hm_prev_succ])
  have hmean_Tj : wilsonExpectation N L β T_j = wilsonExpectation N L β h := by
    rw [hcollapse]
    exact wilsonExpectation_foldedTransfer heven hm_prev_lt β hh hh_supp_prev
  have hPψ_cont : Continuous Pψ := continuous_foldedTransfer M (k + j) β hψ
  have hmean_Pψ : wilsonExpectation N L β Pψ = wilsonExpectation N L β ψ :=
    wilsonExpectation_foldedTransfer heven hkj β hψ hψ_past
  have hmul_ψ : wilsonExpectation N L β (fun U => T_j U * ψ U) =
      wilsonExpectation N L β (fun U => h U * ψ U) := by
    have ht := wilsonExpectation_foldedTransfer_mul heven hm_prev_lt β hh hψ hh_supp_prev hψ_not_prev
    simpa only [← hcollapse] using ht
  have hcov_eq : wilsonCovariance N L β T_j ψ = wilsonCovariance N L β h ψ := by
    rw [wilsonCovariance_eq_mul_sub_p22 β hTj_cont hψ,
      wilsonCovariance_eq_mul_sub_p22 β hh hψ, hmul_ψ, hmean_Tj]
  have hcs1 : (wilsonCovariance N L β h ψ) ^ 2 ≤
      wilsonVariance N L β T_j * wilsonVariance N L β ψ := by
    rw [← hcov_eq]
    exact wilsonCovariance_sq_le_p22 β hTj_cont hψ
  have horth := (foldedTransfer_selfAdjoint_and_orthProj_past
    heven hkj β hTj_cont hψ hTj_past hψ_past).2.2.2.1
  change wilsonExpectation N L β (fun U => (T_j U - T_j1 U) * (ψ U - Pψ U)) =
    wilsonExpectation N L β (fun U => T_j U * (ψ U - Pψ U)) at horth
  let φ : GaugeConfig N L → ℝ := fun U => ψ U - Pψ U
  have hφ_cont : Continuous φ := hψ.sub hPψ_cont
  have hφ_not_prev : ∀ U₁ U₂ : GaugeConfig N L,
      (∀ e : Link4D L, ¬IsPastFoldedLink M m_prev e → U₁ e = U₂ e) →
        φ U₁ = φ U₂ := by
    intro U₁ U₂ heq
    dsimp only [φ]
    have h1 : ψ U₁ = ψ U₂ := hψ_not_prev U₁ U₂ heq
    have h2 : Pψ U₁ = Pψ U₂ :=
      foldedTransfer_congr_comp_p22 M (k + j) β ψ fun e he_kj =>
        heq e fun he_prev => he_kj (IsPastFoldedLink.mono (by omega : m_prev ≤ k + j) he_prev)
    rw [h1, h2]
  have hmul_φ : wilsonExpectation N L β (fun U => T_j U * (ψ U - Pψ U)) =
      wilsonExpectation N L β (fun U => h U * (ψ U - Pψ U)) := by
    have ht := wilsonExpectation_foldedTransfer_mul heven hm_prev_lt β hh
      hφ_cont hh_supp_prev hφ_not_prev
    rw [← hcollapse] at ht
    exact ht
  have hinner_eq : wilsonExpectation N L β (fun U => (T_j U - T_j1 U) * (ψ U - Pψ U)) =
      wilsonCovariance N L β h ψ - wilsonCovariance N L β h Pψ := by
    rw [horth, hmul_φ,
      wilsonCovariance_eq_mul_sub_p22 β hh hψ,
      wilsonCovariance_eq_mul_sub_p22 β hh hPψ_cont, hmean_Pψ]
    have he0 : (fun U : GaugeConfig N L => h U * (ψ U - Pψ U)) =
        fun U => h U * ψ U - h U * Pψ U := by funext U; ring
    rw [he0, wilsonExpectation_sub_p22 β (f := fun U => h U * ψ U) (g := fun U => h U * Pψ U)
      (hh.mul hψ) (hh.mul hPψ_cont)]
    ring
  have hTj1_cont : Continuous T_j1 := continuous_foldedTransfer M (k + j) β hTj_cont
  have hcs2 : (wilsonCovariance N L β h ψ - wilsonCovariance N L β h Pψ) ^ 2 ≤
      wilsonExpectation N L β (fun U => (T_j U - T_j1 U) ^ 2) *
        wilsonExpectation N L β (fun U => (ψ U - Pψ U) ^ 2) := by
    rw [← hinner_eq]
    exact wilsonExpectation_mul_sq_le_p22 β (hTj_cont.sub hTj1_cont) (hψ.sub hPψ_cont)
  exact ⟨hcov_eq, hcs1, hinner_eq, hcs2⟩

/-- **Sharp Folded-Torus Time-Evolved Variance Lower Bound & Strict Positive-Time Retention**:
For any even-time 4D periodic torus `L 0 = 2 * M`, any intermediate rung `1 ≤ j < M`, and any
continuous zero-slice spatial observable `O` (`IsZeroSliceSpatialObservable O`), testing the
`j`-rung time-evolved state `T_j O = blockFoldedTransfer M 0 β j O` against both `O_j` and the
folded-symmetric boundary observable `ψ_j = O_j + O_{2M - j}` yields:
1. `Cov_β(T_j O, O_j) = C_O(j)`, `Cov_β(T_j O, ψ_j) = 2 * C_O(j)`, and
   `Var_β(ψ_j) = 2 * (C_O(0) + C_O(2 * j))`;
2. Sharp folded-torus variational lower bound (saturated on single-exponential torus modes):
   `2 * C_O(j)² ≤ (C_O(0) + C_O(2 * j)) * Var_β(T_j O)` and `C_O(j)² ≤ C_O(0) * Var_β(T_j O)`;
3. Specializing to `O = zeroSliceOctahedralScalarPlaquette x` (`N ≥ 2`, `∀ i : Fin 3, 3 ≤ L i.succ`,
   `β > 0`), `0 < Var_β(blockFoldedTransfer M 0 β j (zeroSliceOctahedralScalarPlaquette x))` holds
   at **every** intermediate rung `1 ≤ j < M` with explicit 4D-volume-uniform lower bound
   `C_oct(0) * (haarTraceVariance N / (144 e^{156β} (2 + 768 N⁶ / β⁴))) ^ (2 * j)`. -/
theorem wilsonVariance_blockFoldedTransfer_ge_correlator_ratio
    {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] {M j : ℕ}
    (heven : L 0 = 2 * M) (hj1 : 1 ≤ j) (hjM : j < M) (β : ℝ)
    {O : GaugeConfig N L → ℝ} (hO : IsZeroSliceSpatialObservable O) (hO_cont : Continuous O) :
    let C := sliceConnectedCorrelator N L β O
    let T_j := blockFoldedTransfer M 0 β j O
    let O_j : GaugeConfig N L → ℝ := fun U => O (timeShiftConfig (j : ZMod (L 0)) U)
    let ψ_j : GaugeConfig N L → ℝ := fun U =>
      O (timeShiftConfig (j : ZMod (L 0)) U) +
        O (timeShiftConfig (((2 * M - j : ℕ) : ZMod (L 0))) U)
    wilsonCovariance N L β T_j O_j = C j ∧
      wilsonCovariance N L β T_j ψ_j = 2 * C j ∧
      wilsonVariance N L β ψ_j = 2 * (C 0 + C (2 * j)) ∧
      2 * (C j) ^ 2 ≤ (C 0 + C (2 * j)) * wilsonVariance N L β T_j ∧
      (C j) ^ 2 ≤ C 0 * wilsonVariance N L β T_j ∧
      (2 ≤ N → (∀ i : Fin 3, 3 ≤ L i.succ) → 0 < β →
        ∀ x : Site4D L,
          0 < wilsonVariance N L β
              (blockFoldedTransfer M 0 β j (zeroSliceOctahedralScalarPlaquette x)) ∧
            sliceConnectedCorrelator N L β (zeroSliceOctahedralScalarPlaquette x) 0 *
                (haarTraceVariance N /
                  (144 * Real.exp (156 * β) * (2 + 768 * (N : ℝ) ^ 6 / β ^ 4))) ^ (2 * j) ≤
              wilsonVariance N L β
                (blockFoldedTransfer M 0 β j (zeroSliceOctahedralScalarPlaquette x))) := by
  intro C T_j O_j ψ_j
  let O_neg : GaugeConfig N L → ℝ := fun U =>
    O (timeShiftConfig (((2 * M - j : ℕ) : ZMod (L 0))) U)
  have hO_past0 : ∀ U₁ U₂ : GaugeConfig N L,
      (∀ e : Link4D L, IsPastFoldedLink M 0 e → U₁ e = U₂ e) → O U₁ = O U₂ := by
    intro U₁ U₂ heq
    refine hO U₁ U₂ fun ⟨z, μ⟩ hμ hz0 => ?_
    dsimp only at hμ hz0
    refine heq (z, μ) (IsFoldedBoundarySpatialLink.isPastFoldedLink ⟨hμ, Or.inl ?_⟩)
    dsimp only; rw [hz0, ZMod.val_zero]
  have hOj_bd : ∀ U₁ U₂ : GaugeConfig N L,
      (∀ e : Link4D L, IsFoldedBoundarySpatialLink M j e → U₁ e = U₂ e) → O_j U₁ = O_j U₂ := by
    intro U₁ U₂ heq
    dsimp only [O_j]
    refine hO _ _ fun ⟨z, μ⟩ hμ hz0 => ?_
    dsimp only at hμ hz0
    rw [timeShiftConfig_apply, timeShiftConfig_apply]
    refine heq (timeShiftSite (j : ZMod (L 0)) z, μ) ⟨hμ, Or.inl ?_⟩
    dsimp only [timeShiftSite]
    rw [Function.update_self, hz0, zero_add, ZMod.val_natCast_of_lt (by omega : j < L 0)]
  have hOneg_bd : ∀ U₁ U₂ : GaugeConfig N L,
      (∀ e : Link4D L, IsFoldedBoundarySpatialLink M j e → U₁ e = U₂ e) → O_neg U₁ = O_neg U₂ := by
    intro U₁ U₂ heq
    dsimp only [O_neg]
    refine hO _ _ fun ⟨z, μ⟩ hμ hz0 => ?_
    dsimp only at hμ hz0
    rw [timeShiftConfig_apply, timeShiftConfig_apply]
    refine heq (timeShiftSite (((2 * M - j : ℕ) : ZMod (L 0))) z, μ) ⟨hμ, Or.inr ?_⟩
    dsimp only [timeShiftSite]
    rw [Function.update_self, hz0, zero_add,
      ZMod.val_natCast_of_lt (by omega : 2 * M - j < L 0)]
    omega
  have hψ_bd : ∀ U₁ U₂ : GaugeConfig N L,
      (∀ e : Link4D L, IsFoldedBoundarySpatialLink M j e → U₁ e = U₂ e) → ψ_j U₁ = ψ_j U₂ := by
    intro U₁ U₂ heq
    change O_j U₁ + O_neg U₁ = O_j U₂ + O_neg U₂
    rw [hOj_bd U₁ U₂ heq, hOneg_bd U₁ U₂ heq]
  have hOj_cont : Continuous O_j := hO_cont.comp (continuous_timeShiftConfig _)
  have hOneg_cont : Continuous O_neg := hO_cont.comp (continuous_timeShiftConfig _)
  have hψ_cont : Continuous ψ_j := hOj_cont.add hOneg_cont
  have hbd_to_past : ∀ {f : GaugeConfig N L → ℝ},
      (∀ U₁ U₂ : GaugeConfig N L,
        (∀ e : Link4D L, IsFoldedBoundarySpatialLink M j e → U₁ e = U₂ e) → f U₁ = f U₂) →
      (∀ U₁ U₂ : GaugeConfig N L,
        (∀ e : Link4D L, IsPastFoldedLink M (0 + j) e → U₁ e = U₂ e) → f U₁ = f U₂) ∧
      (∀ U₁ U₂ : GaugeConfig N L,
        (∀ e : Link4D L, ¬IsPastFoldedLink M (0 + j - 1) e → U₁ e = U₂ e) → f U₁ = f U₂) := by
    intro f hbd
    refine ⟨fun U₁ U₂ heq => hbd U₁ U₂ fun e he => heq e (by simpa using he.isPastFoldedLink),
      fun U₁ U₂ heq => hbd U₁ U₂ fun e he => heq e ?_⟩
    rw [show 0 + j - 1 = j - 1 by omega]
    exact IsFoldedBoundarySpatialLink.not_isPastFoldedLink_pred heven hj1 (le_of_lt hjM) he
  rcases hbd_to_past hOj_bd with ⟨hOj_past, hOj_not_prev⟩
  rcases hbd_to_past hψ_bd with ⟨hψ_past, hψ_not_prev⟩
  have hr_Oj := blockFoldedTransfer_rungFluct_inner_eq_cov_diff
    heven hj1 (by omega : 0 + j < M) β hO_cont hOj_cont hO_past0 hOj_past hOj_not_prev
  have hr_ψ := blockFoldedTransfer_rungFluct_inner_eq_cov_diff
    heven hj1 (by omega : 0 + j < M) β hO_cont hψ_cont hO_past0 hψ_past hψ_not_prev
  have hcov_O_Oj : wilsonCovariance N L β O O_j = C j := by
    unfold wilsonCovariance C sliceConnectedCorrelator O_j
    rw [wilsonExpectation_timeShiftConfig]
  have hcov_O_Oneg : wilsonCovariance N L β O O_neg = C j := by
    have h1 : wilsonCovariance N L β O O_neg = sliceConnectedCorrelator N L β O (2 * M - j) := by
      unfold wilsonCovariance sliceConnectedCorrelator O_neg
      rw [wilsonExpectation_timeShiftConfig]
    rw [h1, sliceConnectedCorrelator_reflect_period heven β hO (by omega : j ≤ 2 * M)]
  have hmean_Oj : wilsonExpectation N L β O_j = wilsonExpectation N L β O :=
    wilsonExpectation_timeShiftConfig β _ O
  have hmean_Oneg : wilsonExpectation N L β O_neg = wilsonExpectation N L β O :=
    wilsonExpectation_timeShiftConfig β _ O
  have hmean_ψ : wilsonExpectation N L β ψ_j = 2 * wilsonExpectation N L β O := by
    change wilsonExpectation N L β (fun U => O_j U + O_neg U) = _
    rw [wilsonExpectation_add β (f := O_j) (g := O_neg) hOj_cont hOneg_cont,
      hmean_Oj, hmean_Oneg]
    ring
  have hcov_O_ψ : wilsonCovariance N L β O ψ_j = 2 * C j := by
    unfold wilsonCovariance
    rw [hmean_ψ]
    set μ := wilsonExpectation N L β O
    have hpt : (fun U : GaugeConfig N L => (O U - μ) * (ψ_j U - 2 * μ)) =
        fun U => (O U - μ) * (O_j U - μ) + (O U - μ) * (O_neg U - μ) := by
      funext U; dsimp only [ψ_j, O_j, O_neg]; ring
    rw [hpt, wilsonExpectation_add β
      (f := fun U => (O U - μ) * (O_j U - μ))
      (g := fun U => (O U - μ) * (O_neg U - μ))
      ((hO_cont.sub continuous_const).mul (hOj_cont.sub continuous_const))
      ((hO_cont.sub continuous_const).mul (hOneg_cont.sub continuous_const))]
    have hc1 : wilsonExpectation N L β (fun U => (O U - μ) * (O_j U - μ)) =
        wilsonCovariance N L β O O_j := by
      unfold wilsonCovariance; rw [hmean_Oj]
    have hc2 : wilsonExpectation N L β (fun U => (O U - μ) * (O_neg U - μ)) =
        wilsonCovariance N L β O O_neg := by
      unfold wilsonCovariance; rw [hmean_Oneg]
    rw [hc1, hc2, hcov_O_Oj, hcov_O_Oneg]; ring
  have hvar_O_eq_C0 : wilsonVariance N L β O = C 0 := by
    unfold wilsonVariance C sliceConnectedCorrelator
    congr 1; funext U
    have h0 : timeShiftConfig ((0 : ℕ) : ZMod (L 0)) U = U := by
      rw [Nat.cast_zero, timeShiftConfig_zero]
    rw [h0, sq]
  have hvar_ψ : wilsonVariance N L β ψ_j = 2 * (C 0 + C (2 * j)) := by
    unfold wilsonVariance
    rw [hmean_ψ]
    set μ := wilsonExpectation N L β O
    have hpt : (fun U : GaugeConfig N L => (ψ_j U - 2 * μ) ^ 2) =
        fun U => ((O_j U - μ) ^ 2 + (O_neg U - μ) ^ 2) +
          2 * ((O_neg U - μ) * (O_j U - μ)) := by
      funext U; dsimp only [ψ_j, O_j, O_neg]; ring
    rw [hpt,
      wilsonExpectation_add β
        (f := fun U => (O_j U - μ) ^ 2 + (O_neg U - μ) ^ 2)
        (g := fun U => 2 * ((O_neg U - μ) * (O_j U - μ)))
        (((hOj_cont.sub continuous_const).pow 2).add ((hOneg_cont.sub continuous_const).pow 2))
        (continuous_const.mul ((hOneg_cont.sub continuous_const).mul (hOj_cont.sub continuous_const))),
      wilsonExpectation_add β
        (f := fun U => (O_j U - μ) ^ 2)
        (g := fun U => (O_neg U - μ) ^ 2)
        ((hOj_cont.sub continuous_const).pow 2)
        ((hOneg_cont.sub continuous_const).pow 2),
      wilsonExpectation_const_mul]
    have hv1 : wilsonExpectation N L β (fun U => (O_j U - μ) ^ 2) = C 0 := by
      have hs := wilsonExpectation_timeShiftConfig β (j : ZMod (L 0)) (fun U => (O U - μ) ^ 2)
      dsimp only [O_j]; rw [hs]; exact hvar_O_eq_C0
    have hv2 : wilsonExpectation N L β (fun U => (O_neg U - μ) ^ 2) = C 0 := by
      have hs := wilsonExpectation_timeShiftConfig β (((2 * M - j : ℕ) : ZMod (L 0)))
        (fun U => (O U - μ) ^ 2)
      dsimp only [O_neg]; rw [hs]; exact hvar_O_eq_C0
    have hcross : wilsonExpectation N L β (fun U => (O_neg U - μ) * (O_j U - μ)) = C (2 * j) := by
      have hcast_neg : (((2 * M - j : ℕ) : ZMod (L 0))) = -(j : ZMod (L 0)) := by
        have hsum : (((2 * M - j : ℕ) : ZMod (L 0))) + (j : ZMod (L 0)) = 0 := by
          have hnat : (((2 * M - j + j : ℕ) : ZMod (L 0))) = ((L 0 : ℕ) : ZMod (L 0)) :=
            congrArg Nat.cast (by omega)
          simpa [Nat.cast_add, ZMod.natCast_self] using hnat
        exact eq_neg_of_add_eq_zero_left hsum
      rw [← wilsonExpectation_timeShiftConfig β (j : ZMod (L 0))
        (fun U => (O_neg U - μ) * (O_j U - μ))]
      unfold C sliceConnectedCorrelator
      refine congrArg (wilsonExpectation N L β) (funext fun U => ?_)
      dsimp only [O_neg, O_j]
      rw [timeShiftConfig_add, timeShiftConfig_add, hcast_neg, add_neg_cancel,
        timeShiftConfig_zero]
      have h2j : (j : ZMod (L 0)) + (j : ZMod (L 0)) = ((2 * j : ℕ) : ZMod (L 0)) := by
        push_cast; ring
      rw [h2j]
    rw [hv1, hv2, hcross]; ring
  have h1 : wilsonCovariance N L β T_j O_j = C j := hr_Oj.1.trans hcov_O_Oj
  have h2 : wilsonCovariance N L β T_j ψ_j = 2 * C j := hr_ψ.1.trans hcov_O_ψ
  have hcs_ψ : (2 * C j) ^ 2 ≤ wilsonVariance N L β T_j * (2 * (C 0 + C (2 * j))) := by
    have h := hr_ψ.2.1
    rwa [hcov_O_ψ, hvar_ψ] at h
  have h4 : 2 * (C j) ^ 2 ≤ (C 0 + C (2 * j)) * wilsonVariance N L β T_j := by linarith
  have hvar_Oj : wilsonVariance N L β O_j = C 0 := by
    unfold wilsonVariance
    rw [hmean_Oj]
    have hs := wilsonExpectation_timeShiftConfig β (j : ZMod (L 0))
      (fun U => (O U - wilsonExpectation N L β O) ^ 2)
    dsimp only [O_j]; rw [hs]; exact hvar_O_eq_C0
  have h5 : (C j) ^ 2 ≤ C 0 * wilsonVariance N L β T_j := by
    have h := hr_Oj.2.1
    rw [hcov_O_Oj, hvar_Oj] at h
    linarith
  refine ⟨h1, h2, hvar_ψ, h4, h5, ?_⟩
  intro hN hLs hβ x
  have hM2 : 2 ≤ M := by omega
  let P₀ : GaugeConfig N L → ℝ := zeroSliceOctahedralScalarPlaquette x
  let C_oct : ℕ → ℝ := sliceConnectedCorrelator N L β P₀
  let r_base : ℝ := haarTraceVariance N /
    (144 * Real.exp (156 * β) * (2 + 768 * (N : ℝ) ^ 6 / β ^ 4))
  rcases zeroSliceOctahedralScalarPlaquette_correlator_pos_and_ratio_ge
    hN heven hM2 hLs hβ x with ⟨hpos_all, hratio_ge⟩
  have hC0_pos : 0 < C_oct 0 := hpos_all 0
  have hCj_ge : C_oct 0 * r_base ^ j ≤ C_oct j := hratio_ge (le_of_lt hjM)
  have hP₀_obs := isZeroSliceSpatialObservable_zeroSliceOctahedralScalarPlaquette (N := N) x
  have hP₀_cont := continuous_zeroSliceOctahedralScalarPlaquette (N := N) x
  have hP₀_past0 : ∀ U₁ U₂ : GaugeConfig N L,
      (∀ e : Link4D L, IsPastFoldedLink M 0 e → U₁ e = U₂ e) → P₀ U₁ = P₀ U₂ := by
    intro U₁ U₂ heq
    refine hP₀_obs U₁ U₂ fun ⟨z, μ⟩ hμ hz0 => ?_
    dsimp only at hμ hz0
    refine heq (z, μ) (IsFoldedBoundarySpatialLink.isPastFoldedLink ⟨hμ, Or.inl ?_⟩)
    dsimp only; rw [hz0, ZMod.val_zero]
  let P_j : GaugeConfig N L → ℝ := fun U => P₀ (timeShiftConfig (j : ZMod (L 0)) U)
  have hPj_cont : Continuous P_j := hP₀_cont.comp (continuous_timeShiftConfig _)
  have hPj_bd : ∀ U₁ U₂ : GaugeConfig N L,
      (∀ e : Link4D L, IsFoldedBoundarySpatialLink M j e → U₁ e = U₂ e) → P_j U₁ = P_j U₂ := by
    intro U₁ U₂ heq
    dsimp only [P_j]
    refine hP₀_obs _ _ fun ⟨z, μ⟩ hμ hz0 => ?_
    dsimp only at hμ hz0
    rw [timeShiftConfig_apply, timeShiftConfig_apply]
    refine heq (timeShiftSite (j : ZMod (L 0)) z, μ) ⟨hμ, Or.inl ?_⟩
    dsimp only [timeShiftSite]
    rw [Function.update_self, hz0, zero_add, ZMod.val_natCast_of_lt (by omega : j < L 0)]
  rcases hbd_to_past hPj_bd with ⟨hPj_past, hPj_not_prev⟩
  have hr_Pj := (blockFoldedTransfer_rungFluct_inner_eq_cov_diff
    heven hj1 (by omega : 0 + j < M) β (h := P₀) (ψ := P_j)
    hP₀_cont hPj_cont hP₀_past0 hPj_past hPj_not_prev).2.1
  have hcov_P : wilsonCovariance N L β P₀ P_j = C_oct j := by
    unfold wilsonCovariance C_oct sliceConnectedCorrelator P_j
    rw [wilsonExpectation_timeShiftConfig]
  have hvar_Pj : wilsonVariance N L β P_j = C_oct 0 := by
    unfold wilsonVariance C_oct sliceConnectedCorrelator P_j
    rw [wilsonExpectation_timeShiftConfig]
    have hs := wilsonExpectation_timeShiftConfig β (j : ZMod (L 0))
      (fun U => (P₀ U - wilsonExpectation N L β P₀) ^ 2)
    rw [hs]; congr 1; funext U
    have h0 : timeShiftConfig ((0 : ℕ) : ZMod (L 0)) U = U := by
      rw [Nat.cast_zero, timeShiftConfig_zero]
    rw [h0, sq]
  rw [hcov_P, hvar_Pj] at hr_Pj
  have hht : 0 < haarTraceVariance N := haarTraceVariance_pos hN
  have hrb_pos : 0 < r_base := by dsimp only [r_base]; positivity
  have hr_nn : 0 ≤ C_oct 0 * r_base ^ j := by positivity
  have hsq_ge : (C_oct 0 * r_base ^ j) ^ 2 ≤ (C_oct j) ^ 2 :=
    pow_le_pow_left₀ hr_nn hCj_ge 2
  have hcomb : C_oct 0 * (C_oct 0 * r_base ^ (2 * j)) ≤
      C_oct 0 * wilsonVariance N L β (blockFoldedTransfer M 0 β j P₀) := by
    have lhs_eq : (C_oct 0 * r_base ^ j) ^ 2 = C_oct 0 * (C_oct 0 * r_base ^ (2 * j)) := by
      rw [mul_pow, ← pow_mul, Nat.mul_comm j 2]; ring
    linarith [hsq_ge, hr_Pj]
  have hlb : C_oct 0 * r_base ^ (2 * j) ≤
      wilsonVariance N L β (blockFoldedTransfer M 0 β j P₀) :=
    le_of_mul_le_mul_left hcomb hC0_pos
  have hpos_var : 0 < wilsonVariance N L β (blockFoldedTransfer M 0 β j P₀) :=
    lt_of_lt_of_le (mul_pos hC0_pos (pow_pos hrb_pos (2 * j))) hlb
  exact ⟨hpos_var, hlb⟩

/-- **Exact Non-Perturbative Midpoint Reflection Identity on `L 0 = 4 * j` Tori (`j ≥ 2`)**:
On every 4D periodic torus with temporal extent `L 0 = 4 * j` (`M = 2 * j`, `j ≥ 2`) and every
continuous `SU(N)` gauge-invariant zero-slice spatial observable `O`
(`IsZeroSliceSpatialObservable O`), the shifted Euclidean site reflection
`Θ_j U := siteReflectConfig (timeShiftConfig (2 * j) U)` fixes every link of the 3D spatial boundary
collar `IsFoldedBoundarySpatialLink (2 * j) j` (`{x_0 = j, x_0 = 3 * j}`) pointwise and maps `O` to
`O ∘ timeShiftConfig (2 * j)`. Combining `blockFoldedTransfer_congr_spatialBoundarySlice` (`j ≥ 2`)
with `Θ_j`-invariance of the Wilson measure proves:
1. Pointwise reflection invariance:
   `blockFoldedTransfer (2 * j) 0 β j O (siteReflectConfig (timeShiftConfig (2 * j) U)) =
    blockFoldedTransfer (2 * j) 0 β j O U`;
2. **Exact variance-to-correlator identity**:
   `wilsonVariance N L β (blockFoldedTransfer (2 * j) 0 β j O) =
    sliceConnectedCorrelator N L β O (2 * j)`;
3. **Exact cumulative `j`-rung variance-loss identity**:
   `∑ r ∈ Finset.range j, ⟨(T_r O - T_{r+1} O)²⟩_β = C_O(0) - C_O(2 * j)`. -/
theorem wilsonVariance_blockFoldedTransfer_quarterTorus_eq_correlator
    {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] {j : ℕ}
    (hj : 2 ≤ j) (hL0 : L 0 = 4 * j) (β : ℝ)
    {O : GaugeConfig N L → ℝ} (hO : IsZeroSliceSpatialObservable O)
    (hO_gauge : ∀ (γ : Site4D L → SUN N) (U : GaugeConfig N L), O (gaugeTransform γ U) = O U)
    (hO_cont : Continuous O) :
    let T : ℕ → GaugeConfig N L → ℝ := fun r => blockFoldedTransfer (2 * j) 0 β r O
    let Θ : GaugeConfig N L → GaugeConfig N L :=
      fun U => siteReflectConfig (timeShiftConfig (((2 * j : ℕ) : ZMod (L 0))) U)
    (∀ U : GaugeConfig N L, T j (Θ U) = T j U) ∧
      wilsonVariance N L β (T j) = sliceConnectedCorrelator N L β O (2 * j) ∧
      (∑ r ∈ Finset.range j,
        wilsonExpectation N L β (fun U => (T r U - T (r + 1) U) ^ 2)) =
        sliceConnectedCorrelator N L β O 0 -
          sliceConnectedCorrelator N L β O (2 * j) := by
  intro T Θ
  have heven : L 0 = 2 * (2 * j) := by omega
  have hO_past0 : ∀ U₁ U₂ : GaugeConfig N L,
      (∀ e : Link4D L, IsPastFoldedLink (2 * j) 0 e → U₁ e = U₂ e) → O U₁ = O U₂ := by
    intro U₁ U₂ heq
    refine hO U₁ U₂ fun ⟨z, μ⟩ hμ hz0 => ?_
    dsimp only at hμ hz0
    refine heq (z, μ) (IsFoldedBoundarySpatialLink.isPastFoldedLink ⟨hμ, Or.inl ?_⟩)
    dsimp only; rw [hz0, ZMod.val_zero]
  have hΘ_fix_bd : ∀ (U : GaugeConfig N L) (e : Link4D L),
      IsFoldedBoundarySpatialLink (2 * j) (0 + j) e → Θ U e = U e := by
    intro U ⟨x, μ⟩ he_bd
    rw [Nat.zero_add] at he_bd
    rcases he_bd with ⟨hμ, hx0⟩
    dsimp only at hμ hx0
    dsimp only [Θ]
    unfold siteReflectConfig reflectPartnerLink
    simp only [hμ, ↓reduceIte, timeShiftConfig_apply]
    refine congrArg U (Prod.ext ?_ rfl)
    ext ν
    by_cases hν : ν = 0
    · subst hν
      simp only [timeShiftSite, siteReflect, Function.update_self]
      have hdouble : x 0 + x 0 = ((2 * j : ℕ) : ZMod (L 0)) := by
        have hx_cast : (((x 0).val : ℕ) : ZMod (L 0)) = x 0 := ZMod.natCast_zmod_val (x 0)
        rcases hx0 with h1 | h2
        · rw [← hx_cast, h1]
          push_cast; ring
        · have h3j : (x 0).val = 3 * j := by omega
          rw [← hx_cast, h3j]
          have h6j : ((3 * j : ℕ) : ZMod (L 0)) + ((3 * j : ℕ) : ZMod (L 0)) =
              ((L 0 : ℕ) : ZMod (L 0)) + ((2 * j : ℕ) : ZMod (L 0)) := by
            rw [hL0]; push_cast; ring
          rw [h6j, ZMod.natCast_self, zero_add]
      rw [← hdouble]; ring
    · simp [timeShiftSite, siteReflect, Function.update_of_ne hν]
  have hTj_Θ : ∀ U : GaugeConfig N L, T j (Θ U) = T j U := fun U =>
    blockFoldedTransfer_congr_spatialBoundarySlice heven hj (by omega : 0 + j ≤ 2 * j)
      β hO_cont hO_gauge hO_past0 (hΘ_fix_bd U)
  have hO_Θ : ∀ U : GaugeConfig N L,
      O (Θ U) = O (timeShiftConfig (((2 * j : ℕ) : ZMod (L 0))) U) := fun U =>
    hO.siteReflectConfig_eq heven (timeShiftConfig (((2 * j : ℕ) : ZMod (L 0))) U)
  set m_prev : ℕ := j - 1
  have hm_prev_lt : m_prev < 2 * j := by omega
  have hcollapse : T j = foldedTransfer (2 * j) m_prev β O := by
    have hc := blockFoldedTransfer_eq_foldedTransfer_last heven
      (by omega : 1 ≤ j) (by omega : 0 + j ≤ 2 * j) β hO_cont hO_past0
    simpa only [T, show 0 + j - 1 = m_prev by omega] using hc
  have hO_supp_prev : ∀ U₁ U₂ : GaugeConfig N L,
      (∀ e : Link4D L, IsPastFoldedLink (2 * j) m_prev e → U₁ e = U₂ e) → O U₁ = O U₂ :=
    fun _ _ heq => hO_past0 _ _ fun e he0 =>
      heq e (IsPastFoldedLink.mono (Nat.zero_le m_prev) he0)
  let O_2j : GaugeConfig N L → ℝ := fun U =>
    O (timeShiftConfig (((2 * j : ℕ) : ZMod (L 0))) U)
  have hO2j_comp : ∀ U₁ U₂ : GaugeConfig N L,
      (∀ e : Link4D L, ¬IsPastFoldedLink (2 * j) m_prev e → U₁ e = U₂ e) →
        O_2j U₁ = O_2j U₂ := by
    intro U₁ U₂ heq
    dsimp only [O_2j]
    refine hO _ _ fun ⟨z, μ⟩ hμ hz0 => ?_
    dsimp only at hμ hz0
    rw [timeShiftConfig_apply, timeShiftConfig_apply]
    refine heq (timeShiftSite (((2 * j : ℕ) : ZMod (L 0))) z, μ) ?_
    unfold IsPastFoldedLink
    simp only [hμ, ↓reduceIte, timeShiftSite, Function.update_self, hz0, zero_add,
      ZMod.val_natCast_of_lt (by omega : 2 * j < L 0)]
    omega
  set μ : ℝ := wilsonExpectation N L β O
  have hmean_Tj : wilsonExpectation N L β (T j) = μ := by
    rw [hcollapse]
    exact wilsonExpectation_foldedTransfer heven hm_prev_lt β hO_cont hO_supp_prev
  have hTj_cont : Continuous (T j) := by
    rw [hcollapse]; exact continuous_foldedTransfer (2 * j) m_prev β hO_cont
  have hO2j_cont : Continuous O_2j := hO_cont.comp (continuous_timeShiftConfig _)
  have hmean_O2j : wilsonExpectation N L β O_2j = μ :=
    wilsonExpectation_timeShiftConfig β _ O
  have hmul1 : wilsonExpectation N L β (fun U => T j U * O_2j U) =
      wilsonExpectation N L β (fun U => O U * O_2j U) := by
    have ht := wilsonExpectation_foldedTransfer_mul heven hm_prev_lt β
      hO_cont hO2j_cont hO_supp_prev hO2j_comp
    simpa only [← hcollapse] using ht
  have hC2j_eq : sliceConnectedCorrelator N L β O (2 * j) =
      wilsonCovariance N L β (T j) O_2j := by
    have hcov1 : sliceConnectedCorrelator N L β O (2 * j) = wilsonCovariance N L β O O_2j := by
      unfold sliceConnectedCorrelator wilsonCovariance
      rw [hmean_O2j]
    rw [hcov1,
      wilsonCovariance_eq_mul_sub_p22 β hO_cont hO2j_cont,
      wilsonCovariance_eq_mul_sub_p22 β hTj_cont hO2j_cont,
      hmul1, hmean_Tj]
  have hΘ_inv : wilsonCovariance N L β (T j) O_2j =
      wilsonCovariance N L β O (T j) := by
    unfold wilsonCovariance
    rw [hmean_Tj, hmean_O2j]
    let F : GaugeConfig N L → ℝ := fun U => (T j U - μ) * (O U - μ)
    have hF_Θ : (fun U : GaugeConfig N L => (T j U - μ) * (O_2j U - μ)) =
        fun U => F (Θ U) := by
      funext U
      dsimp only [F, O_2j]
      rw [hTj_Θ U, hO_Θ U]
    rw [hF_Θ]
    dsimp only [Θ]
    have h1 := wilsonExpectation_timeShiftConfig β (((2 * j : ℕ) : ZMod (L 0)))
      (fun V => F (siteReflectConfig V))
    rw [h1, wilsonExpectation_siteReflectConfig_p22]
    refine congrArg (wilsonExpectation N L β) (funext fun U => ?_)
    dsimp only [F]; ring
  have hTj_comp : ∀ U₁ U₂ : GaugeConfig N L,
      (∀ e : Link4D L, ¬IsPastFoldedLink (2 * j) m_prev e → U₁ e = U₂ e) →
        T j U₁ = T j U₂ := by
    intro U₁ U₂ heq
    rw [hcollapse]
    exact foldedTransfer_congr_comp_p22 (2 * j) m_prev β O heq
  have hmul2 : wilsonExpectation N L β (fun U => O U * T j U) =
      wilsonExpectation N L β (fun U => T j U * T j U) := by
    have ht := wilsonExpectation_foldedTransfer_mul heven hm_prev_lt β
      hO_cont hTj_cont hO_supp_prev hTj_comp
    simpa only [← hcollapse] using ht.symm
  have hvar_eq : wilsonVariance N L β (T j) = wilsonCovariance N L β O (T j) := by
    have hself : wilsonVariance N L β (T j) = wilsonCovariance N L β (T j) (T j) := by
      unfold wilsonVariance wilsonCovariance
      congr 1; funext U; ring
    rw [hself,
      wilsonCovariance_eq_mul_sub_p22 β hTj_cont hTj_cont,
      wilsonCovariance_eq_mul_sub_p22 β hO_cont hTj_cont,
      hmul2, hmean_Tj]
  have hmain_eq : wilsonVariance N L β (T j) = sliceConnectedCorrelator N L β O (2 * j) := by
    rw [hvar_eq, ← hΘ_inv, ← hC2j_eq]
  have htele := (blockFoldedTransfer_iterated_rungLoss_product
    heven (k := 0) (ℓ := j) (by omega : 0 + j ≤ 2 * j) β hO_cont hO_past0
    (fun _ => []) (fun _ _ _ he => nomatch he)).1
  have hvarO_C0 : wilsonVariance N L β O = sliceConnectedCorrelator N L β O 0 := by
    unfold wilsonVariance sliceConnectedCorrelator
    congr 1; funext U
    have h0 : timeShiftConfig ((0 : ℕ) : ZMod (L 0)) U = U := by
      rw [Nat.cast_zero, timeShiftConfig_zero]
    rw [h0, sq]
  change wilsonVariance N L β (T j) +
      ∑ r ∈ Finset.range j, wilsonExpectation N L β (fun U => (T r U - T (r + 1) U) ^ 2) =
    wilsonVariance N L β O at htele
  rw [hmain_eq, hvarO_C0] at htele
  exact ⟨hTj_Θ, hmain_eq, by linarith⟩

private theorem uvIr_real_balance_p22
    {c0 cj c2j dj duv : ℝ}
    (hcj_nn : 0 ≤ cj) (hc2j_nn : 0 ≤ c2j) (hc2j_le_cj : c2j ≤ cj)
    (hdj_nn : 0 ≤ dj) (hduv_nn : 0 ≤ duv)
    (hdj_le : dj ≤ c2j) (hduv_le : duv ≤ 2 * (c0 + c2j))
    (hcs : 2 * cj ≤ Real.sqrt (c2j - dj) * Real.sqrt (2 * (c0 + c2j) - duv) +
      Real.sqrt (dj * duv)) :
    c2j * duv ≤ (2 * c2j * (c0 + c2j) - 4 * cj ^ 2) + 4 * cj * Real.sqrt (dj * duv) ∧
      c2j * duv ≤ 2 * c2j * (c0 - c2j) + 4 * c2j * Real.sqrt (dj * duv) ∧
      (0 < c2j →
        duv ≤ 2 * (c0 - c2j) + 4 * Real.sqrt (dj * duv) ∧
          duv ≤ 4 * (c0 - c2j) + 16 * dj) := by
  have hsq_root : (Real.sqrt (dj * duv)) ^ 2 = dj * duv :=
    Real.sq_sqrt (mul_nonneg hdj_nn hduv_nn)
  have h1_nn1 : 0 ≤ c2j - dj := by linarith
  have h1_nn2 : 0 ≤ 2 * (c0 + c2j) - duv := by linarith
  have hprod_nn : 0 ≤ dj * duv := mul_nonneg hdj_nn hduv_nn
  have hpart1 : c2j * duv ≤
      (2 * c2j * (c0 + c2j) - 4 * cj ^ 2) + 4 * cj * Real.sqrt (dj * duv) := by
    by_cases hcase : Real.sqrt (dj * duv) ≤ 2 * cj
    · have hsub : 2 * cj - Real.sqrt (dj * duv) ≤
          Real.sqrt (c2j - dj) * Real.sqrt (2 * (c0 + c2j) - duv) := by linarith
      have hsq : (2 * cj - Real.sqrt (dj * duv)) ^ 2 ≤
          (c2j - dj) * (2 * (c0 + c2j) - duv) := by
        have h1 := pow_le_pow_left₀ (by linarith) hsub 2
        rwa [mul_pow, Real.sq_sqrt h1_nn1, Real.sq_sqrt h1_nn2] at h1
      have hrhs_le : (c2j - dj) * (2 * (c0 + c2j) - duv) ≤
          c2j * (2 * (c0 + c2j) - duv) :=
        mul_le_mul_of_nonneg_right (by linarith) h1_nn2
      have hpoly : (2 * cj - Real.sqrt (dj * duv)) ^ 2 =
          4 * cj ^ 2 - 4 * cj * Real.sqrt (dj * duv) + dj * duv := by
        calc (2 * cj - Real.sqrt (dj * duv)) ^ 2
            = 4 * cj ^ 2 - 4 * cj * Real.sqrt (dj * duv) + (Real.sqrt (dj * duv)) ^ 2 := by ring
          _ = 4 * cj ^ 2 - 4 * cj * Real.sqrt (dj * duv) + dj * duv := by rw [hsq_root]
      linarith
    · have hlt : 2 * cj < Real.sqrt (dj * duv) := not_le.mp hcase
      have h1 : c2j * duv ≤ 2 * c2j * (c0 + c2j) := by
        have hm := mul_le_mul_of_nonneg_left hduv_le hc2j_nn
        linarith
      have h2 : 4 * cj ^ 2 ≤ 4 * cj * Real.sqrt (dj * duv) := by
        have hm := mul_le_mul_of_nonneg_left (le_of_lt hlt) (by linarith : 0 ≤ 2 * cj)
        have hnn : 0 ≤ 2 * cj * Real.sqrt (dj * duv) :=
          mul_nonneg (by linarith) (Real.sqrt_nonneg _)
        linarith
      linarith
  have hpart2 : c2j * duv ≤ 2 * c2j * (c0 - c2j) + 4 * c2j * Real.sqrt (dj * duv) := by
    by_cases hcase : Real.sqrt (dj * duv) ≤ 2 * c2j
    · have hsub : 2 * c2j - Real.sqrt (dj * duv) ≤
          Real.sqrt (c2j - dj) * Real.sqrt (2 * (c0 + c2j) - duv) := by linarith
      have hsq : (2 * c2j - Real.sqrt (dj * duv)) ^ 2 ≤
          (c2j - dj) * (2 * (c0 + c2j) - duv) := by
        have h1 := pow_le_pow_left₀ (by linarith) hsub 2
        rwa [mul_pow, Real.sq_sqrt h1_nn1, Real.sq_sqrt h1_nn2] at h1
      have hrhs_le : (c2j - dj) * (2 * (c0 + c2j) - duv) ≤
          c2j * (2 * (c0 + c2j) - duv) :=
        mul_le_mul_of_nonneg_right (by linarith) h1_nn2
      have hpoly : (2 * c2j - Real.sqrt (dj * duv)) ^ 2 =
          4 * c2j ^ 2 - 4 * c2j * Real.sqrt (dj * duv) + dj * duv := by
        calc (2 * c2j - Real.sqrt (dj * duv)) ^ 2
            = 4 * c2j ^ 2 - 4 * c2j * Real.sqrt (dj * duv) + (Real.sqrt (dj * duv)) ^ 2 := by ring
          _ = 4 * c2j ^ 2 - 4 * c2j * Real.sqrt (dj * duv) + dj * duv := by rw [hsq_root]
      linarith
    · have hlt : 2 * c2j < Real.sqrt (dj * duv) := not_le.mp hcase
      have h1 : c2j * duv ≤ 2 * c2j * (c0 - c2j) + 4 * c2j ^ 2 := by
        have hm := mul_le_mul_of_nonneg_left hduv_le hc2j_nn
        linarith
      have h2 : 4 * c2j ^ 2 ≤ 4 * c2j * Real.sqrt (dj * duv) := by
        have hm := mul_le_mul_of_nonneg_left (le_of_lt hlt) (by linarith : 0 ≤ 2 * c2j)
        have hnn : 0 ≤ 2 * c2j * Real.sqrt (dj * duv) :=
          mul_nonneg (by linarith) (Real.sqrt_nonneg _)
        linarith
      linarith
  refine ⟨hpart1, hpart2, ?_⟩
  intro hc2j_pos
  have hdiv : duv ≤ 2 * (c0 - c2j) + 4 * Real.sqrt (dj * duv) := by
    have hrw : 2 * c2j * (c0 - c2j) + 4 * c2j * Real.sqrt (dj * duv) =
        c2j * (2 * (c0 - c2j) + 4 * Real.sqrt (dj * duv)) := by ring
    rw [hrw] at hpart2
    exact le_of_mul_le_mul_left hpart2 hc2j_pos
  have hyoung : 4 * Real.sqrt (dj * duv) ≤ (1 / 2 : ℝ) * duv + 8 * dj := by
    rw [Real.sqrt_mul hdj_nn]
    have hsq_nn : 0 ≤ (Real.sqrt duv - 4 * Real.sqrt dj) ^ 2 := sq_nonneg _
    have hexp : (Real.sqrt duv - 4 * Real.sqrt dj) ^ 2 =
        duv - 8 * (Real.sqrt dj * Real.sqrt duv) + 16 * dj := by
      calc (Real.sqrt duv - 4 * Real.sqrt dj) ^ 2
          = (Real.sqrt duv) ^ 2 - 8 * (Real.sqrt dj * Real.sqrt duv) +
              16 * (Real.sqrt dj) ^ 2 := by ring
        _ = duv - 8 * (Real.sqrt dj * Real.sqrt duv) + 16 * dj := by
              rw [Real.sq_sqrt hduv_nn, Real.sq_sqrt hdj_nn]
    linarith
  exact ⟨hdiv, by linarith⟩

/-- **Exact Non-Perturbative UV-vs-IR Rung-`j` Hankel-Defect Balance on `L 0 = 4 * j` (`j ≥ 2`)**:
On every 4D periodic torus with `L 0 = 4 * j` (`j ≥ 2`, `β ≥ 0`) and every continuous `SU(N)`
gauge-invariant zero-slice spatial observable `O` (`IsZeroSliceSpatialObservable O`), let
`T_r := blockFoldedTransfer (2 * j) 0 β r O`, `Δ_j := ⟨(T_j - T_{j+1})²⟩_β` (the `j`-th rung
variance loss of the time-evolved state `T_j`), and
`δ_UV := ⟨(ψ_j - foldedTransfer (2 * j) j β ψ_j)²⟩_β` (the equal-time one-rung fluctuation of
`ψ_j = O_j + O_{3j}`). Combining `wilsonVariance_blockFoldedTransfer_quarterTorus_eq_correlator`
(`Var_β(T_j) = C_O(2 * j)`) with the orthogonal decomposition of `P_j = foldedTransfer (2 * j) j β`
and unit-step correlator monotonicity `C_O(2 * j) ≤ C_O(j)` yields:
1. **Exact Hankel-defect balance**:
   `C_O(2 * j) * δ_UV ≤ (2 * C_O(2 * j) * (C_O(0) + C_O(2 * j)) - 4 * C_O(j)²) +
     4 * C_O(j) * Real.sqrt (Δ_j * δ_UV)`;
2. **Monotonicity-reduced UV-vs-IR balance**:
   `C_O(2 * j) * δ_UV ≤ 2 * C_O(2 * j) * (C_O(0) - C_O(2 * j)) +
     4 * C_O(2 * j) * Real.sqrt (Δ_j * δ_UV)`;
3. **Strict-positivity & Young-reduced dichotomy** (whenever `0 < C_O(2 * j)`, which holds
   unconditionally for `O = zeroSliceOctahedralScalarPlaquette x` at all `β > 0`):
   `δ_UV ≤ 2 * (C_O(0) - C_O(2 * j)) + 4 * Real.sqrt (Δ_j * δ_UV)` and
   `δ_UV ≤ 4 * (∑ r ∈ Finset.range j, ⟨(T_r - T_{r+1})²⟩_β) + 16 * Δ_j`. -/
theorem quarterTorus_uvIr_rungLoss_balance
    {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] {j : ℕ}
    (hj : 2 ≤ j) (hL0 : L 0 = 4 * j) {β : ℝ} (hβ : 0 ≤ β)
    {O : GaugeConfig N L → ℝ} (hO : IsZeroSliceSpatialObservable O)
    (hO_gauge : ∀ (γ : Site4D L → SUN N) (U : GaugeConfig N L), O (gaugeTransform γ U) = O U)
    (hO_cont : Continuous O) :
    let C := sliceConnectedCorrelator N L β O
    let T : ℕ → GaugeConfig N L → ℝ := fun r => blockFoldedTransfer (2 * j) 0 β r O
    let ψ_j : GaugeConfig N L → ℝ := fun U =>
      O (timeShiftConfig (j : ZMod (L 0)) U) +
        O (timeShiftConfig (((3 * j : ℕ) : ZMod (L 0))) U)
    let Δ_j : ℝ := wilsonExpectation N L β (fun U => (T j U - T (j + 1) U) ^ 2)
    let δ_UV : ℝ := wilsonExpectation N L β
      (fun U => (ψ_j U - foldedTransfer (2 * j) j β ψ_j U) ^ 2)
    C (2 * j) * δ_UV ≤
        (2 * C (2 * j) * (C 0 + C (2 * j)) - 4 * (C j) ^ 2) +
          4 * C j * Real.sqrt (Δ_j * δ_UV) ∧
      C (2 * j) * δ_UV ≤
        2 * C (2 * j) * (C 0 - C (2 * j)) +
          4 * C (2 * j) * Real.sqrt (Δ_j * δ_UV) ∧
      (0 < C (2 * j) →
        δ_UV ≤ 2 * (C 0 - C (2 * j)) + 4 * Real.sqrt (Δ_j * δ_UV) ∧
          δ_UV ≤ 4 * (∑ r ∈ Finset.range j,
            wilsonExpectation N L β (fun U => (T r U - T (r + 1) U) ^ 2)) + 16 * Δ_j) := by
  intro C T ψ_j Δ_j δ_UV
  have heven : L 0 = 2 * (2 * j) := by omega
  have hM2 : 2 ≤ 2 * j := by omega
  have hj1 : 1 ≤ j := by omega
  have hjM : j < 2 * j := by omega
  have h3j_eq : 2 * (2 * j) - j = 3 * j := by omega
  rcases wilsonVariance_blockFoldedTransfer_quarterTorus_eq_correlator
    hj hL0 β hO hO_gauge hO_cont with ⟨_, hvar_Tj, hcum_eq⟩
  have hratio := wilsonVariance_blockFoldedTransfer_ge_correlator_ratio
    heven hj1 hjM β hO hO_cont
  have hψ_eq : (fun U : GaugeConfig N L =>
      O (timeShiftConfig (j : ZMod (L 0)) U) +
        O (timeShiftConfig (((2 * (2 * j) - j : ℕ) : ZMod (L 0))) U)) = ψ_j := by
    rw [h3j_eq]
  have hcov_Tj_ψ : wilsonCovariance N L β (T j) ψ_j = 2 * C j := by
    have h2 := hratio.2.1; rwa [hψ_eq] at h2
  have hvar_ψ : wilsonVariance N L β ψ_j = 2 * (C 0 + C (2 * j)) := by
    have h3 := hratio.2.2.1; rwa [hψ_eq] at h3
  have hO_past0 : ∀ U₁ U₂ : GaugeConfig N L,
      (∀ e : Link4D L, IsPastFoldedLink (2 * j) 0 e → U₁ e = U₂ e) → O U₁ = O U₂ := by
    intro U₁ U₂ heq
    refine hO U₁ U₂ fun ⟨z, μ⟩ hμ hz0 => ?_
    dsimp only at hμ hz0
    refine heq (z, μ) (IsFoldedBoundarySpatialLink.isPastFoldedLink ⟨hμ, Or.inl ?_⟩)
    dsimp only; rw [hz0, ZMod.val_zero]
  set m_prev : ℕ := j - 1
  have hm_prev_lt : m_prev < 2 * j := by omega
  have hcollapse : T j = foldedTransfer (2 * j) m_prev β O := by
    have hc := blockFoldedTransfer_eq_foldedTransfer_last heven
      hj1 (by omega : 0 + j ≤ 2 * j) β hO_cont hO_past0
    simpa only [T, show 0 + j - 1 = m_prev by omega] using hc
  have hTj_cont : Continuous (T j) := by
    rw [hcollapse]; exact continuous_foldedTransfer (2 * j) m_prev β hO_cont
  have hTj_past : ∀ U₁ U₂ : GaugeConfig N L,
      (∀ e : Link4D L, IsPastFoldedLink (2 * j) j e → U₁ e = U₂ e) → T j U₁ = T j U₂ := by
    intro U₁ U₂ heq
    rw [hcollapse]
    exact foldedTransfer_congr_succ heven hm_prev_lt β O
      (by simpa only [show m_prev + 1 = j by omega] using heq)
  have hTj1_eq : T (j + 1) = foldedTransfer (2 * j) j β (T j) := by
    change foldedTransfer (2 * j) (0 + j) β (T j) = foldedTransfer (2 * j) j β (T j)
    rw [Nat.zero_add]
  have hψ_cont : Continuous ψ_j :=
    (hO_cont.comp (continuous_timeShiftConfig _)).add
      (hO_cont.comp (continuous_timeShiftConfig _))
  have hψ_past : ∀ U₁ U₂ : GaugeConfig N L,
      (∀ e : Link4D L, IsPastFoldedLink (2 * j) j e → U₁ e = U₂ e) → ψ_j U₁ = ψ_j U₂ := by
    intro U₁ U₂ heq
    dsimp only [ψ_j]
    have h1 : O (timeShiftConfig (j : ZMod (L 0)) U₁) =
        O (timeShiftConfig (j : ZMod (L 0)) U₂) := by
      refine hO _ _ fun ⟨z, μ⟩ hμ hz0 => ?_
      dsimp only at hμ hz0
      rw [timeShiftConfig_apply, timeShiftConfig_apply]
      refine heq (timeShiftSite (j : ZMod (L 0)) z, μ)
        (IsFoldedBoundarySpatialLink.isPastFoldedLink ⟨hμ, Or.inl ?_⟩)
      dsimp only [timeShiftSite]
      rw [Function.update_self, hz0, zero_add, ZMod.val_natCast_of_lt (by omega : j < L 0)]
    have h2 : O (timeShiftConfig (((3 * j : ℕ) : ZMod (L 0))) U₁) =
        O (timeShiftConfig (((3 * j : ℕ) : ZMod (L 0))) U₂) := by
      refine hO _ _ fun ⟨z, μ⟩ hμ hz0 => ?_
      dsimp only at hμ hz0
      rw [timeShiftConfig_apply, timeShiftConfig_apply]
      refine heq (timeShiftSite (((3 * j : ℕ) : ZMod (L 0))) z, μ)
        (IsFoldedBoundarySpatialLink.isPastFoldedLink ⟨hμ, Or.inr ?_⟩)
      dsimp only [timeShiftSite]
      rw [Function.update_self, hz0, zero_add,
        ZMod.val_natCast_of_lt (by omega : 3 * j < L 0)]
      omega
    rw [h1, h2]
  have hΔ_eq_fold : Δ_j =
      wilsonExpectation N L β (fun U => (T j U - foldedTransfer (2 * j) j β (T j) U) ^ 2) := by
    dsimp only [Δ_j]; rw [hTj1_eq]
  have hpyth_Tj : Δ_j + wilsonVariance N L β (T (j + 1)) = C (2 * j) := by
    have hp := wilsonVariance_foldedTransfer_pythagoras heven hjM β hTj_cont hTj_past
    rw [← hΔ_eq_fold, ← hTj1_eq, hvar_Tj] at hp
    exact hp
  have hpyth_ψ : δ_UV + wilsonVariance N L β (foldedTransfer (2 * j) j β ψ_j) =
      2 * (C 0 + C (2 * j)) := by
    have hp := wilsonVariance_foldedTransfer_pythagoras heven hjM β hψ_cont hψ_past
    rwa [hvar_ψ] at hp
  have hΔ_nn : 0 ≤ Δ_j := wilsonExpectation_nonneg_p22 β (fun _ => sq_nonneg _)
  have hδ_nn : 0 ≤ δ_UV := wilsonExpectation_nonneg_p22 β (fun _ => sq_nonneg _)
  have hvarTj1_nn : 0 ≤ wilsonVariance N L β (T (j + 1)) :=
    wilsonExpectation_nonneg_p22 β (fun _ => sq_nonneg _)
  have hvarPψ_nn : 0 ≤ wilsonVariance N L β (foldedTransfer (2 * j) j β ψ_j) :=
    wilsonExpectation_nonneg_p22 β (fun _ => sq_nonneg _)
  have horth_all := foldedTransfer_selfAdjoint_and_orthProj_past
    heven hjM β hTj_cont hψ_cont hTj_past hψ_past
  have hTj1_cont : Continuous (T (j + 1)) := by
    rw [hTj1_eq]; exact continuous_foldedTransfer (2 * j) j β hTj_cont
  have hPψ_cont : Continuous (foldedTransfer (2 * j) j β ψ_j) :=
    continuous_foldedTransfer (2 * j) j β hψ_cont
  have hcov_diff : wilsonCovariance N L β (T j) ψ_j -
      wilsonCovariance N L β (T (j + 1)) (foldedTransfer (2 * j) j β ψ_j) =
      wilsonExpectation N L β
        (fun U => (T j U - T (j + 1) U) * (ψ_j U - foldedTransfer (2 * j) j β ψ_j U)) := by
    have hcov_par : wilsonCovariance N L β (T (j + 1)) ψ_j =
        wilsonCovariance N L β (T (j + 1)) (foldedTransfer (2 * j) j β ψ_j) := by
      rw [hTj1_eq]; exact horth_all.2.2.2.2.1
    have hmean1 : wilsonExpectation N L β (T (j + 1)) = wilsonExpectation N L β (T j) := by
      rw [hTj1_eq]; exact wilsonExpectation_foldedTransfer heven hjM β hTj_cont hTj_past
    rw [← hcov_par,
      wilsonCovariance_eq_mul_sub_p22 β hTj_cont hψ_cont,
      wilsonCovariance_eq_mul_sub_p22 β hTj1_cont hψ_cont, hmean1]
    have hsub_mul : wilsonExpectation N L β (fun U => T j U * ψ_j U) -
        wilsonExpectation N L β (fun U => T (j + 1) U * ψ_j U) =
        wilsonExpectation N L β (fun U => (T j U - T (j + 1) U) * ψ_j U) := by
      rw [← wilsonExpectation_sub_p22 β
        (f := fun U => T j U * ψ_j U) (g := fun U => T (j + 1) U * ψ_j U)
        (hTj_cont.mul hψ_cont) (hTj1_cont.mul hψ_cont)]
      refine congrArg (wilsonExpectation N L β) (funext fun U => by ring)
    have h3 : wilsonExpectation N L β
        (fun U => (T j U - T (j + 1) U) * (ψ_j U - foldedTransfer (2 * j) j β ψ_j U)) =
        wilsonExpectation N L β (fun U => (T j U - T (j + 1) U) * ψ_j U) := by
      rw [hTj1_eq]; exact horth_all.2.2.1
    linarith [hsub_mul, h3]
  have hcs_par : wilsonCovariance N L β (T (j + 1)) (foldedTransfer (2 * j) j β ψ_j) ≤
      Real.sqrt (C (2 * j) - Δ_j) * Real.sqrt (2 * (C 0 + C (2 * j)) - δ_UV) := by
    have hsq := wilsonCovariance_sq_le_p22 β hTj1_cont hPψ_cont
    have hv1 : wilsonVariance N L β (T (j + 1)) = C (2 * j) - Δ_j := by linarith
    have hv2 : wilsonVariance N L β (foldedTransfer (2 * j) j β ψ_j) =
        2 * (C 0 + C (2 * j)) - δ_UV := by linarith
    rw [hv1, hv2] at hsq
    have hle := Real.sqrt_le_sqrt hsq
    rw [Real.sqrt_sq_eq_abs, Real.sqrt_mul (by linarith : 0 ≤ C (2 * j) - Δ_j)] at hle
    exact (le_abs_self _).trans hle
  have hcs_perp : wilsonExpectation N L β
      (fun U => (T j U - T (j + 1) U) * (ψ_j U - foldedTransfer (2 * j) j β ψ_j U)) ≤
      Real.sqrt (Δ_j * δ_UV) := by
    have hsq := wilsonExpectation_mul_sq_le_p22 β (hTj_cont.sub hTj1_cont) (hψ_cont.sub hPψ_cont)
    have hle := Real.sqrt_le_sqrt hsq
    rw [Real.sqrt_sq_eq_abs] at hle
    exact (le_abs_self _).trans hle
  have h2Cj_le : 2 * C j ≤
      Real.sqrt (C (2 * j) - Δ_j) * Real.sqrt (2 * (C 0 + C (2 * j)) - δ_UV) +
        Real.sqrt (Δ_j * δ_UV) := by
    linarith [hcov_Tj_ψ, hcov_diff, hcs_par, hcs_perp]
  have hCj_nn : 0 ≤ C j :=
    sliceConnectedCorrelator_nonneg_all_times heven hM2 hβ hO hO_gauge hO_cont j
  have hC2j_nn : 0 ≤ C (2 * j) :=
    sliceConnectedCorrelator_nonneg_all_times heven hM2 hβ hO hO_gauge hO_cont (2 * j)
  have hC2j_le_Cj : C (2 * j) ≤ C j :=
    sliceConnectedCorrelator_unit_antitone heven hM2 hβ hO hO_gauge hO_cont (by omega) le_rfl
  rcases uvIr_real_balance_p22 hCj_nn hC2j_nn hC2j_le_Cj hΔ_nn hδ_nn
    (by linarith : Δ_j ≤ C (2 * j)) (by linarith : δ_UV ≤ 2 * (C 0 + C (2 * j))) h2Cj_le with
    ⟨hp1, hp2, hp3⟩
  refine ⟨hp1, hp2, fun hpos => ?_⟩
  rcases hp3 hpos with ⟨hd1, hd2⟩
  rw [← hcum_eq] at hd2
  exact ⟨hd1, hd2⟩

/-- **Unconditional `Ω(β⁻²)`, `1 / V_3`-Free, `N`-Uniform Positive-Time Glueball & `O_h`-Clover
Correlator Drops Across All Positive Separations `1 ≤ τ < L 0`**:
1. **General unit-rung-to-correlator bridge** (`∀ M ≥ 1, L 0 = 2 * M, ∀ β ≥ 0`): for any continuous
   `SU(N)` gauge-invariant zero-slice spatial observable `O` (`IsZeroSliceSpatialObservable O`) and
   any positive time separation `1 ≤ τ ≤ 2 * M - 1`,
   `C_O(0) * ⟨(O - foldedTransfer M 0 β O)²⟩_β ≤ C_O(0)² - C_O(1)²` and
   `(1 / 2) * ⟨(O - foldedTransfer M 0 β O)²⟩_β ≤ C_O(0) - C_O(1) ≤ C_O(0) - C_O(τ)`;
2. **Sharp `Ω(β⁻²)`, `N`-uniform positive-time correlator drops (`∀ N ≥ 2, β ≥ β₀(N)`)**:
   - **Local `O_h`-clover `P_oct = zeroSliceOctahedralScalarPlaquette x`** (both unconditional
     additive drop AND unconditional multiplicative ratio contraction across `1 ≤ τ ≤ 2 * M - 1`,
     requiring no `χ_max` hypothesis):
     `(N² - 1) / (331776 * N² * β²) ≤ C_{P_oct}(0) - C_{P_oct}(1) ≤ C_{P_oct}(0) - C_{P_oct}(τ)`
     and
     `C_{P_oct}(τ) ≤ (1 - (N² - 1) / (331776 * N² * β²)) * C_{P_oct}(0)`;
   - **Extensive `(L_1 L_2 L_3)^{-1/2}`-normalized 3D zero-momentum (`p = 0`, `A_1^{++}`) glueball
     slice sum `O_zm = sliceZeroMomentumOctahedralClover 0`**:
     - **Unconditional `1 / V_3`-free absolute positive-time drop**:
       `(N² - 1) / (2985984 * N² * β²) ≤ C_{O_zm}(0) - C_{O_zm}(1) ≤ C_{O_zm}(0) - C_{O_zm}(τ)`;
     - **`χ_max`-conditional multiplicative positive-time contraction**: whenever the spatial
       susceptibility obeys `∑_y Cov_β(P_oct(0, 0), P_oct(0, y)) ≤ χ_max` (`χ_max > 0`),
       `C_{O_zm}(τ) ≤ (1 - (N² - 1) / (2985984 * N² * χ_max * β²)) * C_{O_zm}(0)`. -/
theorem positiveTime_sliceConnectedCorrelator_drop_ge_inv_beta_sq
    {N : ℕ} (hN : 2 ≤ N) :
    (∀ (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)] {M : ℕ},
      L 0 = 2 * M → 1 ≤ M → ∀ {β : ℝ}, 0 ≤ β →
      ∀ {O : GaugeConfig N L → ℝ}, IsZeroSliceSpatialObservable O →
      (∀ (γ : Site4D L → SUN N) (U : GaugeConfig N L), O (gaugeTransform γ U) = O U) →
      Continuous O →
      let C := sliceConnectedCorrelator N L β O
      let Δ₀ := wilsonExpectation N L β (fun U => (O U - foldedTransfer M 0 β O U) ^ 2)
      C 0 * Δ₀ ≤ (C 0) ^ 2 - (C 1) ^ 2 ∧
        ∀ {τ : ℕ}, 1 ≤ τ → τ ≤ 2 * M - 1 →
          (1 / 2 : ℝ) * Δ₀ ≤ C 0 - C 1 ∧ C 0 - C 1 ≤ C 0 - C τ) ∧
    ∃ β₀ : ℝ, 0 < β₀ ∧
      ∀ (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)] {M : ℕ},
        L 0 = 2 * M → 1 ≤ M → (∀ i : Fin 3, 3 ≤ L i.succ) →
        ∀ {β : ℝ}, β₀ ≤ β → ∀ {τ : ℕ}, 1 ≤ τ → τ ≤ 2 * M - 1 →
        (∀ x : Site4D L,
          let C_oct := sliceConnectedCorrelator N L β (zeroSliceOctahedralScalarPlaquette x);
          ((N : ℝ) ^ 2 - 1) / (331776 * (N : ℝ) ^ 2 * β ^ 2) ≤ C_oct 0 - C_oct 1 ∧
            C_oct 0 - C_oct 1 ≤ C_oct 0 - C_oct τ ∧
            C_oct τ ≤ (1 - ((N : ℝ) ^ 2 - 1) / (331776 * (N : ℝ) ^ 2 * β ^ 2)) * C_oct 0) ∧
        (let C_zm := sliceConnectedCorrelator N L β
            (sliceZeroMomentumOctahedralClover (0 : ZMod (L 0)));
          ((N : ℝ) ^ 2 - 1) / (2985984 * (N : ℝ) ^ 2 * β ^ 2) ≤ C_zm 0 - C_zm 1 ∧
            C_zm 0 - C_zm 1 ≤ C_zm 0 - C_zm τ ∧
            (∀ {χ_max : ℝ}, 0 < χ_max →
              (∑ y : ZMod (L 1) × ZMod (L 2) × ZMod (L 3),
                wilsonCovariance N L β
                  (sliceOctahedralScalarPlaquette (0 : ZMod (L 0)) (embedZeroSliceSite 0))
                  (sliceOctahedralScalarPlaquette (0 : ZMod (L 0)) (embedZeroSliceSite y))) ≤
                χ_max →
              C_zm τ ≤
                (1 - ((N : ℝ) ^ 2 - 1) / (2985984 * (N : ℝ) ^ 2 * χ_max * β ^ 2)) * C_zm 0)) := by
  have hgen : ∀ (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)] {M : ℕ},
      L 0 = 2 * M → 1 ≤ M → ∀ {β : ℝ}, 0 ≤ β →
      ∀ {O : GaugeConfig N L → ℝ}, IsZeroSliceSpatialObservable O →
      (∀ (γ : Site4D L → SUN N) (U : GaugeConfig N L), O (gaugeTransform γ U) = O U) →
      Continuous O →
      let C := sliceConnectedCorrelator N L β O
      let Δ₀ := wilsonExpectation N L β (fun U => (O U - foldedTransfer M 0 β O U) ^ 2)
      C 0 * Δ₀ ≤ (C 0) ^ 2 - (C 1) ^ 2 ∧
        ∀ {τ : ℕ}, 1 ≤ τ → τ ≤ 2 * M - 1 →
          (1 / 2 : ℝ) * Δ₀ ≤ C 0 - C 1 ∧ C 0 - C 1 ≤ C 0 - C τ := by
    intro L _ M heven hM1 β hβ O hO hO_gauge hO_cont C Δ₀
    have h0_lt : 0 < M := by omega
    have hO_past0 : ∀ U₁ U₂ : GaugeConfig N L,
        (∀ e : Link4D L, IsPastFoldedLink M 0 e → U₁ e = U₂ e) → O U₁ = O U₂ := by
      intro U₁ U₂ heq
      refine hO U₁ U₂ fun ⟨z, μ⟩ hμ hz0 => ?_
      dsimp only at hμ hz0
      refine heq (z, μ) (IsFoldedBoundarySpatialLink.isPastFoldedLink ⟨hμ, Or.inl ?_⟩)
      dsimp only; rw [hz0, ZMod.val_zero]
    let O₁ : GaugeConfig N L → ℝ := fun U => O (timeShiftConfig ((1 : ℕ) : ZMod (L 0)) U)
    have hO₁_cont : Continuous O₁ := hO_cont.comp (continuous_timeShiftConfig _)
    have hO₁_comp0 : ∀ U₁ U₂ : GaugeConfig N L,
        (∀ e : Link4D L, ¬IsPastFoldedLink M 0 e → U₁ e = U₂ e) → O₁ U₁ = O₁ U₂ := by
      intro U₁ U₂ heq
      dsimp only [O₁]
      refine hO _ _ fun ⟨z, μ⟩ hμ hz0 => ?_
      dsimp only at hμ hz0
      rw [timeShiftConfig_apply, timeShiftConfig_apply]
      refine heq (timeShiftSite ((1 : ℕ) : ZMod (L 0)) z, μ) ?_
      rw [isPastFoldedLink_zero_iff heven]
      intro ⟨_, h0⟩
      dsimp only [timeShiftSite] at h0
      rw [Function.update_self, hz0, zero_add] at h0
      have hval := congrArg ZMod.val h0
      rw [ZMod.val_natCast_of_lt (by omega : 1 < L 0), ZMod.val_zero] at hval
      omega
    have hT1_cont : Continuous (foldedTransfer M 0 β O) :=
      continuous_foldedTransfer M 0 β hO_cont
    have hmean_T1 : wilsonExpectation N L β (foldedTransfer M 0 β O) =
        wilsonExpectation N L β O :=
      wilsonExpectation_foldedTransfer heven h0_lt β hO_cont hO_past0
    have hmean_O₁ : wilsonExpectation N L β O₁ = wilsonExpectation N L β O :=
      wilsonExpectation_timeShiftConfig β _ O
    have hmul : wilsonExpectation N L β (fun U => foldedTransfer M 0 β O U * O₁ U) =
        wilsonExpectation N L β (fun U => O U * O₁ U) :=
      wilsonExpectation_foldedTransfer_mul heven h0_lt β hO_cont hO₁_cont hO_past0 hO₁_comp0
    have hcov_eq : wilsonCovariance N L β (foldedTransfer M 0 β O) O₁ = C 1 := by
      have hc1 : C 1 = wilsonCovariance N L β O O₁ := by
        unfold C sliceConnectedCorrelator wilsonCovariance
        rw [hmean_O₁]
      rw [hc1,
        wilsonCovariance_eq_mul_sub_p22 β hT1_cont hO₁_cont,
        wilsonCovariance_eq_mul_sub_p22 β hO_cont hO₁_cont,
        hmul, hmean_T1]
    have hvar_O : wilsonVariance N L β O = C 0 := by
      unfold wilsonVariance C sliceConnectedCorrelator
      congr 1; funext U
      have h0 : timeShiftConfig ((0 : ℕ) : ZMod (L 0)) U = U := by
        rw [Nat.cast_zero, timeShiftConfig_zero]
      rw [h0, sq]
    have hvar_O₁ : wilsonVariance N L β O₁ = C 0 := by
      unfold wilsonVariance
      rw [hmean_O₁]
      have hs := wilsonExpectation_timeShiftConfig β ((1 : ℕ) : ZMod (L 0))
        (fun U => (O U - wilsonExpectation N L β O) ^ 2)
      dsimp only [O₁]; rw [hs]; exact hvar_O
    have hpyth : Δ₀ + wilsonVariance N L β (foldedTransfer M 0 β O) = C 0 := by
      have hp := wilsonVariance_foldedTransfer_pythagoras heven h0_lt β hO_cont hO_past0
      rwa [hvar_O] at hp
    have hcs := wilsonCovariance_sq_le_p22 β hT1_cont hO₁_cont
    rw [hcov_eq, hvar_O₁] at hcs
    have hvarT1_eq : wilsonVariance N L β (foldedTransfer M 0 β O) = C 0 - Δ₀ := by linarith
    rw [hvarT1_eq] at hcs
    have hquad_ineq : C 0 * Δ₀ ≤ (C 0) ^ 2 - (C 1) ^ 2 := by
      calc C 0 * Δ₀ = (C 0) ^ 2 - (C 0 - Δ₀) * C 0 := by ring
        _ ≤ (C 0) ^ 2 - (C 1) ^ 2 := by linarith
    have hC0_nn : 0 ≤ C 0 := by
      rw [← hvar_O]; exact wilsonExpectation_nonneg_p22 β (fun _ => sq_nonneg _)
    have hΔ_nn : 0 ≤ Δ₀ := wilsonExpectation_nonneg_p22 β (fun _ => sq_nonneg _)
    have hvarT1_nn : 0 ≤ C 0 - Δ₀ := by
      rw [← hvarT1_eq]; exact wilsonExpectation_nonneg_p22 β (fun _ => sq_nonneg _)
    have hhalf_drop : (1 / 2 : ℝ) * Δ₀ ≤ C 0 - C 1 := by
      by_cases hC0_zero : C 0 = 0
      · have hΔ_zero : Δ₀ = 0 := by linarith
        have hC1_sq : (C 1) ^ 2 ≤ 0 := by
          rw [hC0_zero] at hcs; linarith
        have hC1_zero : C 1 = 0 := sq_eq_zero_iff.mp (le_antisymm hC1_sq (sq_nonneg _))
        rw [hC0_zero, hΔ_zero, hC1_zero]; norm_num
      · have hC0_pos : 0 < C 0 := lt_of_le_of_ne hC0_nn (Ne.symm hC0_zero)
        by_cases hC1_neg : C 1 < 0
        · linarith
        · have hC1_nn : 0 ≤ C 1 := not_lt.mp hC1_neg
          have hC1_sq_le : (C 1) ^ 2 ≤ (C 0) ^ 2 := by
            have hd : 0 ≤ C 0 * Δ₀ := mul_nonneg hC0_nn hΔ_nn
            linarith
          have hC1_le : C 1 ≤ C 0 := by
            by_contra hgt
            have hlt : C 0 < C 1 := not_le.mp hgt
            have hprod_pos : 0 < (C 1 - C 0) * (C 1 + C 0) :=
              mul_pos (by linarith) (by linarith)
            have hprod_eq : (C 1 - C 0) * (C 1 + C 0) = (C 1) ^ 2 - (C 0) ^ 2 := by ring
            linarith
          have hfac : (C 0) ^ 2 - (C 1) ^ 2 ≤ 2 * C 0 * (C 0 - C 1) := by
            have hdiff : 2 * C 0 * (C 0 - C 1) - ((C 0) ^ 2 - (C 1) ^ 2) =
                (C 0 - C 1) ^ 2 := by ring
            have hsq_nn : 0 ≤ (C 0 - C 1) ^ 2 := sq_nonneg _
            linarith
          have h1 : C 0 * Δ₀ ≤ 2 * C 0 * (C 0 - C 1) := hquad_ineq.trans hfac
          have h2 : C 0 * ((1 / 2 : ℝ) * Δ₀) ≤ C 0 * (C 0 - C 1) := by linarith
          exact le_of_mul_le_mul_left h2 hC0_pos
    refine ⟨hquad_ineq, ?_⟩
    intro τ hτ1 hτ2
    refine ⟨hhalf_drop, ?_⟩
    by_cases hM2 : 2 ≤ M
    · have hCτ_le : C τ ≤ C 1 := by
        by_cases hτM : τ ≤ M
        · exact sliceConnectedCorrelator_unit_antitone heven hM2 hβ hO hO_gauge hO_cont hτ1 hτM
        · have hr := sliceConnectedCorrelator_reflect_period heven β hO (τ := τ) (by omega)
          dsimp only [C]
          rw [← hr]
          exact sliceConnectedCorrelator_unit_antitone heven hM2 hβ hO hO_gauge hO_cont
            (by omega) (by omega)
      linarith
    · have hτ_eq : τ = 1 := by omega
      subst hτ_eq; exact le_rfl
  obtain ⟨β₁, hβ₁_pos, hhalf⟩ := exists_beta_individualPlaquette_ge_half (N := N) (by omega)
  obtain ⟨β₂, hβ₂_pos, hzm_thm⟩ := weakCoupling_extensive_zeroMomentum_octahedralClover_inv_beta_sq hN
  refine ⟨hgen, max β₁ β₂, lt_max_of_lt_left hβ₁_pos, ?_⟩
  intro L _ M heven hM1 hLs β hβ τ hτ1 hτ2
  have hβ₁ : β₁ ≤ β := le_trans (le_max_left _ _) hβ
  have hβ₂ : β₂ ≤ β := le_trans (le_max_right _ _) hβ
  have hβ_pos : 0 < β := lt_of_lt_of_le hβ₁_pos hβ₁
  have hβ_nn : 0 ≤ β := le_of_lt hβ_pos
  have hL_ge2 : ∀ μ : Fin 4, 2 ≤ L μ := by
    intro μ
    fin_cases μ
    · change 2 ≤ L 0; omega
    · exact le_trans (by decide : 2 ≤ 3) (hLs 0)
    · exact le_trans (by decide : 2 ≤ 3) (hLs 1)
    · exact le_trans (by decide : 2 ≤ 3) (hLs 2)
  have hNr_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hNr : (N : ℝ) ≠ 0 := ne_of_gt hNr_pos
  have hN2_sub_pos : (0 : ℝ) < (N : ℝ) ^ 2 - 1 := by
    have h2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    nlinarith
  refine ⟨?_, ?_⟩
  · intro x
    let P₀ : GaugeConfig N L → ℝ := zeroSliceOctahedralScalarPlaquette x
    let C_oct := sliceConnectedCorrelator N L β P₀
    let e₀ : Link4D L := octahedralCloverAnchorLink x
    have hP₀_obs := isZeroSliceSpatialObservable_zeroSliceOctahedralScalarPlaquette (N := N) x
    have hP₀_gauge := zeroSliceOctahedralScalarPlaquette_gaugeTransform (N := N) x
    have hP₀_cont := continuous_zeroSliceOctahedralScalarPlaquette (N := N) x
    have hP₀_past0 : ∀ U₁ U₂ : GaugeConfig N L,
        (∀ e : Link4D L, IsPastFoldedLink M 0 e → U₁ e = U₂ e) → P₀ U₁ = P₀ U₂ := by
      intro U₁ U₂ heq
      refine hP₀_obs U₁ U₂ fun ⟨z, μ⟩ hμ hz0 => ?_
      dsimp only at hμ hz0
      refine heq (z, μ) (IsFoldedBoundarySpatialLink.isPastFoldedLink ⟨hμ, Or.inl ?_⟩)
      dsimp only; rw [hz0, ZMod.val_zero]
    have he₀_past0 : IsPastFoldedLink M 0 e₀ := by
      have hdef : e₀ = (shiftSite (Function.update x 0 0) 1, (2 : Fin 4)) := rfl
      refine IsFoldedBoundarySpatialLink.isPastFoldedLink ⟨?_, Or.inl ?_⟩
      · rw [hdef]; dsimp only; decide
      · rw [hdef]; simp [shiftSite]
    let ps : CloverIdx → Plaquette4D L := fun c => zeroSliceCloverPlaquette x c
    let w : CloverIdx → ℝ := fun _ => (1 : ℝ) / 12
    have hP₀_idx : (fun U : GaugeConfig N L =>
        (∑ c : CloverIdx, w c * (((plaquetteHolonomy U (ps c)).1.trace.re) / (N : ℝ))) + 0) =
        P₀ := by
      funext U
      dsimp only [P₀, w, ps, zeroSliceOctahedralScalarPlaquette]
      rw [add_zero, ← Finset.mul_sum, ← Finset.sum_div]
      field_simp [hNr]
    let c0 : CloverIdx := (⟨(0, 1), by decide⟩, false, false)
    have hS_inc : (Finset.univ : Finset CloverIdx).filter
        (fun c => e₀ ∈ boundaryFinset (ps c)) = {c0} := by
      ext c
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, e₀, ps]
      exact octahedralCloverAnchorLink_mem_iff_p20 hLs x c
    have hds := linkGibbsUpdate_fluct_indexedPlaquette_ge_inv_beta_sq
      hN hL_ge2 hβ_pos e₀ ps w 0
    dsimp only at hds
    have hrhs_idx : (fun U : GaugeConfig N L =>
        ((∑ c : CloverIdx, w c * (((plaquetteHolonomy U (ps c)).1.trace.re) / (N : ℝ))) + 0 -
          linkGibbsUpdate e₀ β
            (fun W => (∑ c : CloverIdx,
              w c * (((plaquetteHolonomy W (ps c)).1.trace.re) / (N : ℝ))) + 0) U) ^ 2) =
        fun U => (P₀ U - linkGibbsUpdate e₀ β P₀ U) ^ 2 := by
      funext U; have hu := congrFun hP₀_idx U; rw [hu, hP₀_idx]
    rw [hrhs_idx, hS_inc, Finset.sum_singleton] at hds
    set μ_p : ℝ := wilsonExpectation N L β
      (fun U => ((plaquetteHolonomy U (ps c0)).1.trace.re) / (N : ℝ))
    have hμ_ge : (1 / 2 : ℝ) ≤ μ_p := (hhalf L hβ₁ (ps c0)).1
    have hwμ_sq : (1 : ℝ) / 576 ≤ (w c0 * μ_p) ^ 2 := by
      dsimp only [w]
      have hμ2 : (1 / 4 : ℝ) ≤ μ_p ^ 2 := by
        calc (1 / 4 : ℝ) = (1 / 2 : ℝ) ^ 2 := by norm_num
          _ ≤ μ_p ^ 2 := pow_le_pow_left₀ (by norm_num) hμ_ge 2
      calc (1 : ℝ) / 576 = ((1 : ℝ) / 12) ^ 2 * (1 / 4 : ℝ) := by norm_num
        _ ≤ ((1 : ℝ) / 12) ^ 2 * μ_p ^ 2 := mul_le_mul_of_nonneg_left hμ2 (by positivity)
        _ = ((1 : ℝ) / 12 * μ_p) ^ 2 := by ring
    have hlink_lb : ((N : ℝ) ^ 2 - 1) / (165888 * (N : ℝ) ^ 2 * β ^ 2) ≤
        wilsonExpectation N L β (fun U => (P₀ U - linkGibbsUpdate e₀ β P₀ U) ^ 2) := by
      calc
        ((N : ℝ) ^ 2 - 1) / (165888 * (N : ℝ) ^ 2 * β ^ 2)
            = (((N : ℝ) ^ 2 - 1) * ((1 : ℝ) / 576)) / (288 * (N : ℝ) ^ 2 * β ^ 2) := by ring
        _ ≤ (((N : ℝ) ^ 2 - 1) * (w c0 * μ_p) ^ 2) / (288 * (N : ℝ) ^ 2 * β ^ 2) :=
            div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_left hwμ_sq (le_of_lt hN2_sub_pos))
              (by positivity)
        _ ≤ wilsonExpectation N L β (fun U => (P₀ U - linkGibbsUpdate e₀ β P₀ U) ^ 2) := hds
    have hdecomp := wilsonExpectation_foldedCondVariance_eq_pastLinkGibbsFluctSum
      heven (by omega : 0 < M) [e₀]
      (fun e he => by simp only [List.mem_singleton] at he; subst he; exact he₀_past0)
      β hP₀_cont hP₀_past0
    rw [wilsonExpectation_foldedCondVariance_eq heven (by omega : 0 < M) β hP₀_cont hP₀_past0]
      at hdecomp
    have hfluct_e₀ : pastLinkGibbsFluctSum N L [e₀] β P₀ =
        wilsonExpectation N L β (fun U => (P₀ U - linkGibbsUpdate e₀ β P₀ U) ^ 2) := by
      simp [pastLinkGibbsFluctSum]
    have hres_nn : 0 ≤ wilsonExpectation N L β
        (fun U => (pastLinkGibbsSweep [e₀] β P₀ U - foldedTransfer M 0 β P₀ U) ^ 2) :=
      wilsonExpectation_nonneg_p22 β (fun _ => sq_nonneg _)
    have hΔ₀_lb : ((N : ℝ) ^ 2 - 1) / (165888 * (N : ℝ) ^ 2 * β ^ 2) ≤
        wilsonExpectation N L β (fun U => (P₀ U - foldedTransfer M 0 β P₀ U) ^ 2) := by
      rw [hdecomp, hfluct_e₀]; linarith
    rcases (hgen L heven hM1 hβ_nn hP₀_obs hP₀_gauge hP₀_cont).2 hτ1 hτ2 with ⟨hdrop1, hdropτ⟩
    have hdrop_oct : ((N : ℝ) ^ 2 - 1) / (331776 * (N : ℝ) ^ 2 * β ^ 2) ≤ C_oct 0 - C_oct 1 := by
      have hhalf_lb : ((N : ℝ) ^ 2 - 1) / (331776 * (N : ℝ) ^ 2 * β ^ 2) =
          (1 / 2 : ℝ) * (((N : ℝ) ^ 2 - 1) / (165888 * (N : ℝ) ^ 2 * β ^ 2)) := by ring
      linarith
    have hC0_le1 : C_oct 0 ≤ 1 :=
      (zeroSliceOctahedralScalarPlaquette_correlator_zero_ge_volumeUniform
        hN (by omega : 2 ≤ L 0) hLs hβ_nn x).2
    have hratio_oct :
        (((N : ℝ) ^ 2 - 1) / (331776 * (N : ℝ) ^ 2 * β ^ 2)) * C_oct 0 ≤ C_oct 0 - C_oct τ := by
      have h1 : (((N : ℝ) ^ 2 - 1) / (331776 * (N : ℝ) ^ 2 * β ^ 2)) * C_oct 0 ≤
          ((N : ℝ) ^ 2 - 1) / (331776 * (N : ℝ) ^ 2 * β ^ 2) :=
        mul_le_of_le_one_right (by positivity) hC0_le1
      linarith
    exact ⟨hdrop_oct, hdropτ, by linarith⟩
  · let O_zm : GaugeConfig N L → ℝ := sliceZeroMomentumOctahedralClover (0 : ZMod (L 0))
    let C_zm := sliceConnectedCorrelator N L β O_zm
    have hOzm_obs : IsZeroSliceSpatialObservable O_zm := by
      intro U₁ U₂ heq
      unfold O_zm sliceZeroMomentumOctahedralClover
      refine congrArg ((1 / Real.sqrt ((L 1 * L 2 * L 3 : ℕ) : ℝ)) * ·)
        (Finset.sum_congr rfl fun y _ => ?_)
      unfold sliceOctahedralScalarPlaquette
      rw [timeShiftConfig_zero, timeShiftConfig_zero]
      exact isZeroSliceSpatialObservable_zeroSliceOctahedralScalarPlaquette
        (embedZeroSliceSite y) U₁ U₂ heq
    have hOzm_gauge : ∀ (γ : Site4D L → SUN N) (U : GaugeConfig N L),
        O_zm (gaugeTransform γ U) = O_zm U := by
      intro γ U
      unfold O_zm sliceZeroMomentumOctahedralClover
      refine congrArg ((1 / Real.sqrt ((L 1 * L 2 * L 3 : ℕ) : ℝ)) * ·)
        (Finset.sum_congr rfl fun y _ => ?_)
      unfold sliceOctahedralScalarPlaquette
      rw [timeShiftConfig_zero, timeShiftConfig_zero]
      exact zeroSliceOctahedralScalarPlaquette_gaugeTransform (embedZeroSliceSite y) γ U
    have hOzm_cont : Continuous O_zm := by
      unfold O_zm sliceZeroMomentumOctahedralClover
      refine continuous_const.mul (continuous_finsetSum _ fun y _ => ?_)
      exact (continuous_zeroSliceOctahedralScalarPlaquette _).comp (continuous_timeShiftConfig 0)
    rcases hzm_thm L (k := 0) (ℓ := 1) heven le_rfl (by omega : 0 + 1 ≤ M) hLs hβ₂ 1 0 with
      ⟨_, _, _, hfluct_ge, hfluct_le_blk, _, _, hcond⟩
    have hH_eq : (fun U : GaugeConfig N L =>
        (1 : ℝ) * sliceZeroMomentumOctahedralClover (((0 : ℕ) : ZMod (L 0))) U + 0) = O_zm := by
      funext U; dsimp only [O_zm]; rw [Nat.cast_zero]; ring
    have hΔ₀_zm : ((N : ℝ) ^ 2 - 1) / (1492992 * (N : ℝ) ^ 2 * β ^ 2) ≤
        wilsonExpectation N L β (fun U => (O_zm U - foldedTransfer M 0 β O_zm U) ^ 2) := by
      have h1 := hfluct_ge.trans hfluct_le_blk
      have hrw : (fun U : GaugeConfig N L =>
          (((1 : ℝ) * sliceZeroMomentumOctahedralClover (((0 : ℕ) : ZMod (L 0))) U + 0) -
            blockFoldedTransfer M 0 β 1
              (fun W => (1 : ℝ) *
                sliceZeroMomentumOctahedralClover (((0 : ℕ) : ZMod (L 0))) W + 0) U) ^ 2) =
          fun U => (O_zm U - foldedTransfer M 0 β O_zm U) ^ 2 := by
        funext U
        have hu := congrFun hH_eq U
        rw [hu, hH_eq]
        rfl
      rw [hrw] at h1
      simpa only [one_pow, mul_one] using h1
    rcases (hgen L heven hM1 hβ_nn hOzm_obs hOzm_gauge hOzm_cont).2 hτ1 hτ2 with
      ⟨hdrop1_zm, hdropτ_zm⟩
    have hdrop_zm :
        ((N : ℝ) ^ 2 - 1) / (2985984 * (N : ℝ) ^ 2 * β ^ 2) ≤ C_zm 0 - C_zm 1 := by
      have hhalf_lb : ((N : ℝ) ^ 2 - 1) / (2985984 * (N : ℝ) ^ 2 * β ^ 2) =
          (1 / 2 : ℝ) * (((N : ℝ) ^ 2 - 1) / (1492992 * (N : ℝ) ^ 2 * β ^ 2)) := by ring
      linarith
    refine ⟨hdrop_zm, hdropτ_zm, ?_⟩
    intro χ_max hχ_pos hχ_bd
    rcases hcond hχ_pos hχ_bd with ⟨hratio_fluct, _⟩
    have hvar_Ozm_eq : wilsonVariance N L β O_zm = C_zm 0 := by
      unfold wilsonVariance C_zm sliceConnectedCorrelator
      congr 1; funext U
      have h0 : timeShiftConfig ((0 : ℕ) : ZMod (L 0)) U = U := by
        rw [Nat.cast_zero, timeShiftConfig_zero]
      rw [h0, sq]
    have hvar_H_eq : wilsonVariance N L β
        (fun W => (1 : ℝ) * sliceZeroMomentumOctahedralClover (((0 : ℕ) : ZMod (L 0))) W + 0) =
        C_zm 0 := by
      rw [hH_eq, hvar_Ozm_eq]
    have hratio_Δ₀ :
        (((N : ℝ) ^ 2 - 1) / (1492992 * (N : ℝ) ^ 2 * χ_max * β ^ 2)) * C_zm 0 ≤
          wilsonExpectation N L β (fun U => (O_zm U - foldedTransfer M 0 β O_zm U) ^ 2) := by
      have h1 := hratio_fluct.trans hfluct_le_blk
      rw [hvar_H_eq] at h1
      have hrw : (fun U : GaugeConfig N L =>
          (((1 : ℝ) * sliceZeroMomentumOctahedralClover (((0 : ℕ) : ZMod (L 0))) U + 0) -
            blockFoldedTransfer M 0 β 1
              (fun W => (1 : ℝ) *
                sliceZeroMomentumOctahedralClover (((0 : ℕ) : ZMod (L 0))) W + 0) U) ^ 2) =
          fun U => (O_zm U - foldedTransfer M 0 β O_zm U) ^ 2 := by
        funext U
        have hu := congrFun hH_eq U
        rw [hu, hH_eq]
        rfl
      rwa [hrw] at h1
    have hhalf_ratio :
        (((N : ℝ) ^ 2 - 1) / (2985984 * (N : ℝ) ^ 2 * χ_max * β ^ 2)) * C_zm 0 ≤
          C_zm 0 - C_zm τ := by
      have h1 : (((N : ℝ) ^ 2 - 1) / (2985984 * (N : ℝ) ^ 2 * χ_max * β ^ 2)) * C_zm 0 =
          (1 / 2 : ℝ) *
            ((((N : ℝ) ^ 2 - 1) / (1492992 * (N : ℝ) ^ 2 * χ_max * β ^ 2)) * C_zm 0) := by
        ring
      linarith
    linarith

end TruthMines.YangMills4DMassGap
