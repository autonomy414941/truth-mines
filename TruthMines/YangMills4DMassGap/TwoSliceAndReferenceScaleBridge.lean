module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.Order.Real
public import Mathlib.Topology.Sequences
public import TruthMines.YangMills4DMassGap.ContinuumSpectralAndOctahedral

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
   `hasSpatialCollarConditionalVarianceFloor_of_spacingScaledPerRungFloor`):
   Proves exact commutativity of single-link heat-bath updates across plaquette-disjoint links and
   order-invariance `pastLinkGibbsFluctSum [e₁, e₂] = pastLinkGibbsFluctSum [e₂, e₁]`, yielding
   deterministic fixed-order `Var_β(H)`-normalized conditional-Gibbs fluctuation lower bounds
   across all 4-parameter nonlinear cross-slice bilinear polynomials (`1 ≤ k`) and spatially
   separated zero-slice bilinear polynomials (`k = 0`, instantiated concretely for `4 ≤ L 3`);
   proves an **all-`β` finite-torus quantitative ceiling and weak-coupling (`β → ∞`) No-Go theorem**
   showing under `hsingle_step` and `htemp_sched` that any uniform variance-ratio floor `1 - q_k²`
   across fixed lattice thickness `ℓ₀ ≥ 2` (`(s + 1) * ℓ₀ ≤ M_k`)—and hence across **even positions
   `2s` (`2(s + 1) ≤ M_k`) for single-slice `ℓ = 1` conditional variance or arbitrary-length
   collar-only update lists `es ⊆ IsPastFoldedLink M_k (2s)`**—must vanish at explicit rate
   `O(1 / m_k) = O(a(β_k)) → 0` (ruling out any constant `q₀ < 1` from fixed-thickness or
   collar-only updates); and conversely proves that extending updates to interior-slab links across
   all `ℓ_k = ⌈d_blk / a(β_k)⌉` unit rungs (`∑_{j=0}^{ℓ-1} ⟨(T_j h - T_{j+1} h)²⟩_β`) allows an
   **`O(a(β_k))` infinitesimal per-rung gauge-invariant floor `η_k = 2 γ_phys a(β_k)`** to compound
   into uniform `q₀ = exp(-γ_phys d_blk) < 1` in `HasSpatialCollarConditionalVarianceFloor`, with
   `(1 - O(a(β_k)))` of the variance reduction carried by the beyond-thickness-1 multiscale
   increment `⟨(T_1 h - T_ℓ h)²⟩_β`.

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
   thickness-1 fluctuation is bounded above by `ε₁ * Var_β(h)` (where Theorem 2 proves the
   worst-case `ε₁` vanishes as `O(a(β_k)) → 0`!), `⟨(T_1 h - T_ℓ h)²⟩_β` captures at least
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

/-- **Reconciling Weak-Coupling Slab Contraction with the `O(a(β))` Single-Slice No-Go Ceiling**:
If each unit rung `m ∈ [k, k + ⌈d_blk / a⌉ - 1]` satisfies an **`O(a)` infinitesimal per-rung
gauge-invariant conditional-variance floor** `(2 * γ_phys * a) * Var_β(g) ≤ ⟨(g - foldedTransfer M m β g)²⟩_β`
(`0 < a`, `0 < d_blk`, `0 < γ_phys`, `2 * γ_phys * a ≤ 1`, matching the `O(a(β_k))` single-slice
ceiling forced by `continuum_no_uniform_fixedThickness_or_evenPosition_collarOnly_floor_of_singleStep`),
then across physical block thickness `ℓ = ⌈d_blk / a⌉`, `HasSpatialCollarConditionalVarianceFloor`
holds with `a`-independent uniform contraction factor `q₀ = exp(-γ_phys * d_blk) ∈ (0, 1)`. -/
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


end TruthMines.YangMills4DMassGap
