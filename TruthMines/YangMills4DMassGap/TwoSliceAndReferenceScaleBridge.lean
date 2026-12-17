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

1. **Variance-Normalized, All-Block-Position (`1 ≤ k`, `1 ≤ ℓ`, `k + ℓ ≤ M`) Joint Two-Slice
   Linear, Shifted-Product, and Nonlinear Bilinear `O_h`-Clover Contraction**
   (`sliceOctahedralScalarPlaquette`,
   `wilsonVariance_blockFoldedTransfer_twoSliceOctahedralClover_le_volumeUniform`,
   `pastLinkGibbsFluctSum_and_blockFoldedTransfer_twoSliceBilinearOctahedralClover_ge_wilsonVariance`,
   `pastLinkGibbsFluctSum_shiftedProduct_twoSliceOctahedralClover_ge_wilsonVariance`):
   Uses `sharedIncidentPlaquettes_empty_of_foldedBoundarySlices` and the two-replica variance
   identity `wilsonVariance_eq_half_twoReplica` to prove 4D-volume-independent, `Var_β(H)`-normalized
   lower bounds directly on the conditional-Gibbs fluctuation sum `pastLinkGibbsFluctSum` and
   `blockFoldedTransfer` across both linear combinations
   `H = c_+ P_oct(k, x_+) + c_- P_oct(2M - k, x_-)` and nonlinear cross-slice bilinear polynomials
   `H = c_+ P_oct(k, x_+) + c_- P_oct(2M - k, x_-) + c_× P_oct(k, x_+) P_oct(2M - k, x_-) + c_0`
   (including raw and centered cross-slice products `(P_+ - a_+)(P_- - a_-)`), contrasting the
   `e^{-12 β}` local Haar comparison factor with the `e^{-12 β}`-free sufficient Gibbs-Dirichlet
   criterion `hasSpatialCollarConditionalVarianceFloor_of_pastLinkGibbsFluctSum_ratio`.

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

/-- **Variance-Normalized Conditional-Gibbs Fluctuation Sum (`pastLinkGibbsFluctSum`) and
Block-Transfer Contraction Across All Nonlinear Cross-Slice Bilinear `O_h`-Clover Polynomials on
`{x_0 = k, x_0 = 2M - k}` (`1 ≤ k`, `1 ≤ ℓ`, `k + ℓ ≤ M`)**:
For every interior block position `1 ≤ k` and thickness `1 ≤ ℓ` with `k + ℓ ≤ M` on `L 0 = 2 * M`
(`L_1, L_2, L_3 ≥ 3`, `β ≥ 0`), and every 4-parameter **nonlinear cross-slice bilinear observable**
`H(U) = c_+ * P_+(U) + c_- * P_-(U) + c_× * (P_+(U) * P_-(U)) + c_0`
(where `P_+ = sliceOctahedralScalarPlaquette k x_+` on `{x_0 = k}` and
`P_- = sliceOctahedralScalarPlaquette (2M - k) x_-` on `{x_0 = 2M - k}`, subsuming single-slice
clovers, two-slice linear sums, raw inter-slice products `P_+ * P_-`, and centered connected
inter-slice products `(P_+ - ⟨P_+⟩_β) * (P_- - ⟨P_-⟩_β)`):
1. Using the two-replica decomposition
   `H(U) - H(U') = (P_+(U) - P_+(U')) * (c_+ + c_× * P_-(U)) + (P_-(U) - P_-(U')) * (c_- + c_× * P_+(U'))`
   and `|P_±| ≤ 1` in `wilsonVariance_eq_half_twoReplica`, the unconditional Wilson variance obeys
   `wilsonVariance N L β H ≤ 4 * ⟨(c_+ + c_× * P_-)²⟩_β + 4 * ⟨(c_- + c_× * P_+)²⟩_β`;
2. The two 2-link conditional-Gibbs fluctuation sums along `[e_+, e_-]` and `[e_-, e_+]` in
   `IsPastFoldedLink M (k + ℓ - 1)` satisfy
   `(1 / 576) e^{-12 β} haarTraceVariance N * Var_β(H) ≤
    pastLinkGibbsFluctSum N L [e_+, e_-] β H + pastLinkGibbsFluctSum N L [e_-, e_+] β H`;
3. Consequently, there exists `es ∈ {[e_+, e_-], [e_-, e_+]}` (`∀ e ∈ es, IsPastFoldedLink M (k + ℓ - 1) e`)
   directly satisfying the `Var_β(H)`-normalized conditional-Gibbs fluctuation bound
   `(1 / 1152) e^{-12 β} haarTraceVariance N * Var_β(H) ≤ pastLinkGibbsFluctSum N L es β H ≤
    ⟨(H - blockFoldedTransfer M k β ℓ H)²⟩_β`,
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
      (2 * c_ratio) * wilsonVariance N L β H ≤
        pastLinkGibbsFluctSum N L [e_pos, e_neg] β H +
          pastLinkGibbsFluctSum N L [e_neg, e_pos] β H ∧
      (∃ es : List (Link4D L),
        (es = [e_pos, e_neg] ∨ es = [e_neg, e_pos]) ∧
        (∀ e ∈ es, IsPastFoldedLink M (k + ℓ - 1) e) ∧
        c_ratio * wilsonVariance N L β H ≤ pastLinkGibbsFluctSum N L es β H) ∧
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
  have hes_np : ∀ e ∈ ([e_neg, e_pos] : List (Link4D L)), IsPastFoldedLink M (k + ℓ - 1) e := by
    intro e he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl
    · exact he_neg_past
    · exact he_pos_past
  have hex_es : ∃ es : List (Link4D L),
      (es = [e_pos, e_neg] ∨ es = [e_neg, e_pos]) ∧
      (∀ e ∈ es, IsPastFoldedLink M (k + ℓ - 1) e) ∧
      c_ratio * wilsonVariance N L β H ≤ pastLinkGibbsFluctSum N L es β H := by
    rcases le_total
      (pastLinkGibbsFluctSum N L [e_pos, e_neg] β H)
      (pastLinkGibbsFluctSum N L [e_neg, e_pos] β H) with hle | hle
    · exact ⟨[e_neg, e_pos], Or.inr rfl, hes_np, by linarith⟩
    · exact ⟨[e_pos, e_neg], Or.inl rfl, hes_pn, by linarith⟩
  rcases hex_es with ⟨es₀, hes_or, hes_past, hes_ge⟩
  have hfluct_blk :
      c_ratio * wilsonVariance N L β H ≤
        wilsonExpectation N L β (fun U => (H U - blockFoldedTransfer M k β ℓ H U) ^ 2) :=
    le_trans hes_ge
      (pastLinkGibbsFluctSum_le_blockFoldedTransfer_fluct heven hℓ hkℓ es₀ hes_past β hH_cont hH_past)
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
  exact ⟨hH_cont, hH_gauge, hH_bd, hc_pos, hc_lt1, hsum_fluct,
    ⟨es₀, hes_or, hes_past, hes_ge⟩, hfluct_blk, by linarith⟩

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
