module

public import TruthMines.Core.MeasureTheory.GaugeTheory.WilsonPeriodicTransferSpectrum
public import TruthMines.Core.MeasureTheory.GaugeTheory.SU2WilsonBessel.CharacterExpansion
public import TruthMines.YangMills4DMassGap.SingleTorusAxialGaugeAndMutualInfoBounds

/-!
# Theorem I: Ground-State Spectral-Excess Mutual-Information Refinement, Two-Sided Heat-Kernel Fisher Representation, and Compact-`SU(2)` Heat-Kernel Truncation Bounds

Unconditional machine-checked formalization of **Theorem I** (`a₂(n; β) ≤ ln(1 + X_n) ≤ I(X₀; X_{n/2})`)
and its two-sided compact-`SU(2)` heat-kernel Fisher / De Bruijn integral representation on the
four-dimensional periodic torus `(2m, 4m, 4m, 4m)` (`n = 2m`, spatial section `(2n)³ = (4m)³`):

1. **Theorem I Ground-State Spectral-Excess & Fidelity Chain**:
   - `theoremI_spectralSeries_doublingDefect_le_log_one_add_excess` and
     `theoremI_singleTorusPartitionDefect_le_log_one_add_transferExcess_and_mutualInfo`:
     connects `singleTorusPartitionDefect N (2 * m) β` (`β ≥ 0`) to the physical transfer
     eigenvalue trace series on `gaugeFixed`, extracting the maximum transfer eigenvalue
     `lam j₀ > 0` and proving `a_N(2m; β) ≤ log (1 + X_n)` where
     `X_n = Z(2m, (4m)³) / (lam j₀)^(2m) - 1 = ∑'_{j ≠ j₀} (lam j / lam j₀)^(2m) ≥ 0`;
   - `theoremI_groundState_fidelity_mutualInfo_chain`: proves the complete 4-stage refinement
     `log Z₂ - (1 / 2) log Z₄ ≤ log (1 + X_exc) = -2 log ∫∫ √p ψ₀⊗ψ₀ ≤ -2 log ∫∫ √(p π⊗π) ≤ I(X₀; X_{n/2})`
     for any continuous symmetric strictly positive half-period kernel `K` with ground state `ψ₀`
     satisfying Rayleigh–Ritz dominance `⟨φ, K φ⟩ ≤ μ₀ ‖φ‖₂²`.
2. **KL Data-Processing Monotonicity Under Independent Two-Sided Smoothing Channels**:
   - `klDiv_nonneg`, `klDiv_markovChannel_le`, and `mutualInfo_twoSidedMarkov_le`:
     proves `0 ≤ I(X_s; Y_t) ≤ I(X₀; Y₀)` under arbitrary independent continuous Markov
     transition kernels `Q` on `Ω_X` and `R` on `Ω_Y`.
3. **Exact Two-Sided Heat-Kernel De Bruijn / Cross-Score Fisher Representation**:
   - `measurePreservingFlow_ibp`: zero-boundary integration by parts `∫ (D f) g = - ∫ f (D g)` along
     any 1-parameter measure-preserving flow;
   - `oneSided_flow_entropy_deriv_eq_neg_half_fisher` and
     `twoSided_flow_singlePair_fisher_cancellation`: proves the exact two-sided heat-equation
     cancellation `(∂_s ∂_t) I(X_s; Y_t) = (1 / 2) 𝔼_{p_{s, t}}[∑_{α, β} (D_α^X D_β^Y log p_{s, t})²]`;
   - `twoSidedHeatMutualInfo_box_eq_half_fisher_integral`,
     `twoSidedHeatMutualInfo_truncatedSquare_le_and_tendsto`, and
     `singleTorusPartitionDefect_le_truncatedHeatFisher_add_tails`:
     integrates over `[a, b] × [c, d]` (and `[0, S_star]²`) to express `I(X₀; Y₀)` and bound
     `a_N(2m; β) ≤ (1 / 2) ∫₀^{S_star} ∫₀^{S_star} 𝔼_{p_{s, t}}[‖∇_X ∇_Y log p_{s, t}‖_HS²] dt ds + I(X_{S_star}; Y₀) + I(X₀; Y_{S_star})`.
4. **Compact-`SU(2)` Spectral Heat Kernel, Character Derivative Sup-Bound (`|χ'_d(ψ)| ≤ d² / 2`),
   and Haar-Covariant Force Representation**:
   - Constructs orthonormal `𝔰𝔲(2)` Pauli rotations `su2Rot`, proves right-Haar measure preservation
     on `SpatialSlice3DConfig 2 b`, defines `su2HeatKernel s U = ∑'_{m ≥ 0} (m + 1) e^{-m(m+2)s/4} χ_m(U)`
     (`s > 0`, unit Haar integral `1`), proves `|deriv (su2AngleCharacter m) ψ| ≤ (m + 1)² / 2` and
     uniform strict positivity `su2HeatKernel s U > 1 / 2` for `s ≥ 3` with exponential mixing to `1`,
     and proves the Haar change-of-variables identity removing `(x, y)` from the smoothing kernels.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.YangMills4DMassGap

open _root_.MeasureTheory Set Finset Matrix Filter Topology
open scoped BigOperators Matrix ComplexConjugate Topology

attribute [local instance 10000] _root_.TruthMines.Core.MeasureTheory.GaugeTheory.instMeasurableSpaceSUN

/-! ## Section 1: Theorem I Ground-State Spectral-Excess, Fidelity & Mutual-Information Chain -/

private theorem sunHaar_eq_core_local (N : ℕ) :
    sunHaar N = _root_.TruthMines.Core.MeasureTheory.GaugeTheory.sunHaar N := by
  change Measure.haarMeasure (sunUniv N) = _root_.TruthMines.Core.MeasureTheory.GaugeTheory.sunHaar N
  apply (Measure.haarMeasure_eq_iff (sunUniv N)
    (_root_.TruthMines.Core.MeasureTheory.GaugeTheory.sunHaar N)).2
  exact _root_.TruthMines.Core.MeasureTheory.GaugeTheory.sunHaar_univ N

private theorem configHaar_eq_core_local (N : ℕ) (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)] :
    configHaar N L = _root_.TruthMines.Core.MeasureTheory.GaugeTheory.configHaar N L := by
  unfold configHaar _root_.TruthMines.Core.MeasureTheory.GaugeTheory.configHaar
  simp_rw [sunHaar_eq_core_local N]

private theorem partitionFunction_eq_core_local (N : ℕ) (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)]
    (β : ℝ) :
    partitionFunction N L β =
      _root_.TruthMines.Core.MeasureTheory.GaugeTheory.partitionFunction N L β := by
  unfold partitionFunction _root_.TruthMines.Core.MeasureTheory.GaugeTheory.partitionFunction
  rw [configHaar_eq_core_local N L]
  rfl

/-- Any nonnegative family `lam : ι → ℝ` whose `T`-th power series (`T ≥ 1`) converges to a strictly
positive sum `0 < Z_T` attains its global maximum at some `j₀ : ι` with `0 < lam j₀`. -/
theorem exists_max_eigenvalue_of_hasSum_pow_pos
    {ι : Type*} {lam : ι → ℝ} {T : ℕ} (hT : 0 < T) {Z_T : ℝ}
    (hnn : ∀ j, 0 ≤ lam j) (hZ : 0 < Z_T)
    (hsum : HasSum (fun j => (lam j) ^ T) Z_T) :
    ∃ j₀ : ι, 0 < lam j₀ ∧ ∀ j : ι, lam j ≤ lam j₀ := by
  have hne_zero : ∃ j₁ : ι, 0 < (lam j₁) ^ T := by
    by_contra hnot
    push Not at hnot
    have hzero : (fun j => (lam j) ^ T) = fun _ => (0 : ℝ) :=
      funext fun j => le_antisymm (hnot j) (pow_nonneg (hnn j) T)
    rw [hzero] at hsum
    have hZ0 : Z_T = 0 := hsum.unique hasSum_zero
    linarith
  obtain ⟨j₁, hj₁_pow⟩ := hne_zero
  set ε : ℝ := (lam j₁) ^ T
  have hto0 := hsum.summable.tendsto_cofinite_zero
  have hev : ∀ᶠ j in Filter.cofinite, (lam j) ^ T < ε :=
    hto0.eventually (gt_mem_nhds hj₁_pow)
  have hfin : { j : ι | ε ≤ (lam j) ^ T }.Finite := by
    have hsub : { j : ι | ε ≤ (lam j) ^ T } ⊆ { j : ι | ¬ (lam j) ^ T < ε } :=
      fun j hj => not_lt.mpr hj
    exact hev.subset hsub
  have hne_fin : hfin.toFinset.Nonempty :=
    ⟨j₁, hfin.mem_toFinset.mpr (show ε ≤ (lam j₁) ^ T from le_rfl)⟩
  obtain ⟨j₀, hj₀_mem, hj₀_max⟩ := hfin.toFinset.exists_max_image lam hne_fin
  have hj₀_ge : ε ≤ (lam j₀) ^ T := hfin.mem_toFinset.mp hj₀_mem
  have hj₀_pow_pos : 0 < (lam j₀) ^ T := hj₁_pow.trans_le hj₀_ge
  have hj₀_pos : 0 < lam j₀ := by
    rcases (hnn j₀).eq_or_lt with h0 | hpos
    · exfalso; rw [← h0, zero_pow hT.ne'] at hj₀_pow_pos; exact lt_irrefl 0 hj₀_pow_pos
    · exact hpos
  refine ⟨j₀, hj₀_pos, fun j => ?_⟩
  by_cases hj : ε ≤ (lam j) ^ T
  · exact hj₀_max j (hfin.mem_toFinset.mpr hj)
  · have hlt_pow : (lam j) ^ T < (lam j₀) ^ T := (lt_of_not_ge hj).trans_le hj₀_ge
    by_contra hnot_le
    push Not at hnot_le
    have hge_pow : (lam j₀) ^ T ≤ (lam j) ^ T :=
      pow_le_pow_left₀ hj₀_pos.le hnot_le.le T
    linarith

/-- **Spectral-Series Doubling-Defect vs Excited-Excess Bound (`log Z_T - (1/2) log Z_{2T} ≤ log(1 + X_T)`)**:
For any nonnegative family `lam : ι → ℝ` with maximum `lam j₀ > 0`, `HasSum (lam · ^ T) Z_T`, and
`HasSum (lam · ^ (2 * T)) Z_{2T}`, the excited-state excess `X_T = Z_T / (lam j₀)^T - 1` satisfies
`0 ≤ X_T`, `HasSum (if j = j₀ then 0 else (lam j / lam j₀)^T) X_T`, and
`log Z_T - (1 / 2) * log Z_{2T} ≤ log (1 + X_T)`. -/
theorem theoremI_spectralSeries_doublingDefect_le_log_one_add_excess
    {ι : Type*} [DecidableEq ι] {lam : ι → ℝ} {j₀ : ι} {T : ℕ}
    {Z_T Z_2T : ℝ}
    (hnn : ∀ j, 0 ≤ lam j)
    (hj₀_pos : 0 < lam j₀)
    (h1 : HasSum (fun j => (lam j) ^ T) Z_T)
    (h2 : HasSum (fun j => (lam j) ^ (2 * T)) Z_2T) :
    let X_T := Z_T / (lam j₀) ^ T - 1
    0 ≤ X_T ∧
      HasSum (fun j => if j = j₀ then (0 : ℝ) else (lam j / lam j₀) ^ T) X_T ∧
      (lam j₀) ^ (2 * T) ≤ Z_2T ∧
      Real.log Z_T - (1 / 2 : ℝ) * Real.log Z_2T ≤ Real.log (1 + X_T) := by
  intro X_T
  have hpowT_pos : 0 < (lam j₀) ^ T := pow_pos hj₀_pos T
  have hpow2T_pos : 0 < (lam j₀) ^ (2 * T) := pow_pos hj₀_pos (2 * T)
  have hdiv : HasSum (fun j => (lam j / lam j₀) ^ T) (Z_T / (lam j₀) ^ T) := by
    have hmul := h1.div_const ((lam j₀) ^ T)
    exact hmul.congr_fun fun j => div_pow (lam j) (lam j₀) T
  have hsingle : HasSum (fun j : ι => if j = j₀ then (1 : ℝ) else 0) 1 :=
    hasSum_ite_eq j₀ (1 : ℝ)
  have hexc_sum :
      HasSum (fun j => if j = j₀ then (0 : ℝ) else (lam j / lam j₀) ^ T) X_T := by
    have hsub := hdiv.sub hsingle
    refine hsub.congr_fun fun j => ?_
    by_cases hj : j = j₀
    · subst hj
      simp [div_self hj₀_pos.ne']
    · simp [hj]
  have hX_nn : 0 ≤ X_T :=
    hexc_sum.nonneg fun j => by
      split_ifs
      · exact le_rfl
      · exact pow_nonneg (div_nonneg (hnn j) hj₀_pos.le) T
  have hZ2_ge : (lam j₀) ^ (2 * T) ≤ Z_2T := by
    have hle := h2.summable.le_tsum j₀ fun j _ => pow_nonneg (hnn j) (2 * T)
    rwa [h2.tsum_eq] at hle
  have hZ_T_pos : 0 < Z_T := by
    have hle := h1.summable.le_tsum j₀ fun j _ => pow_nonneg (hnn j) T
    rw [h1.tsum_eq] at hle
    exact hpowT_pos.trans_le hle
  have hZ_2T_pos : 0 < Z_2T := hpow2T_pos.trans_le hZ2_ge
  have hlog2 : Real.log ((lam j₀) ^ (2 * T)) ≤ Real.log Z_2T :=
    Real.log_le_log hpow2T_pos hZ2_ge
  have hlog_pow : Real.log ((lam j₀) ^ (2 * T)) = 2 * Real.log ((lam j₀) ^ T) := by
    rw [mul_comm 2 T, pow_mul, Real.log_pow, Nat.cast_ofNat]
  have h1X : 1 + X_T = Z_T / (lam j₀) ^ T := by dsimp only [X_T]; ring
  refine ⟨hX_nn, hexc_sum, hZ2_ge, ?_⟩
  rw [h1X, Real.log_div hZ_T_pos.ne' hpowT_pos.ne']
  linarith

private instance instNeZeroTwoMulThmI (m : ℕ) [NeZero m] : NeZero (2 * m) :=
  ⟨by have := NeZero.ne m; omega⟩

private instance instNeZeroFourMulThmI (m : ℕ) [NeZero m] : NeZero (4 * m) :=
  ⟨by have := NeZero.ne m; omega⟩

/-- **Theorem I on 4D `SU(N)` Periodic Tori (`a_N(2m; β) ≤ log(1 + X_n)` and `a_N(2m; β) ≤ I(X₀; X_m)`)**:
For every `N : ℕ`, `m ≥ 1` (`[NeZero m]`), and `0 ≤ β`, the compact positive physical transfer
operator on the spatial 3-torus `(4m)³` attains a strictly positive top eigenvalue `lam j₀ > 0`
such that the excited-state spectral excess `X_n = Z_N(2m, (4m)³; β) / (lam j₀)^(2m) - 1 ≥ 0`
simultaneously satisfies `a_N(2m; β) ≤ log (1 + X_n)` and `a_N(2m; β) ≤ I_KL(U|_{t=0} ; U|_{t=m})`. -/
theorem theoremI_singleTorusPartitionDefect_le_log_one_add_transferExcess_and_mutualInfo
    (N m : ℕ) [NeZero m] {β : ℝ} (hβ : 0 ≤ β) :
    (∃ (ι : Type) (lam : ι → ℝ) (j₀ : ι),
      (∀ j, 0 ≤ lam j) ∧
      0 < lam j₀ ∧
      (∀ j, lam j ≤ lam j₀) ∧
      HasSum (fun j => (lam j) ^ (2 * m)) (partitionFunction N (halfTorusDim (2 * m)) β) ∧
      HasSum (fun j => (lam j) ^ (4 * m)) (partitionFunction N (isoDoubleTorusDim (2 * m)) β) ∧
      0 ≤ partitionFunction N (halfTorusDim (2 * m)) β / (lam j₀) ^ (2 * m) - 1 ∧
      singleTorusPartitionDefect N (2 * m) β ≤
        Real.log (1 + (partitionFunction N (halfTorusDim (2 * m)) β / (lam j₀) ^ (2 * m) - 1))) ∧
    (let K := halfTorusSliceKernel N (2 * m) m β
     let Z₂ := partitionFunction N (halfTorusDim (2 * m)) β
     let p : SpatialSlice3DConfig N (2 * m) → SpatialSlice3DConfig N (2 * m) → ℝ :=
       fun u₀ u₁ => (K u₀ u₁) ^ 2 / Z₂
     let π : SpatialSlice3DConfig N (2 * m) → ℝ :=
       fun u₀ => ∫ u₁, p u₀ u₁ ∂(slice3DHaar N (2 * m))
     singleTorusPartitionDefect N (2 * m) β ≤
       ∫ u₀, ∫ u₁, p u₀ u₁ * Real.log (p u₀ u₁ / (π u₀ * π u₁))
         ∂(slice3DHaar N (2 * m)) ∂(slice3DHaar N (2 * m))) := by
  refine ⟨?_, singleTorusPartitionDefect_even_le_oppositeSlice_mutualInfo N m β⟩
  let S : Fin 3 → ℕ := fun _ => 4 * m
  obtain ⟨ι, _e, lam, hlam_nn, _heig, hsum⟩ :=
    _root_.TruthMines.Core.MeasureTheory.GaugeTheory.exists_hilbertBasis_eigenvalues_spatialPhysicalWilsonTransfer
      N S hβ
  classical
  let L_half : Fin 4 → ℕ := Fin.cons (2 * m) S
  let L_iso : Fin 4 → ℕ := Fin.cons (4 * m) S
  have hdim_half : L_half = halfTorusDim (2 * m) := by
    funext μ
    fin_cases μ
    · rfl
    · change 4 * m = 2 * (2 * m); ring
    · change 4 * m = 2 * (2 * m); ring
    · change 4 * m = 2 * (2 * m); ring
  have hdim_iso : L_iso = isoDoubleTorusDim (2 * m) := by
    funext μ
    fin_cases μ
    · change 4 * m = 2 * (2 * m); ring
    · change 4 * m = 2 * (2 * m); ring
    · change 4 * m = 2 * (2 * m); ring
    · change 4 * m = 2 * (2 * m); ring
  have : ∀ μ : Fin 4, NeZero (L_half μ) := fun μ => by
    rw [congrFun hdim_half μ]; infer_instance
  have : ∀ μ : Fin 4, NeZero (L_iso μ) := fun μ => by
    rw [congrFun hdim_iso μ]; infer_instance
  have hsum_half : HasSum (fun j => (lam j) ^ (2 * m))
      (partitionFunction N (halfTorusDim (2 * m)) β) := by
    have h1 : HasSum (fun j => (lam j) ^ (2 * m))
        (_root_.TruthMines.Core.MeasureTheory.GaugeTheory.partitionFunction N L_half β) :=
      hsum (2 * m)
    rw [← partitionFunction_eq_core_local N L_half β,
      partitionFunction_congr_dim N hdim_half β] at h1
    exact h1
  have hsum_iso : HasSum (fun j => (lam j) ^ (4 * m))
      (partitionFunction N (isoDoubleTorusDim (2 * m)) β) := by
    have h2 : HasSum (fun j => (lam j) ^ (4 * m))
        (_root_.TruthMines.Core.MeasureTheory.GaugeTheory.partitionFunction N L_iso β) :=
      hsum (4 * m)
    rw [← partitionFunction_eq_core_local N L_iso β,
      partitionFunction_congr_dim N hdim_iso β] at h2
    exact h2
  have h2m_pos : 0 < 2 * m := by have := NeZero.pos m; omega
  obtain ⟨j₀, hj₀_pos, hj₀_max⟩ := exists_max_eigenvalue_of_hasSum_pow_pos h2m_pos hlam_nn
    (partitionFunction_pos N (halfTorusDim (2 * m)) β) hsum_half
  have hsum_iso' : HasSum (fun j => (lam j) ^ (2 * (2 * m)))
      (partitionFunction N (isoDoubleTorusDim (2 * m)) β) := by
    simpa only [show 2 * (2 * m) = 4 * m by ring] using hsum_iso
  obtain ⟨hX_nn, _, _, hdef⟩ :=
    theoremI_spectralSeries_doublingDefect_le_log_one_add_excess hlam_nn hj₀_pos hsum_half hsum_iso'
  exact ⟨ι, lam, j₀, hlam_nn, hj₀_pos, hj₀_max, hsum_half, hsum_iso, hX_nn, hdef⟩

/-- **Theorem I Complete 4-Stage Ground-State Fidelity & Mutual-Information Refinement Chain**:
For any continuous symmetric strictly positive half-period kernel `K : S → S → ℝ` on a compact
probability space `(S, μ)` admitting a continuous nonnegative normalized ground state `ψ₀ : S → ℝ`
(`ψ₀ ≥ 0`, `∫ ψ₀² = 1`) with eigenvalue `μ₀ > 0` (`∫ y, K x y * ψ₀ y = μ₀ * ψ₀ x`) and Rayleigh–Ritz
dominance (`∫∫ K(x, y) φ(x) φ(y) ≤ μ₀ ∫ φ²` for all continuous `φ`), setting `X_exc = Z₂ / μ₀² - 1`:
1. `0 ≤ X_exc`;
2. `log Z₂ - (1 / 2) log Z₄ ≤ log (1 + X_exc)`;
3. `log (1 + X_exc) = -2 log (∫ x, ∫ y, √(p x y) * ψ₀ x * ψ₀ y)`;
4. `-2 log (∫ x, ∫ y, √(p x y) * ψ₀ x * ψ₀ y) ≤ -2 log (∫ x, ∫ y, √(p x y * π x * π y))`;
5. `-2 log (∫ x, ∫ y, √(p x y * π x * π y)) ≤ ∫ x, ∫ y, p x y * log (p x y / (π x * π y))`. -/
theorem theoremI_groundState_fidelity_mutualInfo_chain
    {S : Type*} [TopologicalSpace S] [CompactSpace S] [T2Space S] [SecondCountableTopology S]
    [MeasurableSpace S] [OpensMeasurableSpace S]
    (μ : Measure S) [IsProbabilityMeasure μ]
    (K : S → S → ℝ)
    (hK_cont : Continuous (Function.uncurry K))
    (hK_pos : ∀ x y, 0 < K x y)
    (hK_symm : ∀ x y, K x y = K y x)
    (ψ₀ : S → ℝ) (μ₀ : ℝ)
    (hψ₀_cont : Continuous ψ₀)
    (hψ₀_nn : ∀ x, 0 ≤ ψ₀ x)
    (hψ₀_norm : ∫ x, (ψ₀ x) ^ 2 ∂μ = 1)
    (hμ₀_pos : 0 < μ₀)
    (heig : ∀ x, ∫ y, K x y * ψ₀ y ∂μ = μ₀ * ψ₀ x)
    (hrayleigh : ∀ φ : S → ℝ, Continuous φ →
      (∫ x, ∫ y, K x y * φ x * φ y ∂μ ∂μ) ≤ μ₀ * ∫ x, (φ x) ^ 2 ∂μ) :
    let Z₂ := ∫ x, ∫ y, (K x y) ^ 2 ∂μ ∂μ
    let K₂ : S → S → ℝ := fun x₀ x₂ => ∫ x₁, K x₀ x₁ * K x₁ x₂ ∂μ
    let Z₄ := ∫ x₀, ∫ x₂, (K₂ x₀ x₂) ^ 2 ∂μ ∂μ
    let p : S → S → ℝ := fun x y => (K x y) ^ 2 / Z₂
    let π : S → ℝ := fun x => ∫ y, p x y ∂μ
    let X_exc := Z₂ / μ₀ ^ 2 - 1
    let F_gs := ∫ x, ∫ y, Real.sqrt (p x y) * ψ₀ x * ψ₀ y ∂μ ∂μ
    let F_pi := ∫ x, ∫ y, Real.sqrt (p x y * π x * π y) ∂μ ∂μ
    0 ≤ X_exc ∧
      Real.log Z₂ - (1 / 2 : ℝ) * Real.log Z₄ ≤ Real.log (1 + X_exc) ∧
      Real.log (1 + X_exc) = -2 * Real.log F_gs ∧
      -2 * Real.log F_gs ≤ -2 * Real.log F_pi ∧
      -2 * Real.log F_pi ≤ ∫ x, ∫ y, p x y * Real.log (p x y / (π x * π y)) ∂μ ∂μ := by
  intro Z₂ K₂ Z₄ p π X_exc F_gs F_pi
  have hne : Nonempty S := by
    by_contra hempty
    have hI : IsEmpty S := not_nonempty_iff.mp hempty
    have hμ0 : (1 : ENNReal) = 0 := by
      rw [← measure_univ (μ := μ), Set.univ_eq_empty_iff.mpr hI, measure_empty]
    exact one_ne_zero hμ0
  obtain ⟨qm, _, hqm⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty hK_cont.continuousOn
  set kmin : ℝ := K qm.1 qm.2
  have hkmin_pos : 0 < kmin := hK_pos qm.1 qm.2
  have hK_ge : ∀ x y, kmin ≤ K x y := fun x y => hqm (Set.mem_univ (x, y))
  have hZ2_prod : Z₂ = ∫ q : S × S, (Function.uncurry K q) ^ 2 ∂(μ.prod μ) :=
    (MeasureTheory.integral_prod _
      ((hK_cont.pow 2).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _))).symm
  have hZ2_pos : 0 < Z₂ := by
    rw [hZ2_prod]
    have hle : (∫ _q : S × S, kmin ^ 2 ∂(μ.prod μ)) ≤
        ∫ q : S × S, (Function.uncurry K q) ^ 2 ∂(μ.prod μ) :=
      integral_mono (integrable_const _)
        ((hK_cont.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
        (fun q => pow_le_pow_left₀ hkmin_pos.le (hK_ge q.1 q.2) 2)
    have hc : (∫ _q : S × S, kmin ^ 2 ∂(μ.prod μ)) = kmin ^ 2 := by
      simp [Measure.real, measure_univ]
    exact lt_of_lt_of_le (pow_pos hkmin_pos 2) (hc ▸ hle)
  -- Exact evaluation `F_gs = μ₀ / √Z₂`
  have hsqrt_p : ∀ x y, Real.sqrt (p x y) = K x y / Real.sqrt Z₂ := by
    intro x y
    dsimp only [p]
    rw [Real.sqrt_div (sq_nonneg _), Real.sqrt_sq (hK_pos x y).le]
  have hF_gs_eq : F_gs = μ₀ / Real.sqrt Z₂ := by
    dsimp only [F_gs]
    have hinner : ∀ x,
        (∫ y, Real.sqrt (p x y) * ψ₀ x * ψ₀ y ∂μ) = (μ₀ / Real.sqrt Z₂) * (ψ₀ x) ^ 2 := by
      intro x
      have hfn : (fun y => Real.sqrt (p x y) * ψ₀ x * ψ₀ y) =
          fun y => (ψ₀ x / Real.sqrt Z₂) * (K x y * ψ₀ y) := by
        funext y; rw [hsqrt_p x y]; ring
      rw [hfn, integral_const_mul, heig x]
      ring
    simp_rw [hinner]
    rw [integral_const_mul, hψ₀_norm, mul_one]
  -- Apply `symmetricKernel_bhattacharyya_pow_four_le_traceFour` with `ν(x) = ψ₀(x)²`
  let ν₀ : S → ℝ := fun x => (ψ₀ x) ^ 2
  have hpow4_gs := symmetricKernel_bhattacharyya_pow_four_le_traceFour μ K ν₀
    hK_cont (fun x y => (hK_pos x y).le) hK_symm
    (hψ₀_cont.pow 2) (fun x => sq_nonneg _) hψ₀_norm hZ2_pos
  have hF_ν₀_eq :
      (∫ x, ∫ y, Real.sqrt (p x y * ν₀ x * ν₀ y) ∂μ ∂μ) = F_gs := by
    dsimp only [F_gs, ν₀]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    dsimp only
    rw [Real.sqrt_mul (mul_nonneg (div_nonneg (sq_nonneg _) hZ2_pos.le) (sq_nonneg _)),
      Real.sqrt_mul (div_nonneg (sq_nonneg _) hZ2_pos.le),
      Real.sqrt_sq (hψ₀_nn x), Real.sqrt_sq (hψ₀_nn y)]
  dsimp only at hpow4_gs
  rw [hF_ν₀_eq, hF_gs_eq] at hpow4_gs
  have hμ₀4_le_Z4 : μ₀ ^ 4 ≤ Z₄ := by
    have hsqrt4 : (Real.sqrt Z₂) ^ 4 = Z₂ ^ 2 := by
      have h2 : (Real.sqrt Z₂) ^ 2 = Z₂ := Real.sq_sqrt hZ2_pos.le
      calc (Real.sqrt Z₂) ^ 4 = ((Real.sqrt Z₂) ^ 2) ^ 2 := by ring
        _ = Z₂ ^ 2 := by rw [h2]
    rw [div_pow, hsqrt4, div_mul_cancel₀ _ (pow_ne_zero 2 hZ2_pos.ne')] at hpow4_gs
    exact hpow4_gs
  -- Also `μ₀² ≤ Z₂` by Cauchy–Schwarz on `S × S` (`∫∫ K (ψ₀ ⊗ ψ₀) = μ₀`)
  have hμ₀2_le_Z2 : μ₀ ^ 2 ≤ Z₂ := by
    let Ψ2 : S × S → ℝ := fun q => ψ₀ q.1 * ψ₀ q.2
    have hΨ2_c : Continuous Ψ2 := (hψ₀_cont.comp continuous_fst).mul (hψ₀_cont.comp continuous_snd)
    have hcs := sq_integral_mul_le_integral_sq_mul (μ.prod μ) hK_cont hΨ2_c
    have h1 : (∫ q : S × S, Function.uncurry K q * Ψ2 q ∂(μ.prod μ)) = μ₀ := by
      rw [MeasureTheory.integral_prod (fun q : S × S => Function.uncurry K q * Ψ2 q)
        ((hK_cont.mul hΨ2_c).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
      have hinner : ∀ x, (∫ y, K x y * (ψ₀ x * ψ₀ y) ∂μ) = μ₀ * (ψ₀ x) ^ 2 := by
        intro x
        have hfn : (fun y => K x y * (ψ₀ x * ψ₀ y)) = fun y => ψ₀ x * (K x y * ψ₀ y) := by
          funext y; ring
        rw [hfn, integral_const_mul, heig x]; ring
      dsimp only [Function.uncurry, Ψ2]
      simp_rw [hinner]
      rw [integral_const_mul, hψ₀_norm, mul_one]
    have h3 : (∫ q : S × S, (Ψ2 q) ^ 2 ∂(μ.prod μ)) = 1 := by
      rw [MeasureTheory.integral_prod (fun q : S × S => (Ψ2 q) ^ 2)
        ((hΨ2_c.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
      dsimp only [Ψ2]
      have hinner : ∀ x, (∫ y, (ψ₀ x * ψ₀ y) ^ 2 ∂μ) = (ψ₀ x) ^ 2 := by
        intro x
        have hfn : (fun y => (ψ₀ x * ψ₀ y) ^ 2) = fun y => (ψ₀ x) ^ 2 * (ψ₀ y) ^ 2 := by
          funext y; ring
        rw [hfn, integral_const_mul, hψ₀_norm, mul_one]
      simp_rw [hinner]
      exact hψ₀_norm
    rw [h1, ← hZ2_prod, h3, mul_one] at hcs
    exact hcs
  have hX_nn : 0 ≤ X_exc := by
    dsimp only [X_exc]
    have h1 : 1 ≤ Z₂ / μ₀ ^ 2 := (one_le_div (pow_pos hμ₀_pos 2)).mpr hμ₀2_le_Z2
    linarith
  -- Stage (1): `log Z₂ - (1/2) log Z₄ ≤ log (1 + X_exc)`
  have hZ4_pos : 0 < Z₄ := (pow_pos hμ₀_pos 4).trans_le hμ₀4_le_Z4
  have h1X : 1 + X_exc = Z₂ / μ₀ ^ 2 := by dsimp only [X_exc]; ring
  have hstage1 : Real.log Z₂ - (1 / 2 : ℝ) * Real.log Z₄ ≤ Real.log (1 + X_exc) := by
    have hlog4 := Real.log_le_log (pow_pos hμ₀_pos 4) hμ₀4_le_Z4
    rw [Real.log_pow, Nat.cast_ofNat] at hlog4
    rw [h1X, Real.log_div hZ2_pos.ne' (pow_pos hμ₀_pos 2).ne', Real.log_pow, Nat.cast_ofNat]
    linarith
  -- Stage (2): `log (1 + X_exc) = -2 * log F_gs`
  have hsqrtZ2_pos : 0 < Real.sqrt Z₂ := Real.sqrt_pos.mpr hZ2_pos
  have hstage2 : Real.log (1 + X_exc) = -2 * Real.log F_gs := by
    rw [h1X, hF_gs_eq,
      Real.log_div hZ2_pos.ne' (pow_pos hμ₀_pos 2).ne',
      Real.log_div hμ₀_pos.ne' hsqrtZ2_pos.ne',
      Real.log_pow, Nat.cast_ofNat, Real.log_sqrt hZ2_pos.le]
    ring
  -- Stage (3): `F_pi ≤ F_gs` by Rayleigh–Ritz on `φ(x) = √(π x)`, hence `-2 log F_gs ≤ -2 log F_pi`
  have hp_cont : Continuous (Function.uncurry p) := (hK_cont.pow 2).div_const Z₂
  have hp_pos : ∀ x y, 0 < p x y := fun x y => div_pos (pow_pos (hK_pos x y) 2) hZ2_pos
  have hp_norm_prod : ∫ q : S × S, Function.uncurry p q ∂(μ.prod μ) = 1 := by
    have hZ2_eq : (∫ q : S × S, (K q.1 q.2) ^ 2 ∂(μ.prod μ)) = Z₂ := by
      simpa only [Function.uncurry] using hZ2_prod.symm
    dsimp only [p, Function.uncurry]
    rw [integral_div, hZ2_eq, div_self hZ2_pos.ne']
  have hπ_cont : Continuous π := by
    have hc := continuous_parametric_integral_of_continuous (μ := μ)
      (f := fun x y => p x y) hp_cont (s := Set.univ) isCompact_univ
    simpa only [Measure.restrict_univ] using hc
  have hπ_pos : ∀ x, 0 < π x := by
    intro x
    have hle : (∫ _y : S, kmin ^ 2 / Z₂ ∂μ) ≤ π x := by
      dsimp only [π, p]
      exact integral_mono (integrable_const _)
        (((hp_cont.comp (Continuous.prodMk (continuous_const (y := x)) continuous_id))).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _))
        (fun y => div_le_div_of_nonneg_right
          (pow_le_pow_left₀ hkmin_pos.le (hK_ge x y) 2) hZ2_pos.le)
    have hc : (∫ _y : S, kmin ^ 2 / Z₂ ∂μ) = kmin ^ 2 / Z₂ := by
      simp [Measure.real, measure_univ]
    exact lt_of_lt_of_le (div_pos (pow_pos hkmin_pos 2) hZ2_pos) (hc ▸ hle)
  have hπ_norm : ∫ x, π x ∂μ = 1 := by
    have hprod := MeasureTheory.integral_prod (μ := μ) (ν := μ) (Function.uncurry p)
      (hp_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    dsimp only [Function.uncurry] at hprod
    dsimp only [π]
    rw [← hprod]
    exact hp_norm_prod
  let φ_pi : S → ℝ := fun x => Real.sqrt (π x)
  have hφ_pi_cont : Continuous φ_pi := Real.continuous_sqrt.comp hπ_cont
  have hφ_pi_sq : ∫ x, (φ_pi x) ^ 2 ∂μ = 1 := by
    have h1 : (∫ x, (φ_pi x) ^ 2 ∂μ) = ∫ x, π x ∂μ :=
      integral_congr_ae (Eventually.of_forall fun x => Real.sq_sqrt (hπ_pos x).le)
    rw [h1, hπ_norm]
  have hF_pi_eq : F_pi = (∫ x, ∫ y, K x y * φ_pi x * φ_pi y ∂μ ∂μ) / Real.sqrt Z₂ := by
    dsimp only [F_pi, φ_pi]
    rw [← integral_div]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    dsimp only
    rw [← integral_div]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    dsimp only
    rw [Real.sqrt_mul (mul_nonneg (hp_pos x y).le (hπ_pos x).le),
      Real.sqrt_mul (hp_pos x y).le, hsqrt_p x y]
    ring
  have hF_pi_le_gs : F_pi ≤ F_gs := by
    rw [hF_pi_eq, hF_gs_eq]
    refine div_le_div_of_nonneg_right ?_ hsqrtZ2_pos.le
    have hray := hrayleigh φ_pi hφ_pi_cont
    rwa [hφ_pi_sq, mul_one] at hray
  -- Stage (4): `-2 log F_pi ≤ I_KL(p ‖ π ⊗ π)` + `0 < F_pi`
  let Q : S × S → ℝ := fun q => π q.1 * π q.2
  have hQ_cont : Continuous Q := (hπ_cont.comp continuous_fst).mul (hπ_cont.comp continuous_snd)
  have hQ_pos : ∀ q : S × S, 0 < Q q := fun q => mul_pos (hπ_pos q.1) (hπ_pos q.2)
  obtain ⟨hF_prod_pos, hkl_prod⟩ := neg_two_log_bhattacharyya_le_klDiv (μ.prod μ)
    hp_cont hQ_cont (fun q => hp_pos q.1 q.2) hQ_pos hp_norm_prod
  have hF_prod_eq :
      (∫ q : S × S, Real.sqrt (Function.uncurry p q * Q q) ∂(μ.prod μ)) = F_pi := by
    dsimp only [F_pi]
    rw [MeasureTheory.integral_prod (fun q : S × S => Real.sqrt (Function.uncurry p q * Q q))
      ((Real.continuous_sqrt.comp (hp_cont.mul hQ_cont)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _))]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    dsimp only [Function.uncurry, Q]
    rw [mul_assoc]
  have hkl_eq :
      (∫ q : S × S, Function.uncurry p q * Real.log (Function.uncurry p q / Q q)
        ∂(μ.prod μ)) =
      ∫ x, ∫ y, p x y * Real.log (p x y / (π x * π y)) ∂μ ∂μ := by
    have hkl_c : Continuous (fun q : S × S =>
        Function.uncurry p q * Real.log (Function.uncurry p q / Q q)) :=
      hp_cont.mul ((Continuous.div hp_cont hQ_cont fun q => (hQ_pos q).ne').log
        fun q => (div_pos (hp_pos q.1 q.2) (hQ_pos q)).ne')
    exact MeasureTheory.integral_prod _
      (hkl_c.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
  rw [hF_prod_eq] at hF_prod_pos hkl_prod
  rw [hkl_eq] at hkl_prod
  have hlog_pi_le_gs : Real.log F_pi ≤ Real.log F_gs :=
    Real.log_le_log hF_prod_pos hF_pi_le_gs
  exact ⟨hX_nn, hstage1, hstage2, by linarith, hkl_prod⟩


/-! ## Section 2: KL Nonnegativity & Data-Processing Monotonicity Under Independent Two-Sided
    Markov Smoothing Channels (`0 ≤ I(X_s; Y_t) ≤ I(X₀; Y₀)`) -/

/-- Gibbs–Shannon nonnegativity `0 ≤ D_KL(P ‖ Q)` for strictly positive continuous probability
densities on any compact finite-measure space. -/
theorem klDiv_nonneg
    {Ω : Type*} [TopologicalSpace Ω] [CompactSpace Ω] [MeasurableSpace Ω] [OpensMeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ]
    {P Q : Ω → ℝ} (hP_cont : Continuous P) (hQ_cont : Continuous Q)
    (hP_pos : ∀ ω, 0 < P ω) (hQ_pos : ∀ ω, 0 < Q ω)
    (hP_int : ∫ ω, P ω ∂μ = 1) (hQ_int : ∫ ω, Q ω ∂μ = 1) :
    0 ≤ ∫ ω, P ω * Real.log (P ω / Q ω) ∂μ := by
  have hint_c : ∀ {h : Ω → ℝ}, Continuous h → Integrable h μ := fun hh =>
    hh.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hkl_cont : Continuous (fun ω => P ω * Real.log (P ω / Q ω)) :=
    hP_cont.mul ((Continuous.div hP_cont hQ_cont fun ω => (hQ_pos ω).ne').log
      fun ω => (div_pos (hP_pos ω) (hQ_pos ω)).ne')
  have hpt : ∀ ω, P ω - Q ω ≤ P ω * Real.log (P ω / Q ω) := by
    intro ω
    have hlog := Real.log_le_sub_one_of_pos (div_pos (hQ_pos ω) (hP_pos ω))
    have hmul := mul_le_mul_of_nonneg_left hlog (hP_pos ω).le
    have h1 : P ω * (Q ω / P ω - 1) = Q ω - P ω := by
      field_simp [(hP_pos ω).ne']
    have h2 : P ω * Real.log (Q ω / P ω) = - (P ω * Real.log (P ω / Q ω)) := by
      rw [Real.log_div (hQ_pos ω).ne' (hP_pos ω).ne',
        Real.log_div (hP_pos ω).ne' (hQ_pos ω).ne']
      ring
    linarith
  have hint := integral_mono (f := fun ω => P ω - Q ω)
    ((hint_c hP_cont).sub (hint_c hQ_cont)) (hint_c hkl_cont) hpt
  rw [integral_sub (f := P) (g := Q) (hint_c hP_cont) (hint_c hQ_cont), hP_int, hQ_int, sub_self] at hint
  exact hint

/-- **KL Data-Processing Inequality (`0 ≤ D_KL(P_M ‖ Q_M) ≤ D_KL(P ‖ Q)`)**:
Pushing strictly positive continuous probability densities `P, Q : Ω → ℝ` forward through any
strictly positive continuous Markov transition kernel `M : Ω → Ω' → ℝ` (`∫ z, M ω z ∂μ' = 1`)
preserves strict positivity, unit normalization, and monotonically contracts KL divergence. -/
theorem klDiv_markovChannel_le
    {Ω Ω' : Type*}
    [TopologicalSpace Ω] [CompactSpace Ω] [T2Space Ω] [SecondCountableTopology Ω]
    [MeasurableSpace Ω] [OpensMeasurableSpace Ω]
    [TopologicalSpace Ω'] [CompactSpace Ω'] [T2Space Ω'] [SecondCountableTopology Ω']
    [MeasurableSpace Ω'] [OpensMeasurableSpace Ω']
    (μ : Measure Ω) [IsFiniteMeasure μ]
    (μ' : Measure Ω') [IsFiniteMeasure μ']
    {P Q : Ω → ℝ} {M : Ω → Ω' → ℝ}
    (hP_cont : Continuous P) (hQ_cont : Continuous Q)
    (hM_cont : Continuous (Function.uncurry M))
    (hP_pos : ∀ ω, 0 < P ω) (hQ_pos : ∀ ω, 0 < Q ω)
    (hM_pos : ∀ ω z, 0 < M ω z)
    (hP_int : ∫ ω, P ω ∂μ = 1) (hQ_int : ∫ ω, Q ω ∂μ = 1)
    (hM_norm : ∀ ω, ∫ z, M ω z ∂μ' = 1) :
    let P_M : Ω' → ℝ := fun z => ∫ ω, P ω * M ω z ∂μ
    let Q_M : Ω' → ℝ := fun z => ∫ ω, Q ω * M ω z ∂μ
    0 ≤ ∫ z, P_M z * Real.log (P_M z / Q_M z) ∂μ' ∧
      (∫ z, P_M z * Real.log (P_M z / Q_M z) ∂μ') ≤
        ∫ ω, P ω * Real.log (P ω / Q ω) ∂μ := by
  intro P_M Q_M
  have hne : Nonempty Ω := by
    by_contra hempty
    have hI : IsEmpty Ω := not_nonempty_iff.mp hempty
    have h0 : μ = 0 :=
      Measure.measure_univ_eq_zero.mp (by rw [Set.univ_eq_empty_iff.mpr hI, measure_empty])
    rw [h0, integral_zero_measure] at hP_int
    norm_num at hP_int
  have hPM_c : Continuous P_M := by
    have hunc : Continuous (fun q : Ω' × Ω => P q.2 * M q.2 q.1) :=
      (hP_cont.comp continuous_snd).mul
        (hM_cont.comp (Continuous.prodMk continuous_snd continuous_fst))
    have hc := continuous_parametric_integral_of_continuous (μ := μ)
      (f := fun z ω => P ω * M ω z) hunc (s := Set.univ) isCompact_univ
    simpa only [Measure.restrict_univ] using hc
  have hQM_c : Continuous Q_M := by
    have hunc : Continuous (fun q : Ω' × Ω => Q q.2 * M q.2 q.1) :=
      (hQ_cont.comp continuous_snd).mul
        (hM_cont.comp (Continuous.prodMk continuous_snd continuous_fst))
    have hc := continuous_parametric_integral_of_continuous (μ := μ)
      (f := fun z ω => Q ω * M ω z) hunc (s := Set.univ) isCompact_univ
    simpa only [Measure.restrict_univ] using hc
  have hM_left : ∀ z, Continuous (fun ω => M ω z) := fun z =>
    hM_cont.comp (Continuous.prodMk continuous_id (continuous_const (y := z)))
  have hPM_pos : ∀ z, 0 < P_M z := by
    intro z
    obtain ⟨ωm, _, hωm⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty (hM_left z).continuousOn
    have hm_pos : 0 < M ωm z := hM_pos ωm z
    have hle : (∫ ω, P ω * M ωm z ∂μ) ≤ P_M z :=
      integral_mono
        ((hP_cont.mul continuous_const).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _))
        ((hP_cont.mul (hM_left z)).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _))
        (fun ω => mul_le_mul_of_nonneg_left (hωm (Set.mem_univ ω)) (hP_pos ω).le)
    rw [integral_mul_const, hP_int, one_mul] at hle
    exact hm_pos.trans_le hle
  have hQM_pos : ∀ z, 0 < Q_M z := by
    intro z
    obtain ⟨ωm, _, hωm⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty (hM_left z).continuousOn
    have hm_pos : 0 < M ωm z := hM_pos ωm z
    have hle : (∫ ω, Q ω * M ωm z ∂μ) ≤ Q_M z :=
      integral_mono
        ((hQ_cont.mul continuous_const).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _))
        ((hQ_cont.mul (hM_left z)).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _))
        (fun ω => mul_le_mul_of_nonneg_left (hωm (Set.mem_univ ω)) (hQ_pos ω).le)
    rw [integral_mul_const, hQ_int, one_mul] at hle
    exact hm_pos.trans_le hle
  have hPM_int : ∫ z, P_M z ∂μ' = 1 := by
    dsimp only [P_M]
    let H : Ω' → Ω → ℝ := fun z ω => P ω * M ω z
    have hH_c : Continuous (Function.uncurry H) :=
      (hP_cont.comp continuous_snd).mul
        (hM_cont.comp (Continuous.prodMk continuous_snd continuous_fst))
    rw [MeasureTheory.integral_integral_swap
      (hH_c.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
    have hinner : ∀ ω, (∫ z, P ω * M ω z ∂μ') = P ω := fun ω => by
      rw [integral_const_mul, hM_norm ω, mul_one]
    dsimp only [H]
    simp_rw [hinner]
    exact hP_int
  have hQM_int : ∫ z, Q_M z ∂μ' = 1 := by
    dsimp only [Q_M]
    let H : Ω' → Ω → ℝ := fun z ω => Q ω * M ω z
    have hH_c : Continuous (Function.uncurry H) :=
      (hQ_cont.comp continuous_snd).mul
        (hM_cont.comp (Continuous.prodMk continuous_snd continuous_fst))
    rw [MeasureTheory.integral_integral_swap
      (hH_c.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
    have hinner : ∀ ω, (∫ z, Q ω * M ω z ∂μ') = Q ω := fun ω => by
      rw [integral_const_mul, hM_norm ω, mul_one]
    dsimp only [H]
    simp_rw [hinner]
    exact hQ_int
  refine ⟨klDiv_nonneg μ' hPM_c hQM_c hPM_pos hQM_pos hPM_int hQM_int, ?_⟩
  -- Pointwise log-sum bound at each `z : Ω'`
  have hkl_in_c : Continuous (fun ω => P ω * Real.log (P ω / Q ω)) :=
    hP_cont.mul ((Continuous.div hP_cont hQ_cont fun ω => (hQ_pos ω).ne').log
      fun ω => (div_pos (hP_pos ω) (hQ_pos ω)).ne')
  have hkl_out_c : Continuous (fun z => P_M z * Real.log (P_M z / Q_M z)) :=
    hPM_c.mul ((Continuous.div hPM_c hQM_c fun z => (hQM_pos z).ne').log
      fun z => (div_pos (hPM_pos z) (hQM_pos z)).ne')
  have hpt_z : ∀ z : Ω',
      P_M z * Real.log (P_M z / Q_M z) ≤
        ∫ ω, (P ω * Real.log (P ω / Q ω)) * M ω z ∂μ := by
    intro z
    have hpt_ω : ∀ ω : Ω,
        (P ω * M ω z) * Real.log (P_M z / Q_M z) -
          (P ω * Real.log (P ω / Q ω)) * M ω z ≤
          (Q ω * M ω z) * (P_M z / Q_M z) - P ω * M ω z := by
      intro ω
      let t : ℝ := (Q ω * P_M z) / (P ω * Q_M z)
      have ht_pos : 0 < t :=
        div_pos (mul_pos (hQ_pos ω) (hPM_pos z)) (mul_pos (hP_pos ω) (hQM_pos z))
      have hlog := Real.log_le_sub_one_of_pos ht_pos
      have hlog_eq : Real.log t =
          Real.log (P_M z / Q_M z) - Real.log (P ω / Q ω) := by
        dsimp only [t]
        rw [Real.log_div (mul_pos (hQ_pos ω) (hPM_pos z)).ne'
              (mul_pos (hP_pos ω) (hQM_pos z)).ne',
          Real.log_mul (hQ_pos ω).ne' (hPM_pos z).ne',
          Real.log_mul (hP_pos ω).ne' (hQM_pos z).ne',
          Real.log_div (hPM_pos z).ne' (hQM_pos z).ne',
          Real.log_div (hP_pos ω).ne' (hQ_pos ω).ne']
        ring
      have hmul := mul_le_mul_of_nonneg_left hlog (mul_pos (hP_pos ω) (hM_pos ω z)).le
      rw [hlog_eq] at hmul
      have hrhs : (P ω * M ω z) * (t - 1) =
          (Q ω * M ω z) * (P_M z / Q_M z) - P ω * M ω z := by
        dsimp only [t]
        field_simp [(hP_pos ω).ne', (hQM_pos z).ne']
      linarith
    have hint1 : Integrable (fun ω => (P ω * M ω z) * Real.log (P_M z / Q_M z)) μ :=
      ((hP_cont.mul (hM_left z)).mul continuous_const).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hint2 : Integrable (fun ω => (P ω * Real.log (P ω / Q ω)) * M ω z) μ :=
      (hkl_in_c.mul (hM_left z)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hint3 : Integrable (fun ω => (Q ω * M ω z) * (P_M z / Q_M z)) μ :=
      ((hQ_cont.mul (hM_left z)).mul continuous_const).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hint4 : Integrable (fun ω => P ω * M ω z) μ :=
      (hP_cont.mul (hM_left z)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hint_le := integral_mono
      (f := fun ω => (P ω * M ω z) * Real.log (P_M z / Q_M z) - (P ω * Real.log (P ω / Q ω)) * M ω z)
      (g := fun ω => (Q ω * M ω z) * (P_M z / Q_M z) - P ω * M ω z)
      (hint1.sub hint2) (hint3.sub hint4) hpt_ω
    rw [integral_sub (f := fun ω => (P ω * M ω z) * Real.log (P_M z / Q_M z))
          (g := fun ω => (P ω * Real.log (P ω / Q ω)) * M ω z) hint1 hint2,
        integral_sub (f := fun ω => (Q ω * M ω z) * (P_M z / Q_M z))
          (g := fun ω => P ω * M ω z) hint3 hint4,
      integral_mul_const, integral_mul_const] at hint_le
    change P_M z * Real.log (P_M z / Q_M z) -
        (∫ ω, P ω * Real.log (P ω / Q ω) * M ω z ∂μ) ≤
        Q_M z * (P_M z / Q_M z) - P_M z at hint_le
    have hcancel : Q_M z * (P_M z / Q_M z) - P_M z = 0 := by
      field_simp [(hQM_pos z).ne']; ring
    linarith
  have hrhs_c : Continuous (fun z : Ω' =>
      ∫ ω, (P ω * Real.log (P ω / Q ω)) * M ω z ∂μ) := by
    have hunc : Continuous (fun q : Ω' × Ω =>
        (P q.2 * Real.log (P q.2 / Q q.2)) * M q.2 q.1) :=
      (hkl_in_c.comp continuous_snd).mul
        (hM_cont.comp (Continuous.prodMk continuous_snd continuous_fst))
    have hc := continuous_parametric_integral_of_continuous (μ := μ)
      (f := fun z ω => (P ω * Real.log (P ω / Q ω)) * M ω z) hunc (s := Set.univ) isCompact_univ
    simpa only [Measure.restrict_univ] using hc
  have hint_z := integral_mono (μ := μ')
    (hkl_out_c.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (hrhs_c.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    hpt_z
  have hswap :
      (∫ z, (∫ ω, (P ω * Real.log (P ω / Q ω)) * M ω z ∂μ) ∂μ') =
        ∫ ω, P ω * Real.log (P ω / Q ω) ∂μ := by
    let H : Ω' → Ω → ℝ := fun z ω => (P ω * Real.log (P ω / Q ω)) * M ω z
    have hH_c : Continuous (Function.uncurry H) :=
      (hkl_in_c.comp continuous_snd).mul
        (hM_cont.comp (Continuous.prodMk continuous_snd continuous_fst))
    rw [MeasureTheory.integral_integral_swap
      (hH_c.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
    refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
    dsimp only [H]
    rw [integral_const_mul, hM_norm ω, mul_one]
  rwa [hswap] at hint_z

/-- Joint mutual information `I_KL(p) = ∫_X ∫_Y p(x, y) log(p(x, y) / (p_X(x) p_Y(y)))` of a
strictly positive continuous joint probability density `p : Ω_X → Ω_Y → ℝ`. -/
noncomputable def jointMutualInfo
    {Ω_X Ω_Y : Type*} [MeasurableSpace Ω_X] [MeasurableSpace Ω_Y]
    (μ_X : Measure Ω_X) (μ_Y : Measure Ω_Y) (p : Ω_X → Ω_Y → ℝ) : ℝ :=
  let p_X : Ω_X → ℝ := fun x => ∫ y, p x y ∂μ_Y
  let p_Y : Ω_Y → ℝ := fun y => ∫ x, p x y ∂μ_X
  ∫ x, ∫ y, p x y * Real.log (p x y / (p_X x * p_Y y)) ∂μ_Y ∂μ_X

/-- Two-sided smoothed joint density `p_{Q, R}(x, y) = ∫∫ p(x₀, y₀) Q(x₀, x) R(y₀, y)` pushed
forward by independent Markov kernels `Q` on `Ω_X` and `R` on `Ω_Y`. -/
noncomputable def twoSidedSmoothJoint
    {Ω_X Ω_Y Ω_X' Ω_Y' : Type*} [MeasurableSpace Ω_X] [MeasurableSpace Ω_Y]
    (μ_X : Measure Ω_X) (μ_Y : Measure Ω_Y)
    (p : Ω_X → Ω_Y → ℝ) (Q : Ω_X → Ω_X' → ℝ) (R : Ω_Y → Ω_Y' → ℝ) :
    Ω_X' → Ω_Y' → ℝ :=
  fun x y => ∫ x₀, ∫ y₀, p x₀ y₀ * Q x₀ x * R y₀ y ∂μ_Y ∂μ_X

/-- **Independent Two-Sided Markov Data-Processing (`0 ≤ I(X_s; Y_t) ≤ I(X₀; Y₀)`)**:
Smoothing `X₀` and `Y₀` by independent strictly positive continuous Markov kernels `Q` and `R`
satisfies `0 ≤ jointMutualInfo μ_X' μ_Y' (twoSidedSmoothJoint μ_X μ_Y p Q R) ≤ jointMutualInfo μ_X μ_Y p`. -/
theorem mutualInfo_twoSidedMarkov_le
    {Ω_X Ω_Y Ω_X' Ω_Y' : Type*}
    [TopologicalSpace Ω_X] [CompactSpace Ω_X] [T2Space Ω_X] [SecondCountableTopology Ω_X]
    [MeasurableSpace Ω_X] [OpensMeasurableSpace Ω_X]
    [TopologicalSpace Ω_Y] [CompactSpace Ω_Y] [T2Space Ω_Y] [SecondCountableTopology Ω_Y]
    [MeasurableSpace Ω_Y] [OpensMeasurableSpace Ω_Y]
    [TopologicalSpace Ω_X'] [CompactSpace Ω_X'] [T2Space Ω_X'] [SecondCountableTopology Ω_X']
    [MeasurableSpace Ω_X'] [OpensMeasurableSpace Ω_X']
    [TopologicalSpace Ω_Y'] [CompactSpace Ω_Y'] [T2Space Ω_Y'] [SecondCountableTopology Ω_Y']
    [MeasurableSpace Ω_Y'] [OpensMeasurableSpace Ω_Y']
    (μ_X : Measure Ω_X) [IsFiniteMeasure μ_X]
    (μ_Y : Measure Ω_Y) [IsFiniteMeasure μ_Y]
    (μ_X' : Measure Ω_X') [IsFiniteMeasure μ_X']
    (μ_Y' : Measure Ω_Y') [IsFiniteMeasure μ_Y']
    {p : Ω_X → Ω_Y → ℝ} {Q : Ω_X → Ω_X' → ℝ} {R : Ω_Y → Ω_Y' → ℝ}
    (hp_cont : Continuous (Function.uncurry p))
    (hQ_cont : Continuous (Function.uncurry Q))
    (hR_cont : Continuous (Function.uncurry R))
    (hp_pos : ∀ x₀ y₀, 0 < p x₀ y₀)
    (hQ_pos : ∀ x₀ x, 0 < Q x₀ x)
    (hR_pos : ∀ y₀ y, 0 < R y₀ y)
    (hp_int : ∫ x₀, ∫ y₀, p x₀ y₀ ∂μ_Y ∂μ_X = 1)
    (hQ_norm : ∀ x₀, ∫ x, Q x₀ x ∂μ_X' = 1)
    (hR_norm : ∀ y₀, ∫ y, R y₀ y ∂μ_Y' = 1) :
    0 ≤ jointMutualInfo μ_X' μ_Y' (twoSidedSmoothJoint μ_X μ_Y p Q R) ∧
      jointMutualInfo μ_X' μ_Y' (twoSidedSmoothJoint μ_X μ_Y p Q R) ≤
        jointMutualInfo μ_X μ_Y p := by
  let p_X : Ω_X → ℝ := fun x₀ => ∫ y₀, p x₀ y₀ ∂μ_Y
  let p_Y : Ω_Y → ℝ := fun y₀ => ∫ x₀, p x₀ y₀ ∂μ_X
  let P_in : Ω_X × Ω_Y → ℝ := Function.uncurry p
  let Q_in : Ω_X × Ω_Y → ℝ := fun w => p_X w.1 * p_Y w.2
  let M : (Ω_X × Ω_Y) → (Ω_X' × Ω_Y') → ℝ := fun w z => Q w.1 z.1 * R w.2 z.2
  have hpX_c : Continuous p_X := by
    have hc := continuous_parametric_integral_of_continuous (μ := μ_Y)
      (f := fun x₀ y₀ => p x₀ y₀) hp_cont (s := Set.univ) isCompact_univ
    simpa only [Measure.restrict_univ] using hc
  have hpY_c : Continuous p_Y := by
    have hswap_c : Continuous (fun q : Ω_Y × Ω_X => p q.2 q.1) :=
      hp_cont.comp (Continuous.prodMk continuous_snd continuous_fst)
    have hc := continuous_parametric_integral_of_continuous (μ := μ_X)
      (f := fun y₀ x₀ => p x₀ y₀) hswap_c (s := Set.univ) isCompact_univ
    simpa only [Measure.restrict_univ] using hc
  have hne_X : Nonempty Ω_X := by
    by_contra hempty
    have hI : IsEmpty Ω_X := not_nonempty_iff.mp hempty
    have h0 : μ_X = 0 :=
      Measure.measure_univ_eq_zero.mp (by rw [Set.univ_eq_empty_iff.mpr hI, measure_empty])
    rw [h0, integral_zero_measure] at hp_int
    norm_num at hp_int
  have hne_Y : Nonempty Ω_Y := by
    by_contra hempty
    have hI : IsEmpty Ω_Y := not_nonempty_iff.mp hempty
    have h0 : μ_Y = 0 :=
      Measure.measure_univ_eq_zero.mp (by rw [Set.univ_eq_empty_iff.mpr hI, measure_empty])
    simp only [h0, integral_zero_measure] at hp_int
    norm_num at hp_int
  have hpX_int : ∫ x₀, p_X x₀ ∂μ_X = 1 := hp_int
  have hpY_int : ∫ y₀, p_Y y₀ ∂μ_Y = 1 := by
    dsimp only [p_Y]
    rw [← MeasureTheory.integral_integral_swap (f := p)
      (hp_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
    exact hp_int
  have hpX_pos : ∀ x₀, 0 < p_X x₀ := by
    intro x₀
    have hslice_c : Continuous (fun y₀ => p x₀ y₀) :=
      hp_cont.comp (Continuous.prodMk (continuous_const (y := x₀)) continuous_id)
    obtain ⟨ym, _, hym⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty hslice_c.continuousOn
    have hμY_pos : 0 < μ_Y.real Set.univ := by
      by_contra hnot
      have h0 : μ_Y = 0 := by
        have hnn : 0 ≤ μ_Y.real Set.univ := ENNReal.toReal_nonneg
        have heq0 : μ_Y.real Set.univ = 0 := le_antisymm (not_lt.mp hnot) hnn
        have htop : μ_Y Set.univ ≠ ⊤ := measure_ne_top μ_Y Set.univ
        exact Measure.measure_univ_eq_zero.mp ((ENNReal.toReal_eq_zero_iff _).mp heq0 |>.resolve_right htop)
      rw [h0, integral_zero_measure] at hpY_int
      norm_num at hpY_int
    have hle : (∫ _y₀ : Ω_Y, p x₀ ym ∂μ_Y) ≤ p_X x₀ :=
      integral_mono (integrable_const _)
        (hslice_c.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
        (fun y₀ => hym (Set.mem_univ y₀))
    rw [integral_const, smul_eq_mul] at hle
    exact (mul_pos hμY_pos (hp_pos x₀ ym)).trans_le hle
  have hpY_pos : ∀ y₀, 0 < p_Y y₀ := by
    intro y₀
    have hslice_c : Continuous (fun x₀ => p x₀ y₀) :=
      hp_cont.comp (Continuous.prodMk continuous_id (continuous_const (y := y₀)))
    obtain ⟨xm, _, hxm⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty hslice_c.continuousOn
    have hμX_pos : 0 < μ_X.real Set.univ := by
      by_contra hnot
      have h0 : μ_X = 0 := by
        have hnn : 0 ≤ μ_X.real Set.univ := ENNReal.toReal_nonneg
        have heq0 : μ_X.real Set.univ = 0 := le_antisymm (not_lt.mp hnot) hnn
        have htop : μ_X Set.univ ≠ ⊤ := measure_ne_top μ_X Set.univ
        exact Measure.measure_univ_eq_zero.mp ((ENNReal.toReal_eq_zero_iff _).mp heq0 |>.resolve_right htop)
      rw [h0, integral_zero_measure] at hpX_int
      norm_num at hpX_int
    have hle : (∫ _x₀ : Ω_X, p xm y₀ ∂μ_X) ≤ p_Y y₀ :=
      integral_mono (integrable_const _)
        (hslice_c.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
        (fun x₀ => hxm (Set.mem_univ x₀))
    rw [integral_const, smul_eq_mul] at hle
    exact (mul_pos hμX_pos (hp_pos xm y₀)).trans_le hle
  have hQ_in_c : Continuous Q_in := (hpX_c.comp continuous_fst).mul (hpY_c.comp continuous_snd)
  have hM_c : Continuous (Function.uncurry M) :=
    (hQ_cont.comp (Continuous.prodMk
        (continuous_fst.comp continuous_fst) (continuous_fst.comp continuous_snd))).mul
      (hR_cont.comp (Continuous.prodMk
        (continuous_snd.comp continuous_fst) (continuous_snd.comp continuous_snd)))
  have hP_in_int : ∫ w, P_in w ∂(μ_X.prod μ_Y) = 1 := by
    rw [MeasureTheory.integral_prod P_in
      (hp_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
    exact hp_int
  have hQ_in_int : ∫ w, Q_in w ∂(μ_X.prod μ_Y) = 1 := by
    dsimp only [Q_in]
    rw [MeasureTheory.integral_prod_mul (μ := μ_X) (ν := μ_Y) p_X p_Y,
      hpX_int, hpY_int, mul_one]
  have hM_norm : ∀ w : Ω_X × Ω_Y, ∫ z, M w z ∂(μ_X'.prod μ_Y') = 1 := by
    intro ⟨x₀, y₀⟩
    have hQz_c : Continuous (fun x => Q x₀ x) :=
      hQ_cont.comp (Continuous.prodMk (continuous_const (y := x₀)) continuous_id)
    have hRz_c : Continuous (fun y => R y₀ y) :=
      hR_cont.comp (Continuous.prodMk (continuous_const (y := y₀)) continuous_id)
    have hMz_c : Continuous (fun z : Ω_X' × Ω_Y' => M (x₀, y₀) z) :=
      (hQz_c.comp continuous_fst).mul (hRz_c.comp continuous_snd)
    rw [MeasureTheory.integral_prod _
      (hMz_c.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
    dsimp only [M]
    have hinner : ∀ x, (∫ y, Q x₀ x * R y₀ y ∂μ_Y') = Q x₀ x := fun x => by
      rw [integral_const_mul, hR_norm y₀, mul_one]
    simp_rw [hinner]
    exact hQ_norm x₀
  obtain ⟨hnn, hdp⟩ := klDiv_markovChannel_le (μ_X.prod μ_Y) (μ_X'.prod μ_Y')
    hp_cont hQ_in_c hM_c
    (fun w => hp_pos w.1 w.2)
    (fun w => mul_pos (hpX_pos w.1) (hpY_pos w.2))
    (fun w z => mul_pos (hQ_pos w.1 z.1) (hR_pos w.2 z.2))
    hP_in_int hQ_in_int hM_norm
  -- Identify `P_M (x, y) = twoSidedSmoothJoint μ_X μ_Y p Q R x y` and `Q_M (x, y) = p_X_out x * p_Y_out y`
  let p_out := twoSidedSmoothJoint μ_X μ_Y p Q R
  have hPM_eq : ∀ z : Ω_X' × Ω_Y',
      (∫ w, P_in w * M w z ∂(μ_X.prod μ_Y)) = p_out z.1 z.2 := by
    intro ⟨x, y⟩
    have hunc : Continuous (fun w : Ω_X × Ω_Y => P_in w * M w (x, y)) :=
      hp_cont.mul
        (((hQ_cont.comp (Continuous.prodMk continuous_id (continuous_const (y := x)))).comp
            continuous_fst).mul
          ((hR_cont.comp (Continuous.prodMk continuous_id (continuous_const (y := y)))).comp
            continuous_snd))
    rw [MeasureTheory.integral_prod _
      (hunc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
    dsimp only [p_out, twoSidedSmoothJoint, P_in, M, Function.uncurry]
    refine integral_congr_ae (Eventually.of_forall fun x₀ => ?_)
    refine integral_congr_ae (Eventually.of_forall fun y₀ => ?_)
    ring
  have hpout_c : Continuous (Function.uncurry p_out) := by
    have hunc : Continuous (fun q : (Ω_X' × Ω_Y') × (Ω_X × Ω_Y) => P_in q.2 * M q.2 q.1) :=
      (hp_cont.comp continuous_snd).mul
        (hM_c.comp (Continuous.prodMk continuous_snd continuous_fst))
    have hc := continuous_parametric_integral_of_continuous (μ := μ_X.prod μ_Y)
      (f := fun z w => P_in w * M w z) hunc (s := Set.univ) isCompact_univ
    rw [Measure.restrict_univ] at hc
    exact hc.congr fun z => hPM_eq z
  have hmargX : ∀ x : Ω_X', (∫ y, p_out x y ∂μ_Y') = ∫ x₀, p_X x₀ * Q x₀ x ∂μ_X := by
    intro x
    have hslice : ∀ y, p_out x y = ∫ w, P_in w * M w (x, y) ∂(μ_X.prod μ_Y) :=
      fun y => (hPM_eq (x, y)).symm
    simp_rw [hslice]
    let H : Ω_Y' → (Ω_X × Ω_Y) → ℝ := fun y w => P_in w * M w (x, y)
    have hH_c : Continuous (Function.uncurry H) :=
      (hp_cont.comp continuous_snd).mul
        (((hQ_cont.comp (Continuous.prodMk (continuous_fst.comp continuous_snd)
            (continuous_const (y := x))))).mul
          (hR_cont.comp (Continuous.prodMk (continuous_snd.comp continuous_snd) continuous_fst)))
    rw [MeasureTheory.integral_integral_swap
      (hH_c.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
    have hinner : ∀ w : Ω_X × Ω_Y, (∫ y, P_in w * M w (x, y) ∂μ_Y') =
        p w.1 w.2 * Q w.1 x := by
      intro ⟨x₀, y₀⟩
      dsimp only [P_in, M, Function.uncurry]
      have hfn : (fun y => p x₀ y₀ * (Q x₀ x * R y₀ y)) =
          fun y => (p x₀ y₀ * Q x₀ x) * R y₀ y := by funext y; ring
      rw [hfn, integral_const_mul, hR_norm y₀, mul_one]
    dsimp only [H]
    simp_rw [hinner]
    have hunc2 : Continuous (fun w : Ω_X × Ω_Y => p w.1 w.2 * Q w.1 x) :=
      hp_cont.mul
        ((hQ_cont.comp (Continuous.prodMk continuous_id (continuous_const (y := x)))).comp
          continuous_fst)
    rw [MeasureTheory.integral_prod _
      (hunc2.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
    refine integral_congr_ae (Eventually.of_forall fun x₀ => ?_)
    dsimp only [p_X]
    rw [← integral_mul_const]
  have hmargY : ∀ y : Ω_Y', (∫ x, p_out x y ∂μ_X') = ∫ y₀, p_Y y₀ * R y₀ y ∂μ_Y := by
    intro y
    have hslice : ∀ x, p_out x y = ∫ w, P_in w * M w (x, y) ∂(μ_X.prod μ_Y) :=
      fun x => (hPM_eq (x, y)).symm
    simp_rw [hslice]
    let H : Ω_X' → (Ω_X × Ω_Y) → ℝ := fun x w => P_in w * M w (x, y)
    have hH_c : Continuous (Function.uncurry H) :=
      (hp_cont.comp continuous_snd).mul
        ((hQ_cont.comp (Continuous.prodMk (continuous_fst.comp continuous_snd) continuous_fst)).mul
          (hR_cont.comp (Continuous.prodMk (continuous_snd.comp continuous_snd)
            (continuous_const (y := y)))))
    rw [MeasureTheory.integral_integral_swap
      (hH_c.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
    have hinner : ∀ w : Ω_X × Ω_Y, (∫ x, P_in w * M w (x, y) ∂μ_X') =
        p w.1 w.2 * R w.2 y := by
      intro ⟨x₀, y₀⟩
      dsimp only [P_in, M, Function.uncurry]
      have hfn : (fun x => p x₀ y₀ * (Q x₀ x * R y₀ y)) =
          fun x => (p x₀ y₀ * R y₀ y) * Q x₀ x := by funext x; ring
      rw [hfn, integral_const_mul, hQ_norm x₀, mul_one]
    dsimp only [H]
    simp_rw [hinner]
    have hunc2 : Continuous (fun w : Ω_X × Ω_Y => p w.1 w.2 * R w.2 y) :=
      hp_cont.mul
        ((hR_cont.comp (Continuous.prodMk continuous_id (continuous_const (y := y)))).comp
          continuous_snd)
    rw [MeasureTheory.integral_prod _
      (hunc2.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
    let H2 : Ω_X → Ω_Y → ℝ := fun x₀ y₀ => p x₀ y₀ * R y₀ y
    have hH2_c : Continuous (Function.uncurry H2) := hunc2
    rw [MeasureTheory.integral_integral_swap
      (hH2_c.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
    refine integral_congr_ae (Eventually.of_forall fun y₀ => ?_)
    dsimp only [H2, p_Y]
    rw [← integral_mul_const]
  have hQM_eq : ∀ z : Ω_X' × Ω_Y',
      (∫ w, Q_in w * M w z ∂(μ_X.prod μ_Y)) =
        (∫ y, p_out z.1 y ∂μ_Y') * (∫ x, p_out x z.2 ∂μ_X') := by
    intro ⟨x, y⟩
    rw [hmargX x, hmargY y]
    have hunc : Continuous (fun w : Ω_X × Ω_Y => Q_in w * M w (x, y)) :=
      hQ_in_c.mul
        (((hQ_cont.comp (Continuous.prodMk continuous_id (continuous_const (y := x)))).comp
            continuous_fst).mul
          ((hR_cont.comp (Continuous.prodMk continuous_id (continuous_const (y := y)))).comp
            continuous_snd))
    rw [MeasureTheory.integral_prod _
      (hunc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
    have hpt : ∀ x₀, (∫ y₀, Q_in (x₀, y₀) * M (x₀, y₀) (x, y) ∂μ_Y) =
        (p_X x₀ * Q x₀ x) * ∫ y₀, p_Y y₀ * R y₀ y ∂μ_Y := by
      intro x₀
      dsimp only [Q_in, M]
      have hfn : (fun y₀ => (p_X x₀ * p_Y y₀) * (Q x₀ x * R y₀ y)) =
          fun y₀ => (p_X x₀ * Q x₀ x) * (p_Y y₀ * R y₀ y) := by funext y₀; ring
      rw [hfn, integral_const_mul]
    simp_rw [hpt]
    rw [integral_mul_const]
  have hout_kl_eq :
      (∫ z : Ω_X' × Ω_Y',
        (∫ w, P_in w * M w z ∂(μ_X.prod μ_Y)) *
          Real.log ((∫ w, P_in w * M w z ∂(μ_X.prod μ_Y)) /
            (∫ w, Q_in w * M w z ∂(μ_X.prod μ_Y)))
        ∂(μ_X'.prod μ_Y')) =
        jointMutualInfo μ_X' μ_Y' p_out := by
    have hPM_c2 : Continuous (fun z : Ω_X' × Ω_Y' => ∫ w, P_in w * M w z ∂(μ_X.prod μ_Y)) := by
      have hunc : Continuous (fun q : (Ω_X' × Ω_Y') × (Ω_X × Ω_Y) => P_in q.2 * M q.2 q.1) :=
        (hp_cont.comp continuous_snd).mul
          (hM_c.comp (Continuous.prodMk continuous_snd continuous_fst))
      have hc := continuous_parametric_integral_of_continuous (μ := μ_X.prod μ_Y)
        (f := fun z w => P_in w * M w z) hunc (s := Set.univ) isCompact_univ
      simpa only [Measure.restrict_univ] using hc
    have hQM_c2 : Continuous (fun z : Ω_X' × Ω_Y' => ∫ w, Q_in w * M w z ∂(μ_X.prod μ_Y)) := by
      have hunc : Continuous (fun q : (Ω_X' × Ω_Y') × (Ω_X × Ω_Y) => Q_in q.2 * M q.2 q.1) :=
        (hQ_in_c.comp continuous_snd).mul
          (hM_c.comp (Continuous.prodMk continuous_snd continuous_fst))
      have hc := continuous_parametric_integral_of_continuous (μ := μ_X.prod μ_Y)
        (f := fun z w => Q_in w * M w z) hunc (s := Set.univ) isCompact_univ
      simpa only [Measure.restrict_univ] using hc
    have hQM_pos2 : ∀ z : Ω_X' × Ω_Y', 0 < ∫ w, Q_in w * M w z ∂(μ_X.prod μ_Y) := by
      intro z
      have hMz : Continuous (fun w => M w z) :=
        hM_c.comp (Continuous.prodMk continuous_id (continuous_const (y := z)))
      obtain ⟨wm, _, hwm⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty hMz.continuousOn
      have hle : (∫ w, Q_in w * M wm z ∂(μ_X.prod μ_Y)) ≤ ∫ w, Q_in w * M w z ∂(μ_X.prod μ_Y) :=
        integral_mono
          ((hQ_in_c.mul continuous_const).integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _))
          ((hQ_in_c.mul hMz).integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _))
          (fun w => mul_le_mul_of_nonneg_left (hwm (Set.mem_univ w))
            (mul_pos (hpX_pos w.1) (hpY_pos w.2)).le)
      rw [integral_mul_const, hQ_in_int, one_mul] at hle
      exact (mul_pos (hQ_pos wm.1 z.1) (hR_pos wm.2 z.2)).trans_le hle
    have hPM_pos2 : ∀ z : Ω_X' × Ω_Y', 0 < ∫ w, P_in w * M w z ∂(μ_X.prod μ_Y) := by
      intro z
      have hMz : Continuous (fun w => M w z) :=
        hM_c.comp (Continuous.prodMk continuous_id (continuous_const (y := z)))
      obtain ⟨wm, _, hwm⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty hMz.continuousOn
      have hle : (∫ w, P_in w * M wm z ∂(μ_X.prod μ_Y)) ≤ ∫ w, P_in w * M w z ∂(μ_X.prod μ_Y) :=
        integral_mono
          ((hp_cont.mul continuous_const).integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _))
          ((hp_cont.mul hMz).integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _))
          (fun w => mul_le_mul_of_nonneg_left (hwm (Set.mem_univ w)) (hp_pos w.1 w.2).le)
      rw [integral_mul_const, hP_in_int, one_mul] at hle
      exact (mul_pos (hQ_pos wm.1 z.1) (hR_pos wm.2 z.2)).trans_le hle
    have hkl_c2 : Continuous (fun z : Ω_X' × Ω_Y' =>
        (∫ w, P_in w * M w z ∂(μ_X.prod μ_Y)) *
          Real.log ((∫ w, P_in w * M w z ∂(μ_X.prod μ_Y)) /
            (∫ w, Q_in w * M w z ∂(μ_X.prod μ_Y)))) :=
      hPM_c2.mul ((Continuous.div hPM_c2 hQM_c2 fun z => (hQM_pos2 z).ne').log
        fun z => (div_pos (hPM_pos2 z) (hQM_pos2 z)).ne')
    rw [MeasureTheory.integral_prod _
      (hkl_c2.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
    unfold jointMutualInfo
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    dsimp only
    rw [hPM_eq (x, y), hQM_eq (x, y)]
  have hin_kl_eq :
      (∫ w : Ω_X × Ω_Y, P_in w * Real.log (P_in w / Q_in w) ∂(μ_X.prod μ_Y)) =
        jointMutualInfo μ_X μ_Y p := by
    have hkl_in_c : Continuous (fun w : Ω_X × Ω_Y => P_in w * Real.log (P_in w / Q_in w)) :=
      hp_cont.mul ((Continuous.div hp_cont hQ_in_c
          fun w => (mul_pos (hpX_pos w.1) (hpY_pos w.2)).ne').log
        fun w => (div_pos (hp_pos w.1 w.2) (mul_pos (hpX_pos w.1) (hpY_pos w.2))).ne')
    exact MeasureTheory.integral_prod _
      (hkl_in_c.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
  rw [hout_kl_eq] at hnn hdp
  rw [hin_kl_eq] at hdp
  exact ⟨hnn, hdp⟩


/-! ## Section 3: Zero-Boundary Measure-Preserving Flow Integration by Parts & Exact Two-Sided
    Heat-Kernel De Bruijn / Cross-Score Fisher Representation -/

/-- Any continuous observable `F : Ω → ℝ` differentiated along a 1-parameter measure-preserving
group flow `Φ : ℝ → Ω → Ω` (`Φ (ε₁ + ε₂) x = Φ ε₁ (Φ ε₂ x)`, `Φ 0 x = x`) on a compact
finite-measure space `(Ω, μ)` has zero mean derivative `∫ x, DF x ∂μ = 0`. -/
theorem measurePreservingFlow_integral_deriv_eq_zero
    {Ω : Type*} [TopologicalSpace Ω] [CompactSpace Ω] [MeasurableSpace Ω] [OpensMeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ]
    (Φ : ℝ → Ω → Ω)
    (hΦ_zero : ∀ x, Φ 0 x = x)
    (hΦ_add : ∀ ε₁ ε₂ x, Φ (ε₁ + ε₂) x = Φ ε₁ (Φ ε₂ x))
    (hΦ_cont : ∀ ε, Continuous (Φ ε))
    (hΦ_mp : ∀ ε, MeasurePreserving (Φ ε) μ μ)
    {F DF : Ω → ℝ} (hF_cont : Continuous F) (hDF_cont : Continuous DF)
    (hderiv : ∀ x, HasDerivAt (fun t => F (Φ t x)) (DF x) 0) :
    ∫ x, DF x ∂μ = 0 := by
  by_cases hne : Nonempty Ω
  · obtain ⟨xm, _, hxm⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty
      hDF_cont.abs.continuousOn
    set B : ℝ := |DF xm|
    have hDF_le : ∀ y : Ω, |DF y| ≤ B := fun y => hxm (Set.mem_univ y)
    have hderiv_all : ∀ (x : Ω) (ε : ℝ),
        HasDerivAt (fun t => F (Φ t x)) (DF (Φ ε x)) ε := by
      intro x ε
      have hsub0 : ε - ε = 0 := sub_self ε
      have h0' : HasDerivAt (fun t => F (Φ t (Φ ε x))) (DF (Φ ε x)) (ε - ε) :=
        hsub0 ▸ hderiv (Φ ε x)
      have h1 := HasDerivAt.comp (h₂ := fun t : ℝ => F (Φ t (Φ ε x))) (h := fun t : ℝ => t - ε)
        ε h0' ((hasDerivAt_id' ε).sub_const ε)
      have hfn : ((fun t => F (Φ t (Φ ε x))) ∘ fun t => t - ε) = fun t => F (Φ t x) := by
        funext t
        dsimp only [Function.comp_def]
        rw [← hΦ_add (t - ε) ε x, sub_add_cancel]
      rw [hfn] at h1
      simpa only [mul_one, sub_zero] using h1
    have hd_int := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (𝕜 := ℝ) (μ := μ)
      (F := fun ε x => F (Φ ε x))
      (F' := fun ε x => DF (Φ ε x))
      (x₀ := (0 : ℝ)) (s := Metric.ball (0 : ℝ) 1)
      (bound := fun _ => B)
      (Metric.ball_mem_nhds 0 zero_lt_one)
      (Eventually.of_forall fun ε => (hF_cont.comp (hΦ_cont ε)).aestronglyMeasurable)
      ((hF_cont.comp (hΦ_cont 0)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _))
      (hDF_cont.comp (hΦ_cont 0)).aestronglyMeasurable
      (Eventually.of_forall fun x ε _ => by
        rw [Real.norm_eq_abs]; exact hDF_le (Φ ε x))
      (integrable_const B)
      (Eventually.of_forall fun x ε _ => hderiv_all x ε)).2
    have hconst_fn : (fun ε : ℝ => ∫ x, F (Φ ε x) ∂μ) = fun _ => ∫ x, F x ∂μ := by
      funext ε
      calc
        (∫ x, F (Φ ε x) ∂μ) = ∫ y, F y ∂(μ.map (Φ ε)) :=
          (MeasureTheory.integral_map (hΦ_mp ε).measurable.aemeasurable hF_cont.aestronglyMeasurable).symm
        _ = ∫ x, F x ∂μ := by rw [(hΦ_mp ε).map_eq]
    have hDF0 : (∫ x, DF (Φ 0 x) ∂μ) = ∫ x, DF x ∂μ := by
      simp_rw [hΦ_zero]
    rw [hconst_fn, hDF0] at hd_int
    exact hd_int.unique (hasDerivAt_const (0 : ℝ) (∫ x, F x ∂μ))
  · have hI : IsEmpty Ω := not_nonempty_iff.mp hne
    have h0 : μ = 0 :=
      Measure.measure_univ_eq_zero.mp (by rw [Set.univ_eq_empty_iff.mpr hI, measure_empty])
    simp [h0]

/-- **Zero-Boundary Measure-Preserving Flow Integration by Parts (`∫ (df) g = - ∫ f (dg)`)**. -/
theorem measurePreservingFlow_ibp
    {Ω : Type*} [TopologicalSpace Ω] [CompactSpace Ω] [MeasurableSpace Ω] [OpensMeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ]
    (Φ : ℝ → Ω → Ω)
    (hΦ_zero : ∀ x, Φ 0 x = x)
    (hΦ_add : ∀ ε₁ ε₂ x, Φ (ε₁ + ε₂) x = Φ ε₁ (Φ ε₂ x))
    (hΦ_cont : ∀ ε, Continuous (Φ ε))
    (hΦ_mp : ∀ ε, MeasurePreserving (Φ ε) μ μ)
    {f df g dg : Ω → ℝ}
    (hf_c : Continuous f) (hdf_c : Continuous df)
    (hg_c : Continuous g) (hdg_c : Continuous dg)
    (hdf : ∀ x, HasDerivAt (fun t => f (Φ t x)) (df x) 0)
    (hdg : ∀ x, HasDerivAt (fun t => g (Φ t x)) (dg x) 0) :
    (∫ x, df x * g x ∂μ) = - ∫ x, f x * dg x ∂μ := by
  have hzero := measurePreservingFlow_integral_deriv_eq_zero μ Φ
    hΦ_zero hΦ_add hΦ_cont hΦ_mp
    (F := fun x => f x * g x) (DF := fun x => df x * g x + f x * dg x)
    (hf_c.mul hg_c) ((hdf_c.mul hg_c).add (hf_c.mul hdg_c))
    (fun x => by
      have hm := (hdf x).mul (hdg x)
      rw [hΦ_zero x] at hm
      exact hm)
  rw [integral_add (f := fun x => df x * g x) (g := fun x => f x * dg x)
    ((hdf_c.mul hg_c).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    ((hf_c.mul hdg_c).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))] at hzero
  linarith

/-- **One-Sided Flow De Bruijn Identity**:
If `q_dot = (1 / 2) ∑_{β ∈ ι} D_β² q` along measure-preserving group flows `Φ β` on `(Ω, μ)` with
`q > 0`, then `∫ q_dot (log q + 1) ∂μ = -(1 / 2) ∑_{β ∈ ι} ∫ (D_β q)² / q ∂μ`. -/
theorem oneSided_flow_entropy_deriv_eq_neg_half_fisher
    {Ω ι : Type*} [Fintype ι]
    [TopologicalSpace Ω] [CompactSpace Ω] [MeasurableSpace Ω] [OpensMeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ]
    (Φ : ι → ℝ → Ω → Ω)
    (hΦ_zero : ∀ β y, Φ β 0 y = y)
    (hΦ_add : ∀ β ε₁ ε₂ y, Φ β (ε₁ + ε₂) y = Φ β ε₁ (Φ β ε₂ y))
    (hΦ_cont : ∀ β ε, Continuous (Φ β ε))
    (hΦ_mp : ∀ β ε, MeasurePreserving (Φ β ε) μ μ)
    {q q_dot : Ω → ℝ} {dq ddq : ι → Ω → ℝ}
    (hq_c : Continuous q) (hq_pos : ∀ y, 0 < q y)
    (hdq_c : ∀ β, Continuous (dq β)) (hddq_c : ∀ β, Continuous (ddq β))
    (hdq : ∀ β y, HasDerivAt (fun t => q (Φ β t y)) (dq β y) 0)
    (hddq : ∀ β y, HasDerivAt (fun t => dq β (Φ β t y)) (ddq β y) 0)
    (hheat : ∀ y, q_dot y = (1 / 2 : ℝ) * ∑ β : ι, ddq β y) :
    (∫ y, q_dot y * (Real.log (q y) + 1) ∂μ) =
      -(1 / 2 : ℝ) * ∑ β : ι, ∫ y, (dq β y) ^ 2 / q y ∂μ := by
  have hlog_c : Continuous (fun y => Real.log (q y) + 1) :=
    (hq_c.log fun y => (hq_pos y).ne').add continuous_const
  have hpt : (fun y => q_dot y * (Real.log (q y) + 1)) =
      fun y => (1 / 2 : ℝ) * ∑ β : ι, ddq β y * (Real.log (q y) + 1) := by
    funext y; rw [hheat y, mul_assoc, Finset.sum_mul]
  rw [hpt, integral_const_mul,
    integral_finsetSum Finset.univ
      (f := fun β y => ddq β y * (Real.log (q y) + 1))
      (fun β _ => ((hddq_c β).mul hlog_c).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _))]
  have hterm : ∀ β : ι,
      (∫ y, ddq β y * (Real.log (q y) + 1) ∂μ) = - ∫ y, (dq β y) ^ 2 / q y ∂μ := by
    intro β
    have hibp := measurePreservingFlow_ibp μ (Φ β)
      (hΦ_zero β) (hΦ_add β) (hΦ_cont β) (hΦ_mp β)
      (f := dq β) (df := ddq β)
      (g := fun y => Real.log (q y) + 1) (dg := fun y => dq β y / q y)
      (hdq_c β) (hddq_c β) hlog_c
      ((hdq_c β).div hq_c fun y => (hq_pos y).ne')
      (hddq β)
      (fun y => by
        have hq0 : q (Φ β 0 y) ≠ 0 := by rw [hΦ_zero β y]; exact (hq_pos y).ne'
        have hl := ((hdq β y).log hq0).add_const 1
        rw [hΦ_zero β y] at hl
        exact hl)
    rw [hibp]
    congr 1
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    dsimp only
    ring
  simp_rw [hterm]
  rw [Finset.sum_neg_distrib]
  ring

/-- **Two-Sided Mixed-Score Fisher Cancellation Along a Single Flow Pair**:
Integrating `-(1 / 4) (2 (fy / p) D_X² fy - (fy / p)² D_X² p)` by parts once along `Φ_X` cancels
the cubic first-score term identically and yields `+(1 / 2) ∫ p * (D_X (fy / p))² ∂μ_X`. -/
theorem twoSided_flow_singlePair_fisher_cancellation
    {Ω_X : Type*}
    [TopologicalSpace Ω_X] [CompactSpace Ω_X] [MeasurableSpace Ω_X] [OpensMeasurableSpace Ω_X]
    (μ_X : Measure Ω_X) [IsFiniteMeasure μ_X]
    (Φ_X : ℝ → Ω_X → Ω_X)
    (hΦ_zero : ∀ x, Φ_X 0 x = x)
    (hΦ_add : ∀ ε₁ ε₂ x, Φ_X (ε₁ + ε₂) x = Φ_X ε₁ (Φ_X ε₂ x))
    (hΦ_cont : ∀ ε, Continuous (Φ_X ε))
    (hΦ_mp : ∀ ε, MeasurePreserving (Φ_X ε) μ_X μ_X)
    {p dp ddp fy dfy ddfy : Ω_X → ℝ}
    (hp_c : Continuous p) (hp_pos : ∀ x, 0 < p x)
    (hdp_c : Continuous dp) (hddp_c : Continuous ddp)
    (hfy_c : Continuous fy) (hdfy_c : Continuous dfy) (hddfy_c : Continuous ddfy)
    (hdp : ∀ x, HasDerivAt (fun t => p (Φ_X t x)) (dp x) 0)
    (hddp : ∀ x, HasDerivAt (fun t => dp (Φ_X t x)) (ddp x) 0)
    (hdfy : ∀ x, HasDerivAt (fun t => fy (Φ_X t x)) (dfy x) 0)
    (hddfy : ∀ x, HasDerivAt (fun t => dfy (Φ_X t x)) (ddfy x) 0) :
    (∫ x, -(1 / 4 : ℝ) *
        (2 * (fy x / p x) * ddfy x - (fy x / p x) ^ 2 * ddp x) ∂μ_X) =
      (1 / 2 : ℝ) * ∫ x, p x * ((dfy x * p x - fy x * dp x) / (p x) ^ 2) ^ 2 ∂μ_X := by
  let v : Ω_X → ℝ := fun x => fy x / p x
  let dv : Ω_X → ℝ := fun x => (dfy x * p x - fy x * dp x) / (p x) ^ 2
  have hv_c : Continuous v := hfy_c.div hp_c fun x => (hp_pos x).ne'
  have hdv_c : Continuous dv :=
    ((hdfy_c.mul hp_c).sub (hfy_c.mul hdp_c)).div (hp_c.pow 2)
      fun x => pow_ne_zero 2 (hp_pos x).ne'
  have hdv : ∀ x, HasDerivAt (fun t => v (Φ_X t x)) (dv x) 0 := fun x => by
    have hp0 : p (Φ_X 0 x) ≠ 0 := by rw [hΦ_zero x]; exact (hp_pos x).ne'
    have hd := (hdfy x).div (hdp x) hp0
    rw [hΦ_zero x] at hd
    exact hd
  have hibp1 := measurePreservingFlow_ibp μ_X Φ_X hΦ_zero hΦ_add hΦ_cont hΦ_mp
    (f := dfy) (df := ddfy) (g := fun x => 2 * v x) (dg := fun x => 2 * dv x)
    hdfy_c hddfy_c (continuous_const.mul hv_c) (continuous_const.mul hdv_c)
    hddfy (fun x => (hdv x).const_mul 2)
  have hibp2 := measurePreservingFlow_ibp μ_X Φ_X hΦ_zero hΦ_add hΦ_cont hΦ_mp
    (f := dp) (df := ddp) (g := fun x => (v x) ^ 2) (dg := fun x => 2 * v x * dv x)
    hdp_c hddp_c (hv_c.pow 2) ((continuous_const.mul hv_c).mul hdv_c)
    hddp (fun x => by
      have hsq := (hdv x).pow 2
      rw [hΦ_zero x] at hsq
      exact hsq.congr_deriv (by ring))
  have hint1 : Integrable (fun x => ddfy x * (2 * v x)) μ_X :=
    (hddfy_c.mul (continuous_const.mul hv_c)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hint2 : Integrable (fun x => ddp x * (v x) ^ 2) μ_X :=
    (hddp_c.mul (hv_c.pow 2)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hlhs_rew :
      (∫ x, -(1 / 4 : ℝ) *
        (2 * (fy x / p x) * ddfy x - (fy x / p x) ^ 2 * ddp x) ∂μ_X) =
      -(1 / 4 : ℝ) * ((∫ x, ddfy x * (2 * v x) ∂μ_X) - ∫ x, ddp x * (v x) ^ 2 ∂μ_X) := by
    rw [← integral_sub hint1 hint2, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    dsimp only [v]
    ring
  rw [hlhs_rew, hibp1, hibp2]
  have hint1' : Integrable (fun x => dfy x * (2 * dv x)) μ_X :=
    (hdfy_c.mul (continuous_const.mul hdv_c)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hint2' : Integrable (fun x => dp x * (2 * v x * dv x)) μ_X :=
    (hdp_c.mul ((continuous_const.mul hv_c).mul hdv_c)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hcomb :
      -(1 / 4 : ℝ) * ((-∫ x, dfy x * (2 * dv x) ∂μ_X) - -∫ x, dp x * (2 * v x * dv x) ∂μ_X) =
      ∫ x, (1 / 4 : ℝ) * (dfy x * (2 * dv x) - dp x * (2 * v x * dv x)) ∂μ_X := by
    rw [integral_const_mul, integral_sub hint1' hint2']
    ring
  rw [hcomb, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  dsimp only [v, dv]
  have hp_ne : p x ≠ 0 := (hp_pos x).ne'
  field_simp [hp_ne]; ring

/-- **Two-Sided Box Fundamental Theorem of Calculus for Smoothed Mutual Information**:
Whenever `∂_t I(s, t) = It(s, t)` and `∂_s It(s, t) = (1 / 2) * J(s, t)` with continuous `It, J`,
for all `a, b, c, d : ℝ`:
`I(a, c) - I(b, c) - I(a, d) + I(b, d) = (1 / 2) * ∫ s in a..b, ∫ t in c..d, J(s, t)`. -/
theorem twoSidedHeatMutualInfo_box_eq_half_fisher_integral
    (I_st It J_st : ℝ → ℝ → ℝ)
    (hIt_cont : Continuous (Function.uncurry It))
    (hJ_cont : Continuous (Function.uncurry J_st))
    (a b c d : ℝ)
    (hder_t : ∀ s ∈ Set.uIcc a b, ∀ t ∈ Set.uIcc c d,
      HasDerivAt (fun τ => I_st s τ) (It s t) t)
    (hder_s : ∀ s, ∀ t ∈ Set.uIcc c d,
      HasDerivAt (fun σ => It σ t) ((1 / 2 : ℝ) * J_st s t) s) :
    I_st a c - I_st b c - I_st a d + I_st b d =
      (1 / 2 : ℝ) * ∫ s in a..b, ∫ t in c..d, J_st s t := by
  let G : ℝ → ℝ := fun s => ∫ t in c..d, It s t
  let G' : ℝ → ℝ := fun s => ∫ t in c..d, (1 / 2 : ℝ) * J_st s t
  have hIt_slice : ∀ s, Continuous (fun t => It s t) := fun s =>
    hIt_cont.comp (Continuous.prodMk (continuous_const (y := s)) continuous_id)
  have hJ_slice : ∀ s, Continuous (fun t => J_st s t) := fun s =>
    hJ_cont.comp (Continuous.prodMk (continuous_const (y := s)) continuous_id)
  have hG_der : ∀ s₀ : ℝ, HasDerivAt G (G' s₀) s₀ := by
    intro s₀
    have hK_ne : (Set.Icc (s₀ - 1) (s₀ + 1) ×ˢ Set.uIcc c d).Nonempty :=
      ⟨(s₀, c), ⟨by linarith, by linarith⟩, Set.left_mem_uIcc⟩
    have hK_comp : IsCompact (Set.Icc (s₀ - 1) (s₀ + 1) ×ˢ Set.uIcc c d) :=
      isCompact_Icc.prod isCompact_uIcc
    obtain ⟨qm, _, hqm⟩ := hK_comp.exists_isMaxOn hK_ne
      ((continuous_const (y := (1 / 2 : ℝ)).mul hJ_cont).abs.continuousOn)
    set B : ℝ := |(1 / 2 : ℝ) * J_st qm.1 qm.2|
    exact (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (𝕜 := ℝ) (μ := volume) (a := c) (b := d)
      (F := It) (F' := fun s t => (1 / 2 : ℝ) * J_st s t)
      (x₀ := s₀) (s := Metric.ball s₀ 1)
      (bound := fun _ => B)
      (Metric.ball_mem_nhds s₀ zero_lt_one)
      (Eventually.of_forall fun s => (hIt_slice s).aestronglyMeasurable)
      ((hIt_slice s₀).intervalIntegrable c d)
      ((continuous_const.mul (hJ_slice s₀)).aestronglyMeasurable)
      (Eventually.of_forall fun t ht s hs => by
        have hball : |s - s₀| < 1 := by simpa only [Metric.mem_ball, Real.dist_eq] using hs
        have hs_mem : s ∈ Set.Icc (s₀ - 1) (s₀ + 1) := by
          have h1 := abs_lt.mp hball
          exact ⟨by linarith, by linarith⟩
        have ht_mem : t ∈ Set.uIcc c d := Set.uIoc_subset_uIcc ht
        rw [Real.norm_eq_abs]
        exact @hqm (s, t) ⟨hs_mem, ht_mem⟩)
      ((continuous_const : Continuous (fun _ : ℝ => B)).intervalIntegrable (μ := volume) c d)
      (Eventually.of_forall fun t ht s _ =>
        hder_s s t (Set.uIoc_subset_uIcc ht))).2
  have hG'_cont : Continuous G' := by
    dsimp only [G']
    have h1 := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (μ := volume) (f := fun s t => (1 / 2 : ℝ) * J_st s t)
      (continuous_const.mul hJ_cont) c d
    exact h1
  have hFTC_s := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s _ => hG_der s) (hG'_cont.intervalIntegrable a b)
  have hGa : G a = I_st a d - I_st a c :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t ht => hder_t a Set.left_mem_uIcc t ht)
      ((hIt_slice a).intervalIntegrable c d)
  have hGb : G b = I_st b d - I_st b c :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t ht => hder_t b Set.right_mem_uIcc t ht)
      ((hIt_slice b).intervalIntegrable c d)
  have hG'_pull : (∫ s in a..b, G' s) =
      (1 / 2 : ℝ) * ∫ s in a..b, ∫ t in c..d, J_st s t := by
    dsimp only [G']
    simp_rw [intervalIntegral.integral_const_mul]
  rw [hG'_pull, hGb, hGa] at hFTC_s
  linarith

/-- **Compact-Square `[0, S_star]²` Truncated Heat-Kernel Fisher Upper Bound on `I(X₀; Y₀)`
and `a_N(2m; β)`**:
Whenever `I_st S_star S_star ≥ 0`, dropping `- I_st S_star S_star` yields
`I_st 0 0 ≤ (1 / 2) * (∫ s in 0..S_star, ∫ t in 0..S_star, J_st s t) + I_st S_star 0 + I_st 0 S_star`,
and if `I_st S 0 → 0`, `I_st 0 S → 0`, `I_st S S → 0` as `S → ∞`, then
`(1 / 2) * ∫ s in 0..S, ∫ t in 0..S, J_st s t → I_st 0 0`. -/
theorem twoSidedHeatMutualInfo_truncatedSquare_le_and_tendsto
    (I_st It J_st : ℝ → ℝ → ℝ)
    (hIt_cont : Continuous (Function.uncurry It))
    (hJ_cont : Continuous (Function.uncurry J_st))
    (hder_t : ∀ s t : ℝ, HasDerivAt (fun τ => I_st s τ) (It s t) t)
    (hder_s : ∀ s t : ℝ, HasDerivAt (fun σ => It σ t) ((1 / 2 : ℝ) * J_st s t) s) :
    (∀ S_star : ℝ, 0 ≤ I_st S_star S_star →
      I_st 0 0 ≤
        (1 / 2 : ℝ) * (∫ s in (0 : ℝ)..S_star, ∫ t in (0 : ℝ)..S_star, J_st s t) +
          I_st S_star 0 + I_st 0 S_star) ∧
    (Tendsto (fun S => I_st S 0) atTop (nhds 0) →
      Tendsto (fun S => I_st 0 S) atTop (nhds 0) →
      Tendsto (fun S => I_st S S) atTop (nhds 0) →
      Tendsto (fun S => (1 / 2 : ℝ) * ∫ s in (0 : ℝ)..S, ∫ t in (0 : ℝ)..S, J_st s t)
        atTop (nhds (I_st 0 0))) := by
  refine ⟨fun S_star hnn => ?_, fun h1 h2 h3 => ?_⟩
  · have hbox := twoSidedHeatMutualInfo_box_eq_half_fisher_integral I_st It J_st
      hIt_cont hJ_cont 0 S_star 0 S_star
      (fun s _ t _ => hder_t s t) (fun s t _ => hder_s s t)
    linarith
  · have hfn :
        (fun S => (1 / 2 : ℝ) * ∫ s in (0 : ℝ)..S, ∫ t in (0 : ℝ)..S, J_st s t) =
        fun S => I_st 0 0 - I_st S 0 - I_st 0 S + I_st S S := by
      funext S
      exact (twoSidedHeatMutualInfo_box_eq_half_fisher_integral I_st It J_st
        hIt_cont hJ_cont 0 S 0 S
        (fun s _ t _ => hder_t s t) (fun s t _ => hder_s s t)).symm
    rw [hfn]
    have hlim := ((tendsto_const_nhds (x := I_st 0 0)).sub h1 |>.sub h2).add h3
    simpa using hlim


/-- **Single-Torus Partition Defect Upper Bound via Compact-Square `[0, S_star]²` Heat-Kernel Fisher
Integral + Smoothed Mutual-Information Tails**:
On `halfTorusDim (2 * m)` (`N, m : ℕ`, `[NeZero m]`, `β : ℝ`), whenever a smooth two-sided
heat-smoothed mutual-information family `(I_st, It, J_st)` satisfies `I_st 0 0 = I_KL(U|_{t=0}; U|_{t=m})`
and `0 ≤ I_st S_star S_star`, one has
`singleTorusPartitionDefect N (2 * m) β ≤ (1 / 2) * (∫ s in 0..S_star, ∫ t in 0..S_star, J_st s t) + I_st S_star 0 + I_st 0 S_star`. -/
theorem singleTorusPartitionDefect_le_truncatedHeatFisher_add_tails
    (N m : ℕ) [NeZero m] (β : ℝ)
    (I_st It J_st : ℝ → ℝ → ℝ)
    (hIt_cont : Continuous (Function.uncurry It))
    (hJ_cont : Continuous (Function.uncurry J_st))
    (hder_t : ∀ s t : ℝ, HasDerivAt (fun τ => I_st s τ) (It s t) t)
    (hder_s : ∀ s t : ℝ, HasDerivAt (fun σ => It σ t) ((1 / 2 : ℝ) * J_st s t) s)
    (hI00 :
      let K := halfTorusSliceKernel N (2 * m) m β
      let Z₂ := partitionFunction N (halfTorusDim (2 * m)) β
      let p : SpatialSlice3DConfig N (2 * m) → SpatialSlice3DConfig N (2 * m) → ℝ :=
        fun u₀ u₁ => (K u₀ u₁) ^ 2 / Z₂
      let π : SpatialSlice3DConfig N (2 * m) → ℝ :=
        fun u₀ => ∫ u₁, p u₀ u₁ ∂(slice3DHaar N (2 * m))
      I_st 0 0 =
        ∫ u₀, ∫ u₁, p u₀ u₁ * Real.log (p u₀ u₁ / (π u₀ * π u₁))
          ∂(slice3DHaar N (2 * m)) ∂(slice3DHaar N (2 * m)))
    (S_star : ℝ) (hnn : 0 ≤ I_st S_star S_star) :
    singleTorusPartitionDefect N (2 * m) β ≤
      (1 / 2 : ℝ) * (∫ s in (0 : ℝ)..S_star, ∫ t in (0 : ℝ)..S_star, J_st s t) +
        I_st S_star 0 + I_st 0 S_star := by
  have hdef := singleTorusPartitionDefect_even_le_oppositeSlice_mutualInfo N m β
  dsimp only at hdef hI00
  rw [← hI00] at hdef
  have htrunc := (twoSidedHeatMutualInfo_truncatedSquare_le_and_tendsto
    I_st It J_st hIt_cont hJ_cont hder_t hder_s).1 S_star hnn
  exact hdef.trans htrunc

/-! ## Section 4: Compact-`SU(2)` Spectral Heat Kernel, Character Derivative Sup-Bound (`|χ'_d(ψ)| ≤ d² / 2`), and Haar-Covariant Shift Representation -/

/-- Anti-Hermitian Pauli basis matrices `{i σ_z, i σ_y, i σ_x}` in `𝔰𝔲(2)`, each squaring to `-1`
and satisfying `-Re Tr(P_a P_b) = 2 δ_{ab}`. -/
private lemma forall_fin_three_local {P : Fin 3 → Prop} :
    (∀ a : Fin 3, P a) ↔ P 0 ∧ P 1 ∧ P 2 := by
  constructor
  · exact fun h => ⟨h 0, h 1, h 2⟩
  · rintro ⟨h0, h1, h2⟩ ⟨_ | _ | _ | n, hn⟩
    · exact h0
    · exact h1
    · exact h2
    · omega

def pauliAntiHerm (a : Fin 3) : Matrix (Fin 2) (Fin 2) ℂ := fun i j =>
  if a = 0 then
    if i = 0 then (if j = 0 then Complex.I else 0)
    else (if j = 0 then 0 else -Complex.I)
  else if a = 1 then
    if i = 0 then (if j = 0 then 0 else 1)
    else (if j = 0 then -1 else 0)
  else
    if i = 0 then (if j = 0 then 0 else Complex.I)
    else (if j = 0 then Complex.I else 0)

lemma conjTranspose_pauliAntiHerm (a : Fin 3) :
    (pauliAntiHerm a)ᴴ = -pauliAntiHerm a := by
  revert a
  rw [forall_fin_three_local]
  refine ⟨?_, ?_, ?_⟩ <;>
  · rw [← Matrix.ext_iff, Fin.forall_fin_two]
    simp [Fin.forall_fin_two, pauliAntiHerm, conjTranspose]

lemma pauliAntiHerm_mul_self (a : Fin 3) :
    pauliAntiHerm a * pauliAntiHerm a = -(1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  revert a
  rw [forall_fin_three_local]
  refine ⟨?_, ?_, ?_⟩ <;>
  · rw [← Matrix.ext_iff, Fin.forall_fin_two]
    simp [Fin.forall_fin_two, pauliAntiHerm, Matrix.mul_apply, Fin.sum_univ_two]

lemma neg_trace_pauliAntiHerm_mul_re (a b : Fin 3) :
    -((pauliAntiHerm a * pauliAntiHerm b).trace).re = if a = b then 2 else 0 := by
  revert a b
  simp only [forall_fin_three_local]
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩ <;>
  · simp [pauliAntiHerm, Matrix.trace, Matrix.diag, Fin.sum_univ_two, Matrix.mul_apply]
    try norm_num

/-- Orthonormal `𝔰𝔲(2)` generators `G_a = (1 / √2) P_a` (`a ∈ Fin 3`) in the TruthMines
bi-invariant metric `-Re Tr(G_a G_b) = δ_{ab}`. -/
noncomputable def su2Gen (a : Fin 3) : Matrix (Fin 2) (Fin 2) ℂ :=
  (((1 / Real.sqrt 2 : ℝ) : ℂ)) • pauliAntiHerm a

theorem su2Gen_conjTranspose (a : Fin 3) :
    (su2Gen a)ᴴ = -su2Gen a := by
  unfold su2Gen
  rw [conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
    conjTranspose_pauliAntiHerm, smul_neg]

theorem su2Gen_orthonormal (a b : Fin 3) :
    -((su2Gen a * su2Gen b).trace).re = if a = b then 1 else 0 := by
  unfold su2Gen
  rw [smul_mul_assoc, mul_smul_comm, smul_smul, Matrix.trace_smul, smul_eq_mul]
  have hc : (((1 / Real.sqrt 2 : ℝ) : ℂ) * ((1 / Real.sqrt 2 : ℝ) : ℂ)) = ((1 / 2 : ℝ) : ℂ) := by
    norm_cast
    have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    field_simp
    linarith
  rw [hc, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  have htr := neg_trace_pauliAntiHerm_mul_re a b
  have hrew : -((1 / 2 : ℝ) * ((pauliAntiHerm a * pauliAntiHerm b).trace).re) =
      (1 / 2 : ℝ) * (-((pauliAntiHerm a * pauliAntiHerm b).trace).re) := by ring
  rw [hrew, htr]
  split_ifs <;> norm_num

/-- Closed-form matrix `exp(ε G_a) = cos(ε / √2) I + sin(ε / √2) P_a` of the 1-parameter subgroup
generated by `su2Gen a`. -/
noncomputable def su2RotMat (a : Fin 3) (ε : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  ((Real.cos (ε / Real.sqrt 2) : ℂ)) • (1 : Matrix (Fin 2) (Fin 2) ℂ) +
    ((Real.sin (ε / Real.sqrt 2) : ℂ)) • pauliAntiHerm a

lemma conjTranspose_su2RotMat (a : Fin 3) (ε : ℝ) :
    (su2RotMat a ε)ᴴ =
      ((Real.cos (ε / Real.sqrt 2) : ℂ)) • (1 : Matrix (Fin 2) (Fin 2) ℂ) -
        ((Real.sin (ε / Real.sqrt 2) : ℂ)) • pauliAntiHerm a := by
  unfold su2RotMat
  rw [conjTranspose_add, conjTranspose_smul, conjTranspose_smul, conjTranspose_one,
    Complex.star_def, Complex.conj_ofReal, Complex.conj_ofReal,
    conjTranspose_pauliAntiHerm, smul_neg, sub_eq_add_neg]

lemma su2RotMat_add (a : Fin 3) (ε₁ ε₂ : ℝ) :
    su2RotMat a (ε₁ + ε₂) = su2RotMat a ε₁ * su2RotMat a ε₂ := by
  unfold su2RotMat
  have hdiv : (ε₁ + ε₂) / Real.sqrt 2 = ε₁ / Real.sqrt 2 + ε₂ / Real.sqrt 2 := add_div _ _ _
  rw [hdiv, Real.cos_add, Real.sin_add]
  simp only [Complex.ofReal_sub, Complex.ofReal_add, Complex.ofReal_mul]
  set c₁ : ℂ := (Real.cos (ε₁ / Real.sqrt 2) : ℂ)
  set s₁ : ℂ := (Real.sin (ε₁ / Real.sqrt 2) : ℂ)
  set c₂ : ℂ := (Real.cos (ε₂ / Real.sqrt 2) : ℂ)
  set s₂ : ℂ := (Real.sin (ε₂ / Real.sqrt 2) : ℂ)
  rw [add_mul, mul_add, mul_add]
  simp only [smul_mul_assoc, mul_smul_comm, smul_smul, one_mul, mul_one,
    pauliAntiHerm_mul_self a, smul_neg, sub_smul, add_smul]
  ext i j
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul]
  ring

lemma su2RotMat_zero (a : Fin 3) :
    su2RotMat a 0 = 1 := by
  unfold su2RotMat
  simp

lemma su2RotMat_conjTranspose_eq_neg (a : Fin 3) (ε : ℝ) :
    (su2RotMat a ε)ᴴ = su2RotMat a (-ε) := by
  rw [conjTranspose_su2RotMat]
  unfold su2RotMat
  rw [neg_div, Real.cos_neg, Real.sin_neg, Complex.ofReal_neg, neg_smul, sub_eq_add_neg]

theorem su2RotMat_mem_specialUnitaryGroup (a : Fin 3) (ε : ℝ) :
    su2RotMat a ε ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ := by
  rw [Matrix.mem_specialUnitaryGroup_iff]
  refine ⟨?_, ?_⟩
  · rw [Unitary.mem_iff]
    change (su2RotMat a ε)ᴴ * su2RotMat a ε = 1 ∧ su2RotMat a ε * (su2RotMat a ε)ᴴ = 1
    rw [su2RotMat_conjTranspose_eq_neg, ← su2RotMat_add, ← su2RotMat_add,
      neg_add_cancel, add_neg_cancel, su2RotMat_zero]
    exact ⟨rfl, rfl⟩
  · set θ : ℝ := ε / Real.sqrt 2
    have hcs : ((Real.cos θ : ℂ)) ^ 2 + ((Real.sin θ : ℂ)) ^ 2 = 1 := by
      exact_mod_cast Real.cos_sq_add_sin_sq θ
    have hmat : su2RotMat a ε =
        ((Real.cos θ : ℂ)) • (1 : Matrix (Fin 2) (Fin 2) ℂ) +
          ((Real.sin θ : ℂ)) • pauliAntiHerm a := rfl
    suffices h_all : ∀ (c s : ℂ), c ^ 2 + s ^ 2 = 1 → ∀ b : Fin 3,
        (c • (1 : Matrix (Fin 2) (Fin 2) ℂ) + s • pauliAntiHerm b).det = 1 by
      rw [hmat]; exact h_all _ _ hcs a
    intro c s hcs_gen
    rw [forall_fin_three_local]
    refine ⟨?_, ?_, ?_⟩
    · simp only [pauliAntiHerm, Matrix.det_fin_two, Matrix.add_apply, Matrix.smul_apply,
        Matrix.one_apply, smul_eq_mul, ↓reduceIte,
        (by decide : ((1 : Fin 2) = 0) = False), (by decide : ((0 : Fin 2) = 1) = False)]
      linear_combination hcs_gen - s ^ 2 * Complex.I_sq
    · simp only [pauliAntiHerm, Matrix.det_fin_two, Matrix.add_apply, Matrix.smul_apply,
        Matrix.one_apply, smul_eq_mul, ↓reduceIte,
        (by decide : ((1 : Fin 2) = 0) = False), (by decide : ((0 : Fin 2) = 1) = False),
        (by decide : ((1 : Fin 3) = 0) = False)]
      linear_combination hcs_gen
    · simp only [pauliAntiHerm, Matrix.det_fin_two, Matrix.add_apply, Matrix.smul_apply,
        Matrix.one_apply, smul_eq_mul, ↓reduceIte,
        (by decide : ((1 : Fin 2) = 0) = False), (by decide : ((0 : Fin 2) = 1) = False),
        (by decide : ((2 : Fin 3) = 0) = False), (by decide : ((2 : Fin 3) = 1) = False)]
      linear_combination hcs_gen - s ^ 2 * Complex.I_sq

/-- Closed-form 1-parameter subgroup `su2Rot a ε = exp(ε G_a) ∈ SUN 2` along `su2Gen a`. -/
noncomputable def su2Rot (a : Fin 3) (ε : ℝ) : SUN 2 :=
  ⟨su2RotMat a ε, su2RotMat_mem_specialUnitaryGroup a ε⟩

@[simp]
theorem su2Rot_zero (a : Fin 3) : su2Rot a 0 = 1 :=
  Subtype.ext (su2RotMat_zero a)

theorem su2Rot_add (a : Fin 3) (ε₁ ε₂ : ℝ) :
    su2Rot a (ε₁ + ε₂) = su2Rot a ε₁ * su2Rot a ε₂ :=
  Subtype.ext (su2RotMat_add a ε₁ ε₂)

theorem su2Rot_neg (a : Fin 3) (ε : ℝ) :
    su2Rot a (-ε) = (su2Rot a ε)⁻¹ := by
  symm
  apply inv_eq_of_mul_eq_one_right
  rw [← su2Rot_add, add_neg_cancel, su2Rot_zero]

theorem continuous_su2Rot (a : Fin 3) : Continuous (su2Rot a) := by
  refine Continuous.subtype_mk ?_ _
  unfold su2RotMat
  have hc : Continuous (fun ε : ℝ => ((Real.cos (ε / Real.sqrt 2) : ℂ))) :=
    Complex.continuous_ofReal.comp (Real.continuous_cos.comp (continuous_id.div_const _))
  have hs : Continuous (fun ε : ℝ => ((Real.sin (ε / Real.sqrt 2) : ℂ))) :=
    Complex.continuous_ofReal.comp (Real.continuous_sin.comp (continuous_id.div_const _))
  exact (hc.smul continuous_const).add (hs.smul continuous_const)

theorem hasDerivAt_su2RotMat_zero_re_im (a : Fin 3) (i j : Fin 2) :
    HasDerivAt (fun ε => (su2RotMat a ε i j).re) (su2Gen a i j).re 0 ∧
      HasDerivAt (fun ε => (su2RotMat a ε i j).im) (su2Gen a i j).im 0 := by
  have hθ : HasDerivAt (fun ε : ℝ => ε / Real.sqrt 2) (1 / Real.sqrt 2) 0 :=
    ((hasDerivAt_id' (0 : ℝ)).div_const (Real.sqrt 2))
  have hc : HasDerivAt (fun ε : ℝ => Real.cos (ε / Real.sqrt 2)) 0 0 :=
    hθ.cos.congr_deriv (by simp)
  have hs : HasDerivAt (fun ε : ℝ => Real.sin (ε / Real.sqrt 2)) (1 / Real.sqrt 2) 0 :=
    hθ.sin.congr_deriv (by simp)
  have hre_fn : (fun ε : ℝ => (su2RotMat a ε i j).re) =
      fun ε => Real.cos (ε / Real.sqrt 2) * ((1 : Matrix (Fin 2) (Fin 2) ℂ) i j).re +
        Real.sin (ε / Real.sqrt 2) * (pauliAntiHerm a i j).re := by
    funext ε
    simp only [su2RotMat, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  have him_fn : (fun ε : ℝ => (su2RotMat a ε i j).im) =
      fun ε => Real.cos (ε / Real.sqrt 2) * ((1 : Matrix (Fin 2) (Fin 2) ℂ) i j).im +
        Real.sin (ε / Real.sqrt 2) * (pauliAntiHerm a i j).im := by
    funext ε
    simp only [su2RotMat, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
  have hre_gen : (su2Gen a i j).re = (1 / Real.sqrt 2) * (pauliAntiHerm a i j).re := by
    simp only [su2Gen, Matrix.smul_apply, smul_eq_mul,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  have him_gen : (su2Gen a i j).im = (1 / Real.sqrt 2) * (pauliAntiHerm a i j).im := by
    simp only [su2Gen, Matrix.smul_apply, smul_eq_mul,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
  rw [hre_fn, him_fn, hre_gen, him_gen]
  exact ⟨((hc.mul_const _).add (hs.mul_const _)).congr_deriv (by ring),
    ((hc.mul_const _).add (hs.mul_const _)).congr_deriv (by ring)⟩

/-- Right coordinatewise multiplication preserves `slice3DHaar N b`. -/
theorem measurePreserving_slice3DHaar_mul_right (N b : ℕ) [NeZero b]
    (w : SpatialSlice3DConfig N b) :
    MeasurePreserving (fun u : SpatialSlice3DConfig N b => u * w)
      (slice3DHaar N b) (slice3DHaar N b) := by
  unfold slice3DHaar
  simp_rw [sunHaar_eq_core_local N]
  exact measurePreserving_pi
    (μ := fun _ : Spatial3D b × Fin 3 => _root_.TruthMines.Core.MeasureTheory.GaugeTheory.sunHaar N)
    (ν := fun _ : Spatial3D b × Fin 3 => _root_.TruthMines.Core.MeasureTheory.GaugeTheory.sunHaar N)
    (f := fun (e : Spatial3D b × Fin 3) (g : SUN N) => g * w e)
    (fun e => measurePreserving_mul_right
      (_root_.TruthMines.Core.MeasureTheory.GaugeTheory.sunHaar N) (w e))

/-- Left coordinatewise multiplication preserves `slice3DHaar N b`. -/
theorem measurePreserving_slice3DHaar_mul_left (N b : ℕ) [NeZero b]
    (w : SpatialSlice3DConfig N b) :
    MeasurePreserving (fun u : SpatialSlice3DConfig N b => w * u)
      (slice3DHaar N b) (slice3DHaar N b) := by
  unfold slice3DHaar
  simp_rw [sunHaar_eq_core_local N]
  exact measurePreserving_pi
    (μ := fun _ : Spatial3D b × Fin 3 => _root_.TruthMines.Core.MeasureTheory.GaugeTheory.sunHaar N)
    (ν := fun _ : Spatial3D b × Fin 3 => _root_.TruthMines.Core.MeasureTheory.GaugeTheory.sunHaar N)
    (f := fun (e : Spatial3D b × Fin 3) (g : SUN N) => w e * g)
    (fun e => measurePreserving_mul_left
      (_root_.TruthMines.Core.MeasureTheory.GaugeTheory.sunHaar N) (w e))

/-- Coordinatewise group inversion preserves `slice3DHaar N b`. -/
theorem measurePreserving_slice3DHaar_inv (N b : ℕ) [NeZero b] :
    MeasurePreserving (fun u : SpatialSlice3DConfig N b => u⁻¹)
      (slice3DHaar N b) (slice3DHaar N b) := by
  unfold slice3DHaar
  simp_rw [sunHaar_eq_core_local N]
  exact measurePreserving_pi
    (μ := fun _ : Spatial3D b × Fin 3 => _root_.TruthMines.Core.MeasureTheory.GaugeTheory.sunHaar N)
    (ν := fun _ : Spatial3D b × Fin 3 => _root_.TruthMines.Core.MeasureTheory.GaugeTheory.sunHaar N)
    (f := fun (_ : Spatial3D b × Fin 3) (g : SUN N) => g⁻¹)
    (fun _ => Measure.measurePreserving_inv
      (_root_.TruthMines.Core.MeasureTheory.GaugeTheory.sunHaar N))

/-- Single-link right-invariant 1-parameter `SU(2)` flow `u_e ↦ u_e * su2Rot a ε` on
`SpatialSlice3DConfig 2 b`. -/
noncomputable def sliceLinkRotFlow {b : ℕ} (e : Spatial3D b × Fin 3) (a : Fin 3) (ε : ℝ)
    (u : SpatialSlice3DConfig 2 b) : SpatialSlice3DConfig 2 b :=
  Function.update u e (u e * su2Rot a ε)

@[simp]
theorem sliceLinkRotFlow_zero {b : ℕ} (e : Spatial3D b × Fin 3) (a : Fin 3)
    (u : SpatialSlice3DConfig 2 b) :
    sliceLinkRotFlow e a 0 u = u := by
  unfold sliceLinkRotFlow
  rw [su2Rot_zero, mul_one, Function.update_eq_self]

theorem sliceLinkRotFlow_add {b : ℕ} (e : Spatial3D b × Fin 3) (a : Fin 3) (ε₁ ε₂ : ℝ)
    (u : SpatialSlice3DConfig 2 b) :
    sliceLinkRotFlow e a (ε₁ + ε₂) u =
      sliceLinkRotFlow e a ε₂ (sliceLinkRotFlow e a ε₁ u) := by
  unfold sliceLinkRotFlow
  rw [Function.update_self, Function.update_idem, su2Rot_add, mul_assoc]

theorem measurePreserving_sliceLinkRotFlow {b : ℕ} [NeZero b]
    (e : Spatial3D b × Fin 3) (a : Fin 3) (ε : ℝ) :
    MeasurePreserving (sliceLinkRotFlow e a ε) (slice3DHaar 2 b) (slice3DHaar 2 b) := by
  let w : SpatialSlice3DConfig 2 b := Function.update 1 e (su2Rot a ε)
  have hfn : sliceLinkRotFlow e a ε = fun u : SpatialSlice3DConfig 2 b => u * w := by
    funext u e'
    unfold sliceLinkRotFlow
    by_cases h : e' = e
    · subst h; simp [w]
    · simp [w, h]
  rw [hfn]
  exact measurePreserving_slice3DHaar_mul_right 2 b w

/-- Angle representation `χ_d(ψ) = ∑_{k=0}^{m} cos((m - 2k) ψ)` (`d = m + 1`) of the `SU(2)`
irreducible spin-`m/2` character at conjugacy angle `ψ` (`halfTrace U = cos ψ`). -/
noncomputable def su2AngleCharacter (m : ℕ) (ψ : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (m + 1), Real.cos (((m : ℝ) - 2 * (k : ℝ)) * ψ)

/-- Exact telescoping identity `(∑_{k=0}^m cos((m - 2k) ψ)) * sin ψ = sin((m + 1) ψ)`. -/
theorem su2AngleCharacter_mul_sin (m : ℕ) (ψ : ℝ) :
    su2AngleCharacter m ψ * Real.sin ψ = Real.sin (((m + 1 : ℕ) : ℝ) * ψ) := by
  let g : ℕ → ℝ := fun k => Real.sin (((m : ℝ) + 1 - 2 * (k : ℝ)) * ψ)
  have hterm : ∀ k : ℕ,
      2 * (Real.cos (((m : ℝ) - 2 * (k : ℝ)) * ψ) * Real.sin ψ) = g k - g (k + 1) := by
    intro k
    dsimp only [g]
    have h1 : ((m : ℝ) + 1 - 2 * (k : ℝ)) * ψ = (((m : ℝ) - 2 * (k : ℝ)) * ψ) + ψ := by ring
    have h2 : ((m : ℝ) + 1 - 2 * ((k + 1 : ℕ) : ℝ)) * ψ =
        (((m : ℝ) - 2 * (k : ℝ)) * ψ) - ψ := by push_cast; ring
    rw [h1, h2, Real.sin_add, Real.sin_sub]
    ring
  have hsum : 2 * (su2AngleCharacter m ψ * Real.sin ψ) =
      ∑ k ∈ Finset.range (m + 1), (g k - g (k + 1)) := by
    unfold su2AngleCharacter
    rw [Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => hterm k
  rw [Finset.sum_range_sub' g (m + 1)] at hsum
  have hg0 : g 0 = Real.sin (((m + 1 : ℕ) : ℝ) * ψ) := by
    dsimp only [g]; push_cast; ring_nf
  have hgm : g (m + 1) = -Real.sin (((m + 1 : ℕ) : ℝ) * ψ) := by
    dsimp only [g]
    have harg : ((m : ℝ) + 1 - 2 * ((m + 1 : ℕ) : ℝ)) * ψ = -(((m + 1 : ℕ) : ℝ) * ψ) := by
      push_cast; ring
    rw [harg, Real.sin_neg]
  linarith

theorem continuous_su2AngleCharacter (m : ℕ) : Continuous (su2AngleCharacter m) := by
  unfold su2AngleCharacter
  exact continuous_finsetSum _ fun k _ =>
    Real.continuous_cos.comp (continuous_const.mul continuous_id)

/-- For every `m : ℕ` and `ψ : ℝ`, `U_m(cos ψ) = su2AngleCharacter m ψ`. -/
theorem chebyshevU_cos_eq_su2AngleCharacter (m : ℕ) (ψ : ℝ) :
    (Polynomial.Chebyshev.U ℝ (m : ℤ)).eval (Real.cos ψ) = su2AngleCharacter m ψ := by
  let f : ℝ → ℝ := fun θ => (Polynomial.Chebyshev.U ℝ (m : ℤ)).eval (Real.cos θ)
  have hf_cont : Continuous f :=
    (Polynomial.Chebyshev.U ℝ (m : ℤ)).continuous.comp Real.continuous_cos
  have h_of_sin_ne : ∀ θ : ℝ, Real.sin θ ≠ 0 → f θ = su2AngleCharacter m θ := by
    intro θ hsin
    apply mul_right_cancel₀ hsin
    dsimp only [f]
    rw [_root_.TruthMines.Core.MeasureTheory.GaugeTheory.SU2WilsonBessel.spinCharacter_angle m θ,
      su2AngleCharacter_mul_sin m θ]
  by_cases hsin : Real.sin ψ ≠ 0
  · exact h_of_sin_ne ψ hsin
  · push Not at hsin
    have hcos : Real.cos ψ ≠ 0 := by
      intro hc0
      have h1 := Real.sin_sq_add_cos_sq ψ
      rw [hsin, hc0] at h1
      norm_num at h1
    let θ_seq : ℕ → ℝ := fun n => ψ + (Real.pi / 2) * (1 / ((n : ℝ) + 1))
    have hseq_eq : ∀ n : ℕ, f (θ_seq n) = su2AngleCharacter m (θ_seq n) := by
      intro n
      apply h_of_sin_ne
      dsimp only [θ_seq]
      rw [Real.sin_add, hsin, zero_mul, zero_add]
      have hpi : 0 < Real.pi := Real.pi_pos
      have hle1 : 1 / ((n : ℝ) + 1) ≤ 1 :=
        div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by positivity)
      have hδ_pos : 0 < (Real.pi / 2) * (1 / ((n : ℝ) + 1)) := by positivity
      have hδ_lt_pi : (Real.pi / 2) * (1 / ((n : ℝ) + 1)) < Real.pi := by nlinarith
      exact mul_ne_zero hcos (ne_of_gt (Real.sin_pos_of_pos_of_lt_pi hδ_pos hδ_lt_pi))
    have hθ_lim : Tendsto θ_seq atTop (nhds ψ) := by
      have h0 : Tendsto (fun n : ℕ => (Real.pi / 2) * (1 / ((n : ℝ) + 1))) atTop (nhds 0) := by
        simpa only [mul_zero] using
          (tendsto_const_nhds (x := Real.pi / 2)).mul tendsto_one_div_add_atTop_nhds_zero_nat
      simpa only [θ_seq, add_zero] using (tendsto_const_nhds (x := ψ)).add h0
    have hlim_f : Tendsto (f ∘ θ_seq) atTop (nhds (f ψ)) :=
      (hf_cont.tendsto ψ).comp hθ_lim
    have hlim_g : Tendsto (su2AngleCharacter m ∘ θ_seq) atTop (nhds (su2AngleCharacter m ψ)) :=
      ((continuous_su2AngleCharacter m).tendsto ψ).comp hθ_lim
    have hcomp_eq : f ∘ θ_seq = su2AngleCharacter m ∘ θ_seq := funext hseq_eq
    rw [hcomp_eq] at hlim_f
    exact tendsto_nhds_unique hlim_f hlim_g

/-- Local alias for `SU(2)` spin-`m/2` Weyl character on `TruthMines.YangMills4DMassGap.SUN 2`. -/
noncomputable abbrev su2SpinChar (m : ℕ) (U : SUN 2) : ℝ :=
  _root_.TruthMines.Core.MeasureTheory.GaugeTheory.SU2WilsonBessel.spinCharacter m U

theorem spinCharacter_eq_su2AngleCharacter (m : ℕ) (U : SUN 2) {ψ : ℝ}
    (hψ : _root_.TruthMines.Core.MeasureTheory.GaugeTheory.SU2WilsonBessel.halfTrace U =
      Real.cos ψ) :
    su2SpinChar m U = su2AngleCharacter m ψ := by
  change (Polynomial.Chebyshev.U ℝ (m : ℤ)).eval
    (_root_.TruthMines.Core.MeasureTheory.GaugeTheory.SU2WilsonBessel.halfTrace U) = _
  rw [hψ]
  exact chebyshevU_cos_eq_su2AngleCharacter m ψ

private lemma sum_abs_spinWeights_le :
    ∀ m : ℕ, (∑ k ∈ Finset.range (m + 1), |(m : ℝ) - 2 * (k : ℝ)|) ≤
      ((m + 1 : ℕ) : ℝ) ^ 2 / 2 := by
  intro m
  induction m using Nat.strong_induction_on with
  | h n ih =>
    rcases n with _ | _ | m
    · simp
    · rw [Finset.sum_range_succ, Finset.sum_range_one]
      norm_num
    · rw [Finset.sum_range_succ _ (m + 2), Finset.sum_range_succ' _ (m + 1)]
      have hmid : (∑ k ∈ Finset.range (m + 1),
          |((m + 2 : ℕ) : ℝ) - 2 * ((k + 1 : ℕ) : ℝ)|) =
          ∑ k ∈ Finset.range (m + 1), |(m : ℝ) - 2 * (k : ℝ)| := by
        refine Finset.sum_congr rfl fun k _ => ?_
        congr 1; push_cast; ring
      have hfirst : |((m + 2 : ℕ) : ℝ) - 2 * ((0 : ℕ) : ℝ)| = (m : ℝ) + 2 := by
        have h1 : ((m + 2 : ℕ) : ℝ) - 2 * ((0 : ℕ) : ℝ) = (m : ℝ) + 2 := by push_cast; ring
        rw [h1, abs_of_nonneg (by positivity)]
      have hlast : |((m + 2 : ℕ) : ℝ) - 2 * ((m + 2 : ℕ) : ℝ)| = (m : ℝ) + 2 := by
        have h1 : ((m + 2 : ℕ) : ℝ) - 2 * ((m + 2 : ℕ) : ℝ) = -((m : ℝ) + 2) := by
          push_cast; ring
        rw [h1, abs_neg, abs_of_nonneg (by positivity)]
      rw [hmid, hfirst, hlast]
      have hih := ih m (by omega)
      have hrhs : ((m + 2 + 1 : ℕ) : ℝ) ^ 2 / 2 =
          ((m + 1 : ℕ) : ℝ) ^ 2 / 2 + ((m : ℝ) + 2) + ((m : ℝ) + 2) := by
        push_cast; ring
      linarith

theorem hasDerivAt_su2AngleCharacter (m : ℕ) (ψ : ℝ) :
    HasDerivAt (su2AngleCharacter m)
      (∑ k ∈ Finset.range (m + 1),
        -(((m : ℝ) - 2 * (k : ℝ)) * Real.sin (((m : ℝ) - 2 * (k : ℝ)) * ψ))) ψ := by
  unfold su2AngleCharacter
  suffices h : ∀ n : ℕ,
      HasDerivAt (fun θ : ℝ => ∑ k ∈ Finset.range n, Real.cos (((m : ℝ) - 2 * (k : ℝ)) * θ))
        (∑ k ∈ Finset.range n,
          -(((m : ℝ) - 2 * (k : ℝ)) * Real.sin (((m : ℝ) - 2 * (k : ℝ)) * ψ))) ψ from
    h (m + 1)
  intro n
  induction n with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty]
    exact hasDerivAt_const ψ (0 : ℝ)
  | succ k ih =>
    have hfn : (fun θ : ℝ => ∑ j ∈ Finset.range (k + 1), Real.cos (((m : ℝ) - 2 * (j : ℝ)) * θ)) =
        fun θ => (∑ j ∈ Finset.range k, Real.cos (((m : ℝ) - 2 * (j : ℝ)) * θ)) +
          Real.cos (((m : ℝ) - 2 * (k : ℝ)) * θ) := by
      funext θ; exact Finset.sum_range_succ _ k
    rw [hfn, Finset.sum_range_succ]
    have hlin : HasDerivAt (fun θ : ℝ => ((m : ℝ) - 2 * (k : ℝ)) * θ)
        ((m : ℝ) - 2 * (k : ℝ)) ψ :=
      ((hasDerivAt_id' ψ).const_mul ((m : ℝ) - 2 * (k : ℝ))).congr_deriv (mul_one _)
    exact ih.add (hlin.cos.congr_deriv (by ring))

/-- **Character Derivative Sup-Bound (`|χ'_d(ψ)| ≤ d² / 2`, `d = m + 1`)**:
For every `m : ℕ` and conjugacy angle `ψ ∈ ℝ`,
`|deriv (su2AngleCharacter m) ψ| ≤ ((m + 1 : ℕ) : ℝ) ^ 2 / 2`. -/
theorem abs_deriv_su2AngleCharacter_le (m : ℕ) (ψ : ℝ) :
    |deriv (su2AngleCharacter m) ψ| ≤ ((m + 1 : ℕ) : ℝ) ^ 2 / 2 := by
  rw [(hasDerivAt_su2AngleCharacter m ψ).deriv]
  calc
    |∑ k ∈ Finset.range (m + 1),
        -(((m : ℝ) - 2 * (k : ℝ)) * Real.sin (((m : ℝ) - 2 * (k : ℝ)) * ψ))|
        ≤ ∑ k ∈ Finset.range (m + 1),
            |-(((m : ℝ) - 2 * (k : ℝ)) * Real.sin (((m : ℝ) - 2 * (k : ℝ)) * ψ))| :=
          Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k ∈ Finset.range (m + 1), |(m : ℝ) - 2 * (k : ℝ)| := by
          refine Finset.sum_le_sum fun k _ => ?_
          rw [abs_neg, abs_mul]
          exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)
    _ ≤ ((m + 1 : ℕ) : ℝ) ^ 2 / 2 := sum_abs_spinWeights_le m

/-- Quadratic Casimir eigenvalue `m(m + 2) / 4 = ((m + 1)² - 1) / 4` of `-(1 / 2) Δ_{SU(2)}` on
`su2SpinChar m` in the TruthMines bi-invariant metric `-Re Tr(G_a G_b) = δ_{ab}`. -/
noncomputable def su2Casimir (m : ℕ) : ℝ :=
  ((m * (m + 2) : ℕ) : ℝ) / 4

/-- `m`-th Peter–Weyl mode `(m + 1) e^{-m(m+2)s/4} χ_m(U)` of the compact-`SU(2)` heat kernel. -/
noncomputable def su2HeatKernelTerm (s : ℝ) (m : ℕ) (U : SUN 2) : ℝ :=
  ((m + 1 : ℕ) : ℝ) * Real.exp (-su2Casimir m * s) * su2SpinChar m U

/-- Bi-invariant spectral heat kernel `q_s(U) = ∑'_{m ≥ 0} (m + 1) e^{-m(m+2)s/4} χ_m(U)` on `SUN 2`
relative to normalized Haar measure `sunHaar 2`. -/
noncomputable def su2HeatKernel (s : ℝ) (U : SUN 2) : ℝ :=
  ∑' m : ℕ, su2HeatKernelTerm s m U

/-- Uniform `L^∞` majorant `(m + 1)² e^{-m(m+2)s/4}` for `|su2HeatKernelTerm s m U|`. -/
noncomputable def su2HeatMajorant (s : ℝ) (m : ℕ) : ℝ :=
  ((m + 1 : ℕ) : ℝ) ^ 2 * Real.exp (-su2Casimir m * s)

lemma norm_su2HeatKernelTerm_le (s : ℝ) (m : ℕ) (U : SUN 2) :
    ‖su2HeatKernelTerm s m U‖ ≤ su2HeatMajorant s m := by
  rw [Real.norm_eq_abs]
  unfold su2HeatKernelTerm su2HeatMajorant
  rw [abs_mul, abs_mul, abs_of_nonneg (by positivity), abs_of_pos (Real.exp_pos _)]
  have hchar :=
    _root_.TruthMines.Core.MeasureTheory.GaugeTheory.SU2WilsonBessel.abs_spinCharacter_le m U
  calc
    ((m + 1 : ℕ) : ℝ) * Real.exp (-su2Casimir m * s) * |su2SpinChar m U|
        ≤ ((m + 1 : ℕ) : ℝ) * Real.exp (-su2Casimir m * s) * ((m + 1 : ℕ) : ℝ) :=
          mul_le_mul_of_nonneg_left hchar (by positivity)
    _ = ((m + 1 : ℕ) : ℝ) ^ 2 * Real.exp (-su2Casimir m * s) := by ring

private lemma nat_succ_sq_le_four_pow (m : ℕ) :
    ((m + 1 : ℕ) : ℝ) ^ 2 ≤ (4 : ℝ) ^ m := by
  induction m with
  | zero => norm_num
  | succ k ih =>
    have hstep : ((k + 1 + 1 : ℕ) : ℝ) ^ 2 ≤ 4 * ((k + 1 : ℕ) : ℝ) ^ 2 := by
      push_cast
      nlinarith [Nat.cast_nonneg (α := ℝ) k]
    calc
      ((k + 1 + 1 : ℕ) : ℝ) ^ 2 ≤ 4 * ((k + 1 : ℕ) : ℝ) ^ 2 := hstep
      _ ≤ 4 * (4 : ℝ) ^ k := mul_le_mul_of_nonneg_left ih (by norm_num)
      _ = (4 : ℝ) ^ (k + 1) := by rw [pow_succ']

theorem summable_su2HeatMajorant {s : ℝ} (hs : 0 < s) :
    Summable (su2HeatMajorant s) := by
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (12 / s)
  have h4_le_exp2 : (4 : ℝ) ≤ Real.exp 2 := by
    have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have hsq : (2 : ℝ) ^ 2 ≤ (Real.exp 1) ^ 2 := pow_le_pow_left₀ (by norm_num) h2 2
    have hexp2 : (Real.exp 1) ^ 2 = Real.exp 2 := by
      rw [← Real.exp_nat_mul]; norm_num
    linarith
  apply (summable_nat_add_iff N₀).mp
  have hgeom : Summable (fun k : ℕ => (Real.exp (-1)) ^ N₀ * (Real.exp (-1)) ^ k) :=
    (summable_geometric_of_lt_one (Real.exp_pos _).le
      (Real.exp_lt_one_iff.mpr (by norm_num))).mul_left _
  refine Summable.of_nonneg_of_le
    (fun k => by unfold su2HeatMajorant; positivity)
    (fun k => ?_) hgeom
  set m : ℕ := k + N₀
  have hm_ge : 12 / s ≤ (m : ℝ) := le_trans hN₀.le (by exact_mod_cast Nat.le_add_left N₀ k)
  have hms : 12 ≤ (m : ℝ) * s := (div_le_iff₀ hs).mp hm_ge
  have hcas : 3 * (m : ℝ) ≤ su2Casimir m * s := by
    unfold su2Casimir
    have hprod : (m : ℝ) * (m : ℝ) ≤ ((m * (m + 2) : ℕ) : ℝ) := by
      push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) m]
    have h1 : ((m : ℝ) * ((m : ℝ) * s)) / 4 ≤ (((m * (m + 2) : ℕ) : ℝ) / 4) * s := by
      nlinarith [hs]
    have h2 : 3 * (m : ℝ) ≤ ((m : ℝ) * ((m : ℝ) * s)) / 4 := by
      nlinarith [Nat.cast_nonneg (α := ℝ) m]
    linarith
  have hpow4 : ((m + 1 : ℕ) : ℝ) ^ 2 ≤ Real.exp (2 * (m : ℝ)) := by
    calc
      ((m + 1 : ℕ) : ℝ) ^ 2 ≤ (4 : ℝ) ^ m := nat_succ_sq_le_four_pow m
      _ ≤ (Real.exp 2) ^ m := pow_le_pow_left₀ (by norm_num) h4_le_exp2 m
      _ = Real.exp (2 * (m : ℝ)) := by rw [← Real.exp_nat_mul]; ring_nf
  calc
    su2HeatMajorant s m
        ≤ Real.exp (2 * (m : ℝ)) * Real.exp (-(3 * (m : ℝ))) := by
          unfold su2HeatMajorant
          exact mul_le_mul hpow4 (Real.exp_le_exp.mpr (by linarith))
            (Real.exp_pos _).le (Real.exp_pos _).le
    _ = Real.exp (-(m : ℝ)) := by rw [← Real.exp_add]; ring_nf
    _ = (Real.exp (-1)) ^ m := by rw [← Real.exp_nat_mul]; ring_nf
    _ = (Real.exp (-1)) ^ N₀ * (Real.exp (-1)) ^ k := by
          dsimp only [m]; rw [pow_add, mul_comm]

theorem summable_su2HeatKernelTerm {s : ℝ} (hs : 0 < s) (U : SUN 2) :
    Summable (fun m => su2HeatKernelTerm s m U) :=
  Summable.of_norm_bounded (summable_su2HeatMajorant hs) (fun m => norm_su2HeatKernelTerm_le s m U)

theorem continuous_su2HeatKernel {s : ℝ} (hs : 0 < s) :
    Continuous (su2HeatKernel s) := by
  unfold su2HeatKernel
  refine continuous_tsum (fun m => ?_) (summable_su2HeatMajorant hs)
    (fun m U => norm_su2HeatKernelTerm_le s m U)
  unfold su2HeatKernelTerm su2SpinChar
    _root_.TruthMines.Core.MeasureTheory.GaugeTheory.SU2WilsonBessel.spinCharacter
  exact continuous_const.mul ((Polynomial.Chebyshev.U ℝ (m : ℤ)).continuous.comp
    _root_.TruthMines.Core.MeasureTheory.GaugeTheory.SU2WilsonBessel.continuous_halfTrace)

/-- Exact Haar normalization `∫_{SUN 2} su2HeatKernel s U dU = 1` for all `s > 0`. -/
theorem integral_su2HeatKernel_eq_one {s : ℝ} (hs : 0 < s) :
    ∫ U : SUN 2, su2HeatKernel s U ∂(sunHaar 2) = 1 := by
  rw [sunHaar_eq_core_local 2]
  set μ := _root_.TruthMines.Core.MeasureTheory.GaugeTheory.sunHaar 2
  have hterm_cont : ∀ m : ℕ, Continuous (su2HeatKernelTerm s m) := fun m => by
    unfold su2HeatKernelTerm su2SpinChar
      _root_.TruthMines.Core.MeasureTheory.GaugeTheory.SU2WilsonBessel.spinCharacter
    exact continuous_const.mul ((Polynomial.Chebyshev.U ℝ (m : ℤ)).continuous.comp
      _root_.TruthMines.Core.MeasureTheory.GaugeTheory.SU2WilsonBessel.continuous_halfTrace)
  have hdom := hasSum_integral_of_dominated_convergence
    (μ := μ) (F := fun m U => su2HeatKernelTerm s m U)
    (bound := fun m _ => su2HeatMajorant s m)
    (fun m => (hterm_cont m).aestronglyMeasurable)
    (fun m => Eventually.of_forall fun U => norm_su2HeatKernelTerm_le s m U)
    (Eventually.of_forall fun _ => summable_su2HeatMajorant hs)
    (integrable_const _)
    (Eventually.of_forall fun U => (summable_su2HeatKernelTerm hs U).hasSum)
  unfold su2HeatKernel
  rw [← hdom.tsum_eq]
  have hterm_int : ∀ m : ℕ,
      (∫ U : SUN 2, su2HeatKernelTerm s m U ∂μ) = if m = 0 then (1 : ℝ) else 0 := by
    intro m
    unfold su2HeatKernelTerm
    rw [integral_const_mul]
    have hint_eq :
        (∫ U : SUN 2, su2SpinChar m U ∂μ) =
          ∫ g : _root_.TruthMines.Core.MeasureTheory.GaugeTheory.SUN 2,
            _root_.TruthMines.Core.MeasureTheory.GaugeTheory.SU2WilsonBessel.spinCharacter m g *
              _root_.TruthMines.Core.MeasureTheory.GaugeTheory.SU2WilsonBessel.spinCharacter 0 g
            ∂μ := by
      refine integral_congr_ae (Eventually.of_forall fun g => ?_)
      dsimp only
      rw [_root_.TruthMines.Core.MeasureTheory.GaugeTheory.SU2WilsonBessel.spinCharacter_zero,
        mul_one]
    rw [hint_eq,
      _root_.TruthMines.Core.MeasureTheory.GaugeTheory.SU2WilsonBessel.integral_spinCharacter_mul m 0]
    by_cases hm : m = 0
    · subst hm; simp [su2Casimir]
    · simp [hm]
  simp_rw [hterm_int]
  exact tsum_ite_eq 0 (fun _ : ℕ => (1 : ℝ))

private lemma su2_halfTrace_inv (U : SUN 2) :
    _root_.TruthMines.Core.MeasureTheory.GaugeTheory.SU2WilsonBessel.halfTrace U⁻¹ =
      _root_.TruthMines.Core.MeasureTheory.GaugeTheory.SU2WilsonBessel.halfTrace U := by
  have hunit : (U.1)ᴴ * U.1 = 1 :=
    (Unitary.mem_iff.mp (Matrix.mem_specialUnitaryGroup_iff.mp U.2).1).1
  have hmul_inv : U.1 * (U⁻¹ : SUN 2).1 = 1 := by
    change (U * U⁻¹ : SUN 2).1 = (1 : SUN 2).1
    rw [mul_inv_cancel]
  have hinv_eq : (U⁻¹ : SUN 2).1 = (U.1)ᴴ := by
    calc
      (U⁻¹ : SUN 2).1 = 1 * (U⁻¹ : SUN 2).1 := (one_mul _).symm
      _ = ((U.1)ᴴ * U.1) * (U⁻¹ : SUN 2).1 := by rw [hunit]
      _ = (U.1)ᴴ * (U.1 * (U⁻¹ : SUN 2).1) := Matrix.mul_assoc _ _ _
      _ = (U.1)ᴴ * 1 := by rw [hmul_inv]
      _ = (U.1)ᴴ := mul_one _
  unfold _root_.TruthMines.Core.MeasureTheory.GaugeTheory.SU2WilsonBessel.halfTrace
  rw [hinv_eq, Matrix.trace_conjTranspose, Complex.star_def, Complex.conj_re]

theorem su2HeatKernel_inv (s : ℝ) (U : SUN 2) :
    su2HeatKernel s U⁻¹ = su2HeatKernel s U := by
  unfold su2HeatKernel su2HeatKernelTerm su2SpinChar
    _root_.TruthMines.Core.MeasureTheory.GaugeTheory.SU2WilsonBessel.spinCharacter
  simp_rw [su2_halfTrace_inv U]

theorem su2HeatKernel_mul_inv_symm (s : ℝ) (U V : SUN 2) :
    su2HeatKernel s (U * V⁻¹) = su2HeatKernel s (V * U⁻¹) := by
  have hinv : (U * V⁻¹)⁻¹ = V * U⁻¹ := by rw [_root_.mul_inv_rev, inv_inv]
  rw [← hinv, su2HeatKernel_inv]

private lemma exp_three_quarters_ge :
    ((33 / 32 : ℝ)) ^ 24 ≤ Real.exp (3 / 4) := by
  have h1 : (33 / 32 : ℝ) ≤ Real.exp (1 / 32) := by
    linarith [Real.add_one_le_exp (1 / 32 : ℝ)]
  have hpow : ((33 / 32 : ℝ)) ^ 24 ≤ (Real.exp (1 / 32)) ^ 24 :=
    pow_le_pow_left₀ (by norm_num) h1 24
  have hexp : (Real.exp (1 / 32)) ^ 24 = Real.exp (3 / 4) := by
    rw [← Real.exp_nat_mul]; norm_num
  linarith

private lemma nat_add_three_sq_le_nine_mul_two_pow (j : ℕ) :
    ((j + 3 : ℕ) : ℝ) ^ 2 ≤ 9 * (2 : ℝ) ^ j := by
  induction j with
  | zero => norm_num
  | succ k ih =>
    have hstep : ((k + 1 + 3 : ℕ) : ℝ) ^ 2 ≤ 2 * ((k + 3 : ℕ) : ℝ) ^ 2 := by
      push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) k]
    calc
      ((k + 1 + 3 : ℕ) : ℝ) ^ 2 ≤ 2 * ((k + 3 : ℕ) : ℝ) ^ 2 := hstep
      _ ≤ 2 * (9 * (2 : ℝ) ^ k) := mul_le_mul_of_nonneg_left ih (by norm_num)
      _ = 9 * (2 : ℝ) ^ (k + 1) := by rw [pow_succ']; ring

/-- **Uniform `L^∞` Exponential Mixing Bound on `su2HeatKernel` for `s ≥ 3`**:
For every `s ≥ 3` and `U : SUN 2`,
`|su2HeatKernel s U - 1| ≤ (9 / 2) * Real.exp (-(3 / 4) * s)`. -/
theorem abs_su2HeatKernel_sub_one_le {s : ℝ} (hs : 3 ≤ s) (U : SUN 2) :
    |su2HeatKernel s U - 1| ≤ (9 / 2 : ℝ) * Real.exp (-(3 / 4 : ℝ) * s) := by
  have hs_pos : 0 < s := by linarith
  have hsum_term := summable_su2HeatKernelTerm hs_pos U
  have hsum_maj := summable_su2HeatMajorant hs_pos
  have hsplit : su2HeatKernel s U =
      su2HeatKernelTerm s 0 U + ∑' m : ℕ, su2HeatKernelTerm s (m + 1) U := by
    unfold su2HeatKernel
    exact hsum_term.tsum_eq_zero_add
  have h0 : su2HeatKernelTerm s 0 U = 1 := by
    unfold su2HeatKernelTerm su2Casimir su2SpinChar
    simp [_root_.TruthMines.Core.MeasureTheory.GaugeTheory.SU2WilsonBessel.spinCharacter_zero]
  rw [hsplit, h0, add_sub_cancel_left]
  have htail_term : Summable (fun m : ℕ => su2HeatKernelTerm s (m + 1) U) :=
    (summable_nat_add_iff 1).mpr hsum_term
  have htail_maj : Summable (fun m : ℕ => su2HeatMajorant s (m + 1)) :=
    (summable_nat_add_iff 1).mpr hsum_maj
  have habs_le : |∑' m : ℕ, su2HeatKernelTerm s (m + 1) U| ≤
      ∑' m : ℕ, su2HeatMajorant s (m + 1) := by
    rw [← Real.norm_eq_abs]
    exact norm_tsum_le_tsum_norm htail_term.norm |>.trans
      (htail_term.norm.tsum_le_tsum (fun m => norm_su2HeatKernelTerm_le s (m + 1) U) htail_maj)
  -- Split `m + 1` into `m = 0` (`spin 1/2`, `su2HeatMajorant s 1`) and `m = j + 1` (`j ≥ 0`)
  rw [htail_maj.tsum_eq_zero_add] at habs_le
  have hmaj1 : su2HeatMajorant s 1 = 4 * Real.exp (-(3 / 4 : ℝ) * s) := by
    unfold su2HeatMajorant su2Casimir
    norm_num
  have htail2_maj : Summable (fun j : ℕ => su2HeatMajorant s (j + 2)) :=
    (summable_nat_add_iff 1).mpr htail_maj
  -- Bound `su2HeatMajorant s (j + 2)` geometrically for `s ≥ 3`
  have hexp_15_4 : (36 : ℝ) ≤ Real.exp (15 / 4) := by
    have hp := pow_le_pow_left₀ (by norm_num) exp_three_quarters_ge 5
    have he : (Real.exp (3 / 4)) ^ 5 = Real.exp (15 / 4) := by
      rw [← Real.exp_nat_mul]; norm_num
    have hnum : (36 : ℝ) ≤ (((33 / 32 : ℝ)) ^ 24) ^ 5 := by norm_num
    linarith
  have hexp_21_4 : (4 : ℝ) ≤ Real.exp (21 / 4) := by
    linarith [Real.add_one_le_exp (21 / 4 : ℝ)]
  have hratio_le : 2 * Real.exp (-(21 / 4 : ℝ)) ≤ 1 / 2 := by
    rw [Real.exp_neg]
    have hinv : (Real.exp (21 / 4))⁻¹ ≤ (4 : ℝ)⁻¹ :=
      inv_anti₀ (by norm_num) hexp_21_4
    linarith
  let C_s : ℝ := 9 * Real.exp (-(15 / 4 : ℝ)) * Real.exp (-(3 / 4 : ℝ) * s)
  have hC_nn : 0 ≤ C_s := by dsimp only [C_s]; positivity
  have hterm_j : ∀ j : ℕ, su2HeatMajorant s (j + 2) ≤ C_s * (1 / 2 : ℝ) ^ j := by
    intro j
    have hcas_j : (3 / 4 : ℝ) * s + 15 / 4 + (21 / 4 : ℝ) * (j : ℝ) ≤
        su2Casimir (j + 2) * s := by
      unfold su2Casimir
      have hj_quad : (0 : ℝ) ≤ (j : ℝ) * ((j : ℝ) - 1) := by
        rcases j with _ | k
        · norm_num
        · push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) k]
      have h1 : (3 / 4 : ℝ) + (5 + 7 * (j : ℝ)) / 4 ≤
          (((j + 2) * (j + 4) : ℕ) : ℝ) / 4 := by
        push_cast; linarith
      have h2 : (0 : ℝ) ≤ (5 + 7 * (j : ℝ)) / 4 := by positivity
      nlinarith
    have hexp_j : Real.exp (-su2Casimir (j + 2) * s) ≤
        Real.exp (-(15 / 4 : ℝ)) * Real.exp (-(3 / 4 : ℝ) * s) *
          (Real.exp (-(21 / 4 : ℝ))) ^ j := by
      have hrw : Real.exp (-(15 / 4 : ℝ)) * Real.exp (-(3 / 4 : ℝ) * s) *
          (Real.exp (-(21 / 4 : ℝ))) ^ j =
          Real.exp (-((3 / 4 : ℝ) * s + 15 / 4 + (21 / 4 : ℝ) * (j : ℝ))) := by
        rw [← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add]
        congr 1; ring
      rw [hrw]
      exact Real.exp_le_exp.mpr (by linarith)
    calc
      su2HeatMajorant s (j + 2)
          ≤ (9 * (2 : ℝ) ^ j) *
              (Real.exp (-(15 / 4 : ℝ)) * Real.exp (-(3 / 4 : ℝ) * s) *
                (Real.exp (-(21 / 4 : ℝ))) ^ j) := by
            unfold su2HeatMajorant
            exact mul_le_mul (nat_add_three_sq_le_nine_mul_two_pow j) hexp_j
              (Real.exp_pos _).le (by positivity)
      _ = C_s * (2 * Real.exp (-(21 / 4 : ℝ))) ^ j := by
            dsimp only [C_s]; rw [mul_pow]; ring
      _ ≤ C_s * (1 / 2 : ℝ) ^ j :=
            mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ (by positivity) hratio_le j) hC_nn
  have hgeom : Summable (fun j : ℕ => C_s * (1 / 2 : ℝ) ^ j) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left C_s
  have htail2_le : (∑' j : ℕ, su2HeatMajorant s (j + 2)) ≤ 2 * C_s := by
    calc
      (∑' j : ℕ, su2HeatMajorant s (j + 2))
          ≤ ∑' j : ℕ, C_s * (1 / 2 : ℝ) ^ j :=
            htail2_maj.tsum_le_tsum (fun j => by simpa using hterm_j j) hgeom
      _ = C_s * 2 := by
            rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
            norm_num
      _ = 2 * C_s := by ring
  have h2C_le : 2 * C_s ≤ (1 / 2 : ℝ) * Real.exp (-(3 / 4 : ℝ) * s) := by
    dsimp only [C_s]
    have h18 : 18 * Real.exp (-(15 / 4 : ℝ)) ≤ 1 / 2 := by
      rw [Real.exp_neg]
      have hinv : (Real.exp (15 / 4))⁻¹ ≤ (36 : ℝ)⁻¹ :=
        inv_anti₀ (by norm_num) hexp_15_4
      linarith
    have hexp_pos : 0 ≤ Real.exp (-(3 / 4 : ℝ) * s) := (Real.exp_pos _).le
    calc
      2 * (9 * Real.exp (-(15 / 4 : ℝ)) * Real.exp (-(3 / 4 : ℝ) * s))
          = (18 * Real.exp (-(15 / 4 : ℝ))) * Real.exp (-(3 / 4 : ℝ) * s) := by ring
      _ ≤ (1 / 2 : ℝ) * Real.exp (-(3 / 4 : ℝ) * s) :=
            mul_le_mul_of_nonneg_right h18 hexp_pos
  have htail_eq : (∑' m : ℕ, su2HeatMajorant s (m + 1 + 1)) =
      ∑' j : ℕ, su2HeatMajorant s (j + 2) := rfl
  rw [hmaj1, htail_eq] at habs_le
  linarith

/-- **Uniform Strict Positivity `su2HeatKernel s U > 1 / 2` for `s ≥ 3`**:
For every `s ≥ 3` and `U : SUN 2`, `1 / 2 < su2HeatKernel s U`. -/
theorem su2HeatKernel_gt_half_of_three_le {s : ℝ} (hs : 3 ≤ s) (U : SUN 2) :
    (1 / 2 : ℝ) < su2HeatKernel s U := by
  have habs := abs_su2HeatKernel_sub_one_le hs U
  have hexp_9_4 : (9 : ℝ) < Real.exp (9 / 4) := by
    have hp := pow_le_pow_left₀ (by norm_num) exp_three_quarters_ge 3
    have he : (Real.exp (3 / 4)) ^ 3 = Real.exp (9 / 4) := by
      rw [← Real.exp_nat_mul]; norm_num
    have hnum : (9 : ℝ) < (((33 / 32 : ℝ)) ^ 24) ^ 3 := by norm_num
    linarith
  have hexp_le : Real.exp (-(3 / 4 : ℝ) * s) ≤ Real.exp (-(9 / 4 : ℝ)) :=
    Real.exp_le_exp.mpr (by linarith)
  have hexp_lt : Real.exp (-(9 / 4 : ℝ)) < 1 / 9 := by
    rw [Real.exp_neg, one_div]
    exact inv_strictAnti₀ (by norm_num) hexp_9_4
  have hsub := (abs_le.mp habs).1
  nlinarith

/-- Product spectral heat kernel `Q_s(u) = ∏_e su2HeatKernel s (u_e)` on `SpatialSlice3DConfig 2 b`. -/
noncomputable def slice3DHeatKernel {b : ℕ} [NeZero b] (s : ℝ) (u : SpatialSlice3DConfig 2 b) : ℝ :=
  ∏ e : Spatial3D b × Fin 3, su2HeatKernel s (u e)

/-- Symmetric right-invariant slice heat transition kernel `Q_s(u₀, u) = slice3DHeatKernel s (u * u₀⁻¹)`. -/
noncomputable def slice3DHeatTransition {b : ℕ} [NeZero b] (s : ℝ)
    (u₀ u : SpatialSlice3DConfig 2 b) : ℝ :=
  slice3DHeatKernel s (u * u₀⁻¹)

theorem continuous_slice3DHeatKernel {b : ℕ} [NeZero b] {s : ℝ} (hs : 0 < s) :
    Continuous (slice3DHeatKernel (b := b) s) := by
  unfold slice3DHeatKernel
  exact continuous_finsetProd _ fun e _ =>
    (continuous_su2HeatKernel hs).comp (continuous_apply e)

theorem continuous_slice3DHeatTransition {b : ℕ} [NeZero b] {s : ℝ} (hs : 0 < s) :
    Continuous (Function.uncurry (slice3DHeatTransition (b := b) s)) := by
  unfold slice3DHeatTransition
  exact (continuous_slice3DHeatKernel hs).comp
    (continuous_snd.mul (continuous_fst.inv))

theorem slice3DHeatTransition_symm {b : ℕ} [NeZero b] (s : ℝ)
    (u₀ u : SpatialSlice3DConfig 2 b) :
    slice3DHeatTransition s u₀ u = slice3DHeatTransition s u u₀ := by
  unfold slice3DHeatTransition slice3DHeatKernel
  refine Finset.prod_congr rfl fun e _ => ?_
  exact su2HeatKernel_mul_inv_symm s (u e) (u₀ e)

theorem integral_slice3DHeatKernel_eq_one {b : ℕ} [NeZero b] {s : ℝ} (hs : 0 < s) :
    ∫ u : SpatialSlice3DConfig 2 b, slice3DHeatKernel s u ∂(slice3DHaar 2 b) = 1 := by
  unfold slice3DHeatKernel slice3DHaar
  rw [MeasureTheory.integral_fintype_prod_eq_prod
    (μ := fun _ : Spatial3D b × Fin 3 => sunHaar 2)
    (f := fun (_ : Spatial3D b × Fin 3) (U : SUN 2) => su2HeatKernel s U)]
  simp [integral_su2HeatKernel_eq_one hs]

theorem integral_slice3DHeatTransition_eq_one {b : ℕ} [NeZero b] {s : ℝ} (hs : 0 < s)
    (u₀ : SpatialSlice3DConfig 2 b) :
    ∫ u : SpatialSlice3DConfig 2 b, slice3DHeatTransition s u₀ u ∂(slice3DHaar 2 b) = 1 := by
  unfold slice3DHeatTransition
  let eRight : SpatialSlice3DConfig 2 b ≃ᵐ SpatialSlice3DConfig 2 b :=
    MeasurableEquiv.mulRight u₀⁻¹
  have hmp : MeasurePreserving eRight (slice3DHaar 2 b) (slice3DHaar 2 b) :=
    measurePreserving_slice3DHaar_mul_right 2 b u₀⁻¹
  change (∫ u : SpatialSlice3DConfig 2 b, slice3DHeatKernel s (eRight u) ∂(slice3DHaar 2 b)) = 1
  rw [hmp.integral_comp']
  exact integral_slice3DHeatKernel_eq_one hs

theorem slice3DHeatTransition_pos_of_three_le {b : ℕ} [NeZero b] {s : ℝ} (hs : 3 ≤ s)
    (u₀ u : SpatialSlice3DConfig 2 b) :
    0 < slice3DHeatTransition s u₀ u := by
  unfold slice3DHeatTransition slice3DHeatKernel
  exact Finset.prod_pos fun e _ =>
    lt_trans (by norm_num : (0 : ℝ) < 1 / 2) (su2HeatKernel_gt_half_of_three_le hs ((u * u₀⁻¹) e))

/-- **KL Data-Processing Monotonicity for Two-Sided Slice Heat-Kernel Smoothing (`s, t ≥ 3`)**:
For any strictly positive continuous joint density `p` on `(SpatialSlice3DConfig 2 b)²`
with unit product-Haar integral and smoothing times `s ≥ 3`, `t ≥ 3`,
`0 ≤ I(X_s; Y_t) ≤ I(X₀; Y₀)`. -/
theorem mutualInfo_slice3DHeatSmoothing_le {b : ℕ} [NeZero b]
    {p : SpatialSlice3DConfig 2 b → SpatialSlice3DConfig 2 b → ℝ}
    (hp_cont : Continuous (Function.uncurry p))
    (hp_pos : ∀ x₀ y₀, 0 < p x₀ y₀)
    (hp_int : ∫ x₀, ∫ y₀, p x₀ y₀ ∂(slice3DHaar 2 b) ∂(slice3DHaar 2 b) = 1)
    {s t : ℝ} (hs : 3 ≤ s) (ht : 3 ≤ t) :
    let p_st := twoSidedSmoothJoint (slice3DHaar 2 b) (slice3DHaar 2 b) p
      (slice3DHeatTransition s) (slice3DHeatTransition t)
    0 ≤ jointMutualInfo (slice3DHaar 2 b) (slice3DHaar 2 b) p_st ∧
      jointMutualInfo (slice3DHaar 2 b) (slice3DHaar 2 b) p_st ≤
        jointMutualInfo (slice3DHaar 2 b) (slice3DHaar 2 b) p := by
  have hs_pos : 0 < s := by linarith
  have ht_pos : 0 < t := by linarith
  exact mutualInfo_twoSidedMarkov_le
    (slice3DHaar 2 b) (slice3DHaar 2 b) (slice3DHaar 2 b) (slice3DHaar 2 b)
    hp_cont (continuous_slice3DHeatTransition hs_pos) (continuous_slice3DHeatTransition ht_pos)
    hp_pos (slice3DHeatTransition_pos_of_three_le hs) (slice3DHeatTransition_pos_of_three_le ht)
    hp_int (integral_slice3DHeatTransition_eq_one hs_pos)
    (integral_slice3DHeatTransition_eq_one ht_pos)

/-- **General Two-Sided Group Convolution Haar-Covariant Shift Representation**:
On any pair of measurable groups `(G_X, μ_X)` and `(G_Y, μ_Y)` with inversion- and
right-multiplication-invariant measures, the substitution `x₀ = a⁻¹ * x`, `y₀ = b⁻¹ * y`
rewrites `∫ x₀, ∫ y₀, p(x₀, y₀) q(x * x₀⁻¹) r(y * y₀⁻¹)` as
`∫ a, ∫ b, p(a⁻¹ * x, b⁻¹ * y) q(a) r(b)`, removing `(x, y)` from the smoothing kernels `(q, r)`. -/
theorem twoSidedGroupConvolution_eq_inv_shift
    {G_X G_Y : Type*}
    [Group G_X] [MeasurableSpace G_X] [MeasurableInv G_X] [MeasurableMul G_X]
    [Group G_Y] [MeasurableSpace G_Y] [MeasurableInv G_Y] [MeasurableMul G_Y]
    (μ_X : Measure G_X) (μ_Y : Measure G_Y)
    (hinv_X : MeasurePreserving (fun a : G_X => a⁻¹) μ_X μ_X)
    (hmul_X : ∀ x : G_X, MeasurePreserving (fun z : G_X => z * x) μ_X μ_X)
    (hinv_Y : MeasurePreserving (fun b : G_Y => b⁻¹) μ_Y μ_Y)
    (hmul_Y : ∀ y : G_Y, MeasurePreserving (fun z : G_Y => z * y) μ_Y μ_Y)
    (p : G_X → G_Y → ℝ) (q : G_X → ℝ) (r : G_Y → ℝ)
    (x : G_X) (y : G_Y) :
    (∫ x₀, ∫ y₀, p x₀ y₀ * q (x * x₀⁻¹) * r (y * y₀⁻¹) ∂μ_Y ∂μ_X) =
      ∫ a, ∫ b, p (a⁻¹ * x) (b⁻¹ * y) * q a * r b ∂μ_Y ∂μ_X := by
  let e_X : G_X ≃ᵐ G_X := (MeasurableEquiv.inv G_X).trans (MeasurableEquiv.mulRight x)
  let e_Y : G_Y ≃ᵐ G_Y := (MeasurableEquiv.inv G_Y).trans (MeasurableEquiv.mulRight y)
  have hmp_X : MeasurePreserving e_X μ_X μ_X := (hmul_X x).comp hinv_X
  have hmp_Y : MeasurePreserving e_Y μ_Y μ_Y := (hmul_Y y).comp hinv_Y
  have he_X_cancel : ∀ a : G_X, x * (e_X a)⁻¹ = a := by
    intro a; change x * (a⁻¹ * x)⁻¹ = a; group
  have he_Y_cancel : ∀ b : G_Y, y * (e_Y b)⁻¹ = b := by
    intro b; change y * (b⁻¹ * y)⁻¹ = b; group
  symm
  calc
    (∫ a, ∫ b, p (a⁻¹ * x) (b⁻¹ * y) * q a * r b ∂μ_Y ∂μ_X)
        = ∫ a, (∫ b, p (e_X a) (e_Y b) * q (x * (e_X a)⁻¹) * r (y * (e_Y b)⁻¹) ∂μ_Y) ∂μ_X := by
          refine integral_congr_ae (Eventually.of_forall fun a => ?_)
          refine integral_congr_ae (Eventually.of_forall fun b => ?_)
          dsimp only
          rw [he_X_cancel a, he_Y_cancel b]
          rfl
    _ = ∫ a, (∫ y₀, p (e_X a) y₀ * q (x * (e_X a)⁻¹) * r (y * y₀⁻¹) ∂μ_Y) ∂μ_X := by
          refine integral_congr_ae (Eventually.of_forall fun a => ?_)
          exact hmp_Y.integral_comp' (fun y₀ => p (e_X a) y₀ * q (x * (e_X a)⁻¹) * r (y * y₀⁻¹))
    _ = ∫ x₀, ∫ y₀, p x₀ y₀ * q (x * x₀⁻¹) * r (y * y₀⁻¹) ∂μ_Y ∂μ_X :=
          hmp_X.integral_comp'
            (fun x₀ => ∫ y₀, p x₀ y₀ * q (x * x₀⁻¹) * r (y * y₀⁻¹) ∂μ_Y)

/-- **Spatial-Slice Specialization of Two-Sided Haar-Covariant Shift Representation**:
On `(SpatialSlice3DConfig N b, slice3DHaar N b)`, `∫ x₀, ∫ y₀, p(x₀, y₀) q(x * x₀⁻¹) r(y * y₀⁻¹)`
equals `∫ a, ∫ b_cfg, p(a⁻¹ * x, b_cfg⁻¹ * y) q(a) r(b_cfg)`. -/
theorem theoremW8_8_slice3D_twoSidedConvolution_repI
    (N b : ℕ) [NeZero b]
    (p : SpatialSlice3DConfig N b → SpatialSlice3DConfig N b → ℝ)
    (q r : SpatialSlice3DConfig N b → ℝ)
    (x y : SpatialSlice3DConfig N b) :
    (∫ x₀, ∫ y₀, p x₀ y₀ * q (x * x₀⁻¹) * r (y * y₀⁻¹)
        ∂(slice3DHaar N b) ∂(slice3DHaar N b)) =
      ∫ a, ∫ b_cfg, p (a⁻¹ * x) (b_cfg⁻¹ * y) * q a * r b_cfg
        ∂(slice3DHaar N b) ∂(slice3DHaar N b) :=
  twoSidedGroupConvolution_eq_inv_shift
    (slice3DHaar N b) (slice3DHaar N b)
    (measurePreserving_slice3DHaar_inv N b)
    (measurePreserving_slice3DHaar_mul_right N b)
    (measurePreserving_slice3DHaar_inv N b)
    (measurePreserving_slice3DHaar_mul_right N b)
    p q r x y

/-- **Smoothed Joint Density Haar-Covariant Shift Identity for `slice3DHeatTransition`**:
`twoSidedSmoothJoint (slice3DHaar 2 b) (slice3DHaar 2 b) p (slice3DHeatTransition s) (slice3DHeatTransition t) x y`
equals `∫ a, ∫ b_cfg, p (a⁻¹ * x) (b_cfg⁻¹ * y) * slice3DHeatKernel s a * slice3DHeatKernel t b_cfg`. -/
theorem slice3DHeatSmoothJoint_eq_repI
    {b : ℕ} [NeZero b]
    (p : SpatialSlice3DConfig 2 b → SpatialSlice3DConfig 2 b → ℝ)
    (s t : ℝ) (x y : SpatialSlice3DConfig 2 b) :
    twoSidedSmoothJoint (slice3DHaar 2 b) (slice3DHaar 2 b) p
        (slice3DHeatTransition s) (slice3DHeatTransition t) x y =
      ∫ a, ∫ b_cfg, p (a⁻¹ * x) (b_cfg⁻¹ * y) *
          slice3DHeatKernel s a * slice3DHeatKernel t b_cfg
        ∂(slice3DHaar 2 b) ∂(slice3DHaar 2 b) :=
  theoremW8_8_slice3D_twoSidedConvolution_repI 2 b p
    (slice3DHeatKernel s) (slice3DHeatKernel t) x y

end TruthMines.YangMills4DMassGap
