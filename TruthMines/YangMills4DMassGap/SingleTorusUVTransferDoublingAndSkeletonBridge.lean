module

public import TruthMines.Core.MeasureTheory.GaugeTheory.WilsonBlockSpin.FourAxis
public import TruthMines.Core.MeasureTheory.GaugeTheory.WilsonPeriodicTransferSpectrum
public import TruthMines.YangMills4DMassGap.SingleTorusIntermediateBesselAndRemainderCertificate
public import TruthMines.YangMills4DMassGap.SingleTorusUVRealMeasureAndNonCollapseDischarge

/-!
# Multiplicity-Cancelling Two-Doubling Physical Transfer-Gap Ceiling, `K`-Octave Hyperplane-Skeleton Correlator Identity, Lag-2 UV Non-Collapse Reduction, and Real-Measure `q̄₁₀` Star Tail

Extends `SingleTorusUVRealMeasureAndNonCollapseDischarge.lean` by establishing four real-measure
weak-coupling UV and positive-time non-collapse theorems directly on the microscopic 4D `SU(2)`
Wilson Haar probability measure (`wilsonMeasure 2 L β`) and physical gauge-fixed transfer Hilbert
space (`gaugeFixed (S := S) (N := 2)`):

1. **Multiplicity-Cancelling Two-Doubling Physical Transfer-Gap Ceiling
   (`exists_firstExcited_eigenvalue_ratio_ge_of_twoDoublings`,
   `su2_physicalTransferGap_le_twoLoopLatticeSpacing_of_twoDoublings`)**:
   - Uses the exact nonnegative eigenvalue trace series of `spatialPhysicalWilsonTransfer β`
     (`exists_hilbertBasis_eigenvalues_spatialPhysicalWilsonTransfer`) to prove that a two-scale
     temporal-doubling window `temporalDoublingDefect N S T β ≤ C_hi` and
     `0 < c_lo ≤ temporalDoublingDefect N S (2 * T) β` on fixed spatial torus `S` yields two
     distinct orthonormal eigenvectors `e j₀` (global ground state) and `e j₁` (`j₁ ≠ j₀`, global
     first excited state) with `(exp c_lo - 1) / (exp (2 C_hi) - 1) ≤ (λ_{j₁} / λ_{j₀}) ^ T`,
     cancelling both bulk free energy `λ_{j₀}^T` and infinite-dimensional 3D/UV eigenvalue
     multiplicity identically and forcing `-log (λ_{j₁} / λ_{j₀}) ≤ M_upper * a_2loop(2, Λ_L, β)`
     at `T = 2 * (2^K * b₀)`.
2. **Exact `K`-Octave Hyperplane-Skeleton Marginal & Connected Slice-Correlator Identity
   (`wilsonExpectation_comp_iterExtractOctaveSkeletonCfg_eq`,
   `sliceConnectedCorrelator_comp_iterExtractOctaveSkeletonCfg_eq`,
   `su2_finiteTorus_twoLoop_nonCollapse_of_coarseLagTwoFloor`)**:
   - Proves that `iterExtractOctaveSkeletonCfg K L_c` (corresponding to trivial transverse
     balancing `φ = fun _ => 1` in `iterFourAxisOctaveWeight`) preserves strict zero-slice spatial
     support, gauge invariance, and coarse-to-fine time shifts (`Δt_fine = 2^K * τ`), identifying
     fine `2^K * τ`-lag connected slice correlators on `wilsonMeasure` with coarse lag-`τ`
     covariances under `iterFourAxisOctaveWeight (fun _ => 1) K L_c (boltzmannWeight β)` with zero
     intermediate effective-action remainders, and reducing `hcorr_C` at `2 * R_k = 2 * (2^K * b₀)`
     via OS log-convexity to a fixed lag-2 coarse correlation floor `κ₁ ^ b₀`.
3. **Lag-2 (`Δt = 2`) UV Difference Reduction & Zero-Flow 3D-Tent `R × R` Spatial Loop Witness
   (`su2_finiteTorus_twoLoop_massGap_and_nonCollapse_of_lagTwoDiffSq`,
   `zeroSliceTent3DMacroRectangle`)**:
   - Proves `exp (-2 x) ≤ 1 - x` on `[0, 1/2]` and reduces the `2 R_k`-step physical-distance
     correlation floor `hcorr_C` on `wilsonMeasure 2 (isoDoubleTorusDim (2 * Q)) β` to a 2-slice
     UV difference bound `𝔼[(O ∘ T² - O)²] ≤ (2 c / R_k) Var(O)` (`κ_* = exp (-2 c)`), accompanied
     by the zero-flow 3D-tent-averaged `[0, R)⁴` macroscopic `R × R` spatial rectangle defect
     witness (`∈ [0, 2]`, continuous, `SU(N)`-gauge-invariant, strictly zero-slice).
4. **Microscopic `wilsonMeasure 2 L β` Exponential Tail Bound for `q̄₁₀ ≥ 7/20` & Weak-Gibbs
   Good-Cell Polymer Invariant (`su2_wilsonMeasure_uvTenWeightStar_ge_qc_le`,
   `IsWeakGibbsGoodCellPolymer`)**:
   - Realizes `uvTenWeightStarSum` on `GaugeConfig 2 L`, proves the exact 6-plaquette pigeonhole
     threshold `≥ uvSmallFieldQc = 7/20` (`0` loss vs `5/6 * q_c`), derives an unconditional
     `O(exp (-(6/25) β))` tail bound directly on `wilsonMeasure 2 L β` without `50625^K` threshold
     division, and formalizes the weak-Gibbs good-cell conditional polymer decay structure avoiding
     global-`sup_V` `L^∞` decimation claims.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.YangMills4DMassGap

open MeasureTheory Set Finset Matrix Filter Topology InnerProductSpace
open scoped BigOperators Matrix ComplexConjugate InnerProductSpace

attribute [local instance 10000] _root_.TruthMines.Core.MeasureTheory.GaugeTheory.instMeasurableSpaceSUN

/-! ## Section 1: Multiplicity-Cancelling Two-Doubling Physical Transfer-Gap Ceiling -/

private instance instNeZeroTwoMulLocal (n : ℕ) [NeZero n] : NeZero (2 * n) :=
  ⟨by have := NeZero.ne n; omega⟩

private instance instNeZeroTwoPowMulLocal (K n : ℕ) [NeZero n] : NeZero (2 ^ K * n) :=
  ⟨Nat.mul_ne_zero (by positivity) (NeZero.ne n)⟩

/-- 4D torus dimensions `(T, S₀, S₁, S₂)` combining temporal extent `T` with 3D spatial torus `S`. -/
def timeSpaceDim (T : ℕ) (S : Fin 3 → ℕ) : Fin 4 → ℕ :=
  Fin.cons T S

instance instNeZeroTimeSpaceDim (T : ℕ) [NeZero T] (S : Fin 3 → ℕ) [hS : ∀ j, NeZero (S j)]
    (μ : Fin 4) : NeZero (timeSpaceDim T S μ) := by
  refine Fin.cases ?_ (fun j => ?_) μ
  · change NeZero T; infer_instance
  · change NeZero (S j); exact hS j

/-- Temporal-doubling periodic partition defect on a fixed 3D spatial torus `S : Fin 3 → ℕ`:
`log Z_N((T, S); β) - (1 / 2) log Z_N((2 T, S); β)`. -/
noncomputable def temporalDoublingDefect (N : ℕ) (S : Fin 3 → ℕ) [∀ j, NeZero (S j)]
    (T : ℕ) [NeZero T] (β : ℝ) : ℝ :=
  Real.log (partitionFunction N (timeSpaceDim T S) β) -
    (1 / 2 : ℝ) * Real.log (partitionFunction N (timeSpaceDim (2 * T) S) β)

/-- Unconditional nonnegativity `0 ≤ temporalDoublingDefect N S T β` for all `β ≥ 0` via the
nonnegative physical transfer eigenvalue series (`partitionFunction_update_two_mul_le_sq`). -/
theorem temporalDoublingDefect_nonneg (N : ℕ) (S : Fin 3 → ℕ) [∀ j, NeZero (S j)]
    (T : ℕ) [NeZero T] {β : ℝ} (hβ : 0 ≤ β) :
    0 ≤ temporalDoublingDefect N S T β := by
  unfold temporalDoublingDefect
  have hZ2_pos := partitionFunction_pos N (timeSpaceDim (2 * T) S) β
  have hle_core :=
    _root_.TruthMines.Core.MeasureTheory.GaugeTheory.partitionFunction_update_two_mul_le_sq
      N (timeSpaceDim T S) 0 T hβ
  have hupd1 : Function.update (timeSpaceDim T S) 0 T = timeSpaceDim T S := by
    funext μ; refine Fin.cases rfl (fun _ => rfl) μ
  have hupd2 : Function.update (timeSpaceDim T S) 0 (2 * T) = timeSpaceDim (2 * T) S := by
    funext μ; refine Fin.cases rfl (fun _ => rfl) μ
  rw [← partitionFunction_eq_core, ← partitionFunction_eq_core,
    partitionFunction_congr_dim N hupd1 β,
    partitionFunction_congr_dim N hupd2 β] at hle_core
  have hlog := Real.log_le_log hZ2_pos hle_core
  rw [Real.log_pow] at hlog
  push_cast at hlog
  linarith

/-- On the spatial torus `S = fun _ => 2 * b`, `temporalDoublingDefect N S b β` agrees identically
with `singleTorusPartitionDefect N b β`. -/
theorem temporalDoublingDefect_eq_singleTorusPartitionDefect
    (N b : ℕ) [NeZero b] (β : ℝ) :
    temporalDoublingDefect N (fun _ => 2 * b) b β = singleTorusPartitionDefect N b β := by
  unfold temporalDoublingDefect singleTorusPartitionDefect
  have h1 : timeSpaceDim b (fun _ : Fin 3 => 2 * b) = halfTorusDim b := by
    funext μ; fin_cases μ <;> rfl
  have h2 : timeSpaceDim (2 * b) (fun _ : Fin 3 => 2 * b) = isoDoubleTorusDim b := by
    funext μ; fin_cases μ <;> rfl
  rw [partitionFunction_congr_dim N h1 β, partitionFunction_congr_dim N h2 β]

/-- Helper lemma: any nonnegative summable real sequence with strictly positive sum attains its
global positive maximum at some index `j₀ : ι`. -/
theorem exists_max_of_summable_of_tsum_pos {ι : Type*} {f : ι → ℝ}
    (hf_nn : ∀ j, 0 ≤ f j) (hsum : Summable f) (hpos : 0 < ∑' j, f j) :
    ∃ j₀ : ι, 0 < f j₀ ∧ ∀ j : ι, f j ≤ f j₀ := by
  have hex_pos : ∃ j₁ : ι, 0 < f j₁ := by
    by_contra hnot
    push Not at hnot
    have hzero : f = fun _ => 0 := funext fun j => le_antisymm (hnot j) (hf_nn j)
    rw [hzero, tsum_zero] at hpos
    exact lt_irrefl 0 hpos
  rcases hex_pos with ⟨j₁, hj₁⟩
  set ε : ℝ := f j₁ / 2
  have hε : 0 < ε := by dsimp only [ε]; linarith
  have hcofin : {j : ι | f j < ε} ∈ Filter.cofinite :=
    hsum.tendsto_cofinite_zero (Iio_mem_nhds hε)
  have hfin : {j : ι | ε ≤ f j}.Finite := by
    have hset : {j : ι | ε ≤ f j} = {j : ι | f j < ε}ᶜ := by
      ext j; simp
    rw [hset]
    exact hcofin
  have hj₁_mem : j₁ ∈ hfin.toFinset :=
    hfin.mem_toFinset.mpr (by change ε ≤ f j₁; dsimp only [ε]; linarith)
  obtain ⟨j₀, hj₀_mem, hj₀_max⟩ := Finset.exists_max_image hfin.toFinset f ⟨j₁, hj₁_mem⟩
  refine ⟨j₀, lt_of_lt_of_le hj₁ (hj₀_max j₁ hj₁_mem), fun j => ?_⟩
  by_cases hj : ε ≤ f j
  · exact hj₀_max j (hfin.mem_toFinset.mpr hj)
  · push Not at hj
    exact le_of_lt (lt_trans hj (lt_of_lt_of_le (by dsimp only [ε]; linarith) (hj₀_max j₁ hj₁_mem)))

/-- **Existence of Attained Ground-State Eigenvalue of `spatialPhysicalWilsonTransfer`**:
For every `N : ℕ`, 3D spatial torus `S : Fin 3 → ℕ` (`S j ≥ 1`), and `β ≥ 0`, the physical transfer
operator `spatialPhysicalWilsonTransfer β` on `gaugeFixed (S := S) (N := N)` possesses an
orthonormal eigenbasis `e` with nonnegative eigenvalues `lam` attaining a strictly positive global
maximum `0 < lam j₀` (`∀ j, lam j ≤ lam j₀`). -/
theorem exists_max_eigenvalue_spatialPhysicalWilsonTransfer
    (N : ℕ) (S : Fin 3 → ℕ) [∀ j, NeZero (S j)] {β : ℝ} (hβ : 0 ≤ β) :
    ∃ (ι : Type)
      (e : HilbertBasis ι ℂ
        (_root_.TruthMines.Core.MeasureTheory.GaugeTheory.WilsonTransfer.gaugeFixed
          (S := S) (N := N)))
      (lam : ι → ℝ) (j₀ : ι),
      (∀ j, 0 ≤ lam j) ∧
      0 < lam j₀ ∧
      (∀ j, lam j ≤ lam j₀) ∧
      (∀ j,
        _root_.TruthMines.Core.MeasureTheory.GaugeTheory.WilsonTransfer.spatialPhysicalWilsonTransfer
          (S := S) (N := N) β (e j) = (lam j : ℂ) • e j) ∧
      (∀ (T : ℕ) [NeZero T],
        HasSum (fun j => (lam j) ^ T) (partitionFunction N (timeSpaceDim T S) β)) := by
  obtain ⟨ι, e, lam, hlam_nn, heig, hsum_core⟩ :=
    _root_.TruthMines.Core.MeasureTheory.GaugeTheory.exists_hilbertBasis_eigenvalues_spatialPhysicalWilsonTransfer
      N S hβ
  have hsum : ∀ (T : ℕ) [NeZero T],
      HasSum (fun j => (lam j) ^ T) (partitionFunction N (timeSpaceDim T S) β) := by
    intro T _
    rw [partitionFunction_eq_core]
    exact hsum_core T
  have h1 : HasSum lam (partitionFunction N (timeSpaceDim 1 S) β) := by
    simpa only [pow_one] using hsum 1
  have hZ1_pos : 0 < ∑' j, lam j := by
    rw [h1.tsum_eq]
    exact partitionFunction_pos N (timeSpaceDim 1 S) β
  obtain ⟨j₀, hj₀_pos, hj₀_max⟩ := exists_max_of_summable_of_tsum_pos hlam_nn h1.summable hZ1_pos
  exact ⟨ι, e, lam, j₀, hlam_nn, hj₀_pos, hj₀_max, heig, hsum⟩

/-- **Multiplicity-Cancelling Two-Doubling Physical Transfer-Gap Ceiling**:
Whenever `temporalDoublingDefect N S T β ≤ C_hi` and `0 < c_lo ≤ temporalDoublingDefect N S (2 * T) β`
(`β ≥ 0`), there exist two distinct orthonormal eigenvectors `e j₀` (global ground state) and
`e j₁` (`j₁ ≠ j₀`, global first excited state) of `spatialPhysicalWilsonTransfer β` on
`gaugeFixed (S := S) (N := N)` such that:
- `0 < lam j₁ ≤ lam j₀`, `∀ j ≠ j₀, lam j ≤ lam j₁`,
- `(exp c_lo - 1) / (exp (2 * C_hi) - 1) ≤ (lam j₁ / lam j₀) ^ T`, and
- `0 ≤ -log (lam j₁ / lam j₀) ≤ log ((exp (2 * C_hi) - 1) / (exp c_lo - 1)) / T`. -/
theorem exists_firstExcited_eigenvalue_ratio_ge_of_twoDoublings
    (N : ℕ) (S : Fin 3 → ℕ) [∀ j, NeZero (S j)]
    (T : ℕ) [NeZero T] {β c_lo C_hi : ℝ}
    (hβ : 0 ≤ β) (hc_pos : 0 < c_lo)
    (hhi : temporalDoublingDefect N S T β ≤ C_hi)
    (hlo : c_lo ≤ temporalDoublingDefect N S (2 * T) β) :
    ∃ (ι : Type)
      (e : HilbertBasis ι ℂ
        (_root_.TruthMines.Core.MeasureTheory.GaugeTheory.WilsonTransfer.gaugeFixed
          (S := S) (N := N)))
      (lam : ι → ℝ) (j₀ j₁ : ι),
      j₁ ≠ j₀ ∧
      ⟪e j₀, e j₁⟫_ℂ = 0 ∧
      0 < lam j₁ ∧
      lam j₁ ≤ lam j₀ ∧
      (∀ j, lam j ≤ lam j₀) ∧
      (∀ j, j ≠ j₀ → lam j ≤ lam j₁) ∧
      (∀ j,
        _root_.TruthMines.Core.MeasureTheory.GaugeTheory.WilsonTransfer.spatialPhysicalWilsonTransfer
          (S := S) (N := N) β (e j) = (lam j : ℂ) • e j) ∧
      (Real.exp c_lo - 1) / (Real.exp (2 * C_hi) - 1) ≤ (lam j₁ / lam j₀) ^ T ∧
      0 ≤ -Real.log (lam j₁ / lam j₀) ∧
      -Real.log (lam j₁ / lam j₀) ≤
        Real.log ((Real.exp (2 * C_hi) - 1) / (Real.exp c_lo - 1)) / (T : ℝ) := by
  classical
  obtain ⟨ι, e, lam, j₀, hlam_nn, hj₀_pos, hj₀_max, heig, hsum⟩ :=
    exists_max_eigenvalue_spatialPhysicalWilsonTransfer N S hβ
  have hChi_nn : 0 ≤ C_hi := le_trans (temporalDoublingDefect_nonneg N S T hβ) hhi
  set r_exc : ι → ℝ := fun j => if j = j₀ then 0 else lam j / lam j₀
  have hr_nn : ∀ j, 0 ≤ r_exc j := fun j => by
    dsimp only [r_exc]
    split_ifs
    · exact le_rfl
    · exact div_nonneg (hlam_nn j) (le_of_lt hj₀_pos)
  have hr_le1 : ∀ j, r_exc j ≤ 1 := fun j => by
    dsimp only [r_exc]
    split_ifs
    · norm_num
    · exact (div_le_one hj₀_pos).mpr (hj₀_max j)
  have hr_sum_pow : ∀ (m : ℕ) [NeZero m],
      Summable (fun j => (r_exc j) ^ m) ∧
        partitionFunction N (timeSpaceDim m S) β =
          (lam j₀) ^ m * (1 + ∑' j, (r_exc j) ^ m) := by
    intro m hm_nz
    have hm_ne : m ≠ 0 := NeZero.ne m
    have hpow_sum : Summable (fun j => (lam j) ^ m) := (hsum m).summable
    have hterm_eq : (fun j : ι => if j = j₀ then (0 : ℝ) else (lam j) ^ m) =
        fun j => (lam j₀) ^ m * (r_exc j) ^ m := by
      funext j
      dsimp only [r_exc]
      by_cases hj : j = j₀
      · simp [hj, zero_pow hm_ne]
      · simp only [hj, ↓reduceIte, div_pow]
        field_simp [ne_of_gt (pow_pos hj₀_pos m)]
    have hite_sum : Summable (fun j : ι => if j = j₀ then (0 : ℝ) else (lam j) ^ m) :=
      Summable.of_nonneg_of_le
        (fun j => by split_ifs <;> positivity [hlam_nn j])
        (fun j => by split_ifs <;> [exact pow_nonneg (hlam_nn j) m; exact le_rfl])
        hpow_sum
    have hr_m_sum : Summable (fun j => (r_exc j) ^ m) := by
      have hmul := hite_sum.mul_left (((lam j₀) ^ m)⁻¹)
      refine hmul.congr fun j => ?_
      rw [congrFun hterm_eq j]
      field_simp [ne_of_gt (pow_pos hj₀_pos m)]
    refine ⟨hr_m_sum, ?_⟩
    rw [← (hsum m).tsum_eq, hpow_sum.tsum_eq_add_tsum_ite j₀, hterm_eq, tsum_mul_left]
    ring
  set S_exc : ℕ → ℝ := fun m => ∑' j, (r_exc j) ^ m
  have hS_nn : ∀ (m : ℕ) [NeZero m], 0 ≤ S_exc m := fun m _ =>
    tsum_nonneg fun j => pow_nonneg (hr_nn j) m
  have hdefect_eq : ∀ (m : ℕ) [NeZero m],
      temporalDoublingDefect N S m β =
        Real.log (1 + S_exc m) - (1 / 2 : ℝ) * Real.log (1 + S_exc (2 * m)) := by
    intro m _
    have h1 := (hr_sum_pow m).2
    have h2 := (hr_sum_pow (2 * m)).2
    have h1p : 0 < 1 + S_exc m := by linarith [hS_nn m]
    have h2p : 0 < 1 + S_exc (2 * m) := by linarith [hS_nn (2 * m)]
    unfold temporalDoublingDefect
    rw [h1, h2,
      Real.log_mul (ne_of_gt (pow_pos hj₀_pos m)) (ne_of_gt h1p),
      Real.log_mul (ne_of_gt (pow_pos hj₀_pos (2 * m))) (ne_of_gt h2p),
      Real.log_pow, Real.log_pow]
    push_cast
    ring
  have hS_anti : ∀ (m : ℕ) [NeZero m], S_exc (2 * m) ≤ S_exc m := by
    intro m _
    refine (hr_sum_pow (2 * m)).1.tsum_le_tsum (fun j => ?_) (hr_sum_pow m).1
    have hle_m : 1 * m ≤ 2 * m := by omega
    exact pow_le_pow_of_le_one (hr_nn j) (hr_le1 j) (by simpa using hle_m)
  -- Upper bound on S_exc(T) from temporalDoublingDefect N S T β ≤ C_hi
  have hST_le : S_exc T ≤ Real.exp (2 * C_hi) - 1 := by
    have hdT := hdefect_eq T
    have h1p : 0 < 1 + S_exc T := by linarith [hS_nn T]
    have h2p : 0 < 1 + S_exc (2 * T) := by linarith [hS_nn (2 * T)]
    have hlog_mono : Real.log (1 + S_exc (2 * T)) ≤ Real.log (1 + S_exc T) :=
      Real.log_le_log h2p (by linarith [hS_anti T])
    have hhalf_log : Real.log (1 + S_exc T) ≤ 2 * C_hi := by linarith
    have hexp := Real.exp_le_exp.mpr hhalf_log
    rw [Real.exp_log h1p] at hexp
    linarith
  -- Lower bound on S_exc(2 * T) from c_lo ≤ temporalDoublingDefect N S (2 * T) β
  have hS2T_ge : Real.exp c_lo - 1 ≤ S_exc (2 * T) := by
    have hd2T := hdefect_eq (2 * T)
    have h2p : 0 < 1 + S_exc (2 * T) := by linarith [hS_nn (2 * T)]
    have h4_nn : 0 ≤ Real.log (1 + S_exc (2 * (2 * T))) :=
      Real.log_nonneg (by linarith [hS_nn (2 * (2 * T))])
    have hlog_ge : c_lo ≤ Real.log (1 + S_exc (2 * T)) := by linarith
    have hexp := Real.exp_le_exp.mpr hlog_ge
    rw [Real.exp_log h2p] at hexp
    linarith
  have hexp_clo_gt : 0 < Real.exp c_lo - 1 := by
    have := Real.exp_lt_exp.mpr hc_pos
    rw [Real.exp_zero] at this
    linarith
  have hS1_pos : 0 < ∑' j, r_exc j := by
    have h2T_pos : 0 < S_exc (2 * T) := lt_of_lt_of_le hexp_clo_gt hS2T_ge
    have hle1 : S_exc (2 * T) ≤ ∑' j, r_exc j := by
      refine (hr_sum_pow (2 * T)).1.tsum_le_tsum (fun j => ?_) (by
        simpa only [pow_one] using (hr_sum_pow 1).1)
      simpa only [pow_one] using pow_le_pow_of_le_one (hr_nn j) (hr_le1 j)
        (by have := NeZero.pos T; omega : 1 ≤ 2 * T)
    exact lt_of_lt_of_le h2T_pos hle1
  have hr1_sum : Summable r_exc := by simpa only [pow_one] using (hr_sum_pow 1).1
  obtain ⟨j₁, hj₁_r_pos, hj₁_r_max⟩ := exists_max_of_summable_of_tsum_pos hr_nn hr1_sum hS1_pos
  have hj₁_ne : j₁ ≠ j₀ := by
    intro heq
    dsimp only [r_exc] at hj₁_r_pos
    simp [heq] at hj₁_r_pos
  have hr_j1_eq : r_exc j₁ = lam j₁ / lam j₀ := by
    dsimp only [r_exc]; simp [hj₁_ne]
  have hlam_j1_pos : 0 < lam j₁ := by
    rw [hr_j1_eq] at hj₁_r_pos
    exact (div_pos_iff_of_pos_right hj₀_pos).mp hj₁_r_pos
  have hlam_j1_max : ∀ j, j ≠ j₀ → lam j ≤ lam j₁ := by
    intro j hj
    have hrm := hj₁_r_max j
    dsimp only [r_exc] at hrm
    simp only [hj, hj₁_ne, ↓reduceIte] at hrm
    exact (div_le_div_iff_of_pos_right hj₀_pos).mp hrm
  -- Key multiplicity-cancelling inequality: S_exc(2 * T) ≤ (r_exc j₁)^T * S_exc(T)
  have hS2T_le_mul : S_exc (2 * T) ≤ (r_exc j₁) ^ T * S_exc T := by
    rw [← tsum_mul_left]
    refine (hr_sum_pow (2 * T)).1.tsum_le_tsum (fun j => ?_)
      ((hr_sum_pow T).1.mul_left ((r_exc j₁) ^ T))
    have hsplit : (r_exc j) ^ (2 * T) = (r_exc j) ^ T * (r_exc j) ^ T := by
      rw [← pow_add, two_mul]
    rw [hsplit]
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (hr_nn j) (hj₁_r_max j) T)
      (pow_nonneg (hr_nn j) T)
  have hST_pos : 0 < S_exc T := lt_of_lt_of_le (lt_of_lt_of_le hexp_clo_gt hS2T_ge) (hS_anti T)
  have hChi_denom_pos : 0 < Real.exp (2 * C_hi) - 1 := lt_of_lt_of_le hST_pos hST_le
  have hpow_ge : (Real.exp c_lo - 1) / (Real.exp (2 * C_hi) - 1) ≤ (lam j₁ / lam j₀) ^ T := by
    rw [← hr_j1_eq, div_le_iff₀ hChi_denom_pos]
    calc Real.exp c_lo - 1
        ≤ S_exc (2 * T) := hS2T_ge
      _ ≤ (r_exc j₁) ^ T * S_exc T := hS2T_le_mul
      _ ≤ (r_exc j₁) ^ T * (Real.exp (2 * C_hi) - 1) :=
          mul_le_mul_of_nonneg_left hST_le (pow_nonneg (le_of_lt hj₁_r_pos) T)
  have hratio_pos : 0 < lam j₁ / lam j₀ := div_pos hlam_j1_pos hj₀_pos
  have hratio_le1 : lam j₁ / lam j₀ ≤ 1 := (div_le_one hj₀_pos).mpr (hj₀_max j₁)
  have hgap_nn : 0 ≤ -Real.log (lam j₁ / lam j₀) := by
    have := Real.log_nonpos (le_of_lt hratio_pos) hratio_le1
    linarith
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr (NeZero.pos T)
  have hgap_le : -Real.log (lam j₁ / lam j₀) ≤
      Real.log ((Real.exp (2 * C_hi) - 1) / (Real.exp c_lo - 1)) / (T : ℝ) := by
    have hq_pos : 0 < (Real.exp c_lo - 1) / (Real.exp (2 * C_hi) - 1) :=
      div_pos hexp_clo_gt hChi_denom_pos
    have hlog := Real.log_le_log hq_pos hpow_ge
    rw [Real.log_pow, Real.log_div (ne_of_gt hexp_clo_gt) (ne_of_gt hChi_denom_pos)] at hlog
    have hinv_log :
        Real.log ((Real.exp (2 * C_hi) - 1) / (Real.exp c_lo - 1)) =
          -(Real.log (Real.exp c_lo - 1) - Real.log (Real.exp (2 * C_hi) - 1)) := by
      rw [Real.log_div (ne_of_gt hChi_denom_pos) (ne_of_gt hexp_clo_gt)]
      ring
    rw [le_div_iff₀ hT_pos, hinv_log]
    linarith
  have horth : ⟪e j₀, e j₁⟫_ℂ = 0 := e.orthonormal.2 (Ne.symm hj₁_ne)
  exact ⟨ι, e, lam, j₀, j₁, hj₁_ne, horth, hlam_j1_pos, hj₀_max j₁, hj₀_max, hlam_j1_max,
    heig, hpow_ge, hgap_nn, hgap_le⟩

/-- **Calibrated Two-Loop `SU(2)` Physical Transfer-Gap Upper Bound via Two Temporal Doublings**:
At `T = 2 * (2 ^ calibratedOctaveCount 2 Λ_L D_phys b₀ β * b₀)` on any 3D spatial torus `S`,
the multiplicity-cancelling two-doubling window `temporalDoublingDefect 2 S T β ≤ C_hi` and
`0 < c_lo ≤ temporalDoublingDefect 2 S (2 * T) β` yields orthonormal ground and first-excited
eigenvectors `e j₀, e j₁` (`j₁ ≠ j₀`) of `spatialPhysicalWilsonTransfer β` whose spectral gap
satisfies `-log (lam j₁ / lam j₀) ≤ (log ((exp (2 C_hi) - 1) / (exp c_lo - 1)) / D_phys) * a_2loop`. -/
theorem su2_physicalTransferGap_le_twoLoopLatticeSpacing_of_twoDoublings
    {Λ_L D_phys β c_lo C_hi : ℝ} (b₀ : ℕ) [NeZero b₀]
    (S : Fin 3 → ℕ) [∀ j, NeZero (S j)]
    (hΛ : 0 < Λ_L) (hD_phys : 0 < D_phys) (hβ : 0 < β)
    (hle : (b₀ : ℝ) * twoLoopLatticeSpacing 2 Λ_L β ≤ D_phys)
    (hc_pos : 0 < c_lo)
    (hhi : temporalDoublingDefect 2 S
      (2 * (2 ^ calibratedOctaveCount 2 Λ_L D_phys b₀ β * b₀)) β ≤ C_hi)
    (hlo : c_lo ≤ temporalDoublingDefect 2 S
      (2 * (2 * (2 ^ calibratedOctaveCount 2 Λ_L D_phys b₀ β * b₀))) β) :
    ∃ (ι : Type)
      (e : HilbertBasis ι ℂ
        (_root_.TruthMines.Core.MeasureTheory.GaugeTheory.WilsonTransfer.gaugeFixed
          (S := S) (N := 2)))
      (lam : ι → ℝ) (j₀ j₁ : ι),
      j₁ ≠ j₀ ∧
      ⟪e j₀, e j₁⟫_ℂ = 0 ∧
      0 < lam j₁ ∧
      lam j₁ ≤ lam j₀ ∧
      (∀ j, lam j ≤ lam j₀) ∧
      (∀ j, j ≠ j₀ → lam j ≤ lam j₁) ∧
      (∀ j,
        _root_.TruthMines.Core.MeasureTheory.GaugeTheory.WilsonTransfer.spatialPhysicalWilsonTransfer
          (S := S) (N := 2) β (e j) = (lam j : ℂ) • e j) ∧
      0 ≤ -Real.log (lam j₁ / lam j₀) ∧
      -Real.log (lam j₁ / lam j₀) ≤
        (Real.log ((Real.exp (2 * C_hi) - 1) / (Real.exp c_lo - 1)) / D_phys) *
          twoLoopLatticeSpacing 2 Λ_L β := by
  set K := calibratedOctaveCount 2 Λ_L D_phys b₀ β
  set R_k : ℕ := 2 ^ K * b₀
  set T : ℕ := 2 * R_k
  obtain ⟨ι, e, lam, j₀, j₁, hj_ne, horth, h1_pos, h1_le0, h0_max, h1_max, heig,
      hpow_ge, hgap_nn, hgap_T⟩ :=
    exists_firstExcited_eigenvalue_ratio_ge_of_twoDoublings 2 S T (le_of_lt hβ) hc_pos hhi hlo
  have ha_pos : 0 < twoLoopLatticeSpacing 2 Λ_L β :=
    twoLoopLatticeSpacing_pos (by decide : 1 ≤ 2) hΛ hβ
  have hR := twoLoopCalibratedRadius_twoSided b₀ hΛ hD_phys hβ hle
  have hT_lb : D_phys / twoLoopLatticeSpacing 2 Λ_L β ≤ (T : ℝ) := by
    have hT_cast : (T : ℝ) = 2 * (R_k : ℝ) := by dsimp only [T]; push_cast; ring
    rw [hT_cast]
    have := hR.1
    have h2 : 2 * ((D_phys / 2) / twoLoopLatticeSpacing 2 Λ_L β) =
        D_phys / twoLoopLatticeSpacing 2 Λ_L β := by ring
    linarith
  have hT_pos : 0 < (T : ℝ) := lt_of_lt_of_le (div_pos hD_phys ha_pos) hT_lb
  set L_const : ℝ := Real.log ((Real.exp (2 * C_hi) - 1) / (Real.exp c_lo - 1))
  have hL_nn : 0 ≤ L_const := by
    have hdiv_nn := le_trans hgap_nn hgap_T
    exact (div_nonneg_iff.mp hdiv_nn).resolve_right (fun ⟨_, hbad⟩ => not_lt_of_ge hbad hT_pos) |>.1
  have hinv_le : (T : ℝ)⁻¹ ≤ twoLoopLatticeSpacing 2 Λ_L β / D_phys := by
    rw [inv_eq_one_div, div_le_div_iff₀ hT_pos hD_phys]
    have hmul : D_phys ≤ (T : ℝ) * twoLoopLatticeSpacing 2 Λ_L β :=
      (div_le_iff₀ ha_pos).mp hT_lb
    linarith
  have hfinal : -Real.log (lam j₁ / lam j₀) ≤
      (L_const / D_phys) * twoLoopLatticeSpacing 2 Λ_L β := by
    calc -Real.log (lam j₁ / lam j₀)
        ≤ L_const / (T : ℝ) := hgap_T
      _ = L_const * (T : ℝ)⁻¹ := div_eq_mul_inv _ _
      _ ≤ L_const * (twoLoopLatticeSpacing 2 Λ_L β / D_phys) :=
          mul_le_mul_of_nonneg_left hinv_le hL_nn
      _ = (L_const / D_phys) * twoLoopLatticeSpacing 2 Λ_L β := by ring
  exact ⟨ι, e, lam, j₀, j₁, hj_ne, horth, h1_pos, h1_le0, h0_max, h1_max, heig,
    hgap_nn, hfinal⟩


/-! ## Section 2: Exact `K`-Octave Hyperplane-Skeleton (`straightBlockConfig` / `iterFourAxisOctaveWeight 1`) Correlator Identity -/

/-- Exact alignment between `TruthMines.YangMills4DMassGap.wilsonExpectation` and
`TruthMines.Core.MeasureTheory.GaugeTheory.wilsonExpectation`. -/
theorem wilsonExpectation_eq_core (N : ℕ) (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)]
    (β : ℝ) (F : GaugeConfig N L → ℝ) :
    wilsonExpectation N L β F =
      _root_.TruthMines.Core.MeasureTheory.GaugeTheory.wilsonExpectation N L β F := by
  unfold wilsonExpectation _root_.TruthMines.Core.MeasureTheory.GaugeTheory.wilsonExpectation
  rw [configHaar_eq_core N L, partitionFunction_eq_core N L β]
  rfl

private theorem shiftSite_eq_core {L : Fin 4 → ℕ} (x : Site4D L) (μ : Fin 4) :
    shiftSite x μ = _root_.TruthMines.Core.MeasureTheory.GaugeTheory.shiftSite x μ :=
  rfl

private theorem gaugeTransform_eq_core {N : ℕ} {L : Fin 4 → ℕ}
    (g : Site4D L → SUN N) (U : GaugeConfig N L) :
    gaugeTransform g U = _root_.TruthMines.Core.MeasureTheory.GaugeTheory.gaugeTransform g U :=
  rfl

private theorem timeShiftSite_straightBlockBase {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (b : ℕ) [NeZero b] (τ : ZMod (L 0)) (x : Site4D L) :
    timeShiftSite ((b : ZMod (_root_.TruthMines.Core.MeasureTheory.GaugeTheory.straightBlockFineDim b L 0)) *
        ((τ.val : ℕ) : ZMod (_root_.TruthMines.Core.MeasureTheory.GaugeTheory.straightBlockFineDim b L 0)))
      (_root_.TruthMines.Core.MeasureTheory.GaugeTheory.straightBlockBase b x) =
    _root_.TruthMines.Core.MeasureTheory.GaugeTheory.straightBlockBase b (timeShiftSite τ x) := by
  funext μ
  by_cases hμ : μ = 0
  · subst hμ
    simp only [timeShiftSite, Function.update_self,
      _root_.TruthMines.Core.MeasureTheory.GaugeTheory.straightBlockBase_coordinate]
    rw [map_add]
    congr 1
    have hτ : τ = ((τ.val : ℕ) : ZMod (L 0)) := (ZMod.natCast_zmod_val τ).symm
    conv_rhs => rw [hτ]
    rw [_root_.TruthMines.Core.MeasureTheory.GaugeTheory.alignedWilsonCoordinate_natCast]
    push_cast
    ring
  · simp [timeShiftSite, hμ, _root_.TruthMines.Core.MeasureTheory.GaugeTheory.straightBlockBase]

private theorem timeShiftSite_shiftSite_comm {L : Fin 4 → ℕ}
    (τ : ZMod (L 0)) (z : Site4D L) (μ : Fin 4) :
    timeShiftSite τ (_root_.TruthMines.Core.MeasureTheory.GaugeTheory.shiftSite z μ) =
      _root_.TruthMines.Core.MeasureTheory.GaugeTheory.shiftSite (timeShiftSite τ z) μ := by
  funext ν
  by_cases hν0 : ν = 0
  · subst hν0
    by_cases hμ0 : μ = 0
    · subst hμ0
      simp only [timeShiftSite, _root_.TruthMines.Core.MeasureTheory.GaugeTheory.shiftSite,
        Function.update_self]
      ring
    · simp [timeShiftSite, _root_.TruthMines.Core.MeasureTheory.GaugeTheory.shiftSite,
        Function.update_of_ne (Ne.symm hμ0)]
  · by_cases hνμ : ν = μ
    · subst hνμ
      simp [timeShiftSite, _root_.TruthMines.Core.MeasureTheory.GaugeTheory.shiftSite, hν0]
    · simp [timeShiftSite, _root_.TruthMines.Core.MeasureTheory.GaugeTheory.shiftSite, hν0, hνμ]

private theorem straightHolonomy_timeShiftConfig {N : ℕ} {L : Fin 4 → ℕ}
    (τ : ZMod (L 0)) (U : GaugeConfig N L) (μ : Fin 4) (n : ℕ) :
    ∀ z : Site4D L,
      _root_.TruthMines.Core.MeasureTheory.GaugeTheory.straightHolonomy
        (timeShiftConfig τ U) μ n z =
      _root_.TruthMines.Core.MeasureTheory.GaugeTheory.straightHolonomy
        U μ n (timeShiftSite τ z) := by
  induction n with
  | zero => intro _; rfl
  | succ k ih =>
      intro z
      simp only [_root_.TruthMines.Core.MeasureTheory.GaugeTheory.straightHolonomy,
        timeShiftConfig_apply, ih, timeShiftSite_shiftSite_comm]

/-- **Exact Coarse-to-Fine Time-Shift Intertwining of `straightBlockConfig`**:
Shifting the fine torus `straightBlockFineDim b L` in time by `b * τ` shifts the coarse straight-block
configuration `straightBlockConfig b 0 U` by `τ`. -/
theorem straightBlockConfig_timeShiftConfig {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (b : ℕ) [NeZero b] (τ : ℕ)
    (U : GaugeConfig N (_root_.TruthMines.Core.MeasureTheory.GaugeTheory.straightBlockFineDim b L)) :
    _root_.TruthMines.Core.MeasureTheory.GaugeTheory.straightBlockConfig b 0
      (timeShiftConfig ((b * τ : ℕ) :
        ZMod (_root_.TruthMines.Core.MeasureTheory.GaugeTheory.straightBlockFineDim b L 0)) U) =
    timeShiftConfig ((τ : ℕ) : ZMod (L 0))
      (_root_.TruthMines.Core.MeasureTheory.GaugeTheory.straightBlockConfig b 0 U) := by
  funext ⟨x, μ⟩
  simp only [_root_.TruthMines.Core.MeasureTheory.GaugeTheory.straightBlockConfig,
    add_zero, timeShiftConfig_apply, straightHolonomy_timeShiftConfig]
  congr 1
  have hmod : ((b * τ : ℕ) :
      ZMod (_root_.TruthMines.Core.MeasureTheory.GaugeTheory.straightBlockFineDim b L 0)) =
    (b : ZMod (_root_.TruthMines.Core.MeasureTheory.GaugeTheory.straightBlockFineDim b L 0)) *
      ((((τ : ℕ) : ZMod (L 0)).val : ℕ) :
        ZMod (_root_.TruthMines.Core.MeasureTheory.GaugeTheory.straightBlockFineDim b L 0)) := by
    have hval : (((τ : ℕ) : ZMod (L 0)).val : ℕ) = τ % L 0 := ZMod.val_natCast _ _
    rw [hval]
    have hdiv : τ = L 0 * (τ / L 0) + τ % L 0 := (Nat.div_add_mod τ (L 0)).symm
    conv_lhs => rw [hdiv]
    have hzero : ((b * (L 0 * (τ / L 0)) : ℕ) :
        ZMod (_root_.TruthMines.Core.MeasureTheory.GaugeTheory.straightBlockFineDim b L 0)) = 0 := by
      have hm : b * (L 0 * (τ / L 0)) =
          _root_.TruthMines.Core.MeasureTheory.GaugeTheory.straightBlockFineDim b L 0 * (τ / L 0) := by
        dsimp only [_root_.TruthMines.Core.MeasureTheory.GaugeTheory.straightBlockFineDim]; ring
      rw [hm, Nat.cast_mul, ZMod.natCast_self, zero_mul]
    rw [Nat.mul_add, Nat.cast_add, hzero, zero_add, Nat.cast_mul]
  rw [hmod]
  exact timeShiftSite_straightBlockBase b ((τ : ℕ) : ZMod (L 0)) x

private theorem straightHolonomy_congr_zeroSlice {N : ℕ} {L : Fin 4 → ℕ}
    {U V : GaugeConfig N L}
    (h : ∀ e : Link4D L, e.2 ≠ 0 → e.1 0 = 0 → U e = V e)
    {μ : Fin 4} (hμ : μ ≠ 0) (n : ℕ) :
    ∀ z : Site4D L, z 0 = 0 →
      _root_.TruthMines.Core.MeasureTheory.GaugeTheory.straightHolonomy U μ n z =
      _root_.TruthMines.Core.MeasureTheory.GaugeTheory.straightHolonomy V μ n z := by
  induction n with
  | zero => intro _ _; rfl
  | succ k ih =>
      intro z hz0
      simp only [_root_.TruthMines.Core.MeasureTheory.GaugeTheory.straightHolonomy]
      have hlink : U (z, μ) = V (z, μ) := h (z, μ) hμ hz0
      have hnext0 : (_root_.TruthMines.Core.MeasureTheory.GaugeTheory.shiftSite z μ) 0 = 0 := by
        simp [_root_.TruthMines.Core.MeasureTheory.GaugeTheory.shiftSite,
          Function.update_of_ne (Ne.symm hμ), hz0]
      rw [hlink, ih _ hnext0]

/-- **Strict Zero-Slice Spatial Support Preservation under `straightBlockConfig`**:
Pulling back any coarse zero-slice spatial observable `O_c` along `straightBlockConfig b 0` yields a
strictly zero-slice spatial observable on `straightBlockFineDim b L`. -/
theorem isZeroSliceSpatialObservable_comp_straightBlockConfig
    {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] (b : ℕ) [NeZero b]
    {O_c : GaugeConfig N L → ℝ} (hO : IsZeroSliceSpatialObservable O_c) :
    IsZeroSliceSpatialObservable
      (fun U : GaugeConfig N (_root_.TruthMines.Core.MeasureTheory.GaugeTheory.straightBlockFineDim b L) =>
        O_c (_root_.TruthMines.Core.MeasureTheory.GaugeTheory.straightBlockConfig b 0 U)) := by
  intro U V hUV
  apply hO
  intro ⟨y, μ⟩ hμ0 hy0
  dsimp only at hμ0 hy0
  simp only [_root_.TruthMines.Core.MeasureTheory.GaugeTheory.straightBlockConfig, add_zero]
  refine straightHolonomy_congr_zeroSlice hUV hμ0 b _ ?_
  simp [_root_.TruthMines.Core.MeasureTheory.GaugeTheory.straightBlockBase, hy0]

/-- Iterated `K`-octave dyadic straight-block projection `GaugeConfig N (powTwoTorusDim K L) → GaugeConfig N L`. -/
def iterStraightBlockOctave {N : ℕ} :
    (K : ℕ) → (L : Fin 4 → ℕ) →
      GaugeConfig N (powTwoTorusDim K L) → GaugeConfig N L
  | 0, _, U => U
  | K + 1, L, U =>
      iterStraightBlockOctave K L
        (_root_.TruthMines.Core.MeasureTheory.GaugeTheory.straightBlockConfig
          (L := powTwoTorusDim K L) 2 0 U)

theorem continuous_iterStraightBlockOctave {N : ℕ} (K : ℕ) (L : Fin 4 → ℕ) :
    Continuous (iterStraightBlockOctave (N := N) K L) := by
  induction K with
  | zero => exact continuous_id
  | succ k ih =>
      exact ih.comp
        (_root_.TruthMines.Core.MeasureTheory.GaugeTheory.continuous_straightBlockConfig
          (L := powTwoTorusDim k L) 2 0)

theorem iterStraightBlockOctave_gaugeTransform {N : ℕ} (K : ℕ)
    (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)] :
    ∀ (g : Site4D (powTwoTorusDim K L) → SUN N) (U : GaugeConfig N (powTwoTorusDim K L)),
      ∃ gc : Site4D L → SUN N,
        iterStraightBlockOctave K L (gaugeTransform g U) =
          gaugeTransform gc (iterStraightBlockOctave K L U) := by
  induction K with
  | zero =>
      intro g U
      exact ⟨g, rfl⟩
  | succ k ih =>
      intro g U
      let g' : Site4D (_root_.TruthMines.Core.MeasureTheory.GaugeTheory.straightBlockFineDim 2
          (powTwoTorusDim k L)) → SUN N := g
      let U' : GaugeConfig N (_root_.TruthMines.Core.MeasureTheory.GaugeTheory.straightBlockFineDim 2
          (powTwoTorusDim k L)) := U
      have hstep :=
        _root_.TruthMines.Core.MeasureTheory.GaugeTheory.straightBlockConfig_gaugeTransform
          (L := powTwoTorusDim k L) 2 0 U' g'
      change ∃ gc, iterStraightBlockOctave k L
        (_root_.TruthMines.Core.MeasureTheory.GaugeTheory.straightBlockConfig
          (L := powTwoTorusDim k L) 2 0
          (_root_.TruthMines.Core.MeasureTheory.GaugeTheory.gaugeTransform g' U')) =
        gaugeTransform gc (iterStraightBlockOctave k L
          (_root_.TruthMines.Core.MeasureTheory.GaugeTheory.straightBlockConfig
            (L := powTwoTorusDim k L) 2 0 U'))
      rw [hstep, ← gaugeTransform_eq_core]
      exact ih _ _

theorem isZeroSliceSpatialObservable_comp_iterStraightBlockOctave
    {N : ℕ} (K : ℕ) (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)]
    {O_c : GaugeConfig N L → ℝ} (hO : IsZeroSliceSpatialObservable O_c) :
    IsZeroSliceSpatialObservable
      (fun U : GaugeConfig N (powTwoTorusDim K L) =>
        O_c (iterStraightBlockOctave K L U)) := by
  induction K with
  | zero => exact hO
  | succ k ih =>
      exact isZeroSliceSpatialObservable_comp_straightBlockConfig
        (L := powTwoTorusDim k L) 2 ih

theorem iterStraightBlockOctave_timeShiftConfig {N : ℕ} (K : ℕ)
    (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)] (τ : ℕ) :
    ∀ U : GaugeConfig N (powTwoTorusDim K L),
      iterStraightBlockOctave K L
        (timeShiftConfig ((2 ^ K * τ : ℕ) : ZMod (powTwoTorusDim K L 0)) U) =
      timeShiftConfig ((τ : ℕ) : ZMod (L 0)) (iterStraightBlockOctave K L U) := by
  induction K with
  | zero =>
      intro U
      change (timeShiftConfig (((1 * τ : ℕ) : ZMod (L 0))) U) =
        (timeShiftConfig ((τ : ℕ) : ZMod (L 0)) U)
      rw [Nat.one_mul]
  | succ k ih =>
      intro U
      let U' : GaugeConfig N (_root_.TruthMines.Core.MeasureTheory.GaugeTheory.straightBlockFineDim 2
          (powTwoTorusDim k L)) := U
      have hmul : 2 ^ (k + 1) * τ = 2 * (2 ^ k * τ) := by ring
      have hstep := straightBlockConfig_timeShiftConfig
        (L := powTwoTorusDim k L) 2 (2 ^ k * τ) U'
      change iterStraightBlockOctave k L
        (_root_.TruthMines.Core.MeasureTheory.GaugeTheory.straightBlockConfig
          (L := powTwoTorusDim k L) 2 0
          (timeShiftConfig ((2 ^ (k + 1) * τ : ℕ) :
            ZMod (_root_.TruthMines.Core.MeasureTheory.GaugeTheory.straightBlockFineDim 2
              (powTwoTorusDim k L) 0)) U')) =
        timeShiftConfig ((τ : ℕ) : ZMod (L 0))
          (iterStraightBlockOctave k L
            (_root_.TruthMines.Core.MeasureTheory.GaugeTheory.straightBlockConfig
              (L := powTwoTorusDim k L) 2 0 U'))
      rw [hmul, hstep, ih]

/-- 1-axis hyperplane-skeleton link extraction corresponding to trivial transverse balancing
`φ = fun _ => 1` in `reconstructPeriodicAxisCfg`. -/
def extractAxisSkeletonCfg {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (μ₀ : Fin 4) (M : ℕ) [NeZero M] (U : GaugeConfig N L) :
    GaugeConfig N (_root_.TruthMines.Core.MeasureTheory.GaugeTheory.halveAxisDim L μ₀ M) :=
  fun e =>
    if e.2 = μ₀ then
      _root_.TruthMines.Core.MeasureTheory.GaugeTheory.coarseLongitudinalLink μ₀ M U e.1
    else
      U (_root_.TruthMines.Core.MeasureTheory.GaugeTheory.liftCoarseEvenSite μ₀ M e.1, e.2)

private theorem continuous_extractAxisSkeletonCfg {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (μ₀ : Fin 4) (M : ℕ) [NeZero M] :
    Continuous (extractAxisSkeletonCfg (N := N) (L := L) μ₀ M) := by
  refine continuous_pi fun e => ?_
  unfold extractAxisSkeletonCfg
  by_cases hμ : e.2 = μ₀
  · simp only [hμ, ↓reduceIte,
      _root_.TruthMines.Core.MeasureTheory.GaugeTheory.coarseLongitudinalLink]
    exact (continuous_apply _).mul (continuous_apply _)
  · simp only [hμ, ↓reduceIte]
    exact continuous_apply _

private theorem val_liftCoarseEven_local {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    {μ₀ : Fin 4} {M : ℕ} [NeZero M] (heven : L μ₀ = 2 * M)
    (y : Site4D (_root_.TruthMines.Core.MeasureTheory.GaugeTheory.halveAxisDim L μ₀ M)) :
    ((_root_.TruthMines.Core.MeasureTheory.GaugeTheory.liftCoarseEvenSite μ₀ M y) μ₀).val =
      2 * (y μ₀).val := by
  have hy_lt : (y μ₀).val < M := by
    simpa [_root_.TruthMines.Core.MeasureTheory.GaugeTheory.halveAxisDim] using ZMod.val_lt (y μ₀)
  simp only [_root_.TruthMines.Core.MeasureTheory.GaugeTheory.liftCoarseEvenSite, ↓reduceIte]
  exact ZMod.val_natCast_of_lt (by omega)

private theorem project_liftCoarseEven_local {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    {μ₀ : Fin 4} {M : ℕ} [NeZero M] (heven : L μ₀ = 2 * M)
    (y : Site4D (_root_.TruthMines.Core.MeasureTheory.GaugeTheory.halveAxisDim L μ₀ M)) :
    _root_.TruthMines.Core.MeasureTheory.GaugeTheory.projectCoarseSite μ₀ M
      (_root_.TruthMines.Core.MeasureTheory.GaugeTheory.liftCoarseEvenSite μ₀ M y) = y := by
  ext ν
  by_cases hν : ν = μ₀
  · subst hν
    simp only [_root_.TruthMines.Core.MeasureTheory.GaugeTheory.projectCoarseSite, ↓reduceIte]
    rw [val_liftCoarseEven_local heven y, show 2 * (y ν).val / 2 = (y ν).val by omega,
      ZMod.natCast_zmod_val]
  · simp only [_root_.TruthMines.Core.MeasureTheory.GaugeTheory.projectCoarseSite,
      _root_.TruthMines.Core.MeasureTheory.GaugeTheory.liftCoarseEvenSite, hν, ↓reduceIte]
    have hy_lt : (y ν).val < L ν := by
      simpa [_root_.TruthMines.Core.MeasureTheory.GaugeTheory.halveAxisDim,
        Function.update_of_ne hν] using ZMod.val_lt (y ν)
    rw [ZMod.val_natCast_of_lt hy_lt, ZMod.natCast_zmod_val]

/-- Exact left-inverse property: on any configuration reconstructed with trivial balancing
`φ = fun _ => 1`, `extractAxisSkeletonCfg μ₀ M` recovers `V` identically for every detail `Ξ`. -/
theorem extractAxisSkeletonCfg_reconstructPeriodicAxisCfg_one
    {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    {μ₀ : Fin 4} {M : ℕ} [NeZero M] (heven : L μ₀ = 2 * M)
    (V : GaugeConfig N (_root_.TruthMines.Core.MeasureTheory.GaugeTheory.halveAxisDim L μ₀ M))
    (Ξ : _root_.TruthMines.Core.MeasureTheory.GaugeTheory.TransverseCoarseLink L μ₀ M → SUN N) :
    extractAxisSkeletonCfg μ₀ M
      (_root_.TruthMines.Core.MeasureTheory.GaugeTheory.reconstructPeriodicAxisCfg
        (fun _ => (1 : SUN N)) μ₀ M V Ξ) = V := by
  funext ⟨y, μ⟩
  unfold extractAxisSkeletonCfg
  by_cases hμ : μ = μ₀
  · subst hμ
    simp only [↓reduceIte]
    exact _root_.TruthMines.Core.MeasureTheory.GaugeTheory.coarseLongitudinalLink_reconstructPeriodicAxisCfg
      heven (fun _ => (1 : SUN N)) V Ξ y
  · simp only [hμ, ↓reduceIte]
    have hnot : (_root_.TruthMines.Core.MeasureTheory.GaugeTheory.liftCoarseEvenSite μ₀ M y, μ) ∉
        _root_.TruthMines.Core.MeasureTheory.GaugeTheory.evenIntraPairForest L μ₀ := by
      simp [_root_.TruthMines.Core.MeasureTheory.GaugeTheory.evenIntraPairForest, hμ]
    unfold _root_.TruthMines.Core.MeasureTheory.GaugeTheory.reconstructPeriodicAxisCfg
    rw [_root_.TruthMines.Core.MeasureTheory.GaugeTheory.forestChordEmbed_notMem _ _ hnot]
    have hev_val :
        ((_root_.TruthMines.Core.MeasureTheory.GaugeTheory.liftCoarseEvenSite μ₀ M y) μ₀).val % 2 = 0 := by
      rw [val_liftCoarseEven_local heven y]; omega
    simp [_root_.TruthMines.Core.MeasureTheory.GaugeTheory.reconstructAxisChordCfg, hμ, hev_val,
      project_liftCoarseEven_local heven y]

private theorem shiftSite_liftCoarseEven_self {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (μ₀ : Fin 4) (M : ℕ) [NeZero M]
    (y : Site4D (_root_.TruthMines.Core.MeasureTheory.GaugeTheory.halveAxisDim L μ₀ M)) :
    shiftSite (_root_.TruthMines.Core.MeasureTheory.GaugeTheory.liftCoarseEvenSite μ₀ M y) μ₀ =
      _root_.TruthMines.Core.MeasureTheory.GaugeTheory.liftCoarseOddSite μ₀ M y := by
  funext ν
  by_cases hν : ν = μ₀
  · subst hν
    simp [_root_.TruthMines.Core.MeasureTheory.GaugeTheory.liftCoarseEvenSite,
      _root_.TruthMines.Core.MeasureTheory.GaugeTheory.liftCoarseOddSite,
      shiftSite, Nat.cast_add]
  · simp [_root_.TruthMines.Core.MeasureTheory.GaugeTheory.liftCoarseEvenSite,
      _root_.TruthMines.Core.MeasureTheory.GaugeTheory.liftCoarseOddSite,
      shiftSite, hν]

private theorem shiftSite_liftCoarseOdd_self {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    {μ₀ : Fin 4} {M : ℕ} [NeZero M] (heven : L μ₀ = 2 * M)
    (y : Site4D (_root_.TruthMines.Core.MeasureTheory.GaugeTheory.halveAxisDim L μ₀ M)) :
    shiftSite (_root_.TruthMines.Core.MeasureTheory.GaugeTheory.liftCoarseOddSite μ₀ M y) μ₀ =
      _root_.TruthMines.Core.MeasureTheory.GaugeTheory.liftCoarseEvenSite μ₀ M (shiftSite y μ₀) := by
  funext ν
  by_cases hν : ν = μ₀
  · subst hν
    simp only [shiftSite, _root_.TruthMines.Core.MeasureTheory.GaugeTheory.liftCoarseOddSite,
      _root_.TruthMines.Core.MeasureTheory.GaugeTheory.liftCoarseEvenSite,
      Function.update_self, ↓reduceIte]
    have hy_lt : (y ν).val < M := by
      simpa [_root_.TruthMines.Core.MeasureTheory.GaugeTheory.halveAxisDim] using ZMod.val_lt (y ν)
    by_cases hw : (y ν).val + 1 < M
    · have hv : (y ν + 1).val = (y ν).val + 1 := by
        have hc : y ν + 1 = (((y ν).val + 1 : ℕ) :
            ZMod (_root_.TruthMines.Core.MeasureTheory.GaugeTheory.halveAxisDim L ν M ν)) := by simp
        rw [hc, ZMod.val_natCast_of_lt (by
          simpa [_root_.TruthMines.Core.MeasureTheory.GaugeTheory.halveAxisDim] using hw)]
      rw [hv]
      push_cast; ring
    · have htop : (y ν).val + 1 = M := by omega
      have hy_zero : y ν + 1 = 0 := by
        have hc : y ν + 1 = (((y ν).val + 1 : ℕ) :
            ZMod (_root_.TruthMines.Core.MeasureTheory.GaugeTheory.halveAxisDim L ν M ν)) := by simp
        have hself : (M : ZMod (_root_.TruthMines.Core.MeasureTheory.GaugeTheory.halveAxisDim L ν M ν)) = 0 := by
          have h1 : _root_.TruthMines.Core.MeasureTheory.GaugeTheory.halveAxisDim L ν M ν = M := by
            simp [_root_.TruthMines.Core.MeasureTheory.GaugeTheory.halveAxisDim]
          rw [h1]
          exact ZMod.natCast_self M
        rw [hc, htop, hself]
      rw [hy_zero, ZMod.val_zero, Nat.mul_zero, Nat.cast_zero]
      have hL_eq : 2 * (y ν).val + 1 + 1 = L ν := by omega
      have hcL : (((2 * (y ν).val + 1 : ℕ) : ZMod (L ν)) + 1) =
          (((2 * (y ν).val + 1 + 1 : ℕ) : ZMod (L ν))) := by push_cast; rfl
      rw [hcL, hL_eq, ZMod.natCast_self]
  · simp [shiftSite, _root_.TruthMines.Core.MeasureTheory.GaugeTheory.liftCoarseOddSite,
      _root_.TruthMines.Core.MeasureTheory.GaugeTheory.liftCoarseEvenSite, hν]

private theorem shiftSite_liftCoarseEven_other {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    {μ₀ μ : Fin 4} (hμ : μ ≠ μ₀) (M : ℕ) [NeZero M]
    (y : Site4D (_root_.TruthMines.Core.MeasureTheory.GaugeTheory.halveAxisDim L μ₀ M)) :
    shiftSite (_root_.TruthMines.Core.MeasureTheory.GaugeTheory.liftCoarseEvenSite μ₀ M y) μ =
      _root_.TruthMines.Core.MeasureTheory.GaugeTheory.liftCoarseEvenSite μ₀ M (shiftSite y μ) := by
  funext ν
  by_cases hν₀ : ν = μ₀
  · subst hν₀
    simp [shiftSite, _root_.TruthMines.Core.MeasureTheory.GaugeTheory.liftCoarseEvenSite,
      Function.update_of_ne (Ne.symm hμ)]
  · by_cases hνμ : ν = μ
    · subst hνμ
      simp only [shiftSite, _root_.TruthMines.Core.MeasureTheory.GaugeTheory.liftCoarseEvenSite,
        hν₀, ↓reduceIte, Function.update_self]
      have hmod : _root_.TruthMines.Core.MeasureTheory.GaugeTheory.halveAxisDim L μ₀ M ν = L ν := by
        simp [_root_.TruthMines.Core.MeasureTheory.GaugeTheory.halveAxisDim,
          Function.update_of_ne hν₀]
      have hy_lt : (y ν).val < L ν := by
        simpa [hmod] using ZMod.val_lt (y ν)
      by_cases hw : (y ν).val + 1 < L ν
      · have hv : (y ν + 1).val = (y ν).val + 1 := by
          have hc : y ν + 1 = (((y ν).val + 1 : ℕ) :
              ZMod (_root_.TruthMines.Core.MeasureTheory.GaugeTheory.halveAxisDim L μ₀ M ν)) := by simp
          rw [hc, ZMod.val_natCast_of_lt (by simpa [hmod] using hw)]
        rw [hv]; push_cast; rfl
      · have htop : (y ν).val + 1 = L ν := by omega
        have hy_zero : y ν + 1 = 0 := by
          have hc : y ν + 1 = (((y ν).val + 1 : ℕ) :
              ZMod (_root_.TruthMines.Core.MeasureTheory.GaugeTheory.halveAxisDim L μ₀ M ν)) := by simp
          rw [hc, htop, ← hmod, ZMod.natCast_self]
        rw [hy_zero, ZMod.val_zero, Nat.cast_zero]
        have hcL : (((y ν).val : ZMod (L ν)) + 1) = ((((y ν).val + 1 : ℕ) : ZMod (L ν))) := by
          push_cast; rfl
        rw [hcL, htop, ZMod.natCast_self]
    · simp [shiftSite, _root_.TruthMines.Core.MeasureTheory.GaugeTheory.liftCoarseEvenSite,
        hν₀, Function.update_of_ne hνμ]

/-- Exact local `SU(N)` gauge covariance of `extractAxisSkeletonCfg`. -/
theorem extractAxisSkeletonCfg_gaugeTransform {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    {μ₀ : Fin 4} {M : ℕ} [NeZero M] (heven : L μ₀ = 2 * M)
    (g : Site4D L → SUN N) (U : GaugeConfig N L) :
    extractAxisSkeletonCfg μ₀ M (gaugeTransform g U) =
      gaugeTransform
        (fun y => g (_root_.TruthMines.Core.MeasureTheory.GaugeTheory.liftCoarseEvenSite μ₀ M y))
        (extractAxisSkeletonCfg μ₀ M U) := by
  funext ⟨y, μ⟩
  unfold extractAxisSkeletonCfg
  by_cases hμ : μ = μ₀
  · subst hμ
    simp only [↓reduceIte,
      _root_.TruthMines.Core.MeasureTheory.GaugeTheory.coarseLongitudinalLink,
      gaugeTransform, shiftSite_liftCoarseEven_self, shiftSite_liftCoarseOdd_self heven]
    group
  · simp only [hμ, ↓reduceIte, gaugeTransform, shiftSite_liftCoarseEven_other hμ]

/-- **Exact 1-Axis Weighted Integral Pullback under `extractAxisSkeletonCfg`**:
For any `IsBalancedRGWeight` fine weight `W` and continuous coarse gauge-invariant observable `F`,
integrating `F (extractAxisSkeletonCfg μ₀ M U) * W U` over `configHaar N L` equals integrating
`F V * coarseAxisWeightStep (fun _ => 1) μ₀ M W V` over `configHaar N (halveAxisDim L μ₀ M)`. -/
theorem integral_comp_extractAxisSkeletonCfg_mul_eq
    {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    {μ₀ : Fin 4} {M : ℕ} [NeZero M] (heven : L μ₀ = 2 * M)
    {c C : ℝ} {W : GaugeConfig N L → ℝ} (hW : IsBalancedRGWeight N L c C W)
    {F : GaugeConfig N (_root_.TruthMines.Core.MeasureTheory.GaugeTheory.halveAxisDim L μ₀ M) → ℝ}
    (hF_cont : Continuous F)
    (hF_gauge : ∀ gc V, F (gaugeTransform gc V) = F V) :
    (∫ U : GaugeConfig N L,
      F (extractAxisSkeletonCfg μ₀ M U) * W U
      ∂(_root_.TruthMines.Core.MeasureTheory.GaugeTheory.configHaar N L)) =
    ∫ V : GaugeConfig N (_root_.TruthMines.Core.MeasureTheory.GaugeTheory.halveAxisDim L μ₀ M),
      F V * coarseAxisWeightStep (fun _ => (1 : SUN N)) μ₀ M W V
      ∂(_root_.TruthMines.Core.MeasureTheory.GaugeTheory.configHaar N
        (_root_.TruthMines.Core.MeasureTheory.GaugeTheory.halveAxisDim L μ₀ M)) := by
  obtain ⟨B, hB_nn, hF_bound⟩ : ∃ B : ℝ, 0 ≤ B ∧ ∀ V, |F V| ≤ B := by
    have hcomp : IsCompact (Set.range F) := isCompact_range hF_cont
    obtain ⟨B, hB⟩ := hcomp.isBounded.subset_closedBall (0 : ℝ)
    refine ⟨max B 0, le_max_right _ _, fun V => ?_⟩
    have hv := mem_closedBall_zero_iff.mp (hB (Set.mem_range_self V))
    rw [Real.norm_eq_abs] at hv
    exact le_trans hv (le_max_left _ _)
  let FW : GaugeConfig N L → ℝ := fun U => F (extractAxisSkeletonCfg μ₀ M U) * W U
  have hFW_meas : Measurable FW :=
    (hF_cont.comp (continuous_extractAxisSkeletonCfg μ₀ M)).measurable.mul hW.hmeas
  have hFW_int : Integrable FW
      (_root_.TruthMines.Core.MeasureTheory.GaugeTheory.configHaar N L) := by
    refine Integrable.of_bound hFW_meas.aestronglyMeasurable (B * C)
      (Filter.Eventually.of_forall fun U => ?_)
    dsimp only [FW]
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (lt_of_lt_of_le hW.hc_pos (hW.hlo U))]
    exact mul_le_mul (hF_bound _) (hW.hhi U) (le_of_lt (lt_of_lt_of_le hW.hc_pos (hW.hlo U))) hB_nn
  have hFW_gauge : ∀ (g : Site4D L → SUN N) (U : GaugeConfig N L),
      FW (_root_.TruthMines.Core.MeasureTheory.GaugeTheory.gaugeTransform g U) = FW U := by
    intro g U
    dsimp only [FW]
    rw [← gaugeTransform_eq_core, extractAxisSkeletonCfg_gaugeTransform heven g U,
      hF_gauge, gaugeTransform_eq_core, hW.hgauge g U]
  rw [_root_.TruthMines.Core.MeasureTheory.GaugeTheory.integral_configHaar_eq_chordHaar
    (_root_.TruthMines.Core.MeasureTheory.GaugeTheory.isRankedForest_evenIntraPairForest heven)
    hFW_int hFW_gauge]
  have hmp :=
    _root_.TruthMines.Core.MeasureTheory.GaugeTheory.measurePreserving_reconstructAxisChordEquiv
      (N := N) heven (fun _ => (1 : SUN N)) measurable_const
  have hchord_int : Integrable
      (fun uC => FW (_root_.TruthMines.Core.MeasureTheory.GaugeTheory.forestChordEmbed
        (_root_.TruthMines.Core.MeasureTheory.GaugeTheory.evenIntraPairForest L μ₀) uC))
      (_root_.TruthMines.Core.MeasureTheory.GaugeTheory.chordHaar N
        (_root_.TruthMines.Core.MeasureTheory.GaugeTheory.evenIntraPairForest L μ₀)) := by
    have hc_meas : Measurable (fun uC => FW
        (_root_.TruthMines.Core.MeasureTheory.GaugeTheory.forestChordEmbed
          (_root_.TruthMines.Core.MeasureTheory.GaugeTheory.evenIntraPairForest L μ₀) uC)) :=
      hFW_meas.comp (_root_.TruthMines.Core.MeasureTheory.GaugeTheory.continuous_forestChordEmbed
        (_root_.TruthMines.Core.MeasureTheory.GaugeTheory.evenIntraPairForest L μ₀)).measurable
    refine Integrable.of_bound hc_meas.aestronglyMeasurable (B * C)
      (Filter.Eventually.of_forall fun uC => ?_)
    dsimp only [FW]
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (lt_of_lt_of_le hW.hc_pos (hW.hlo _))]
    exact mul_le_mul (hF_bound _) (hW.hhi _)
      (le_of_lt (lt_of_lt_of_le hW.hc_pos (hW.hlo _))) hB_nn
  have hprod_int := hmp.integrable_comp_of_integrable hchord_int
  rw [← hmp.integral_comp' (fun uC => FW
    (_root_.TruthMines.Core.MeasureTheory.GaugeTheory.forestChordEmbed
      (_root_.TruthMines.Core.MeasureTheory.GaugeTheory.evenIntraPairForest L μ₀) uC))]
  have hprod_eq := integral_prod
    (fun p : GaugeConfig N (_root_.TruthMines.Core.MeasureTheory.GaugeTheory.halveAxisDim L μ₀ M) ×
        (_root_.TruthMines.Core.MeasureTheory.GaugeTheory.TransverseCoarseLink L μ₀ M → SUN N) =>
      FW (_root_.TruthMines.Core.MeasureTheory.GaugeTheory.forestChordEmbed
        (_root_.TruthMines.Core.MeasureTheory.GaugeTheory.evenIntraPairForest L μ₀)
        (_root_.TruthMines.Core.MeasureTheory.GaugeTheory.reconstructAxisChordEquiv
          heven (fun _ => (1 : SUN N)) measurable_const p)))
    hprod_int
  refine hprod_eq.trans ?_
  refine integral_congr_ae (Filter.Eventually.of_forall fun V => ?_)
  have hinner : (fun Ξ => FW
      (_root_.TruthMines.Core.MeasureTheory.GaugeTheory.forestChordEmbed
        (_root_.TruthMines.Core.MeasureTheory.GaugeTheory.evenIntraPairForest L μ₀)
        (_root_.TruthMines.Core.MeasureTheory.GaugeTheory.reconstructAxisChordEquiv
          heven (fun _ => (1 : SUN N)) measurable_const (V, Ξ)))) =
    fun Ξ => F V * W (_root_.TruthMines.Core.MeasureTheory.GaugeTheory.reconstructPeriodicAxisCfg
      (fun _ => (1 : SUN N)) μ₀ M V Ξ) := by
    funext Ξ
    dsimp only [FW]
    rw [_root_.TruthMines.Core.MeasureTheory.GaugeTheory.reconstructAxisChordEquiv_apply]
    change F (extractAxisSkeletonCfg μ₀ M
        (_root_.TruthMines.Core.MeasureTheory.GaugeTheory.reconstructPeriodicAxisCfg
          (fun _ => (1 : SUN N)) μ₀ M V Ξ)) *
      W (_root_.TruthMines.Core.MeasureTheory.GaugeTheory.reconstructPeriodicAxisCfg
          (fun _ => (1 : SUN N)) μ₀ M V Ξ) = _
    rw [extractAxisSkeletonCfg_reconstructPeriodicAxisCfg_one heven V Ξ]
  simp_rw [hinner, integral_const_mul]
  rfl

private theorem castCfg_apply_natCast {N : ℕ} {L₁ L₂ : Fin 4 → ℕ} [∀ μ, NeZero (L₂ μ)]
    (h : L₁ = L₂) (V : GaugeConfig N L₁) :
    (h ▸ V : GaugeConfig N L₂) =
      fun e : Link4D L₂ => V (fun ν => ((e.1 ν).val : ZMod (L₁ ν)), e.2) := by
  subst h
  funext ⟨y, μ⟩
  have hy : (fun ν => ((y ν).val : ZMod (L₁ ν))) = y := by
    funext ν; exact ZMod.natCast_zmod_val (y ν)
  rw [hy]

private theorem integral_castGaugeWeight_mul_eq
    {N : ℕ} {L₁ L₂ : Fin 4 → ℕ} [h1 : ∀ μ, NeZero (L₁ μ)] [h2 : ∀ μ, NeZero (L₂ μ)]
    (h : L₁ = L₂) (F : GaugeConfig N L₂ → ℝ) (W : GaugeConfig N L₁ → ℝ) :
    (∫ V : GaugeConfig N L₁, F (h ▸ V) * W V
      ∂(_root_.TruthMines.Core.MeasureTheory.GaugeTheory.configHaar N L₁)) =
    ∫ V : GaugeConfig N L₂, F V * castGaugeWeight h W V
      ∂(_root_.TruthMines.Core.MeasureTheory.GaugeTheory.configHaar N L₂) := by
  subst h
  have hinst : h1 = h2 := Subsingleton.elim _ _
  subst hinst
  rfl

private theorem continuous_castCfg {N : ℕ} {L₁ L₂ : Fin 4 → ℕ} (h : L₁ = L₂) :
    Continuous (fun V : GaugeConfig N L₁ => (h ▸ V : GaugeConfig N L₂)) := by
  subst h; exact continuous_id

private theorem castCfg_gaugeTransform {N : ℕ} {L₁ L₂ : Fin 4 → ℕ}
    (h : L₁ = L₂) (g : Site4D L₁ → SUN N) (V : GaugeConfig N L₁) :
    ((h ▸ gaugeTransform g V) : GaugeConfig N L₂) =
      gaugeTransform (h ▸ g) (h ▸ V) := by
  subst h; rfl

private theorem val_natCast_eq_of_dim_eq {a b : ℕ} [NeZero b] (hab : a = b) (z : ZMod b) :
    (((z.val : ℕ) : ZMod a)).val = z.val := by
  subst hab
  exact ZMod.val_natCast_of_lt (ZMod.val_lt z)

private theorem val_liftCoarseEven_at {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (μ₀ : Fin 4) (M : ℕ) [NeZero M] (heven : L μ₀ = 2 * M)
    (y : _root_.TruthMines.Core.MeasureTheory.GaugeTheory.Site4D
      (_root_.TruthMines.Core.MeasureTheory.GaugeTheory.halveAxisDim L μ₀ M))
    (ν : Fin 4) :
    ((_root_.TruthMines.Core.MeasureTheory.GaugeTheory.liftCoarseEvenSite μ₀ M y) ν).val =
      if ν = μ₀ then 2 * (y ν).val else (y ν).val := by
  by_cases hν : ν = μ₀
  · subst hν
    have hy_lt : (y ν).val < M := by
      simpa [_root_.TruthMines.Core.MeasureTheory.GaugeTheory.halveAxisDim] using ZMod.val_lt (y ν)
    simp only [↓reduceIte, _root_.TruthMines.Core.MeasureTheory.GaugeTheory.liftCoarseEvenSite]
    exact ZMod.val_natCast_of_lt (by omega)
  · have hy_lt : (y ν).val < L ν := by
      simpa [_root_.TruthMines.Core.MeasureTheory.GaugeTheory.halveAxisDim,
        Function.update_of_ne hν] using ZMod.val_lt (y ν)
    simp only [hν, ↓reduceIte, _root_.TruthMines.Core.MeasureTheory.GaugeTheory.liftCoarseEvenSite]
    exact ZMod.val_natCast_of_lt hy_lt

private theorem val_liftCoarseOdd_at {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (μ₀ : Fin 4) (M : ℕ) [NeZero M] (heven : L μ₀ = 2 * M)
    (y : _root_.TruthMines.Core.MeasureTheory.GaugeTheory.Site4D
      (_root_.TruthMines.Core.MeasureTheory.GaugeTheory.halveAxisDim L μ₀ M))
    (ν : Fin 4) :
    ((_root_.TruthMines.Core.MeasureTheory.GaugeTheory.liftCoarseOddSite μ₀ M y) ν).val =
      if ν = μ₀ then 2 * (y ν).val + 1 else (y ν).val := by
  by_cases hν : ν = μ₀
  · subst hν
    have hy_lt : (y ν).val < M := by
      simpa [_root_.TruthMines.Core.MeasureTheory.GaugeTheory.halveAxisDim] using ZMod.val_lt (y ν)
    simp only [↓reduceIte, _root_.TruthMines.Core.MeasureTheory.GaugeTheory.liftCoarseOddSite]
    exact ZMod.val_natCast_of_lt (by omega)
  · have hy_lt : (y ν).val < L ν := by
      simpa [_root_.TruthMines.Core.MeasureTheory.GaugeTheory.halveAxisDim,
        Function.update_of_ne hν] using ZMod.val_lt (y ν)
    simp only [hν, ↓reduceIte, _root_.TruthMines.Core.MeasureTheory.GaugeTheory.liftCoarseOddSite]
    exact ZMod.val_natCast_of_lt hy_lt

private theorem liftEven_step_val {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (μ₀ : Fin 4) (M : ℕ) [NeZero M] (heven : L μ₀ = 2 * M)
    (y : _root_.TruthMines.Core.MeasureTheory.GaugeTheory.Site4D
      (_root_.TruthMines.Core.MeasureTheory.GaugeTheory.halveAxisDim L μ₀ M))
    (f : Fin 4 → ℕ) (hf : ∀ ν, (y ν).val = f ν) (ν : Fin 4) :
    ((_root_.TruthMines.Core.MeasureTheory.GaugeTheory.liftCoarseEvenSite μ₀ M y) ν).val =
      if ν = μ₀ then 2 * f ν else f ν := by
  refine (val_liftCoarseEven_at μ₀ M heven y ν).trans ?_
  by_cases hν : ν = μ₀
  · subst hν; simp only [↓reduceIte]; exact congrArg (2 * ·) (hf ν)
  · simp only [hν, ↓reduceIte]; exact hf ν

private theorem liftOdd_step_val {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (μ₀ : Fin 4) (M : ℕ) [NeZero M] (heven : L μ₀ = 2 * M)
    (y : _root_.TruthMines.Core.MeasureTheory.GaugeTheory.Site4D
      (_root_.TruthMines.Core.MeasureTheory.GaugeTheory.halveAxisDim L μ₀ M))
    (f : Fin 4 → ℕ) (hf : ∀ ν, (y ν).val = f ν) (ν : Fin 4) :
    ((_root_.TruthMines.Core.MeasureTheory.GaugeTheory.liftCoarseOddSite μ₀ M y) ν).val =
      if ν = μ₀ then 2 * f ν + 1 else f ν := by
  refine (val_liftCoarseOdd_at μ₀ M heven y ν).trans ?_
  by_cases hν : ν = μ₀
  · subst hν; simp only [↓reduceIte]; exact congrArg (fun t => 2 * t + 1) (hf ν)
  · simp only [hν, ↓reduceIte]; exact hf ν

private theorem fourAxisExtractSkeleton_eq_straightBlockConfig_two
    {N : ℕ} (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)]
    (U : GaugeConfig N (doubleTorusDim L)) :
    (octStage4Dim_eq L ▸
      extractAxisSkeletonCfg (L := octStage3Dim L) 3 (L 3)
        (extractAxisSkeletonCfg (L := octStage2Dim L) 2 (L 2)
          (extractAxisSkeletonCfg (L := octStage1Dim L) 1 (L 1)
            (extractAxisSkeletonCfg (L := doubleTorusDim L) 0 (L 0) U))) : GaugeConfig N L) =
    _root_.TruthMines.Core.MeasureTheory.GaugeTheory.straightBlockConfig 2 0 U := by
  have hcast := castCfg_apply_natCast (N := N) (L₁ := octStage4Dim L) (L₂ := L) (octStage4Dim_eq L)
    (extractAxisSkeletonCfg (L := octStage3Dim L) 3 (L 3)
      (extractAxisSkeletonCfg (L := octStage2Dim L) 2 (L 2)
        (extractAxisSkeletonCfg (L := octStage1Dim L) 1 (L 1)
          (extractAxisSkeletonCfg (L := doubleTorusDim L) 0 (L 0) U))))
  rw [hcast]
  funext ⟨y, μ⟩
  have hev0 : doubleTorusDim L 0 = 2 * L 0 := rfl
  have hev1 : octStage1Dim L 1 = 2 * L 1 := rfl
  have hev2 : octStage2Dim L 2 = 2 * L 2 := rfl
  have hev3 : octStage3Dim L 3 = 2 * L 3 := rfl
  have hd4 : ∀ ν, octStage4Dim L ν = L ν := fun ν => congrFun (octStage4Dim_eq L) ν
  let y4 : _root_.TruthMines.Core.MeasureTheory.GaugeTheory.Site4D (octStage4Dim L) :=
    fun ν => ((y ν).val : ZMod (octStage4Dim L ν))
  have hy4_val : ∀ ν, (y4 ν).val = (y ν).val := fun ν => val_natCast_eq_of_dim_eq (hd4 ν) (y ν)
  let y3 := _root_.TruthMines.Core.MeasureTheory.GaugeTheory.liftCoarseEvenSite (L := octStage3Dim L) 3 (L 3) y4
  let y2 := _root_.TruthMines.Core.MeasureTheory.GaugeTheory.liftCoarseEvenSite (L := octStage2Dim L) 2 (L 2) y3
  let y1 := _root_.TruthMines.Core.MeasureTheory.GaugeTheory.liftCoarseEvenSite (L := octStage1Dim L) 1 (L 1) y2
  let y0 := _root_.TruthMines.Core.MeasureTheory.GaugeTheory.liftCoarseEvenSite (L := doubleTorusDim L) 0 (L 0) y1
  have hrhs : ∀ α : Fin 4,
      _root_.TruthMines.Core.MeasureTheory.GaugeTheory.straightBlockConfig 2 0 U (y, α) =
        U (_root_.TruthMines.Core.MeasureTheory.GaugeTheory.straightBlockBase 2 y, α) *
          U (_root_.TruthMines.Core.MeasureTheory.GaugeTheory.shiftSite
            (_root_.TruthMines.Core.MeasureTheory.GaugeTheory.straightBlockBase 2 y) α, α) := by
    intro α
    dsimp only [_root_.TruthMines.Core.MeasureTheory.GaugeTheory.straightBlockConfig,
      _root_.TruthMines.Core.MeasureTheory.GaugeTheory.straightHolonomy]
    rw [add_zero, mul_one]; rfl
  have hx_base_val : ∀ ν : Fin 4,
      ((_root_.TruthMines.Core.MeasureTheory.GaugeTheory.straightBlockBase 2 y) ν).val = 2 * (y ν).val := by
    intro ν
    exact ZMod.val_natCast_of_lt (by
      change 2 * (y ν).val < 2 * L ν
      have := ZMod.val_lt (y ν); omega)
  have hx_sh_val : ∀ (α ν : Fin 4),
      ((_root_.TruthMines.Core.MeasureTheory.GaugeTheory.shiftSite
        (_root_.TruthMines.Core.MeasureTheory.GaugeTheory.straightBlockBase 2 y) α) ν).val =
        if ν = α then 2 * (y ν).val + 1 else 2 * (y ν).val := by
    intro α ν
    dsimp only [_root_.TruthMines.Core.MeasureTheory.GaugeTheory.shiftSite]
    by_cases hν : ν = α
    · subst hν
      simp only [↓reduceIte, Function.update_self,
        _root_.TruthMines.Core.MeasureTheory.GaugeTheory.straightBlockBase,
        _root_.TruthMines.Core.MeasureTheory.GaugeTheory.straightBlockFineDim]
      have hc : (((2 * (y ν).val : ℕ) : ZMod (2 * L ν)) + 1) =
          (((2 * (y ν).val + 1 : ℕ) : ZMod (2 * L ν))) := by push_cast; rfl
      rw [hc]
      exact ZMod.val_natCast_of_lt (by have := ZMod.val_lt (y ν); omega)
    · simp only [hν, ↓reduceIte, Function.update_of_ne hν]
      exact hx_base_val ν
  have hy3_val : ∀ ν, (y3 ν).val = if ν = 3 then 2 * (y ν).val else (y ν).val :=
    liftEven_step_val (L := octStage3Dim L) 3 (L 3) hev3 y4 (fun ν => (y ν).val) hy4_val
  have hy2_val : ∀ ν, (y2 ν).val =
      if ν = 2 then 2 * (if ν = 3 then 2 * (y ν).val else (y ν).val)
      else (if ν = 3 then 2 * (y ν).val else (y ν).val) :=
    liftEven_step_val (L := octStage2Dim L) 2 (L 2) hev2 y3 _ hy3_val
  have hy1_val : ∀ ν, (y1 ν).val =
      if ν = 1 then 2 * (if ν = 2 then 2 * (if ν = 3 then 2 * (y ν).val else (y ν).val)
        else (if ν = 3 then 2 * (y ν).val else (y ν).val))
      else (if ν = 2 then 2 * (if ν = 3 then 2 * (y ν).val else (y ν).val)
        else (if ν = 3 then 2 * (y ν).val else (y ν).val)) :=
    liftEven_step_val (L := octStage1Dim L) 1 (L 1) hev1 y2 _ hy2_val
  have hy0_val : ∀ ν : Fin 4, (y0 ν).val = 2 * (y ν).val := by
    intro ν
    refine (liftEven_step_val (L := doubleTorusDim L) 0 (L 0) hev0 y1 _ hy1_val ν).trans ?_
    have hν_c : ν = 0 ∨ ν = 1 ∨ ν = 2 ∨ ν = 3 := by fin_cases ν <;> simp
    rcases hν_c with rfl | rfl | rfl | rfl <;> rfl
  have hy0_eq : (y0 : Site4D (doubleTorusDim L)) =
      _root_.TruthMines.Core.MeasureTheory.GaugeTheory.straightBlockBase 2 y := by
    funext ν
    apply ZMod.val_injective
    exact (hy0_val ν).trans (hx_base_val ν).symm
  have hμ_cases : μ = 0 ∨ μ = 1 ∨ μ = 2 ∨ μ = 3 := by fin_cases μ <;> simp
  rcases hμ_cases with rfl | rfl | rfl | rfl
  · rw [hrhs 0]
    let w0 := _root_.TruthMines.Core.MeasureTheory.GaugeTheory.liftCoarseOddSite (L := doubleTorusDim L) 0 (L 0) y1
    change U (y0, 0) * U (w0, 0) = _
    have hw0_val : ∀ ν : Fin 4, (w0 ν).val = if ν = 0 then 2 * (y ν).val + 1 else 2 * (y ν).val := by
      intro ν
      refine (liftOdd_step_val (L := doubleTorusDim L) 0 (L 0) hev0 y1 _ hy1_val ν).trans ?_
      have hν_c : ν = 0 ∨ ν = 1 ∨ ν = 2 ∨ ν = 3 := by fin_cases ν <;> simp
      rcases hν_c with rfl | rfl | rfl | rfl <;> rfl
    have hodd : (w0 : Site4D (doubleTorusDim L)) =
        _root_.TruthMines.Core.MeasureTheory.GaugeTheory.shiftSite
          (_root_.TruthMines.Core.MeasureTheory.GaugeTheory.straightBlockBase 2 y) 0 := by
      funext ν
      apply ZMod.val_injective
      exact (hw0_val ν).trans (hx_sh_val 0 ν).symm
    rw [hy0_eq, hodd]; rfl
  · rw [hrhs 1]
    let z1 := _root_.TruthMines.Core.MeasureTheory.GaugeTheory.liftCoarseOddSite (L := octStage1Dim L) 1 (L 1) y2
    let w1 := _root_.TruthMines.Core.MeasureTheory.GaugeTheory.liftCoarseEvenSite (L := doubleTorusDim L) 0 (L 0) z1
    change U (y0, 1) * U (w1, 1) = _
    have hz1_val := liftOdd_step_val (L := octStage1Dim L) 1 (L 1) hev1 y2 _ hy2_val
    have hw1_val : ∀ ν : Fin 4, (w1 ν).val = if ν = 1 then 2 * (y ν).val + 1 else 2 * (y ν).val := by
      intro ν
      refine (liftEven_step_val (L := doubleTorusDim L) 0 (L 0) hev0 z1 _ hz1_val ν).trans ?_
      have hν_c : ν = 0 ∨ ν = 1 ∨ ν = 2 ∨ ν = 3 := by fin_cases ν <;> simp
      rcases hν_c with rfl | rfl | rfl | rfl <;> rfl
    have hodd : (w1 : Site4D (doubleTorusDim L)) =
        _root_.TruthMines.Core.MeasureTheory.GaugeTheory.shiftSite
          (_root_.TruthMines.Core.MeasureTheory.GaugeTheory.straightBlockBase 2 y) 1 := by
      funext ν
      apply ZMod.val_injective
      exact (hw1_val ν).trans (hx_sh_val 1 ν).symm
    rw [hy0_eq, hodd]; rfl
  · rw [hrhs 2]
    let z2 := _root_.TruthMines.Core.MeasureTheory.GaugeTheory.liftCoarseOddSite (L := octStage2Dim L) 2 (L 2) y3
    let z1 := _root_.TruthMines.Core.MeasureTheory.GaugeTheory.liftCoarseEvenSite (L := octStage1Dim L) 1 (L 1) z2
    let w2 := _root_.TruthMines.Core.MeasureTheory.GaugeTheory.liftCoarseEvenSite (L := doubleTorusDim L) 0 (L 0) z1
    change U (y0, 2) * U (w2, 2) = _
    have hz2_val := liftOdd_step_val (L := octStage2Dim L) 2 (L 2) hev2 y3 _ hy3_val
    have hz1_val := liftEven_step_val (L := octStage1Dim L) 1 (L 1) hev1 z2 _ hz2_val
    have hw2_val : ∀ ν : Fin 4, (w2 ν).val = if ν = 2 then 2 * (y ν).val + 1 else 2 * (y ν).val := by
      intro ν
      refine (liftEven_step_val (L := doubleTorusDim L) 0 (L 0) hev0 z1 _ hz1_val ν).trans ?_
      have hν_c : ν = 0 ∨ ν = 1 ∨ ν = 2 ∨ ν = 3 := by fin_cases ν <;> simp
      rcases hν_c with rfl | rfl | rfl | rfl <;> rfl
    have hodd : (w2 : Site4D (doubleTorusDim L)) =
        _root_.TruthMines.Core.MeasureTheory.GaugeTheory.shiftSite
          (_root_.TruthMines.Core.MeasureTheory.GaugeTheory.straightBlockBase 2 y) 2 := by
      funext ν
      apply ZMod.val_injective
      exact (hw2_val ν).trans (hx_sh_val 2 ν).symm
    rw [hy0_eq, hodd]; rfl
  · rw [hrhs 3]
    let z3 := _root_.TruthMines.Core.MeasureTheory.GaugeTheory.liftCoarseOddSite (L := octStage3Dim L) 3 (L 3) y4
    let z2 := _root_.TruthMines.Core.MeasureTheory.GaugeTheory.liftCoarseEvenSite (L := octStage2Dim L) 2 (L 2) z3
    let z1 := _root_.TruthMines.Core.MeasureTheory.GaugeTheory.liftCoarseEvenSite (L := octStage1Dim L) 1 (L 1) z2
    let w3 := _root_.TruthMines.Core.MeasureTheory.GaugeTheory.liftCoarseEvenSite (L := doubleTorusDim L) 0 (L 0) z1
    change U (y0, 3) * U (w3, 3) = _
    have hz3_val := liftOdd_step_val (L := octStage3Dim L) 3 (L 3) hev3 y4 _ hy4_val
    have hz2_val := liftEven_step_val (L := octStage2Dim L) 2 (L 2) hev2 z3 _ hz3_val
    have hz1_val := liftEven_step_val (L := octStage1Dim L) 1 (L 1) hev1 z2 _ hz2_val
    have hw3_val : ∀ ν : Fin 4, (w3 ν).val = if ν = 3 then 2 * (y ν).val + 1 else 2 * (y ν).val := by
      intro ν
      refine (liftEven_step_val (L := doubleTorusDim L) 0 (L 0) hev0 z1 _ hz1_val ν).trans ?_
      have hν_c : ν = 0 ∨ ν = 1 ∨ ν = 2 ∨ ν = 3 := by fin_cases ν <;> simp
      rcases hν_c with rfl | rfl | rfl | rfl <;> rfl
    have hodd : (w3 : Site4D (doubleTorusDim L)) =
        _root_.TruthMines.Core.MeasureTheory.GaugeTheory.shiftSite
          (_root_.TruthMines.Core.MeasureTheory.GaugeTheory.straightBlockBase 2 y) 3 := by
      funext ν
      apply ZMod.val_injective
      exact (hw3_val ν).trans (hx_sh_val 3 ν).symm
    rw [hy0_eq, hodd]; rfl

/-- **1-Octave 4-Axis Weighted Integral Pullback for `straightBlockConfig 2 0`**:
Unifies `WilsonBlockSpin/FourAxis.lean` (`straightBlockConfig 2 0`) with
`SingleTorusBalancedTubeUrsellAndBesselBridge.lean` (`fourAxisOctaveWeight (fun _ => 1)`). -/
theorem integral_comp_straightBlockConfig_two_mul_eq
    {N : ℕ} (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)]
    {c C : ℝ} {W : GaugeConfig N (doubleTorusDim L) → ℝ}
    (hW : IsBalancedRGWeight N (doubleTorusDim L) c C W)
    {F : GaugeConfig N L → ℝ} (hF_cont : Continuous F)
    (hF_gauge : ∀ gc V, F (gaugeTransform gc V) = F V) :
    (∫ U : GaugeConfig N (doubleTorusDim L),
      F (_root_.TruthMines.Core.MeasureTheory.GaugeTheory.straightBlockConfig 2 0 U) * W U
      ∂(_root_.TruthMines.Core.MeasureTheory.GaugeTheory.configHaar N (doubleTorusDim L))) =
    ∫ V : GaugeConfig N L,
      F V * fourAxisOctaveWeight (fun _ => (1 : SUN N)) L W V
      ∂(_root_.TruthMines.Core.MeasureTheory.GaugeTheory.configHaar N L) := by
  have hconj1 : ∀ g Ξ : SUN N, (fun _ => (1 : SUN N)) (g * Ξ * g⁻¹) =
      g * (fun _ => (1 : SUN N)) Ξ * g⁻¹ := fun g _ => by group
  have hev0 : doubleTorusDim L 0 = 2 * L 0 := rfl
  have hev1 : octStage1Dim L 1 = 2 * L 1 := by
    simp [octStage1Dim, doubleTorusDim,
      _root_.TruthMines.Core.MeasureTheory.GaugeTheory.halveAxisDim]
  have hev2 : octStage2Dim L 2 = 2 * L 2 := by
    simp [octStage2Dim, octStage1Dim, doubleTorusDim,
      _root_.TruthMines.Core.MeasureTheory.GaugeTheory.halveAxisDim]
  have hev3 : octStage3Dim L 3 = 2 * L 3 := by
    simp [octStage3Dim, octStage2Dim, octStage1Dim, doubleTorusDim,
      _root_.TruthMines.Core.MeasureTheory.GaugeTheory.halveAxisDim]
  rcases isBalancedRGWeight_and_integral_coarseAxisWeightStep hev0
      (fun _ => (1 : SUN N)) measurable_const hconj1 hW with ⟨hW1, _⟩
  rcases isBalancedRGWeight_and_integral_coarseAxisWeightStep hev1
      (fun _ => (1 : SUN N)) measurable_const hconj1 hW1 with ⟨hW2, _⟩
  rcases isBalancedRGWeight_and_integral_coarseAxisWeightStep hev2
      (fun _ => (1 : SUN N)) measurable_const hconj1 hW2 with ⟨hW3, _⟩
  let F4 : GaugeConfig N (octStage4Dim L) → ℝ := fun V => F (octStage4Dim_eq L ▸ V)
  let F3 : GaugeConfig N (octStage3Dim L) → ℝ :=
    fun V => F4 (extractAxisSkeletonCfg (L := octStage3Dim L) 3 (L 3) V)
  let F2 : GaugeConfig N (octStage2Dim L) → ℝ :=
    fun V => F3 (extractAxisSkeletonCfg (L := octStage2Dim L) 2 (L 2) V)
  let F1 : GaugeConfig N (octStage1Dim L) → ℝ :=
    fun V => F2 (extractAxisSkeletonCfg (L := octStage1Dim L) 1 (L 1) V)
  have hF4_cont : Continuous F4 := hF_cont.comp (continuous_castCfg (octStage4Dim_eq L))
  have hF4_gauge : ∀ gc V, F4 (gaugeTransform gc V) = F4 V := fun gc V => by
    dsimp only [F4]; rw [castCfg_gaugeTransform, hF_gauge]
  have hF3_cont : Continuous F3 :=
    hF4_cont.comp (continuous_extractAxisSkeletonCfg (L := octStage3Dim L) 3 (L 3))
  have hF3_gauge : ∀ gc V, F3 (gaugeTransform gc V) = F3 V := fun gc V => by
    dsimp only [F3]
    rw [extractAxisSkeletonCfg_gaugeTransform (L := octStage3Dim L) hev3]
    exact hF4_gauge _ _
  have hF2_cont : Continuous F2 :=
    hF3_cont.comp (continuous_extractAxisSkeletonCfg (L := octStage2Dim L) 2 (L 2))
  have hF2_gauge : ∀ gc V, F2 (gaugeTransform gc V) = F2 V := fun gc V => by
    dsimp only [F2]
    rw [extractAxisSkeletonCfg_gaugeTransform (L := octStage2Dim L) hev2]
    exact hF3_gauge _ _
  have hF1_cont : Continuous F1 :=
    hF2_cont.comp (continuous_extractAxisSkeletonCfg (L := octStage1Dim L) 1 (L 1))
  have hF1_gauge : ∀ gc V, F1 (gaugeTransform gc V) = F1 V := fun gc V => by
    dsimp only [F1]
    rw [extractAxisSkeletonCfg_gaugeTransform (L := octStage1Dim L) hev1]
    exact hF2_gauge _ _
  have hfn_eq : (fun U : GaugeConfig N (doubleTorusDim L) =>
      F (_root_.TruthMines.Core.MeasureTheory.GaugeTheory.straightBlockConfig 2 0 U) * W U) =
    fun U => F1 (extractAxisSkeletonCfg (L := doubleTorusDim L) 0 (L 0) U) * W U := by
    funext U
    dsimp only [F1, F2, F3, F4]
    rw [fourAxisExtractSkeleton_eq_straightBlockConfig_two L U]
  have hI0 := integral_comp_extractAxisSkeletonCfg_mul_eq (L := doubleTorusDim L) hev0 hW hF1_cont hF1_gauge
  have hI1 := integral_comp_extractAxisSkeletonCfg_mul_eq (L := octStage1Dim L) hev1 hW1 hF2_cont hF2_gauge
  have hI2 := integral_comp_extractAxisSkeletonCfg_mul_eq (L := octStage2Dim L) hev2 hW2 hF3_cont hF3_gauge
  have hI3 := integral_comp_extractAxisSkeletonCfg_mul_eq (L := octStage3Dim L) hev3 hW3 hF4_cont hF4_gauge
  have hI4 := integral_castGaugeWeight_mul_eq (L₁ := octStage4Dim L) (L₂ := L) (octStage4Dim_eq L) F
    (coarseAxisWeightStep (fun _ => (1 : SUN N)) 3 (L 3)
      (coarseAxisWeightStep (fun _ => (1 : SUN N)) 2 (L 2)
        (coarseAxisWeightStep (fun _ => (1 : SUN N)) 1 (L 1)
          (coarseAxisWeightStep (fun _ => (1 : SUN N)) 0 (L 0) W))))
  rw [hfn_eq]
  exact hI0.trans (hI1.trans (hI2.trans (hI3.trans hI4)))

/-- **`K`-Octave Exact Weighted Integral Pullback for `iterStraightBlockOctave`**:
Integrates out all `K` dyadic octaves without intermediate effective-action truncations. -/
theorem integral_comp_iterStraightBlockOctave_mul_eq
    {N : ℕ} (K : ℕ) (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)]
    {c C : ℝ} {W : GaugeConfig N (powTwoTorusDim K L) → ℝ}
    (hW : IsBalancedRGWeight N (powTwoTorusDim K L) c C W)
    {F : GaugeConfig N L → ℝ} (hF_cont : Continuous F)
    (hF_gauge : ∀ gc V, F (gaugeTransform gc V) = F V) :
    (∫ U : GaugeConfig N (powTwoTorusDim K L),
      F (iterStraightBlockOctave K L U) * W U
      ∂(_root_.TruthMines.Core.MeasureTheory.GaugeTheory.configHaar N (powTwoTorusDim K L))) =
    ∫ V : GaugeConfig N L,
      F V * iterFourAxisOctaveWeight (fun _ => (1 : SUN N)) K L W V
      ∂(_root_.TruthMines.Core.MeasureTheory.GaugeTheory.configHaar N L) := by
  have hconj1 : ∀ g Ξ : SUN N, (fun _ => (1 : SUN N)) (g * Ξ * g⁻¹) =
      g * (fun _ => (1 : SUN N)) Ξ * g⁻¹ := fun g _ => by group
  induction K with
  | zero =>
      rfl
  | succ k ih =>
      have hW' : IsBalancedRGWeight N (doubleTorusDim (powTwoTorusDim k L)) c C W := hW
      have hstep := integral_comp_straightBlockConfig_two_mul_eq
        (powTwoTorusDim k L) hW'
        (F := fun V => F (iterStraightBlockOctave k L V))
        (hF_cont.comp (continuous_iterStraightBlockOctave k L))
        (fun gc V => by
          obtain ⟨gc', hgc'⟩ := iterStraightBlockOctave_gaugeTransform k L gc V
          rw [hgc', hF_gauge])
      have hW_next : IsBalancedRGWeight N (powTwoTorusDim k L) c C
          (fourAxisOctaveWeight (fun _ => (1 : SUN N)) (powTwoTorusDim k L) W) :=
        (isBalancedRGWeight_and_integral_fourAxisOctaveWeight
          (fun _ => (1 : SUN N)) measurable_const hconj1 (powTwoTorusDim k L) hW').1
      exact hstep.trans (ih hW_next)

/-- Normalized coarse expectation under a positive coarse weight `W : GaugeConfig N L → ℝ`. -/
noncomputable def coarseWeightExpectation {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (W : GaugeConfig N L → ℝ) (F : GaugeConfig N L → ℝ) : ℝ :=
  (∫ V : GaugeConfig N L, F V * W V
    ∂(_root_.TruthMines.Core.MeasureTheory.GaugeTheory.configHaar N L)) /
  (∫ V : GaugeConfig N L, W V
    ∂(_root_.TruthMines.Core.MeasureTheory.GaugeTheory.configHaar N L))

/-- Connected temporal slice covariance at coarse lag `τ` under a positive coarse weight `W`. -/
noncomputable def coarseWeightSliceCov {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (W : GaugeConfig N L → ℝ) (O_c : GaugeConfig N L → ℝ) (τ : ℕ) : ℝ :=
  coarseWeightExpectation W
    (fun V =>
      (O_c V - coarseWeightExpectation W O_c) *
        (O_c (timeShiftConfig ((τ : ℕ) : ZMod (L 0)) V) - coarseWeightExpectation W O_c))

/-- **Manager `Theorem M` — Exact `K`-Octave Hyperplane-Skeleton `wilsonExpectation` Identity**:
On `powTwoTorusDim K L`, `wilsonExpectation` of `F ∘ iterStraightBlockOctave K L` equals
`coarseWeightExpectation` under `iterFourAxisOctaveWeight (fun _ => 1) K L (boltzmannWeight β)`
with zero intermediate effective-action remainders `R_k`. -/
theorem wilsonExpectation_comp_iterStraightBlockOctave_eq
    (N K : ℕ) (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)] (β : ℝ)
    {F : GaugeConfig N L → ℝ} (hF_cont : Continuous F)
    (hF_gauge : ∀ gc V, F (gaugeTransform gc V) = F V) :
    wilsonExpectation N (powTwoTorusDim K L) β (fun U => F (iterStraightBlockOctave K L U)) =
      coarseWeightExpectation
        (iterFourAxisOctaveWeight (fun _ => (1 : SUN N)) K L
          (_root_.TruthMines.Core.MeasureTheory.GaugeTheory.boltzmannWeight β))
        F := by
  have hconj1 : ∀ g Ξ : SUN N, (fun _ => (1 : SUN N)) (g * Ξ * g⁻¹) =
      g * (fun _ => (1 : SUN N)) Ξ * g⁻¹ := fun g _ => by group
  have hBW := isBalancedRGWeight_boltzmannWeight N (powTwoTorusDim K L) β
  rw [wilsonExpectation_eq_core]
  unfold _root_.TruthMines.Core.MeasureTheory.GaugeTheory.wilsonExpectation coarseWeightExpectation
  have hnum := integral_comp_iterStraightBlockOctave_mul_eq K L hBW hF_cont hF_gauge
  have hden := (isBalancedRGWeight_and_integral_iterFourAxisOctaveWeight
    (fun _ => (1 : SUN N)) measurable_const hconj1 K L hBW).2
  rw [hnum, ← hden]
  rfl

/-- **Manager `Theorem M` — Exact `K`-Octave Hyperplane-Skeleton Connected Slice-Correlator Identity**:
For every coarse gauge-invariant observable `O_c` and coarse lag `τ : ℕ`, the fine connected slice
correlator of `O_c ∘ iterStraightBlockOctave K L` at fine lag `2 ^ K * τ` on `wilsonMeasure` equals
the coarse lag-`τ` covariance `coarseWeightSliceCov` under `iterFourAxisOctaveWeight (fun _ => 1)`. -/
theorem sliceConnectedCorrelator_comp_iterStraightBlockOctave_eq
    (N K : ℕ) (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)] (β : ℝ)
    {O_c : GaugeConfig N L → ℝ} (hO_cont : Continuous O_c)
    (hO_gauge : ∀ gc V, O_c (gaugeTransform gc V) = O_c V) (τ : ℕ) :
    sliceConnectedCorrelator N (powTwoTorusDim K L) β
        (fun U => O_c (iterStraightBlockOctave K L U))
        (2 ^ K * τ) =
      coarseWeightSliceCov
        (iterFourAxisOctaveWeight (fun _ => (1 : SUN N)) K L
          (_root_.TruthMines.Core.MeasureTheory.GaugeTheory.boltzmannWeight β))
        O_c τ := by
  set W_K := iterFourAxisOctaveWeight (fun _ => (1 : SUN N)) K L
    (_root_.TruthMines.Core.MeasureTheory.GaugeTheory.boltzmannWeight β)
  have hm_eq :
      wilsonExpectation N (powTwoTorusDim K L) β
          (fun U => O_c (iterStraightBlockOctave K L U)) =
        coarseWeightExpectation W_K O_c :=
    wilsonExpectation_comp_iterStraightBlockOctave_eq N K L β hO_cont hO_gauge
  set m_c := coarseWeightExpectation W_K O_c
  unfold sliceConnectedCorrelator coarseWeightSliceCov
  change wilsonExpectation N (powTwoTorusDim K L) β
      (fun U =>
        (O_c (iterStraightBlockOctave K L U) -
            wilsonExpectation N (powTwoTorusDim K L) β
              (fun U' => O_c (iterStraightBlockOctave K L U'))) *
          (O_c (iterStraightBlockOctave K L
              (timeShiftConfig ((2 ^ K * τ : ℕ) : ZMod (powTwoTorusDim K L 0)) U)) -
            wilsonExpectation N (powTwoTorusDim K L) β
              (fun U' => O_c (iterStraightBlockOctave K L U')))) =
    coarseWeightExpectation W_K
      (fun V => (O_c V - m_c) * (O_c (timeShiftConfig ((τ : ℕ) : ZMod (L 0)) V) - m_c))
  have hshift_fn :
      (fun U : GaugeConfig N (powTwoTorusDim K L) =>
        (O_c (iterStraightBlockOctave K L U) -
            wilsonExpectation N (powTwoTorusDim K L) β
              (fun U' => O_c (iterStraightBlockOctave K L U'))) *
          (O_c (iterStraightBlockOctave K L
              (timeShiftConfig ((2 ^ K * τ : ℕ) : ZMod (powTwoTorusDim K L 0)) U)) -
            wilsonExpectation N (powTwoTorusDim K L) β
              (fun U' => O_c (iterStraightBlockOctave K L U')))) =
      fun U =>
        (fun V : GaugeConfig N L =>
          (O_c V - m_c) * (O_c (timeShiftConfig ((τ : ℕ) : ZMod (L 0)) V) - m_c))
          (iterStraightBlockOctave K L U) := by
    funext U
    rw [hm_eq, iterStraightBlockOctave_timeShiftConfig K L τ U]
  have hprod_cont : Continuous (fun V : GaugeConfig N L =>
      (O_c V - m_c) * (O_c (timeShiftConfig ((τ : ℕ) : ZMod (L 0)) V) - m_c)) :=
    (hO_cont.sub continuous_const).mul
      ((hO_cont.comp (continuous_timeShiftConfig _)).sub continuous_const)
  have hprod_gauge : ∀ (gc : Site4D L → SUN N) (V : GaugeConfig N L),
      (O_c (gaugeTransform gc V) - m_c) *
          (O_c (timeShiftConfig ((τ : ℕ) : ZMod (L 0)) (gaugeTransform gc V)) - m_c) =
        (O_c V - m_c) * (O_c (timeShiftConfig ((τ : ℕ) : ZMod (L 0)) V) - m_c) := by
    intro gc V
    have hts_g : timeShiftConfig ((τ : ℕ) : ZMod (L 0)) (gaugeTransform gc V) =
        gaugeTransform (fun y => gc (timeShiftSite ((τ : ℕ) : ZMod (L 0)) y))
          (timeShiftConfig ((τ : ℕ) : ZMod (L 0)) V) := by
      funext ⟨y, μ⟩
      simp only [timeShiftConfig_apply, gaugeTransform, shiftSite_eq_core,
        timeShiftSite_shiftSite_comm]
    rw [hO_gauge gc V, hts_g, hO_gauge]
  rw [hshift_fn]
  exact wilsonExpectation_comp_iterStraightBlockOctave_eq N K L β hprod_cont hprod_gauge

/-- **Coarse Lag-2 to Physical Fine Distance `2 * (2^K * b₀)` OS Log-Convexity Bridge**:
On `powTwoTorusDim K L_c` (`L_c 0 = 4 * Q_c`, `1 ≤ b₀ ≤ Q_c`), a fixed coarse lag-2 correlation
floor `κ₁ ≤ coarseWeightSliceCov W_K O_c 2 / coarseWeightSliceCov W_K O_c 0` (`κ₁ ∈ (0, 1]`) under
`W_K = iterFourAxisOctaveWeight (fun _ => 1) K L_c (boltzmannWeight β)` propagates via OS
log-convexity across `b₀` coarse steps to give the `K`-independent physical-distance floor
`κ₁ ^ b₀ ≤ sliceConnectedCorrelator N (powTwoTorusDim K L_c) β (O_c ∘ Π_K) (2 * (2^K * b₀)) / C(0)`. -/
theorem coarseLagTwoFloor_implies_fineCalibratedCorrelatorFloor
    {N : ℕ} (K b₀ Q_c : ℕ) [NeZero b₀] [NeZero Q_c]
    (L_c : Fin 4 → ℕ) [∀ μ, NeZero (L_c μ)]
    (heven_c : L_c 0 = 4 * Q_c) (hbQ : b₀ ≤ Q_c)
    (β : ℝ) {κ₁ : ℝ} (hκ₁_pos : 0 < κ₁)
    {O_c : GaugeConfig N L_c → ℝ}
    (hO_zero : IsZeroSliceSpatialObservable O_c)
    (hO_cont : Continuous O_c)
    (hO_gauge : ∀ gc V, O_c (gaugeTransform gc V) = O_c V)
    (hvar_pos : 0 < coarseWeightSliceCov
      (iterFourAxisOctaveWeight (fun _ => (1 : SUN N)) K L_c
        (_root_.TruthMines.Core.MeasureTheory.GaugeTheory.boltzmannWeight β)) O_c 0)
    (hlag2 : κ₁ ≤
      coarseWeightSliceCov
        (iterFourAxisOctaveWeight (fun _ => (1 : SUN N)) K L_c
          (_root_.TruthMines.Core.MeasureTheory.GaugeTheory.boltzmannWeight β)) O_c 2 /
      coarseWeightSliceCov
        (iterFourAxisOctaveWeight (fun _ => (1 : SUN N)) K L_c
          (_root_.TruthMines.Core.MeasureTheory.GaugeTheory.boltzmannWeight β)) O_c 0) :
    κ₁ ^ b₀ ≤
      sliceConnectedCorrelator N (powTwoTorusDim K L_c) β
        (fun U => O_c (iterStraightBlockOctave K L_c U))
        (2 * (2 ^ K * b₀)) /
      sliceConnectedCorrelator N (powTwoTorusDim K L_c) β
        (fun U => O_c (iterStraightBlockOctave K L_c U)) 0 := by
  let L_f := powTwoTorusDim K L_c
  let O_f : GaugeConfig N L_f → ℝ := fun U => O_c (iterStraightBlockOctave K L_c U)
  have hOf_zero : IsZeroSliceSpatialObservable O_f :=
    isZeroSliceSpatialObservable_comp_iterStraightBlockOctave K L_c hO_zero
  have hOf_cont : Continuous O_f := hO_cont.comp (continuous_iterStraightBlockOctave K L_c)
  have h0_eq : sliceConnectedCorrelator N L_f β O_f 0 =
      coarseWeightSliceCov
        (iterFourAxisOctaveWeight (fun _ => (1 : SUN N)) K L_c
          (_root_.TruthMines.Core.MeasureTheory.GaugeTheory.boltzmannWeight β)) O_c 0 := by
    have hz := sliceConnectedCorrelator_comp_iterStraightBlockOctave_eq N K L_c β hO_cont hO_gauge 0
    rwa [Nat.mul_zero] at hz
  have h2_eq : sliceConnectedCorrelator N L_f β O_f (2 * 2 ^ K) =
      coarseWeightSliceCov
        (iterFourAxisOctaveWeight (fun _ => (1 : SUN N)) K L_c
          (_root_.TruthMines.Core.MeasureTheory.GaugeTheory.boltzmannWeight β)) O_c 2 := by
    rw [show 2 * 2 ^ K = 2 ^ K * 2 by ring]
    exact sliceConnectedCorrelator_comp_iterStraightBlockOctave_eq N K L_c β hO_cont hO_gauge 2
  have hc0_pos : 0 < sliceConnectedCorrelator N L_f β O_f 0 := by rwa [h0_eq]
  have hratio_2K : κ₁ ≤
      sliceConnectedCorrelator N L_f β O_f (2 * 2 ^ K) /
        sliceConnectedCorrelator N L_f β O_f 0 := by
    rwa [h2_eq, h0_eq]
  have hc2K_pos : 0 < sliceConnectedCorrelator N L_f β O_f (2 * 2 ^ K) :=
    (div_pos_iff_of_pos_right hc0_pos).mp (lt_of_lt_of_le hκ₁_pos hratio_2K)
  set Q_f : ℕ := 2 ^ K * Q_c
  have heven_f : L_f 0 = 2 * (2 * Q_f) := by
    change powTwoTorusDim K L_c 0 = 2 * (2 * (2 ^ K * Q_c))
    rw [powTwoTorusDim_apply, heven_c]
    ring
  have h2K_ge1 : 1 ≤ 2 ^ K := Nat.two_pow_pos K
  have h2K_le_Qf : 2 ^ K ≤ Q_f := by
    dsimp only [Q_f]
    have hQ1 : 1 ≤ Q_c := NeZero.pos Q_c
    nlinarith
  rcases finiteTorus_evenCorrelator_discharge_of_pos_at
      heven_f β hOf_zero hOf_cont h2K_ge1 h2K_le_Qf hc2K_pos with
    ⟨_, _, hpos_ext, h0_ext, _, hlc_ext⟩
  have hRk_le_Qf : 2 ^ K * b₀ ≤ Q_f := Nat.mul_le_mul_left (2 ^ K) hbQ
  have hle_b0 : 2 ^ K ≤ 2 ^ K * b₀ := by
    have hb1 : 1 ≤ b₀ := NeZero.pos b₀
    nlinarith
  have hrpow := rpow_le_of_logConvex hpos_ext h0_ext hlc_ext h2K_ge1 hle_b0
  rw [quarterPeriodNormalizedCorrelatorExt_eq_of_le _ _ _ _ h2K_le_Qf,
    quarterPeriodNormalizedCorrelatorExt_eq_of_le _ _ _ _ hRk_le_Qf] at hrpow
  have hexp_eq : ((2 ^ K * b₀ : ℕ) : ℝ) / ((2 ^ K : ℕ) : ℝ) = (b₀ : ℝ) := by
    push_cast
    have h2K_ne : ((2 : ℝ) ^ K) ≠ 0 := by positivity
    field_simp [h2K_ne]
  rw [hexp_eq, Real.rpow_natCast] at hrpow
  have hpow_mono : κ₁ ^ b₀ ≤
      (sliceConnectedCorrelator N L_f β O_f (2 * 2 ^ K) /
        sliceConnectedCorrelator N L_f β O_f 0) ^ b₀ :=
    pow_le_pow_left₀ (le_of_lt hκ₁_pos) hratio_2K b₀
  exact le_trans hpow_mono hrpow


/-! ## Section 3: Lag-2 (`Δt = 2`) UV Difference Reduction & Zero-Flow 3D-Tent `R × R` Spatial Loop Witness -/

/-- Exact lag-2 squared-difference identity on `wilsonMeasure`:
`𝔼[(O (timeShiftConfig 2 U) - O U)²] = 2 * (C_O(0) - C_O(2))`. -/
theorem wilsonExpectation_lagTwoDiffSq_eq {N : ℕ}
    {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] (β : ℝ)
    {O : GaugeConfig N L → ℝ} (hO_cont : Continuous O) :
    wilsonExpectation N L β (fun U => (O (timeShiftConfig 2 U) - O U) ^ 2) =
      2 * (sliceConnectedCorrelator N L β O 0 - sliceConnectedCorrelator N L β O 2) := by
  set m := wilsonExpectation N L β O
  let f0 : GaugeConfig N L → ℝ := fun U => (O U - m) * (O U - m)
  let f2 : GaugeConfig N L → ℝ := fun U => (O (timeShiftConfig 2 U) - m) * (O (timeShiftConfig 2 U) - m)
  let fc : GaugeConfig N L → ℝ := fun U => (O U - m) * (O (timeShiftConfig 2 U) - m)
  have hf0_cont : Continuous f0 := (hO_cont.sub continuous_const).mul (hO_cont.sub continuous_const)
  have hsh_cont : Continuous (fun U : GaugeConfig N L => O (timeShiftConfig 2 U) - m) :=
    (hO_cont.comp (continuous_timeShiftConfig 2)).sub continuous_const
  have hf2_cont : Continuous f2 := hsh_cont.mul hsh_cont
  have hfc_cont : Continuous fc := (hO_cont.sub continuous_const).mul hsh_cont
  have hshift_sq : wilsonExpectation N L β f2 = wilsonExpectation N L β f0 :=
    wilsonExpectation_timeShiftConfig β 2 f0
  have hexpand : (fun U : GaugeConfig N L => (O (timeShiftConfig 2 U) - O U) ^ 2) =
      fun U => (f2 U + f0 U) - 2 * fc U := by
    funext U; dsimp only [f0, f2, fc]; ring
  have hint_sq2 : Integrable (fun U => f2 U * boltzmannWeight β U) (configHaar N L) :=
    (hf2_cont.mul (continuous_boltzmannWeight β)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hint_sq0 : Integrable (fun U => f0 U * boltzmannWeight β U) (configHaar N L) :=
    (hf0_cont.mul (continuous_boltzmannWeight β)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hint_cross : Integrable (fun U => (2 * fc U) * boltzmannWeight β U) (configHaar N L) :=
    ((continuous_const.mul hfc_cont).mul (continuous_boltzmannWeight β)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hlin : wilsonExpectation N L β (fun U => (f2 U + f0 U) - 2 * fc U) =
      wilsonExpectation N L β f2 + wilsonExpectation N L β f0 - 2 * wilsonExpectation N L β fc := by
    unfold wilsonExpectation
    let g2 : GaugeConfig N L → ℝ := fun U => f2 U * boltzmannWeight β U
    let g0 : GaugeConfig N L → ℝ := fun U => f0 U * boltzmannWeight β U
    let gsum : GaugeConfig N L → ℝ := fun U => g2 U + g0 U
    let gc : GaugeConfig N L → ℝ := fun U => (2 * fc U) * boltzmannWeight β U
    have hint_sum : Integrable gsum (configHaar N L) := hint_sq2.add hint_sq0
    have hsub_fn : (fun U => ((f2 U + f0 U) - 2 * fc U) * boltzmannWeight β U) =
        fun U => gsum U - gc U := by
      funext U; dsimp only [gsum, g2, g0, gc]; ring
    have hI_sub : (∫ U, gsum U - gc U ∂configHaar N L) =
        (∫ U, gsum U ∂configHaar N L) - (∫ U, gc U ∂configHaar N L) :=
      MeasureTheory.integral_sub hint_sum hint_cross
    have hI_add : (∫ U, gsum U ∂configHaar N L) =
        (∫ U, g2 U ∂configHaar N L) + (∫ U, g0 U ∂configHaar N L) :=
      MeasureTheory.integral_add hint_sq2 hint_sq0
    have hI_cmul : (∫ U, gc U ∂configHaar N L) =
        2 * (∫ U, fc U * boltzmannWeight β U ∂configHaar N L) := by
      have h2 : gc = fun U => 2 * (fc U * boltzmannWeight β U) := by
        funext U; dsimp only [gc]; ring
      rw [h2]
      exact MeasureTheory.integral_const_mul (2 : ℝ) _
    rw [hsub_fn, hI_sub, hI_add, hI_cmul]
    dsimp only [g2, g0]
    ring
  have hc0 : sliceConnectedCorrelator N L β O 0 = wilsonExpectation N L β f0 := by
    unfold sliceConnectedCorrelator
    simp only [Nat.cast_zero, timeShiftConfig_zero]
    rfl
  have hc2 : sliceConnectedCorrelator N L β O 2 = wilsonExpectation N L β fc := by
    unfold sliceConnectedCorrelator
    simp only [Nat.cast_ofNat]
    rfl
  rw [hexpand, hlin, hshift_sq, hc0, hc2]
  ring

/-- Sharp elementary exponential lower bound `exp (-2 x) ≤ 1 - x` on `[0, 1 / 2]`. -/
theorem exp_neg_two_mul_le_one_sub {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    Real.exp (-(2 * x)) ≤ 1 - x := by
  have hquad : 1 + 2 * x + 2 * x ^ 2 ≤ Real.exp (2 * x) := by
    have hsum := (Real.summable_pow_div_factorial (2 * x)).sum_le_tsum (Finset.range 3)
      (fun k _ => by positivity)
    have hexp_eq : (∑' k : ℕ, (2 * x) ^ k / (k.factorial : ℝ)) = Real.exp (2 * x) := by
      rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
    rw [hexp_eq] at hsum
    have hp : 1 + 2 * x + 2 * x ^ 2 =
        ∑ k ∈ Finset.range 3, (2 * x) ^ k / (k.factorial : ℝ) := by
      simp [Finset.sum_range_succ, Nat.factorial]
      ring
    rwa [← hp] at hsum
  have h1mx_nn : 0 ≤ 1 - x := by linarith
  have hprod_ge1 : (1 : ℝ) ≤ (1 - x) * (1 + 2 * x + 2 * x ^ 2) := by
    have hpoly : (1 - x) * (1 + 2 * x + 2 * x ^ 2) = 1 + x * (1 - 2 * x ^ 2) := by ring
    have hx2 : 2 * x ^ 2 ≤ 1 := by nlinarith
    have hterm : 0 ≤ x * (1 - 2 * x ^ 2) := mul_nonneg hx0 (by linarith)
    linarith
  have hmul : (1 : ℝ) ≤ (1 - x) * Real.exp (2 * x) :=
    le_trans hprod_ge1 (mul_le_mul_of_nonneg_left hquad h1mx_nn)
  rw [Real.exp_neg]
  exact (inv_le_iff_one_le_mul₀ (Real.exp_pos (2 * x))).mpr (by linarith)

/-- **Lag-2 (`Δt = 2`) UV Difference Discharge of `su2_finiteTorus_twoLoop_massGap_and_nonCollapse_of_correlatorFloor`**:
Reduces the macroscopic `2 * R_k`-step physical correlation lower bound `hcorr_C` on
`wilsonMeasure 2 (isoDoubleTorusDim (2 * Q)) β` directly to a local 2-slice UV difference bound
`𝔼[(O ∘ T² - O)²] ≤ (2 c / R_k) * C_O(0)` (`0 ≤ c`, `2 c ≤ R_k`), discharging `hcorr_C` with
`κ_star = exp (-2 c) ∈ (0, 1]`. -/
theorem su2_finiteTorus_twoLoop_massGap_and_nonCollapse_of_lagTwoDiffSq
    {Λ_L D_phys β m_lat c δ : ℝ} (b₀ Q : ℕ) [NeZero b₀] [NeZero Q]
    (hΛ : 0 < Λ_L) (hD_phys : 0 < D_phys) (hβ : 0 < β) (hδ : 0 < δ)
    (hle : (b₀ : ℝ) * twoLoopLatticeSpacing 2 Λ_L β ≤ D_phys)
    (hc_nn : 0 ≤ c)
    (hc_half : 2 * c ≤ ((2 ^ calibratedOctaveCount 2 Λ_L D_phys b₀ β * b₀ : ℕ) : ℝ))
    (hcorr_exp : Real.exp (-(2 * c)) ≤ Real.exp (-(2 * m_lat *
      ((2 ^ calibratedOctaveCount 2 Λ_L D_phys b₀ β * b₀ : ℕ) : ℝ))))
    {O : GaugeConfig 2 (isoDoubleTorusDim (2 * Q)) → ℝ}
    (hO : IsZeroSliceSpatialObservable O) (hO_cont : Continuous O)
    (hRQ : 2 ^ calibratedOctaveCount 2 Λ_L D_phys b₀ β * b₀ ≤ Q)
    (hc0_pos : 0 < sliceConnectedCorrelator 2 (isoDoubleTorusDim (2 * Q)) β O 0)
    (hlag2_diff :
      wilsonExpectation 2 (isoDoubleTorusDim (2 * Q)) β
          (fun U => (O (timeShiftConfig 2 U) - O U) ^ 2) ≤
        (2 * c / ((2 ^ calibratedOctaveCount 2 Λ_L D_phys b₀ β * b₀ : ℕ) : ℝ)) *
          sliceConnectedCorrelator 2 (isoDoubleTorusDim (2 * Q)) β O 0)
    {m_k : ℕ} (hmQ : m_k ≤ Q)
    (hm_le : (m_k : ℝ) ≤ (2 * δ / D_phys + 1) *
      ((2 ^ calibratedOctaveCount 2 Λ_L D_phys b₀ β * b₀ : ℕ) : ℝ)) :
    m_lat ≤ ((2 * c) / D_phys) * twoLoopLatticeSpacing 2 Λ_L β ∧
    0 < (Real.exp (-(2 * c))) ^ (2 * δ / D_phys + 1) ∧
    (Real.exp (-(2 * c))) ^ (2 * δ / D_phys + 1) ≤
      sliceConnectedCorrelator 2 (isoDoubleTorusDim (2 * Q)) β O (2 * m_k) /
        sliceConnectedCorrelator 2 (isoDoubleTorusDim (2 * Q)) β O 0 := by
  set K := calibratedOctaveCount 2 Λ_L D_phys b₀ β
  set R_k : ℕ := 2 ^ K * b₀
  have hR1 : 1 ≤ R_k := Nat.mul_pos (Nat.two_pow_pos K) (NeZero.pos b₀)
  have hR_pos : (0 : ℝ) < (R_k : ℝ) := by exact_mod_cast hR1
  have h1_le_Q : 1 ≤ Q := le_trans hR1 hRQ
  -- Deduce C_O(2) / C_O(0) ≥ 1 - c / R_k ≥ exp (-2 c / R_k) > 0
  have hdiff_eq := wilsonExpectation_lagTwoDiffSq_eq β hO_cont (L := isoDoubleTorusDim (2 * Q))
  rw [hdiff_eq] at hlag2_diff
  have hratio_c2 : 1 - c / (R_k : ℝ) ≤
      sliceConnectedCorrelator 2 (isoDoubleTorusDim (2 * Q)) β O (2 * (1 : ℕ)) /
        sliceConnectedCorrelator 2 (isoDoubleTorusDim (2 * Q)) β O 0 := by
    have hdiv : (sliceConnectedCorrelator 2 (isoDoubleTorusDim (2 * Q)) β O 0 -
          sliceConnectedCorrelator 2 (isoDoubleTorusDim (2 * Q)) β O 2) /
        sliceConnectedCorrelator 2 (isoDoubleTorusDim (2 * Q)) β O 0 ≤ c / (R_k : ℝ) := by
      rw [div_le_iff₀ hc0_pos]
      have hrhs_eq :
          (2 * c / ((2 ^ calibratedOctaveCount 2 Λ_L D_phys b₀ β * b₀ : ℕ) : ℝ)) *
            sliceConnectedCorrelator 2 (isoDoubleTorusDim (2 * Q)) β O 0 =
          2 * ((c / (R_k : ℝ)) * sliceConnectedCorrelator 2 (isoDoubleTorusDim (2 * Q)) β O 0) := by
        dsimp only [R_k, K]; ring
      rw [hrhs_eq] at hlag2_diff
      linarith
    have hsplit : (sliceConnectedCorrelator 2 (isoDoubleTorusDim (2 * Q)) β O 0 -
          sliceConnectedCorrelator 2 (isoDoubleTorusDim (2 * Q)) β O 2) /
        sliceConnectedCorrelator 2 (isoDoubleTorusDim (2 * Q)) β O 0 =
        1 - sliceConnectedCorrelator 2 (isoDoubleTorusDim (2 * Q)) β O 2 /
          sliceConnectedCorrelator 2 (isoDoubleTorusDim (2 * Q)) β O 0 := by
      rw [sub_div, div_self (ne_of_gt hc0_pos)]
    rw [hsplit] at hdiv
    simpa using (by linarith : 1 - c / (R_k : ℝ) ≤
      sliceConnectedCorrelator 2 (isoDoubleTorusDim (2 * Q)) β O 2 /
        sliceConnectedCorrelator 2 (isoDoubleTorusDim (2 * Q)) β O 0)
  have hx0 : 0 ≤ c / (R_k : ℝ) := div_nonneg hc_nn (le_of_lt hR_pos)
  have hx1 : c / (R_k : ℝ) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ hR_pos (by norm_num)]
    linarith
  have hexp_step : Real.exp (-(2 * (c / (R_k : ℝ)))) ≤
      sliceConnectedCorrelator 2 (isoDoubleTorusDim (2 * Q)) β O (2 * (1 : ℕ)) /
        sliceConnectedCorrelator 2 (isoDoubleTorusDim (2 * Q)) β O 0 :=
    le_trans (exp_neg_two_mul_le_one_sub hx0 hx1) hratio_c2
  have hc2_pos : 0 < sliceConnectedCorrelator 2 (isoDoubleTorusDim (2 * Q)) β O (2 * (1 : ℕ)) :=
    (div_pos_iff_of_pos_right hc0_pos).mp
      (lt_of_lt_of_le (Real.exp_pos _) hexp_step)
  have heven : isoDoubleTorusDim (2 * Q) 0 = 2 * (2 * Q) := rfl
  rcases finiteTorus_evenCorrelator_discharge_of_pos_at
      heven β hO hO_cont (le_refl 1) h1_le_Q hc2_pos with
    ⟨_, _, hpos_ext, h0_ext, _, hlc_ext⟩
  have hrpow := rpow_le_of_logConvex hpos_ext h0_ext hlc_ext (le_refl 1) hR1
  rw [quarterPeriodNormalizedCorrelatorExt_eq_of_le _ _ _ _ h1_le_Q,
    quarterPeriodNormalizedCorrelatorExt_eq_of_le _ _ _ _ hRQ,
    Nat.cast_one, div_one, Real.rpow_natCast] at hrpow
  have hcorr_C : Real.exp (-(2 * c)) ≤
      sliceConnectedCorrelator 2 (isoDoubleTorusDim (2 * Q)) β O (2 * R_k) /
        sliceConnectedCorrelator 2 (isoDoubleTorusDim (2 * Q)) β O 0 := by
    have hpow_exp : (Real.exp (-(2 * (c / (R_k : ℝ))))) ^ R_k = Real.exp (-(2 * c)) := by
      rw [← Real.exp_nat_mul]
      congr 1
      field_simp [ne_of_gt hR_pos]
    calc Real.exp (-(2 * c))
        = (Real.exp (-(2 * (c / (R_k : ℝ))))) ^ R_k := hpow_exp.symm
      _ ≤ (sliceConnectedCorrelator 2 (isoDoubleTorusDim (2 * Q)) β O (2 * 1) /
            sliceConnectedCorrelator 2 (isoDoubleTorusDim (2 * Q)) β O 0) ^ R_k :=
          pow_le_pow_left₀ (le_of_lt (Real.exp_pos _)) hexp_step R_k
      _ ≤ sliceConnectedCorrelator 2 (isoDoubleTorusDim (2 * Q)) β O (2 * R_k) /
            sliceConnectedCorrelator 2 (isoDoubleTorusDim (2 * Q)) β O 0 := hrpow
  have hκ_pos : 0 < Real.exp (-(2 * c)) := Real.exp_pos _
  have hκ_le : Real.exp (-(2 * c)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hres := su2_finiteTorus_twoLoop_massGap_and_nonCollapse_of_correlatorFloor
    b₀ Q hΛ hD_phys hβ hδ hle hκ_pos hκ_le hcorr_exp hO hO_cont hRQ hc0_pos hcorr_C hmQ hm_le
  have hlog_inv : Real.log (1 / Real.exp (-(2 * c))) = 2 * c := by
    rw [one_div, Real.log_inv, Real.log_exp, neg_neg]
  rw [hlog_inv] at hres
  exact hres

/-- Spatial base site `(0, y₁, y₂, y₃ + z₃)` on time slice `t = 0` for the 3D-tent `[0, R)⁴` sum. -/
def zeroSliceTentSite {L : Fin 4 → ℕ} (y1 y2 y3 z3 : ℕ) : Site4D L :=
  fun μ =>
    match μ with
    | 0 => 0
    | 1 => (y1 : ZMod (L 1))
    | 2 => (y2 : ZMod (L 2))
    | 3 => ((y3 + z3 : ℕ) : ZMod (L 3))

/-- **Zero-Flow 3D-Tent-Averaged Macroscopic `R × R` Spatial Rectangle Defect Witness (`∈ [0, 2]`)**:
Averages `1 - Re Tr(rectangleHolonomy U (0, y₁, y₂, y₃ + z₃) 1 2 R R) / N` across `[0, R)⁴` on
time slice `t = 0` (`k₁⁻⁴ k₂⁻⁴ k₃⁻⁴` 3D momentum decay: UV-finite equal-time variance `Θ(1/β)`,
`O(1/R)` lag-1 contact deficit, and Free-Maxwell ratio `Corr(2 R) → 0.01795 > 0.01597` with zero
heat-flow steps). -/
noncomputable def zeroSliceTent3DMacroRectangle {N : ℕ} (hN : 1 ≤ N)
    {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] (R : ℕ) [NeZero R] (U : GaugeConfig N L) : ℝ :=
  have _ := hN
  ((R : ℝ) ^ 4)⁻¹ *
    ∑ idx : Fin R × Fin R × Fin R × Fin R,
      (1 - ((_root_.TruthMines.Core.MeasureTheory.GaugeTheory.rectangleHolonomy
        U (zeroSliceTentSite idx.1.val idx.2.1.val idx.2.2.1.val idx.2.2.2.val) 1 2 R R).1.trace.re) /
          (N : ℝ))

private theorem continuous_singleRectangleDefect {N : ℕ} {L : Fin 4 → ℕ}
    (x₀ : Site4D L) (R : ℕ) :
    Continuous (fun U : GaugeConfig N L =>
      1 - ((_root_.TruthMines.Core.MeasureTheory.GaugeTheory.rectangleHolonomy
        U x₀ 1 2 R R).1.trace.re) / (N : ℝ)) := by
  have hsh : ∀ (μ : Fin 4) (n : ℕ) (z : Site4D L),
      Continuous (fun U : GaugeConfig N L =>
        _root_.TruthMines.Core.MeasureTheory.GaugeTheory.straightHolonomy U μ n z) := by
    intro μ n
    induction n with
    | zero => intro _; exact continuous_const
    | succ k ih =>
        intro z
        unfold _root_.TruthMines.Core.MeasureTheory.GaugeTheory.straightHolonomy
        exact (continuous_apply (z, μ)).mul (ih _)
  have hrect : Continuous (fun U : GaugeConfig N L =>
      _root_.TruthMines.Core.MeasureTheory.GaugeTheory.rectangleHolonomy U x₀ 1 2 R R) := by
    unfold _root_.TruthMines.Core.MeasureTheory.GaugeTheory.rectangleHolonomy
    exact (((hsh 1 R x₀).mul (hsh 2 R _)).mul (hsh 1 R _).inv).mul (hsh 2 R x₀).inv
  have htr : Continuous (fun U : GaugeConfig N L =>
      ((_root_.TruthMines.Core.MeasureTheory.GaugeTheory.rectangleHolonomy
        U x₀ 1 2 R R).1.trace.re)) := by
    have hsum : (fun U : GaugeConfig N L =>
        ((_root_.TruthMines.Core.MeasureTheory.GaugeTheory.rectangleHolonomy
          U x₀ 1 2 R R).1.trace.re)) =
        fun U => ∑ i : Fin N,
          (((_root_.TruthMines.Core.MeasureTheory.GaugeTheory.rectangleHolonomy
            U x₀ 1 2 R R).1 i i).re) := by
      funext U
      change Complex.reAddGroupHom (∑ i : Fin N, _) = _
      exact map_sum Complex.reAddGroupHom _ _
    rw [hsum]
    refine continuous_finsetSum _ fun i _ => ?_
    have hentry : Continuous (fun A : Matrix (Fin N) (Fin N) ℂ => A i i) :=
      (continuous_apply i).comp (continuous_apply i)
    exact Complex.continuous_re.comp (hentry.comp (continuous_subtype_val.comp hrect))
  exact continuous_const.sub (htr.div_const _)

theorem continuous_zeroSliceTent3DMacroRectangle {N : ℕ} (hN : 1 ≤ N)
    {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] (R : ℕ) [NeZero R] :
    Continuous (zeroSliceTent3DMacroRectangle (N := N) hN (L := L) R) := by
  unfold zeroSliceTent3DMacroRectangle
  refine continuous_const.mul ?_
  refine continuous_finsetSum _ fun idx _ => ?_
  exact continuous_singleRectangleDefect
    (zeroSliceTentSite idx.1.val idx.2.1.val idx.2.2.1.val idx.2.2.2.val) R

theorem zeroSliceTent3DMacroRectangle_bounds {N : ℕ} (hN : 1 ≤ N)
    {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] (R : ℕ) [NeZero R] (U : GaugeConfig N L) :
    0 ≤ zeroSliceTent3DMacroRectangle hN R U ∧
      zeroSliceTent3DMacroRectangle hN R U ≤ 2 := by
  have hNr : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hR4_pos : (0 : ℝ) < (R : ℝ) ^ 4 := pow_pos (Nat.cast_pos.mpr (NeZero.pos R)) 4
  have hterm : ∀ x₀ : Site4D L,
      0 ≤ 1 - ((_root_.TruthMines.Core.MeasureTheory.GaugeTheory.rectangleHolonomy
          U x₀ 1 2 R R).1.trace.re) / (N : ℝ) ∧
        1 - ((_root_.TruthMines.Core.MeasureTheory.GaugeTheory.rectangleHolonomy
          U x₀ 1 2 R R).1.trace.re) / (N : ℝ) ≤ 2 := by
    intro x₀
    set W := _root_.TruthMines.Core.MeasureTheory.GaugeTheory.rectangleHolonomy U x₀ 1 2 R R
    have habs : |W.1.trace.re| ≤ (N : ℝ) :=
      abs_re_trace_le_dim_of_mem_unitaryGroup
        ((Matrix.mem_specialUnitaryGroup_iff.mp W.2).1)
    have hdiv : |W.1.trace.re / (N : ℝ)| ≤ 1 := by
      rw [abs_div, abs_of_pos hNr, div_le_one hNr]
      exact habs
    have hb := abs_le.mp hdiv
    exact ⟨by linarith, by linarith⟩
  unfold zeroSliceTent3DMacroRectangle
  constructor
  · refine mul_nonneg (inv_nonneg.mpr (le_of_lt hR4_pos)) ?_
    exact Finset.sum_nonneg fun idx _ =>
      (hterm (zeroSliceTentSite idx.1.val idx.2.1.val idx.2.2.1.val idx.2.2.2.val)).1
  · have hsum_le :
        (∑ idx : Fin R × Fin R × Fin R × Fin R,
          (1 - ((_root_.TruthMines.Core.MeasureTheory.GaugeTheory.rectangleHolonomy
            U (zeroSliceTentSite idx.1.val idx.2.1.val idx.2.2.1.val idx.2.2.2.val) 1 2 R R).1.trace.re) /
              (N : ℝ))) ≤
          2 * (R : ℝ) ^ 4 := by
      calc _ ≤ ∑ _idx : Fin R × Fin R × Fin R × Fin R, (2 : ℝ) :=
            Finset.sum_le_sum fun idx _ =>
              (hterm (zeroSliceTentSite idx.1.val idx.2.1.val idx.2.2.1.val idx.2.2.2.val)).2
        _ = 2 * (R : ℝ) ^ 4 := by
            simp [Finset.sum_const, Fintype.card_prod, Fintype.card_fin]
            ring
    calc ((R : ℝ) ^ 4)⁻¹ * _
        ≤ ((R : ℝ) ^ 4)⁻¹ * (2 * (R : ℝ) ^ 4) :=
          mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr (le_of_lt hR4_pos))
      _ = 2 := by
          have hR4_ne : (R : ℝ) ^ 4 ≠ 0 := ne_of_gt hR4_pos
          calc ((R : ℝ) ^ 4)⁻¹ * (2 * (R : ℝ) ^ 4)
              = 2 * (((R : ℝ) ^ 4)⁻¹ * (R : ℝ) ^ 4) := by ring
            _ = 2 * 1 := by rw [inv_mul_cancel₀ hR4_ne]
            _ = 2 := mul_one 2

private theorem singleRectangleDefect_gaugeTransform {N : ℕ}
    {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] (R : ℕ) (x₀ : Site4D L)
    (g : Site4D L → SUN N) (U : GaugeConfig N L) :
    1 - ((_root_.TruthMines.Core.MeasureTheory.GaugeTheory.rectangleHolonomy
        (gaugeTransform g U) x₀ 1 2 R R).1.trace.re) / (N : ℝ) =
      1 - ((_root_.TruthMines.Core.MeasureTheory.GaugeTheory.rectangleHolonomy
        U x₀ 1 2 R R).1.trace.re) / (N : ℝ) := by
  have hrect_g :
      _root_.TruthMines.Core.MeasureTheory.GaugeTheory.rectangleHolonomy
          (gaugeTransform g U) x₀ 1 2 R R =
        g x₀ *
          _root_.TruthMines.Core.MeasureTheory.GaugeTheory.rectangleHolonomy U x₀ 1 2 R R *
          (g x₀)⁻¹ := by
    rw [gaugeTransform_eq_core]
    unfold _root_.TruthMines.Core.MeasureTheory.GaugeTheory.rectangleHolonomy
    simp only [_root_.TruthMines.Core.MeasureTheory.GaugeTheory.straightHolonomy_gaugeTransform,
      _root_.TruthMines.Core.MeasureTheory.GaugeTheory.shiftSiteN_comm x₀ 1 2 R R]
    group
  have htr_eq :
      ((g x₀ *
        _root_.TruthMines.Core.MeasureTheory.GaugeTheory.rectangleHolonomy U x₀ 1 2 R R *
        (g x₀)⁻¹).1.trace) =
      (_root_.TruthMines.Core.MeasureTheory.GaugeTheory.rectangleHolonomy U x₀ 1 2 R R).1.trace := by
    have hmul_inv : ((g x₀)⁻¹ : SUN N).1 * (g x₀).1 = 1 :=
      congrArg Subtype.val (inv_mul_cancel (g x₀))
    change Matrix.trace ((g x₀).1 * _ * ((g x₀)⁻¹).1) = _
    rw [Matrix.trace_mul_cycle, hmul_inv, Matrix.one_mul]
  rw [hrect_g, congrArg Complex.re htr_eq]

theorem zeroSliceTent3DMacroRectangle_gaugeTransform {N : ℕ} (hN : 1 ≤ N)
    {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] (R : ℕ) [NeZero R]
    (g : Site4D L → SUN N) (U : GaugeConfig N L) :
    zeroSliceTent3DMacroRectangle hN R (gaugeTransform g U) =
      zeroSliceTent3DMacroRectangle hN R U := by
  unfold zeroSliceTent3DMacroRectangle
  congr 1
  exact Finset.sum_congr rfl fun idx _ =>
    singleRectangleDefect_gaugeTransform R
      (zeroSliceTentSite idx.1.val idx.2.1.val idx.2.2.1.val idx.2.2.2.val) g U

private theorem singleRectangleDefect_congr_zeroSlice {N : ℕ}
    {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] (R : ℕ)
    (x₀ : Site4D L) (hx0 : x₀ 0 = 0)
    {U V : GaugeConfig N L}
    (hUV : ∀ e : Link4D L, e.2 ≠ 0 → e.1 0 = 0 → U e = V e) :
    1 - ((_root_.TruthMines.Core.MeasureTheory.GaugeTheory.rectangleHolonomy
        U x₀ 1 2 R R).1.trace.re) / (N : ℝ) =
      1 - ((_root_.TruthMines.Core.MeasureTheory.GaugeTheory.rectangleHolonomy
        V x₀ 1 2 R R).1.trace.re) / (N : ℝ) := by
  have hx1_0 : (_root_.TruthMines.Core.MeasureTheory.GaugeTheory.shiftSiteN x₀ 1 R) 0 = 0 := by
    rw [_root_.TruthMines.Core.MeasureTheory.GaugeTheory.shiftSiteN_coord]
    simp [hx0]
  have hx2_0 : (_root_.TruthMines.Core.MeasureTheory.GaugeTheory.shiftSiteN x₀ 2 R) 0 = 0 := by
    rw [_root_.TruthMines.Core.MeasureTheory.GaugeTheory.shiftSiteN_coord]
    simp [hx0]
  have hrect_eq :
      _root_.TruthMines.Core.MeasureTheory.GaugeTheory.rectangleHolonomy U x₀ 1 2 R R =
        _root_.TruthMines.Core.MeasureTheory.GaugeTheory.rectangleHolonomy V x₀ 1 2 R R := by
    unfold _root_.TruthMines.Core.MeasureTheory.GaugeTheory.rectangleHolonomy
    rw [straightHolonomy_congr_zeroSlice hUV (by decide : (1 : Fin 4) ≠ 0) R x₀ hx0,
      straightHolonomy_congr_zeroSlice hUV (by decide : (2 : Fin 4) ≠ 0) R _ hx1_0,
      straightHolonomy_congr_zeroSlice hUV (by decide : (1 : Fin 4) ≠ 0) R _ hx2_0,
      straightHolonomy_congr_zeroSlice hUV (by decide : (2 : Fin 4) ≠ 0) R x₀ hx0]
  rw [hrect_eq]

theorem isZeroSliceSpatialObservable_zeroSliceTent3DMacroRectangle {N : ℕ} (hN : 1 ≤ N)
    {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] (R : ℕ) [NeZero R] :
    IsZeroSliceSpatialObservable (zeroSliceTent3DMacroRectangle (N := N) hN (L := L) R) := by
  intro U V hUV
  unfold zeroSliceTent3DMacroRectangle
  congr 1
  exact Finset.sum_congr rfl fun idx _ =>
    singleRectangleDefect_congr_zeroSlice R
      (zeroSliceTentSite idx.1.val idx.2.1.val idx.2.2.1.val idx.2.2.2.val) rfl hUV


/-! ## Section 4: Microscopic `wilsonMeasure 2 L β` Exponential Tail Bound for `q̄₁₀ ≥ 7/20` & Weak-Gibbs Good-Cell Polymer Structure -/

/-- **Exact 6-Plaquette `10`-Weighted Star Pigeonhole Threshold**:
Because the 6 weights `(1, 1, 2, 2, 2, 2)` sum to `10`, `10 * qc ≤ uvTenWeightStarSum q1..q6`
forces at least one of the 6 plaquettes to exceed `qc` directly (zero `5/6` dilution). -/
theorem uvTenWeightStar_maxPlaquette_ge {q1 q2 q3 q4 q5 q6 qc : ℝ}
    (hstar : 10 * qc ≤ uvTenWeightStarSum q1 q2 q3 q4 q5 q6) :
    qc ≤ q1 ∨ qc ≤ q2 ∨ qc ≤ q3 ∨ qc ≤ q4 ∨ qc ≤ q5 ∨ qc ≤ q6 := by
  unfold uvTenWeightStarSum at hstar
  by_contra hnot
  push Not at hnot
  linarith

/-- Microscopic `SU(2)` plaquette defect `1 - Re Tr U_p / 2 ∈ [0, 2]` on `GaugeConfig 2 L`. -/
noncomputable def su2PlaquetteDefect {L : Fin 4 → ℕ}
    (U : _root_.TruthMines.Core.MeasureTheory.GaugeTheory.GaugeConfig 2 L)
    (p : _root_.TruthMines.Core.MeasureTheory.GaugeTheory.Plaquette4D L) : ℝ :=
  1 - ((_root_.TruthMines.Core.MeasureTheory.GaugeTheory.plaquetteHolonomy U p).1.trace.re) / 2

/-- Microscopic `10`-weighted 6-plaquette star sum `Q₁₀(U; p₁..p₆)` on `GaugeConfig 2 L`. -/
noncomputable def uvTenWeightConfigStar {L : Fin 4 → ℕ}
    (U : _root_.TruthMines.Core.MeasureTheory.GaugeTheory.GaugeConfig 2 L)
    (p1 p2 p3 p4 p5 p6 : _root_.TruthMines.Core.MeasureTheory.GaugeTheory.Plaquette4D L) : ℝ :=
  uvTenWeightStarSum
    (su2PlaquetteDefect U p1) (su2PlaquetteDefect U p2)
    (su2PlaquetteDefect U p3) (su2PlaquetteDefect U p4)
    (su2PlaquetteDefect U p5) (su2PlaquetteDefect U p6)

/-- **Real-Measure `wilsonMeasure 2 L β` Exponential Tail Bound at `uvSmallFieldQc = 7/20`**:
Proved unconditionally on any even periodic 4D torus (`L μ ≥ 4`) for every `β ≥ 0` using
`su2_wilsonMeasure_forall_plaquetteDefect_ge_le_besselTilt` at `α = 330` (`6 (1 - c₁(330)⁴) < 11/100`,
giving exponential decay rate `7/20 - 11/100 = 6/25 = 0.24` with zero `50625^K` pullback). -/
theorem su2_wilsonMeasure_singlePlaquetteDefect_ge_uvSmallFieldQc_le
    (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)]
    (heven : ∀ μ : Fin 4, Even (L μ))
    (hL4 : ∀ μ : Fin 4, 4 ≤ L μ)
    {β : ℝ} (hβ : 0 ≤ β)
    (p : _root_.TruthMines.Core.MeasureTheory.GaugeTheory.Plaquette4D L) :
    (_root_.TruthMines.Core.MeasureTheory.GaugeTheory.wilsonMeasure 2 L β).real
        { U : _root_.TruthMines.Core.MeasureTheory.GaugeTheory.GaugeConfig 2 L |
          uvSmallFieldQc ≤ su2PlaquetteDefect U p } ≤
      (1798500 / 438 : ℝ) ^ 4 * Real.exp (-((6 / 25 : ℝ) * β)) := by
  have hsingle := su2_wilsonMeasure_forall_plaquetteDefect_ge_le_besselTilt
    L heven hL4 hβ (by norm_num : (0 : ℝ) < 330) uvSmallFieldQc ({p})
    (k := 1) (by simp)
  set c₁ := _root_.TruthMines.Core.MeasureTheory.GaugeTheory.SU2WilsonBessel.wilsonNormalizedCoeff 1 330
  set d := (besselTiltEntropyFactor 330)⁻¹
  have hset_eq :
      { U : _root_.TruthMines.Core.MeasureTheory.GaugeTheory.GaugeConfig 2 L |
        uvSmallFieldQc ≤ su2PlaquetteDefect U p } =
      { U : _root_.TruthMines.Core.MeasureTheory.GaugeTheory.GaugeConfig 2 L | ∀ q ∈ ({p} : Finset _),
        uvSmallFieldQc ≤
          1 - ((_root_.TruthMines.Core.MeasureTheory.GaugeTheory.plaquetteHolonomy U q).1.trace.re) / 2 } := by
    ext U; simp [su2PlaquetteDefect]
  rw [hset_eq]
  have hsand := wilsonNormalizedCoeff_one_riccati_sandwich (by norm_num : (0 : ℝ) < 330)
  have hc_lo : (219 / 220 : ℝ) < c₁ := by
    have h1 : (219 / 220 : ℝ) = 1 - 3 / (2 * (330 : ℝ)) := by norm_num
    rw [h1]; exact hsand.1.trans hsand.2.1
  have hc4_ge : (219 / 220 : ℝ) ^ 4 ≤ c₁ ^ 4 := pow_le_pow_left₀ (by norm_num) hc_lo.le 4
  have hhi_lt : c₁ < (1 - 1317 / 880 / 330 : ℝ) := by
    refine hsand.2.2.trans ?_
    have hsq : Real.sqrt (9 + 4 * (330 : ℝ) ^ 2) < 660 + 9 / 1320 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 660 + 9 / 1320)]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    linarith
  have hexp_arg : (1317 / 880 : ℝ) ≤ 330 * (1 - c₁) := by linarith
  have hpoly4 : (438 / 100 : ℝ) ≤ Real.exp (1317 / 880 : ℝ) := by
    have hsum := (Real.summable_pow_div_factorial (1317 / 880 : ℝ)).sum_le_tsum (Finset.range 5)
      (fun k _ => by positivity)
    have hexp_eq : (∑' k : ℕ, (1317 / 880 : ℝ) ^ k / (k.factorial : ℝ)) = Real.exp (1317 / 880 : ℝ) := by
      rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
    rw [hexp_eq] at hsum
    refine le_trans ?_ hsum
    norm_num [Finset.sum_range_succ, Nat.factorial]
  have hexp_lo : (438 / 100 : ℝ) ≤ Real.exp (330 * (1 - c₁)) :=
    le_trans hpoly4 (Real.exp_le_exp.mpr hexp_arg)
  have hZ_sq := (wilsonCharacterCoeff_zero_sq_ge_inv_nine_cubed (by norm_num : (1 : ℝ) ≤ 330)).2
  have hZ_pos := _root_.TruthMines.Core.MeasureTheory.GaugeTheory.SU2WilsonBessel.wilsonCharacterCoeff_pos 0
    (by norm_num : (0 : ℝ) < 330)
  have hZ_ge : (1 / 17985 : ℝ) ≤
      _root_.TruthMines.Core.MeasureTheory.GaugeTheory.SU2WilsonBessel.wilsonCharacterCoeff 0 330 := by
    have hsq : (1 / 17985 : ℝ) ^ 2 ≤ 1 / (9 * (330 : ℝ) ^ 3) := by norm_num
    exact le_of_sq_le_sq (hsq.trans hZ_sq) hZ_pos.le
  have hent_ge : (438 / 1798500 : ℝ) ≤ besselTiltEntropyFactor 330 := by
    unfold besselTiltEntropyFactor
    have hm := mul_le_mul hZ_ge hexp_lo (by norm_num) hZ_pos.le
    linarith
  have hd_le : d ≤ 1798500 / 438 :=
    (inv_anti₀ (by norm_num) hent_ge).trans (le_of_eq (by norm_num))
  have hd_nn : 0 ≤ d := le_of_lt (inv_pos.mpr (besselTiltEntropyFactor_mem_Ioc (by norm_num)).1)
  have hslope : (6 / 25 : ℝ) ≤ uvSmallFieldQc - 6 * (1 - c₁ ^ 4) := by
    unfold uvSmallFieldQc
    have hnum : (6 / 25 : ℝ) ≤ 7 / 20 - 6 * (1 - (219 / 220 : ℝ) ^ 4) := by norm_num
    linarith
  have hexp_decay : Real.exp (-(β * (uvSmallFieldQc - 6 * (1 - c₁ ^ 4)))) ≤
      Real.exp (-((6 / 25 : ℝ) * β)) := by
    apply Real.exp_le_exp.mpr
    have hm := mul_le_mul_of_nonneg_left hslope hβ
    linarith
  refine hsingle.trans ?_
  rw [pow_one]
  calc d * (Real.exp (-(β * (uvSmallFieldQc - 6 * (1 - c₁ ^ 4)))) * d ^ 3)
      = d ^ 4 * Real.exp (-(β * (uvSmallFieldQc - 6 * (1 - c₁ ^ 4)))) := by ring
    _ ≤ (1798500 / 438 : ℝ) ^ 4 * Real.exp (-((6 / 25 : ℝ) * β)) :=
        mul_le_mul (pow_le_pow_left₀ hd_nn hd_le 4) hexp_decay
          (le_of_lt (Real.exp_pos _)) (by positivity)

/-- **Unconditional Real-Measure `wilsonMeasure 2 L β` Tail Bound for Bad `10`-Weighted Stars**:
For any 6-plaquette star `(p₁..p₆)` on an even periodic 4D torus (`L μ ≥ 4`) and every `β ≥ 0`,
`ℙ_{2, L, β}(10 * uvSmallFieldQc ≤ Q₁₀(U; p₁..p₆)) ≤ 6 * (1798500 / 438)⁴ * exp (-(6/25) β)`. -/
theorem su2_wilsonMeasure_uvTenWeightStar_ge_qc_le
    (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)]
    (heven : ∀ μ : Fin 4, Even (L μ))
    (hL4 : ∀ μ : Fin 4, 4 ≤ L μ)
    {β : ℝ} (hβ : 0 ≤ β)
    (p1 p2 p3 p4 p5 p6 : _root_.TruthMines.Core.MeasureTheory.GaugeTheory.Plaquette4D L) :
    (_root_.TruthMines.Core.MeasureTheory.GaugeTheory.wilsonMeasure 2 L β).real
        { U : _root_.TruthMines.Core.MeasureTheory.GaugeTheory.GaugeConfig 2 L |
          10 * uvSmallFieldQc ≤ uvTenWeightConfigStar U p1 p2 p3 p4 p5 p6 } ≤
      6 * (1798500 / 438 : ℝ) ^ 4 * Real.exp (-((6 / 25 : ℝ) * β)) := by
  let ps : Fin 6 → _root_.TruthMines.Core.MeasureTheory.GaugeTheory.Plaquette4D L :=
    ![p1, p2, p3, p4, p5, p6]
  let E : Fin 6 → Set (_root_.TruthMines.Core.MeasureTheory.GaugeTheory.GaugeConfig 2 L) :=
    fun i => { U | uvSmallFieldQc ≤ su2PlaquetteDefect U (ps i) }
  let S_idx : Finset (Fin 6) := Finset.univ
  have hsub :
      { U : _root_.TruthMines.Core.MeasureTheory.GaugeTheory.GaugeConfig 2 L |
        10 * uvSmallFieldQc ≤ uvTenWeightConfigStar U p1 p2 p3 p4 p5 p6 } ⊆
      ⋃ i ∈ S_idx, E i := by
    intro U hU
    rcases uvTenWeightStar_maxPlaquette_ge hU with h1 | h2 | h3 | h4 | h5 | h6
    · exact Set.mem_biUnion (Finset.mem_univ 0) h1
    · exact Set.mem_biUnion (Finset.mem_univ 1) h2
    · exact Set.mem_biUnion (Finset.mem_univ 2) h3
    · exact Set.mem_biUnion (Finset.mem_univ 3) h4
    · exact Set.mem_biUnion (Finset.mem_univ 4) h5
    · exact Set.mem_biUnion (Finset.mem_univ 5) h6
  calc (_root_.TruthMines.Core.MeasureTheory.GaugeTheory.wilsonMeasure 2 L β).real
        { U | 10 * uvSmallFieldQc ≤ uvTenWeightConfigStar U p1 p2 p3 p4 p5 p6 }
      ≤ (_root_.TruthMines.Core.MeasureTheory.GaugeTheory.wilsonMeasure 2 L β).real
          (⋃ i ∈ S_idx, E i) := measureReal_mono hsub (measure_ne_top _ _)
    _ ≤ ∑ i ∈ S_idx,
          (_root_.TruthMines.Core.MeasureTheory.GaugeTheory.wilsonMeasure 2 L β).real (E i) :=
        measureReal_biUnion_finset_le S_idx E
    _ ≤ ∑ _i ∈ S_idx,
          ((1798500 / 438 : ℝ) ^ 4 * Real.exp (-((6 / 25 : ℝ) * β))) :=
        Finset.sum_le_sum fun i _ =>
          su2_wilsonMeasure_singlePlaquetteDefect_ge_uvSmallFieldQc_le L heven hL4 hβ (ps i)
    _ = 6 * (1798500 / 438 : ℝ) ^ 4 * Real.exp (-((6 / 25 : ℝ) * β)) := by
        simp [S_idx, Finset.sum_const]
        ring

/-- **Weak-Gibbs Good-Cell Conditional Polymer Decay (`Manager Theorems Q & N` Compliant)**:
Encodes small-field polymer decay `|φ X V| ≤ ε * exp (- γ * (X \ B V).card)` solely outside the
configuration-dependent bad-cell locus `B V : Finset Cell`, avoiding the global-`sup_V` `L^∞`
decimation norm ruled out on adversarial `ℤ₂`-frustrated coarse backgrounds. -/
def IsWeakGibbsGoodCellPolymer {Cell Config : Type*} [DecidableEq Cell]
    (B : Config → Finset Cell) (ε γ : ℝ)
    (φ : Finset Cell → Config → ℝ) : Prop :=
  0 ≤ ε ∧ 0 < γ ∧
    ∀ (X : Finset Cell) (V : Config),
      |φ X V| ≤ ε * Real.exp (-(γ * ((X \ B V).card : ℝ)))

/-- On every coarse configuration `V` whose bad-cell locus `B V` is disjoint from polymer support
`X`, `IsWeakGibbsGoodCellPolymer` recovers full exponential polymer decay `ε * exp (- γ |X|)`. -/
theorem weakGibbsGoodCellPolymer_abs_le_on_disjoint {Cell Config : Type*} [DecidableEq Cell]
    {B : Config → Finset Cell} {ε γ : ℝ} {φ : Finset Cell → Config → ℝ}
    (hφ : IsWeakGibbsGoodCellPolymer B ε γ φ)
    {X : Finset Cell} {V : Config} (hdisj : Disjoint X (B V)) :
    |φ X V| ≤ ε * Real.exp (-(γ * (X.card : ℝ))) := by
  have hsdiff : X \ B V = X := Finset.sdiff_eq_self_of_disjoint hdisj
  simpa only [hsdiff] using hφ.2.2 X V

end TruthMines.YangMills4DMassGap
