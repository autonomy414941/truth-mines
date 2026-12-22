module

public import TruthMines.Core.MeasureTheory.GaugeTheory.WilsonPeriodicTransferSpectrum
public import TruthMines.YangMills4DMassGap.SingleTorusAnisoTransferAndFourAxisBootstrap
public import TruthMines.YangMills4DMassGap.SingleTorusBalancedTubeUrsellAndBesselBridge
public import TruthMines.YangMills4DMassGap.ZeroSliceSpatialFlowAndContinuumBridge

/-!
# Boundary-Pin-Free Single-Torus Physical Transfer Spectral Gap, Periodic `osCorrelator` Exponential Decay, and Continuum OS Mass-Gap Bridge

Connects the boundary-pin-free single-torus Rényi-2 partition-defect cascade
`a_N(L_*; β) = log Z_N(L_*, 2 L_*, 2 L_*, 2 L_*; β) - (1 / 2) log Z_N([2 L_*]⁴; β) ≤ 1 / 100`
(`L_* = 2 m_*`) to the shared `TruthMines.Core.MeasureTheory.GaugeTheory` physical transfer
eigenvalue trace series (`WilsonPeriodicTransferSpectrum`, `WilsonPeriodicPartition`,
`WilsonSliceObservables`) and the multi-time Osterwalder–Schrader quotient Hilbert space
(`MultiTimeOSHilbert`, `ZeroSliceSpatialFlowAndContinuumBridge`):

1. **Pure-Series Unique-Vacuum & Spectral-Gap Theorem from Iterated Temporal Doubling Defects**:
   - `exists_max_of_hasSum_pos`: extracts a strictly positive maximum eigenvalue `lam j₀ > 0`
     (`∀ j, lam j ≤ lam j₀`) directly from `HasSum lam Z₁` (`Z₁ > 0`, `lam ≥ 0`);
   - `sum_nonMax_pow_le_exp_two_mul_defect`: proves monotonicity `Z(2T) / lam_{j₀}^{2T} ≤ Z(T) / lam_{j₀}^T`,
     deduces `log(Z(T) / lam_{j₀}^T) ≤ 2 (log Z(T) - (1 / 2) log Z(2T))`, and bounds the normalized
     excited-state thermal trace `∑'_{j ≠ j₀} (lam j / lam j₀)^T ≤ exp(2 d_T) - 1`;
   - `unique_ground_and_spectralGap_of_dyadic_doublingDefect`: proves **strict vacuum uniqueness**
     (`∀ j ≠ j₀, lam j < lam j₀`) and the sharp ratio bound `lam j ≤ α^(1 / T₀) * lam j₀` whenever
     the dyadic temporal doubling defects satisfy `d_r ≤ C₀ * α^(2^r)` (`0 < α < 1`).
2. **Volume-Uniform 4D `SU(N)` Physical Transfer Unique Vacuum & Spectral Gap**:
   - `exists_uniqueVacuum_and_uniformTransferGap_of_singleTorusPartitionDefect_le`: combines
     `WilsonPeriodicTransferSpectrum.exists_hilbertBasis_eigenvalues_spatialPhysicalWilsonTransfer`
     with `singleTorusPartitionDefect_pow_two_mul_even_le` and
     `axisDoublingDefect_double_le_five_quarters_sq` to prove that `a_N(2 m_*; β) ≤ 1 / 100`
     (`0 ≤ β`) implies a unique vacuum and volume-uniform physical transfer spectral gap
     `lam j / lam j₀ ≤ (22 / 25)^(1 / (2 m_*))` across **all** dyadic spatial 3-tori
     `[2^(n + 1) (2 m_*)]³` (`n : ℕ`), with super-exponentially suppressed excited trace
     `∑'_{j ≠ j₀} (lam j / lam j₀)^(2^n (2 m_*)) ≤ exp((1 / 44) (22 / 25)^(2^n)) - 1`.
3. **Boundary-Pin-Free Periodic `osCorrelator` Exponential Decay**:
   - `osCorrelator_zeroSlice_le_of_transferSpectralGap` and
     `osCorrelator_isoDoubleTorus_le_of_singleTorusPartitionDefect_le`: expands two-point connected
     zero-slice `osCorrelator` via `wilsonExpectationC_hasSum_spatialWilsonOrderedTransfer` and
     Parseval on `gaugeFixed` to establish
     `0 ≤ osCorrelator N [S_n]⁴ β F τ ≤ ((22 / 25)^(1 / (2 m_*)))^τ * wilsonVariance N [S_n]⁴ β F + 8 (exp((1 / 44) (22 / 25)^(2^n)) - 1) B²`
     for all `1 ≤ τ ≤ S_n / 2` and bounded gauge-invariant continuous zero-slice observables `|F| ≤ B`.
4. **End-to-End Boundary-Pin-Free Continuum OS Hilbert Space & Two-Sided Mass-Gap Bridge**:
   - `exists_subseq_continuum_osQuotient_massGap_of_singleTorusPartitionDefect` and
     `exists_continuum_osQuotient_twoSidedMassGap_of_singleTorusPartitionDefect_and_zeroSliceFlow`:
     wires the single-torus `osCorrelator` bound directly into `OSQuotientSpace` and the 3D spatial
     Lie-exponential flow witness `zeroSliceFlowSmoothedRankWitness`, producing a non-trivial
     continuum OS state (`osChannelClass hΓ () ≠ 0`) and strict exponential contraction at physical
     mass gap `log(25 / 22) / D_phys > 0` with zero frozen-exterior boundary-pin hypotheses.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.YangMills4DMassGap

open MeasureTheory Set Finset Matrix Filter Topology InnerProductSpace
open scoped BigOperators Matrix ComplexConjugate InnerProductSpace ENNReal Classical

attribute [local instance 10000] _root_.TruthMines.Core.MeasureTheory.GaugeTheory.instMeasurableSpaceSUN

/-! ## Section 1: Pure-Series Unique-Vacuum & Spectral-Gap Theorem from Temporal Doubling Defects -/

/-- Elementary linear upper bound `exp u - 1 ≤ 2 * u` on `[0, 1 / 2]` derived directly from
`1 - u ≤ exp (-u)`. -/
theorem exp_sub_one_le_two_mul_of_le_half {u : ℝ} (hu0 : 0 ≤ u) (hu : u ≤ 1 / 2) :
    Real.exp u - 1 ≤ 2 * u := by
  have h1 : 1 - u ≤ Real.exp (-u) := by
    have h := Real.add_one_le_exp (-u)
    linarith
  have hpos : 0 < 1 - u := by linarith
  have hprod : (1 - u) * Real.exp u ≤ 1 := by
    calc
      (1 - u) * Real.exp u ≤ Real.exp (-u) * Real.exp u :=
        mul_le_mul_of_nonneg_right h1 (le_of_lt (Real.exp_pos u))
      _ = Real.exp (-u + u) := (Real.exp_add (-u) u).symm
      _ = 1 := by simp
  have hpoly : 1 ≤ (1 - u) * (1 + 2 * u) := by nlinarith
  have hcmp : (1 - u) * Real.exp u ≤ (1 - u) * (1 + 2 * u) := le_trans hprod hpoly
  have hexp_le : Real.exp u ≤ 1 + 2 * u := le_of_mul_le_mul_left hcmp hpos
  linarith

/-- Any nonnegative summable real family `lam : ι → ℝ` with strictly positive sum `0 < Z₁` attains
its global maximum at some index `j₀ : ι` with `0 < lam j₀`. -/
theorem exists_max_of_hasSum_pos {ι : Type*} {lam : ι → ℝ} {Z₁ : ℝ}
    (hnn : ∀ j, 0 ≤ lam j) (hZ₁ : 0 < Z₁) (hsum : HasSum lam Z₁) :
    ∃ j₀ : ι, 0 < lam j₀ ∧ ∀ j : ι, lam j ≤ lam j₀ := by
  have hne_zero : ∃ j₁ : ι, 0 < lam j₁ := by
    by_contra hnot
    push Not at hnot
    have hall0 : lam = fun _ => (0 : ℝ) := funext fun j => le_antisymm (hnot j) (hnn j)
    rw [hall0] at hsum
    have hZ0 : Z₁ = 0 := hsum.unique hasSum_zero
    linarith
  rcases hne_zero with ⟨j₁, hj₁_pos⟩
  set ε₀ : ℝ := lam j₁
  let S₀ : Set ι := {j : ι | ε₀ ≤ lam j}
  have hfin : S₀.Finite := by
    by_contra hinf
    have hinf' : S₀.Infinite := hinf
    let K : ℕ := Nat.floor (Z₁ / ε₀) + 1
    obtain ⟨F, hF_sub, hcard⟩ := hinf'.exists_subset_card_eq K
    have hF_le_Z : ∑ j ∈ F, lam j ≤ Z₁ :=
      sum_le_hasSum F (fun j _ => hnn j) hsum
    have hK_le : (K : ℝ) * ε₀ ≤ ∑ j ∈ F, lam j := by
      calc
        (K : ℝ) * ε₀ = ∑ _j ∈ F, ε₀ := by simp [hcard]
        _ ≤ ∑ j ∈ F, lam j := Finset.sum_le_sum fun j hj => hF_sub hj
    have hdiv_lt : Z₁ / ε₀ < (K : ℝ) := by
      dsimp only [K]
      push_cast
      exact Nat.lt_floor_add_one (Z₁ / ε₀)
    have hZ_lt : Z₁ < (K : ℝ) * ε₀ := (div_lt_iff₀ hj₁_pos).mp hdiv_lt
    linarith
  have hj₁_mem : j₁ ∈ S₀ := show ε₀ ≤ lam j₁ from le_rfl
  have hne_fin : hfin.toFinset.Nonempty := ⟨j₁, hfin.mem_toFinset.mpr hj₁_mem⟩
  obtain ⟨j₀, hj₀_mem, hj₀_max⟩ := hfin.toFinset.exists_max_image lam hne_fin
  have hj₀_ge : ε₀ ≤ lam j₀ := hfin.mem_toFinset.mp hj₀_mem
  refine ⟨j₀, lt_of_lt_of_le hj₁_pos hj₀_ge, fun j => ?_⟩
  by_cases hj : ε₀ ≤ lam j
  · exact hj₀_max j (hfin.mem_toFinset.mpr hj)
  · exact le_of_lt (lt_of_lt_of_le (lt_of_not_ge hj) hj₀_ge)

/-- **Normalized Excited-State Trace Bound from a Single Temporal Doubling Defect**:
If `HasSum (fun j => (lam j) ^ T) (Z T)` and `HasSum (fun j => (lam j) ^ (2 * T)) (Z (2 * T))`
with `0 ≤ lam j ≤ lam j₀` and `0 < lam j₀`, then `0 < Z T`, `0 < Z (2 * T)`,
`0 ≤ log Z(T) - (1 / 2) log Z(2 * T)`, and the normalized excited-state series satisfies
`HasSum (fun j => if j = j₀ then 0 else (lam j / lam j₀) ^ T) (Z T / (lam j₀) ^ T - 1)` with
`Z T / (lam j₀) ^ T - 1 ≤ exp(2 * (log Z(T) - (1 / 2) log Z(2 * T))) - 1`. -/
theorem sum_nonMax_pow_le_exp_two_mul_defect {ι : Type*} {lam : ι → ℝ} {Z : ℕ → ℝ}
    (hnn : ∀ j, 0 ≤ lam j) {j₀ : ι} (hj₀_pos : 0 < lam j₀) (hmax : ∀ j, lam j ≤ lam j₀)
    {T : ℕ} (hsumT : HasSum (fun j => (lam j) ^ T) (Z T))
    (hsum2T : HasSum (fun j => (lam j) ^ (2 * T)) (Z (2 * T))) :
    0 < Z T ∧
    0 < Z (2 * T) ∧
    0 ≤ Real.log (Z T) - (1 / 2 : ℝ) * Real.log (Z (2 * T)) ∧
    HasSum (fun j : ι => if j = j₀ then 0 else (lam j / lam j₀) ^ T)
      (Z T / (lam j₀) ^ T - 1) ∧
    Z T / (lam j₀) ^ T - 1 ≤
      Real.exp (2 * (Real.log (Z T) - (1 / 2 : ℝ) * Real.log (Z (2 * T)))) - 1 := by
  classical
  have hpowT_pos : 0 < (lam j₀) ^ T := pow_pos hj₀_pos T
  have hpow2T_pos : 0 < (lam j₀) ^ (2 * T) := pow_pos hj₀_pos (2 * T)
  have hZT_ge : (lam j₀) ^ T ≤ Z T := by
    simpa using sum_le_hasSum ({j₀} : Finset ι) (fun j _ => pow_nonneg (hnn j) T) hsumT
  have hZ2T_ge : (lam j₀) ^ (2 * T) ≤ Z (2 * T) := by
    simpa using sum_le_hasSum ({j₀} : Finset ι) (fun j _ => pow_nonneg (hnn j) (2 * T)) hsum2T
  have hZT_pos : 0 < Z T := lt_of_lt_of_le hpowT_pos hZT_ge
  have hZ2T_pos : 0 < Z (2 * T) := lt_of_lt_of_le hpow2T_pos hZ2T_ge
  let M1 : ℝ := Z T / (lam j₀) ^ T
  let M2 : ℝ := Z (2 * T) / (lam j₀) ^ (2 * T)
  have hM1_ge1 : 1 ≤ M1 := (one_le_div hpowT_pos).mpr hZT_ge
  have hM2_ge1 : 1 ≤ M2 := (one_le_div hpow2T_pos).mpr hZ2T_ge
  have hM1_pos : 0 < M1 := lt_of_lt_of_le zero_lt_one hM1_ge1
  have hM2_pos : 0 < M2 := lt_of_lt_of_le zero_lt_one hM2_ge1
  have hu1 : HasSum (fun j : ι => (lam j / lam j₀) ^ T) M1 := by
    have h := hsumT.div_const ((lam j₀) ^ T)
    simpa only [div_pow, M1] using h
  have hu2 : HasSum (fun j : ι => (lam j / lam j₀) ^ (2 * T)) M2 := by
    have h := hsum2T.div_const ((lam j₀) ^ (2 * T))
    simpa only [div_pow, M2] using h
  have hterm_le : ∀ j : ι, (lam j / lam j₀) ^ (2 * T) ≤ (lam j / lam j₀) ^ T := by
    intro j
    have hq_nn : 0 ≤ lam j / lam j₀ := div_nonneg (hnn j) (le_of_lt hj₀_pos)
    have hq_le1 : lam j / lam j₀ ≤ 1 := (div_le_one hj₀_pos).mpr (hmax j)
    have hp_nn : 0 ≤ (lam j / lam j₀) ^ T := pow_nonneg hq_nn T
    have hp_le1 : (lam j / lam j₀) ^ T ≤ 1 := pow_le_one₀ hq_nn hq_le1
    have hrew : (lam j / lam j₀) ^ (2 * T) = ((lam j / lam j₀) ^ T) ^ 2 := by
      rw [mul_comm 2 T, pow_mul]
    rw [hrew, sq]
    nlinarith
  have hM2_le_M1 : M2 ≤ M1 := hasSum_le hterm_le hu2 hu1
  have hlogM_nn : 0 ≤ Real.log M2 := Real.log_nonneg hM2_ge1
  have hlogM_le : Real.log M2 ≤ Real.log M1 := Real.log_le_log hM2_pos hM2_le_M1
  have hZT_eq : Z T = M1 * (lam j₀) ^ T := div_mul_cancel₀ _ (ne_of_gt hpowT_pos) |>.symm
  have hZ2T_eq : Z (2 * T) = M2 * (lam j₀) ^ (2 * T) :=
    div_mul_cancel₀ _ (ne_of_gt hpow2T_pos) |>.symm
  have hdef_eq :
      Real.log (Z T) - (1 / 2 : ℝ) * Real.log (Z (2 * T)) =
        Real.log M1 - (1 / 2 : ℝ) * Real.log M2 := by
    conv_lhs => rw [hZT_eq, hZ2T_eq]
    rw [Real.log_mul (ne_of_gt hM1_pos) (ne_of_gt hpowT_pos),
      Real.log_mul (ne_of_gt hM2_pos) (ne_of_gt hpow2T_pos),
      Real.log_pow, Real.log_pow]
    push_cast
    ring
  have hhalf_logM1 : (1 / 2 : ℝ) * Real.log M1 ≤
      Real.log (Z T) - (1 / 2 : ℝ) * Real.log (Z (2 * T)) := by
    rw [hdef_eq]; linarith
  have hdef_nn : 0 ≤ Real.log (Z T) - (1 / 2 : ℝ) * Real.log (Z (2 * T)) := by
    linarith [Real.log_nonneg hM1_ge1, hhalf_logM1]
  have hM1_le_exp : M1 ≤ Real.exp (2 * (Real.log (Z T) - (1 / 2 : ℝ) * Real.log (Z (2 * T)))) := by
    rw [← Real.exp_log hM1_pos]
    exact Real.exp_le_exp.mpr (by linarith)
  have hexc_sum :
      HasSum (fun j : ι => if j = j₀ then 0 else (lam j / lam j₀) ^ T) (M1 - 1) := by
    have hsub := hu1.sub (hasSum_ite_eq j₀ (1 : ℝ))
    refine hsub.congr_fun fun j => ?_
    by_cases hj : j = j₀
    · subst hj
      simp [div_self (ne_of_gt hj₀_pos)]
    · simp [hj]
  exact ⟨hZT_pos, hZ2T_pos, hdef_nn, hexc_sum, by linarith⟩

/-- **Sharp Unique-Vacuum & Spectral-Gap Theorem from Iterated Dyadic Temporal Doubling Defects**:
Suppose `HasSum (fun j => (lam j) ^ (2 ^ r * T₀)) (Z (2 ^ r * T₀))` holds for every `r : ℕ`
with `0 ≤ lam j ≤ lam j₀`, `0 < lam j₀`, `1 ≤ T₀`, `0 < α < 1`, `0 ≤ C₀`, and
`Real.log (Z (2 ^ r * T₀)) - (1 / 2) * Real.log (Z (2 ^ (r + 1) * T₀)) ≤ C₀ * α ^ (2 ^ r)`.
Then **every** excited index `j ≠ j₀` satisfies the strict gap
`lam j ≤ α ^ (1 / (T₀ : ℝ)) * lam j₀ < lam j₀`. -/
theorem unique_ground_and_spectralGap_of_dyadic_doublingDefect
    {ι : Type*} {lam : ι → ℝ} {Z : ℕ → ℝ}
    (hnn : ∀ j, 0 ≤ lam j) {j₀ : ι} (hj₀_pos : 0 < lam j₀) (hmax : ∀ j, lam j ≤ lam j₀)
    {T₀ : ℕ} (hT₀ : 1 ≤ T₀) {α C₀ : ℝ}
    (hα_pos : 0 < α) (hα_lt1 : α < 1) (hC₀_nn : 0 ≤ C₀)
    (hsum : ∀ r : ℕ, HasSum (fun j => (lam j) ^ (2 ^ r * T₀)) (Z (2 ^ r * T₀)))
    (hdef : ∀ r : ℕ,
      Real.log (Z (2 ^ r * T₀)) - (1 / 2 : ℝ) * Real.log (Z (2 ^ (r + 1) * T₀)) ≤
        C₀ * α ^ (2 ^ r)) :
    ∀ j : ι, j ≠ j₀ →
      lam j ≤ α ^ (1 / (T₀ : ℝ)) * lam j₀ ∧ lam j < lam j₀ := by
  classical
  intro j₁ hj₁
  set x : ℝ := lam j₁ / lam j₀
  have hx_nn : 0 ≤ x := div_nonneg (hnn j₁) (le_of_lt hj₀_pos)
  have hxT₀_le : x ^ T₀ ≤ α := by
    by_contra hnot
    push Not at hnot
    set q : ℝ := x ^ T₀ / α
    have hq_gt1 : 1 < q := (one_lt_div hα_pos).mpr hnot
    have hα_lim : Tendsto (fun r : ℕ => 2 * C₀ * α ^ r) atTop (nhds 0) := by
      simpa only [mul_zero] using
        (tendsto_pow_atTop_nhds_zero_of_lt_one (le_of_lt hα_pos) hα_lt1).const_mul (2 * C₀)
    have hq_lim : Tendsto (fun r : ℕ => q ^ r) atTop atTop :=
      tendsto_pow_atTop_atTop_of_one_lt hq_gt1
    obtain ⟨r, hr_small, hr_big⟩ :=
      ((hα_lim.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))).and
        (hq_lim.eventually_gt_atTop (4 * C₀ + 1))).exists
    have hr_pow : r ≤ 2 ^ r := le_of_lt (Nat.lt_pow_self (by norm_num : 1 < 2))
    have hα2r_le : α ^ (2 ^ r) ≤ α ^ r :=
      pow_le_pow_of_le_one (le_of_lt hα_pos) (le_of_lt hα_lt1) hr_pow
    have hsum_next : HasSum (fun j => (lam j) ^ (2 * (2 ^ r * T₀))) (Z (2 * (2 ^ r * T₀))) := by
      have hrew : 2 * (2 ^ r * T₀) = 2 ^ (r + 1) * T₀ := by rw [pow_succ]; ring
      simpa only [hrew] using hsum (r + 1)
    rcases sum_nonMax_pow_le_exp_two_mul_defect hnn hj₀_pos hmax (hsum r) hsum_next with
      ⟨_, _, hdef_nn, hexc_r, hMr_le⟩
    have hrew_next : 2 * (2 ^ r * T₀) = 2 ^ (r + 1) * T₀ := by rw [pow_succ]; ring
    rw [hrew_next] at hdef_nn hMr_le
    have hx_le_exc : x ^ (2 ^ r * T₀) ≤ Z (2 ^ r * T₀) / (lam j₀) ^ (2 ^ r * T₀) - 1 := by
      have h1 := sum_le_hasSum ({j₁} : Finset ι)
        (fun j _ => by
          by_cases hj : j = j₀
          · simp [hj]
          · simp only [hj, ↓reduceIte]
            exact pow_nonneg (div_nonneg (hnn j) (le_of_lt hj₀_pos)) _)
        hexc_r
      simpa [hj₁, x] using h1
    set dr : ℝ := Real.log (Z (2 ^ r * T₀)) - (1 / 2 : ℝ) * Real.log (Z (2 ^ (r + 1) * T₀))
    have h2dr_le : 2 * dr ≤ 2 * C₀ * α ^ (2 ^ r) := by
      have hdr_r := hdef r
      dsimp only [dr]
      linarith
    have h2dr_half : 2 * dr ≤ 1 / 2 := by
      have h1 : 2 * C₀ * α ^ (2 ^ r) ≤ 2 * C₀ * α ^ r :=
        mul_le_mul_of_nonneg_left hα2r_le (by positivity)
      linarith
    have hexp_le : Real.exp (2 * dr) - 1 ≤ 4 * C₀ * α ^ (2 ^ r) := by
      calc
        Real.exp (2 * dr) - 1 ≤ 2 * (2 * dr) :=
          exp_sub_one_le_two_mul_of_le_half (by linarith) h2dr_half
        _ ≤ 4 * C₀ * α ^ (2 ^ r) := by linarith
    have hx_pow_le : (x ^ T₀) ^ (2 ^ r) ≤ 4 * C₀ * α ^ (2 ^ r) := by
      have hmul : (x ^ T₀) ^ (2 ^ r) = x ^ (2 ^ r * T₀) := by rw [← pow_mul, mul_comm]
      rw [hmul]
      exact le_trans hx_le_exc (le_trans hMr_le hexp_le)
    have hq_2r_le : q ^ (2 ^ r) ≤ 4 * C₀ := by
      have hα_2r_pos : 0 < α ^ (2 ^ r) := pow_pos hα_pos (2 ^ r)
      have hq_rew : q ^ (2 ^ r) = (x ^ T₀) ^ (2 ^ r) / α ^ (2 ^ r) := div_pow _ _ _
      rw [hq_rew]
      exact (div_le_iff₀ hα_2r_pos).mpr hx_pow_le
    have hqr_le : q ^ r ≤ q ^ (2 ^ r) :=
      pow_le_pow_right₀ (le_of_lt hq_gt1) hr_pow
    linarith
  have hT₀_pos : (0 : ℝ) < (T₀ : ℝ) := Nat.cast_pos.mpr (by omega)
  have hx_rpow : x ≤ α ^ (1 / (T₀ : ℝ)) := by
    have h1 : (x ^ T₀) ^ (1 / (T₀ : ℝ)) ≤ α ^ (1 / (T₀ : ℝ)) :=
      Real.rpow_le_rpow (pow_nonneg hx_nn T₀) hxT₀_le (by positivity)
    have h2 : (x ^ T₀) ^ (1 / (T₀ : ℝ)) = x := by
      rw [← Real.rpow_natCast x T₀, ← Real.rpow_mul hx_nn,
        mul_one_div_cancel (ne_of_gt hT₀_pos), Real.rpow_one]
    rwa [h2] at h1
  have hlam_le : lam j₁ ≤ α ^ (1 / (T₀ : ℝ)) * lam j₀ :=
    (div_le_iff₀ hj₀_pos).mp hx_rpow
  have hα_rpow_lt1 : α ^ (1 / (T₀ : ℝ)) < 1 :=
    Real.rpow_lt_one (le_of_lt hα_pos) hα_lt1 (by positivity)
  refine ⟨hlam_le, lt_of_le_of_lt hlam_le ?_⟩
  nlinarith

/-! ## Section 2: Volume-Uniform 4D `SU(N)` Physical Transfer Unique Vacuum & Spectral Gap -/

open scoped _root_.TruthMines.Core.MeasureTheory.GaugeTheory.WilsonTransfer

private instance instNeZeroTwoMulLocal (b : ℕ) [NeZero b] : NeZero (2 * b) :=
  ⟨by have := NeZero.ne b; omega⟩

private instance instNeZeroPowTwoMulLocal (n k : ℕ) [NeZero k] : NeZero (2 ^ n * k) :=
  ⟨Nat.mul_ne_zero (by positivity) (NeZero.ne k)⟩

/-- Exact alignment between `TruthMines.YangMills4DMassGap.wilsonExpectationC` and
`TruthMines.Core.MeasureTheory.GaugeTheory.wilsonExpectationC`. -/
theorem wilsonExpectationC_eq_core (N : ℕ) (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)]
    (β : ℝ) (F : GaugeConfig N L → ℂ) :
    wilsonExpectationC N L β F =
      _root_.TruthMines.Core.MeasureTheory.GaugeTheory.wilsonExpectationC N L β F := by
  unfold wilsonExpectationC _root_.TruthMines.Core.MeasureTheory.GaugeTheory.wilsonExpectationC
  rw [configHaar_eq_core N L, partitionFunction_eq_core N L β]
  rfl

/-- Dyadic spatial 3-torus `[2^(n + 1) * (2 * m)]³` associated to `isoDoubleTorusDim (2^n * (2 * m))`. -/
abbrev dyadicSpatialCube (m n : ℕ) : Fin 3 → ℕ :=
  fun _ => 2 ^ (n + 1) * (2 * m)

instance instNeZeroDyadicSpatialCube (m n : ℕ) [NeZero m] (j : Fin 3) :
    NeZero (dyadicSpatialCube m n j) := by
  dsimp only [dyadicSpatialCube]
  infer_instance

private theorem cons_dyadicSpatialCube_eq_update_isoDoubleTorusDim (m n T : ℕ) :
    Fin.cons T (dyadicSpatialCube m n) =
      Function.update (isoDoubleTorusDim (2 ^ n * (2 * m))) 0 T := by
  funext ν
  fin_cases ν
  · rfl
  · change 2 ^ (n + 1) * (2 * m) = 2 * (2 ^ n * (2 * m))
    rw [pow_succ]; ring
  · change 2 ^ (n + 1) * (2 * m) = 2 * (2 ^ n * (2 * m))
    rw [pow_succ]; ring
  · change 2 ^ (n + 1) * (2 * m) = 2 * (2 ^ n * (2 * m))
    rw [pow_succ]; ring

/-- **Iterated Axis-`0` Temporal Doubling Cascade on `[2^(n + 1) * (2 * m)]³`**:
Whenever `singleTorusPartitionDefect N (2 * m) β ≤ 1 / 100`, on every dyadic spatial 3-torus
`S_n = dyadicSpatialCube m n` with base half-period `T₀ = 2 ^ n * (2 * m)`:
1. the initial temporal doubling defect `T₀ → 2 * T₀` satisfies
   `log Z(T₀, S_n) - (1 / 2) log Z(2 * T₀, S_n) = a_N(2^n * (2 * m); β) ≤ (1 / 88) * (22 / 25)^(2^n)`, and
2. every subsequent temporal doubling `2^r * T₀ → 2^(r + 1) * T₀` (`r : ℕ`) satisfies
   `log Z(2^r * T₀, S_n) - (1 / 2) log Z(2^(r + 1) * T₀, S_n) ≤ (4 / 5) * ((22 / 25)^(2^n))^(2^r)`. -/
theorem axis0Doubling_cascade_of_singleTorusPartitionDefect_le
    (N m : ℕ) [NeZero m] (β : ℝ)
    (ha : singleTorusPartitionDefect N (2 * m) β ≤ 1 / 100) (n : ℕ) :
    let T₀ : ℕ := 2 ^ n * (2 * m)
    let S_n : Fin 3 → ℕ := dyadicSpatialCube m n
    (Real.log (partitionFunction N (Fin.cons T₀ S_n) β) -
        (1 / 2 : ℝ) * Real.log (partitionFunction N (Fin.cons (2 * T₀) S_n) β) =
      singleTorusPartitionDefect N T₀ β) ∧
    (singleTorusPartitionDefect N T₀ β ≤ (1 / 88 : ℝ) * (22 / 25 : ℝ) ^ (2 ^ n)) ∧
    (∀ r : ℕ,
      Real.log (partitionFunction N (Fin.cons (2 ^ r * T₀) S_n) β) -
          (1 / 2 : ℝ) * Real.log (partitionFunction N (Fin.cons (2 ^ (r + 1) * T₀) S_n) β) ≤
        (4 / 5 : ℝ) * ((22 / 25 : ℝ) ^ (2 ^ n)) ^ (2 ^ r)) := by
  let T₀ : ℕ := 2 ^ n * (2 * m)
  let S_n : Fin 3 → ℕ := dyadicSpatialCube m n
  let L_n : Fin 4 → ℕ := isoDoubleTorusDim T₀
  have hcons_half : Fin.cons T₀ S_n = halfTorusDim T₀ := by
    funext ν
    fin_cases ν
    · rfl
    · change 2 ^ (n + 1) * (2 * m) = 2 * (2 ^ n * (2 * m)); rw [pow_succ]; ring
    · change 2 ^ (n + 1) * (2 * m) = 2 * (2 ^ n * (2 * m)); rw [pow_succ]; ring
    · change 2 ^ (n + 1) * (2 * m) = 2 * (2 ^ n * (2 * m)); rw [pow_succ]; ring
  have hcons_iso : Fin.cons (2 * T₀) S_n = L_n := by
    funext ν
    fin_cases ν
    · rfl
    · change 2 ^ (n + 1) * (2 * m) = 2 * (2 ^ n * (2 * m)); rw [pow_succ]; ring
    · change 2 ^ (n + 1) * (2 * m) = 2 * (2 ^ n * (2 * m)); rw [pow_succ]; ring
    · change 2 ^ (n + 1) * (2 * m) = 2 * (2 ^ n * (2 * m)); rw [pow_succ]; ring
  have hd₀_eq :
      Real.log (partitionFunction N (Fin.cons T₀ S_n) β) -
        (1 / 2 : ℝ) * Real.log (partitionFunction N (Fin.cons (2 * T₀) S_n) β) =
      singleTorusPartitionDefect N T₀ β := by
    unfold singleTorusPartitionDefect
    rw [anisoPartitionFunction_congr_dim N hcons_half β,
      anisoPartitionFunction_congr_dim N hcons_iso β]
  have hd₀_le : singleTorusPartitionDefect N T₀ β ≤ (1 / 88 : ℝ) * (22 / 25 : ℝ) ^ (2 ^ n) :=
    (singleTorusPartitionDefect_pow_two_mul_even_le N m β ha n).2
  let k_r : ℕ → ℕ := fun r => 2 ^ r * (2 ^ n * m)
  have hk_ne : ∀ r : ℕ, NeZero (k_r r) := fun r => by dsimp only [k_r]; infer_instance
  let d_r : ℕ → ℝ := fun r => @axisDoublingDefect N L_n _ 0 (k_r r) (hk_ne r) β
  have hdr_eq_cons : ∀ r : ℕ,
      d_r r =
        Real.log (partitionFunction N (Fin.cons (2 ^ r * T₀) S_n) β) -
          (1 / 2 : ℝ) * Real.log (partitionFunction N (Fin.cons (2 ^ (r + 1) * T₀) S_n) β) := by
    intro r
    dsimp only [d_r]
    unfold axisDoublingDefect
    have hu1 : Function.update L_n 0 (2 * k_r r) = Fin.cons (2 ^ r * T₀) S_n := by
      rw [cons_dyadicSpatialCube_eq_update_isoDoubleTorusDim]
      have h1 : 2 * k_r r = 2 ^ r * T₀ := by dsimp [k_r, T₀]; ring
      rw [h1]
    have hu2 : Function.update L_n 0 (4 * k_r r) = Fin.cons (2 ^ (r + 1) * T₀) S_n := by
      rw [cons_dyadicSpatialCube_eq_update_isoDoubleTorusDim]
      have h2 : 4 * k_r r = 2 ^ (r + 1) * T₀ := by dsimp [k_r, T₀]; rw [pow_succ]; ring
      rw [h2]
    rw [anisoPartitionFunction_congr_dim N hu1 β, anisoPartitionFunction_congr_dim N hu2 β]
  have hd₀_r0 : d_r 0 = singleTorusPartitionDefect N T₀ β := by
    rw [hdr_eq_cons 0]
    have h0 : 2 ^ 0 * T₀ = T₀ := by simp
    have h1 : 2 ^ (0 + 1) * T₀ = 2 * T₀ := by simp
    rw [anisoPartitionFunction_congr_dim N (congrArg (fun t => Fin.cons t S_n) h0) β,
      anisoPartitionFunction_congr_dim N (congrArg (fun t => Fin.cons t S_n) h1) β, hd₀_eq]
  set γ_n : ℝ := (5 / 352 : ℝ) * (22 / 25 : ℝ) ^ (2 ^ n)
  have hγ_nn : 0 ≤ γ_n := by dsimp only [γ_n]; positivity
  have hγ_small : γ_n ≤ 5 / 352 := by
    have hp : (22 / 25 : ℝ) ^ (2 ^ n) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    dsimp only [γ_n]; nlinarith
  have hdr_ind : ∀ r : ℕ, (5 / 4 : ℝ) * d_r r ≤ γ_n ^ (2 ^ r) := by
    intro r
    induction r with
    | zero =>
        rw [pow_zero, pow_one, hd₀_r0]
        dsimp only [γ_n]
        linarith
    | succ r ih =>
        have hpos : 1 ≤ 2 ^ r := Nat.one_le_two_pow
        obtain ⟨q, hq⟩ := Nat.exists_eq_add_of_le' hpos
        have hγ_pow_le : γ_n ^ (2 ^ r) ≤ 5 / 352 := by
          rw [hq, pow_add, pow_one]
          have hq1 : γ_n ^ q ≤ 1 := pow_le_one₀ hγ_nn (by linarith)
          nlinarith
        have hdr_le11 : d_r r ≤ 1 / 11 := by linarith
        have hstep_raw : d_r (r + 1) ≤ (5 / 4 : ℝ) * (d_r r) ^ 2 := by
          let _ : NeZero (k_r r) := hk_ne r
          let _ : NeZero (k_r (r + 1)) := hk_ne (r + 1)
          have hk_succ : k_r (r + 1) = 2 * k_r r := by
            dsimp only [k_r]; rw [pow_succ]; ring
          have hcong : d_r (r + 1) = axisDoublingDefect N L_n 0 (2 * k_r r) β := by
            dsimp only [d_r]
            unfold axisDoublingDefect
            have hu2 : Function.update L_n 0 (2 * k_r (r + 1)) =
                Function.update L_n 0 (2 * (2 * k_r r)) := by rw [hk_succ]
            have hu4 : Function.update L_n 0 (4 * k_r (r + 1)) =
                Function.update L_n 0 (4 * (2 * k_r r)) := by rw [hk_succ]
            rw [anisoPartitionFunction_congr_dim N hu2 β,
              anisoPartitionFunction_congr_dim N hu4 β]
          rw [hcong]
          exact axisDoublingDefect_double_le_five_quarters_sq N L_n 0 (k_r r) β hdr_le11
        have hdr_nn : 0 ≤ d_r r := by
          let _ : NeZero (k_r r) := hk_ne r
          exact axisDoublingDefect_nonneg N L_n 0 (k_r r) β
        calc
          (5 / 4 : ℝ) * d_r (r + 1) ≤ ((5 / 4 : ℝ) * d_r r) ^ 2 := by nlinarith
          _ ≤ (γ_n ^ (2 ^ r)) ^ 2 := pow_le_pow_left₀ (by positivity) ih 2
          _ = γ_n ^ (2 ^ (r + 1)) := by rw [← pow_mul, pow_succ]
  refine ⟨hd₀_eq, hd₀_le, fun r => ?_⟩
  rw [← hdr_eq_cons r]
  have h1 := hdr_ind r
  have h2 : γ_n ^ (2 ^ r) ≤ ((22 / 25 : ℝ) ^ (2 ^ n)) ^ (2 ^ r) := by
    refine pow_le_pow_left₀ hγ_nn ?_ (2 ^ r)
    have hp_nn : 0 ≤ (22 / 25 : ℝ) ^ (2 ^ n) := by positivity
    dsimp only [γ_n]; nlinarith
  linarith

/-- **Volume-Uniform 4D `SU(N)` Physical Transfer Unique Vacuum & Spectral Gap from
`singleTorusPartitionDefect N (2 * m) β ≤ 1 / 100`**:
Whenever `singleTorusPartitionDefect N (2 * m) β ≤ 1 / 100` (`m ≥ 1`) and `0 ≤ β`, on **every**
dyadic spatial 3-torus `S_n = [2^(n + 1) * (2 * m)]³` (`n : ℕ`), the physical transfer operator
`spatialPhysicalWilsonTransfer β` on `gaugeFixed (S := S_n) (N := N)` possesses an orthonormal
`HilbertBasis` `e` with real nonnegative eigenvalues `lam : ι → ℝ` and a **unique** vacuum index
`j₀ : ι` (`0 < lam j₀`, `∀ j ≠ j₀, lam j < lam j₀`) satisfying:
1. `lam j ≤ (22 / 25) ^ (1 / (2 * m : ℝ)) * lam j₀` for every `j ≠ j₀` (uniform physical mass gap
   rate `log(25 / 22) / (2 * m) > 0` across arbitrarily large spatial boxes `n → ∞`), and
2. `HasSum (fun j => if j = j₀ then 0 else (lam j / lam j₀) ^ (2^n * (2 * m))) (Z(T₀, S_n) / lam_{j₀}^{T₀} - 1)`
   with `Z(T₀, S_n) / lam_{j₀}^{T₀} - 1 ≤ exp((1 / 44) * (22 / 25)^(2^n)) - 1`. -/
theorem exists_uniqueVacuum_and_uniformTransferGap_of_singleTorusPartitionDefect_le
    (N m : ℕ) [NeZero m] {β : ℝ} (hβ : 0 ≤ β)
    (ha : singleTorusPartitionDefect N (2 * m) β ≤ 1 / 100) (n : ℕ) :
    let T₀ : ℕ := 2 ^ n * (2 * m)
    let S_n : Fin 3 → ℕ := dyadicSpatialCube m n
    ∃ (ι : Type)
      (e : HilbertBasis ι ℂ
        (_root_.TruthMines.Core.MeasureTheory.GaugeTheory.WilsonTransfer.gaugeFixed
          (S := S_n) (N := N)))
      (lam : ι → ℝ) (j₀ : ι),
      (∀ j, 0 ≤ lam j) ∧
      0 < lam j₀ ∧
      (∀ j, lam j ≤ lam j₀) ∧
      (∀ j,
        _root_.TruthMines.Core.MeasureTheory.GaugeTheory.WilsonTransfer.spatialPhysicalWilsonTransfer
          (S := S_n) (N := N) β (e j) = (lam j : ℂ) • e j) ∧
      (∀ (T : ℕ) [NeZero T],
        HasSum (fun j => (lam j) ^ T) (partitionFunction N (Fin.cons T S_n) β)) ∧
      (∀ j, j ≠ j₀ →
        lam j ≤ (22 / 25 : ℝ) ^ (1 / ((2 * m : ℕ) : ℝ)) * lam j₀ ∧ lam j < lam j₀) ∧
      HasSum (fun j : ι => if j = j₀ then 0 else (lam j / lam j₀) ^ T₀)
        (partitionFunction N (Fin.cons T₀ S_n) β / (lam j₀) ^ T₀ - 1) ∧
      partitionFunction N (Fin.cons T₀ S_n) β / (lam j₀) ^ T₀ - 1 ≤
        Real.exp ((1 / 44 : ℝ) * (22 / 25 : ℝ) ^ (2 ^ n)) - 1 := by
  let T₀ : ℕ := 2 ^ n * (2 * m)
  let S_n : Fin 3 → ℕ := dyadicSpatialCube m n
  obtain ⟨ι, e, lam, hlam_nn, heig, hsum_core⟩ :=
    _root_.TruthMines.Core.MeasureTheory.GaugeTheory.exists_hilbertBasis_eigenvalues_spatialPhysicalWilsonTransfer
      N S_n hβ
  have hsum : ∀ (T : ℕ) [NeZero T],
      HasSum (fun j => (lam j) ^ T) (partitionFunction N (Fin.cons T S_n) β) := by
    intro T _
    rw [partitionFunction_eq_core]
    exact hsum_core T
  have hZ1_pos : 0 < partitionFunction N (Fin.cons 1 S_n) β :=
    partitionFunction_pos N (Fin.cons 1 S_n) β
  have hsum1 : HasSum lam (partitionFunction N (Fin.cons 1 S_n) β) :=
    (hsum 1).congr_fun fun j => (pow_one (lam j)).symm
  obtain ⟨j₀, hj₀_pos, hmax⟩ := exists_max_of_hasSum_pos hlam_nn hZ1_pos hsum1
  rcases axis0Doubling_cascade_of_singleTorusPartitionDefect_le N m β ha n with
    ⟨hd₀_eq, hd₀_le, hdr_le⟩
  let Z_fn : ℕ → ℝ := fun T =>
    if hT : T = 0 then 0 else @partitionFunction N (Fin.cons T S_n)
      (@_root_.TruthMines.Core.MeasureTheory.GaugeTheory.WilsonTransfer.instNeZeroConsExtent
        T S_n ⟨hT⟩ _) β
  have hZ_fn_eq : ∀ (T : ℕ) [NeZero T], Z_fn T = partitionFunction N (Fin.cons T S_n) β := by
    intro T _
    simp [Z_fn, NeZero.ne T]
  have hT₀_ge1 : 1 ≤ T₀ := Nat.one_le_iff_ne_zero.mpr (NeZero.ne T₀)
  have hsum_dyad : ∀ r : ℕ, HasSum (fun j => (lam j) ^ (2 ^ r * T₀)) (Z_fn (2 ^ r * T₀)) := by
    intro r
    rw [hZ_fn_eq (2 ^ r * T₀)]
    exact hsum (2 ^ r * T₀)
  have hdef_dyad : ∀ r : ℕ,
      Real.log (Z_fn (2 ^ r * T₀)) - (1 / 2 : ℝ) * Real.log (Z_fn (2 ^ (r + 1) * T₀)) ≤
        (4 / 5 : ℝ) * ((22 / 25 : ℝ) ^ (2 ^ n)) ^ (2 ^ r) := by
    intro r
    rw [hZ_fn_eq (2 ^ r * T₀), hZ_fn_eq (2 ^ (r + 1) * T₀)]
    exact hdr_le r
  set α_n : ℝ := (22 / 25 : ℝ) ^ (2 ^ n)
  have hα_pos : 0 < α_n := by dsimp only [α_n]; positivity
  have hα_lt1 : α_n < 1 := by
    dsimp only [α_n]
    exact pow_lt_one₀ (by norm_num) (by norm_num) (by positivity)
  have hgap_raw := unique_ground_and_spectralGap_of_dyadic_doublingDefect
    hlam_nn hj₀_pos hmax hT₀_ge1 hα_pos hα_lt1 (by norm_num : (0 : ℝ) ≤ 4 / 5) hsum_dyad hdef_dyad
  have hα_rpow_eq : α_n ^ (1 / (T₀ : ℝ)) = (22 / 25 : ℝ) ^ (1 / ((2 * m : ℕ) : ℝ)) := by
    dsimp only [α_n, T₀]
    rw [← Real.rpow_natCast (22 / 25 : ℝ) (2 ^ n),
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 22 / 25)]
    congr 1
    have h2n_ne : ((2 ^ n : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by positivity)
    have h2m_ne : ((2 * m : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne (2 * m))
    push_cast
    field_simp [h2n_ne, h2m_ne]
  have hsum_T₀ : HasSum (fun j => (lam j) ^ T₀) (Z_fn T₀) := by
    rw [hZ_fn_eq T₀]; exact hsum T₀
  have hsum_2T₀ : HasSum (fun j => (lam j) ^ (2 * T₀)) (Z_fn (2 * T₀)) := by
    rw [hZ_fn_eq (2 * T₀)]; exact hsum (2 * T₀)
  rcases sum_nonMax_pow_le_exp_two_mul_defect (Z := Z_fn) hlam_nn hj₀_pos hmax hsum_T₀ hsum_2T₀ with
    ⟨_, _, _, hexc_T₀, hM_T₀_le⟩
  rw [hZ_fn_eq T₀] at hexc_T₀ hM_T₀_le
  rw [hZ_fn_eq (2 * T₀)] at hM_T₀_le
  have hexp_T₀_le :
      Real.exp (2 * (Real.log (partitionFunction N (Fin.cons T₀ S_n) β) -
          (1 / 2 : ℝ) * Real.log (partitionFunction N (Fin.cons (2 * T₀) S_n) β))) - 1 ≤
        Real.exp ((1 / 44 : ℝ) * (22 / 25 : ℝ) ^ (2 ^ n)) - 1 := by
    rw [hd₀_eq]
    have h2 : 2 * singleTorusPartitionDefect N T₀ β ≤ (1 / 44 : ℝ) * (22 / 25 : ℝ) ^ (2 ^ n) := by
      linarith [hd₀_le]
    linarith [Real.exp_le_exp.mpr h2]
  refine ⟨ι, e, lam, j₀, hlam_nn, hj₀_pos, hmax, heig, hsum, ?_, hexc_T₀,
    le_trans hM_T₀_le hexp_T₀_le⟩
  intro j hj
  rcases hgap_raw j hj with ⟨hle, hlt⟩
  rw [hα_rpow_eq] at hle
  exact ⟨hle, hlt⟩

/-! ## Section 3: Boundary-Pin-Free Periodic `osCorrelator` Exponential Decay via `#1106` -/

private theorem list_ofFn_prod_const {M : Type*} [Monoid M] :
    ∀ {r : ℕ} (t : M) (f : Fin r → M), (∀ i : Fin r, f i = t) →
      (List.ofFn f).prod = t ^ r
  | 0, _, _, _ => by simp
  | r + 1, t, f, hf => by
      rw [List.ofFn_succ, List.prod_cons, hf 0,
        list_ofFn_prod_const t (fun i => f i.succ) (fun i => hf i.succ), pow_succ']

private theorem list_ofFn_prod_single_at {M : Type*} [Monoid M] :
    ∀ {r : ℕ} {τ : ℕ} (_hτ : τ < r) (b t : M) (f : Fin r → M),
      (∀ i : Fin r, i.1 = τ → f i = b) →
      (∀ i : Fin r, i.1 ≠ τ → f i = t) →
      (List.ofFn f).prod = t ^ τ * b * t ^ (r - 1 - τ)
  | 0, _, hτ, _, _, _, _, _ => by omega
  | r + 1, 0, _, b, t, f, hfb, hft => by
      rw [List.ofFn_succ, List.prod_cons, hfb 0 rfl,
        list_ofFn_prod_const t (fun i : Fin r => f i.succ)
          (fun i => hft i.succ (Nat.succ_ne_zero i.1))]
      simp
  | r + 1, τ + 1, hτ, b, t, f, hfb, hft => by
      have hτ' : τ < r := Nat.lt_of_succ_lt_succ hτ
      rw [List.ofFn_succ, List.prod_cons, hft 0 (Nat.zero_ne_add_one τ),
        list_ofFn_prod_single_at hτ' b t (fun i : Fin r => f i.succ)
          (fun i hi => hfb i.succ (by change i.1 + 1 = τ + 1; omega))
          (fun i hi => hft i.succ (by
            intro h
            apply hi
            simpa [Fin.val_succ] using h))]
      have hsub : r + 1 - 1 - (τ + 1) = r - 1 - τ := by omega
      rw [hsub, pow_succ', ← mul_assoc, ← mul_assoc]

private theorem list_ofFn_prod_single_zero {M : Type*} [Monoid M]
    {r : ℕ} (hr : 1 ≤ r) (a t : M) (f : Fin r → M)
    (hf0 : ∀ i : Fin r, i.1 = 0 → f i = a * t)
    (hfk : ∀ i : Fin r, i.1 ≠ 0 → f i = t) :
    (List.ofFn f).prod = a * t ^ r := by
  have h0 : 0 < r := by omega
  rw [list_ofFn_prod_single_at h0 (a * t) t f hf0 hfk, pow_zero, one_mul, mul_assoc,
    ← pow_succ', show r - 1 - 0 + 1 = r by omega]

private theorem list_ofFn_prod_two_points {M : Type*} [Monoid M]
    {r τ : ℕ} (hτ1 : 1 ≤ τ) (hτr : τ < r) (a t : M) (f : Fin r → M)
    (hf0 : ∀ i : Fin r, i.1 = 0 → f i = a * t)
    (hfτ : ∀ i : Fin r, i.1 = τ → f i = a * t)
    (hf_other : ∀ i : Fin r, i.1 ≠ 0 → i.1 ≠ τ → f i = t) :
    (List.ofFn f).prod = a * t ^ τ * a * t ^ (r - τ) := by
  cases r with
  | zero => omega
  | succ m =>
      have hτm : τ - 1 < m := by omega
      rw [List.ofFn_succ, List.prod_cons, hf0 0 rfl,
        list_ofFn_prod_single_at hτm (a * t) t (fun i : Fin m => f i.succ)
          (fun i hi => hfτ i.succ (by change i.1 + 1 = τ; omega))
          (fun i hi => hf_other i.succ (Nat.succ_ne_zero i.1)
            (by change i.1 + 1 ≠ τ; omega))]
      have h1 : (a * t) * (t ^ (τ - 1) * (a * t) * t ^ (m - 1 - (τ - 1))) =
          a * (t * t ^ (τ - 1)) * a * (t * t ^ (m - 1 - (τ - 1))) := by
        simp only [mul_assoc]
      rw [h1, ← pow_succ', ← pow_succ',
        show τ - 1 + 1 = τ by omega,
        show m - 1 - (τ - 1) + 1 = m + 1 - τ by omega]

private theorem finEquiv_apply_eq_natCast {r : ℕ} [NeZero r] (i : Fin r) :
    ZMod.finEquiv r i = (i.1 : ZMod r) := by
  rcases eq_or_lt_of_le (Nat.one_le_iff_ne_zero.mpr (NeZero.ne r)) with hr1 | hr2
  · subst hr1
    exact @Subsingleton.elim (ZMod 1) inferInstance _ _
  · have haux : ∀ (n : ℕ) (hn : n < r), ZMod.finEquiv r ⟨n, hn⟩ = (n : ZMod r) := by
      intro n
      induction n with
      | zero =>
          intro hn
          have h0 : (⟨0, hn⟩ : Fin r) = 0 := rfl
          rw [h0, map_zero, Nat.cast_zero]
      | succ n ih =>
          intro hn
          have hadd : (⟨n + 1, hn⟩ : Fin r) = ⟨n, Nat.lt_of_succ_lt hn⟩ + 1 := by
            apply Fin.ext
            rw [Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt hr2, Nat.mod_eq_of_lt hn]
          rw [hadd, map_add, map_one, ih (Nat.lt_of_succ_lt hn), Nat.cast_add, Nat.cast_one]
    exact haux i.1 i.2

/-- Project a 4D site `x : Site4D L` onto the single-slice 4D torus
`sliceLengths (fun j => L j.succ) = Fin.cons 1 (fun j => L j.succ)`. -/
def zeroSliceSiteProject {L : Fin 4 → ℕ} (x : Site4D L) :
    _root_.TruthMines.Core.MeasureTheory.GaugeTheory.Site4D
      (_root_.TruthMines.Core.MeasureTheory.GaugeTheory.WilsonTransfer.sliceLengths
        (fun j : Fin 3 => L j.succ)) :=
  Fin.cons (0 : ZMod 1) (fun j : Fin 3 => x j.succ)

/-- Embed a spatial slice link configuration `V : SliceSpace (fun j => L j.succ) N` into a full 4D
periodic configuration `GaugeConfig N L` (constant along Euclidean time, `1` on temporal links). -/
def zeroSliceEmbed {N : ℕ} {L : Fin 4 → ℕ}
    (V : _root_.TruthMines.Core.MeasureTheory.GaugeTheory.WilsonTransfer.SliceSpace
      (fun j : Fin 3 => L j.succ) N) :
    GaugeConfig N L :=
  fun e => if h : e.2 ≠ 0 then V ⟨(zeroSliceSiteProject e.1, e.2), h⟩ else 1

theorem continuous_zeroSliceEmbed {N : ℕ} {L : Fin 4 → ℕ} :
    Continuous (zeroSliceEmbed (N := N) (L := L)) := by
  refine continuous_pi fun e => ?_
  by_cases h : e.2 ≠ 0
  · simpa only [zeroSliceEmbed, dite_eq_left h] using
      (continuous_apply
        (⟨(zeroSliceSiteProject e.1, e.2), h⟩ :
          _root_.TruthMines.Core.MeasureTheory.GaugeTheory.WilsonTransfer.SliceLink
            (fun j : Fin 3 => L j.succ)))
  · simp only [zeroSliceEmbed, dite_eq_right h]
    exact continuous_const

/-- Lift any continuous real-valued 4D observable `F : GaugeConfig N L → ℝ` to a continuous
complex-valued spatial slice function `C(SliceSpace (fun j => L j.succ) N, ℂ)`. -/
def zeroSliceToSliceMap {N : ℕ} {L : Fin 4 → ℕ}
    (F : GaugeConfig N L → ℝ) (hF_cont : Continuous F) :
    C(_root_.TruthMines.Core.MeasureTheory.GaugeTheory.WilsonTransfer.SliceSpace
      (fun j : Fin 3 => L j.succ) N, ℂ) :=
  ⟨fun V => ((F (zeroSliceEmbed V) : ℝ) : ℂ),
    Complex.continuous_ofReal.comp (hF_cont.comp continuous_zeroSliceEmbed)⟩

theorem zeroSliceToSliceMap_star {N : ℕ} {L : Fin 4 → ℕ}
    (F : GaugeConfig N L → ℝ) (hF_cont : Continuous F) :
    star (zeroSliceToSliceMap F hF_cont) = zeroSliceToSliceMap F hF_cont := by
  ext V
  change star ((F (zeroSliceEmbed V) : ℝ) : ℂ) = ((F (zeroSliceEmbed V) : ℝ) : ℂ)
  rw [Complex.star_def, Complex.conj_ofReal]

theorem zeroSliceToSliceMap_spatialSliceAt {N : ℕ} {L : Fin 4 → ℕ}
    {F : GaugeConfig N L → ℝ} (hF_zero : IsZeroSliceSpatialObservable F)
    (hF_cont : Continuous F) (U : GaugeConfig N L) (t : ZMod (L 0)) :
    zeroSliceToSliceMap F hF_cont
        (_root_.TruthMines.Core.MeasureTheory.GaugeTheory.WilsonTransfer.spatialSliceAt U t) =
      ((F (timeShiftConfig t U) : ℝ) : ℂ) := by
  change ((F (zeroSliceEmbed
      (_root_.TruthMines.Core.MeasureTheory.GaugeTheory.WilsonTransfer.spatialSliceAt U t)) : ℝ) : ℂ) =
    ((F (timeShiftConfig t U) : ℝ) : ℂ)
  apply congrArg Complex.ofReal
  refine hF_zero _ _ fun e hμ hx0 => ?_
  rcases e with ⟨x, μ⟩
  dsimp only at hμ hx0
  simp only [zeroSliceEmbed, dite_eq_left hμ, timeShiftConfig_apply,
    _root_.TruthMines.Core.MeasureTheory.GaugeTheory.WilsonTransfer.spatialSliceAt,
    zeroSliceSiteProject]
  apply congrArg U
  refine Prod.ext ?_ rfl
  funext ν
  refine Fin.cases ?_ (fun j => ?_) ν
  · change t = timeShiftSite t x 0
    simp [timeShiftSite, hx0]
  · change x j.succ = timeShiftSite t x j.succ
    simp [timeShiftSite, Fin.succ_ne_zero]

theorem zeroSliceToSliceMap_sliceGauge {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    {F : GaugeConfig N L → ℝ} (hF_zero : IsZeroSliceSpatialObservable F)
    (hF_cont : Continuous F)
    (hF_gauge : ∀ (g : Site4D L → SUN N) (U : GaugeConfig N L), F (gaugeTransform g U) = F U)
    (g : _root_.TruthMines.Core.MeasureTheory.GaugeTheory.WilsonTransfer.SliceGaugeGroup
      (S := fun j : Fin 3 => L j.succ) (N := N))
    (V : _root_.TruthMines.Core.MeasureTheory.GaugeTheory.WilsonTransfer.SliceSpace
      (fun j : Fin 3 => L j.succ) N) :
    zeroSliceToSliceMap F hF_cont
        (_root_.TruthMines.Core.MeasureTheory.GaugeTheory.WilsonTransfer.sliceGauge g V) =
      zeroSliceToSliceMap F hF_cont V := by
  change ((F (zeroSliceEmbed
      (_root_.TruthMines.Core.MeasureTheory.GaugeTheory.WilsonTransfer.sliceGauge g V)) : ℝ) : ℂ) =
    ((F (zeroSliceEmbed V) : ℝ) : ℂ)
  apply congrArg Complex.ofReal
  let g4 : Site4D L → SUN N := fun x => g (zeroSliceSiteProject x)
  have heq : F (zeroSliceEmbed
      (_root_.TruthMines.Core.MeasureTheory.GaugeTheory.WilsonTransfer.sliceGauge g V)) =
      F (gaugeTransform g4 (zeroSliceEmbed V)) := by
    refine hF_zero _ _ fun e hμ _ => ?_
    rcases e with ⟨x, μ⟩
    dsimp only at hμ
    obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.mpr hμ
    simp only [zeroSliceEmbed, dite_eq_left hμ,
      _root_.TruthMines.Core.MeasureTheory.GaugeTheory.WilsonTransfer.sliceGauge_apply,
      gaugeTransform, g4]
    have hshift :
        _root_.TruthMines.Core.MeasureTheory.GaugeTheory.shiftSite
          (zeroSliceSiteProject x) j.succ =
        zeroSliceSiteProject (shiftSite x j.succ) := by
      funext ν
      refine Fin.cases ?_ (fun k => ?_) ν
      · exact @Subsingleton.elim (ZMod 1) inferInstance _ _
      · change Function.update (zeroSliceSiteProject x) j.succ
            (zeroSliceSiteProject x j.succ + 1) k.succ =
          Function.update x j.succ (x j.succ + 1) k.succ
        by_cases hkj : k = j
        · subst hkj
          rw [Function.update_self, Function.update_self]
          rfl
        · have hne : k.succ ≠ j.succ := fun h => hkj (Fin.succ_inj.mp h)
          rw [Function.update_of_ne hne, Function.update_of_ne hne]
          rfl
    rw [hshift]
  rw [heq, hF_gauge]

private theorem physicalSliceMultiplier_congr
    {S : Fin 3 → ℕ} [∀ j, NeZero (S j)] {N : ℕ}
    {Φ Ψ : C(_root_.TruthMines.Core.MeasureTheory.GaugeTheory.WilsonTransfer.SliceSpace S N, ℂ)}
    (h : Φ = Ψ)
    (hΦ : ∀ g V,
      Φ (_root_.TruthMines.Core.MeasureTheory.GaugeTheory.WilsonTransfer.sliceGauge g V) = Φ V)
    (hΨ : ∀ g V,
      Ψ (_root_.TruthMines.Core.MeasureTheory.GaugeTheory.WilsonTransfer.sliceGauge g V) = Ψ V) :
    _root_.TruthMines.Core.MeasureTheory.GaugeTheory.WilsonTransfer.physicalSliceMultiplier Φ hΦ =
      _root_.TruthMines.Core.MeasureTheory.GaugeTheory.WilsonTransfer.physicalSliceMultiplier Ψ hΨ := by
  subst h
  rfl

private theorem physicalSliceMultiplier_one
    {S : Fin 3 → ℕ} [∀ j, NeZero (S j)] {N : ℕ}
    (h1 : ∀ g (V : _root_.TruthMines.Core.MeasureTheory.GaugeTheory.WilsonTransfer.SliceSpace S N),
      (1 : C(_, ℂ))
        (_root_.TruthMines.Core.MeasureTheory.GaugeTheory.WilsonTransfer.sliceGauge g V) =
        (1 : C(_, ℂ)) V) :
    _root_.TruthMines.Core.MeasureTheory.GaugeTheory.WilsonTransfer.physicalSliceMultiplier
        (1 : C(_, ℂ)) h1 =
      (1 : _root_.TruthMines.Core.MeasureTheory.GaugeTheory.WilsonTransfer.gaugeFixed
          (S := S) (N := N) →L[ℂ]
        _root_.TruthMines.Core.MeasureTheory.GaugeTheory.WilsonTransfer.gaugeFixed
          (S := S) (N := N)) := by
  refine ContinuousLinearMap.ext fun f => Subtype.ext (Lp.ext ?_)
  filter_upwards
    [_root_.TruthMines.Core.MeasureTheory.GaugeTheory.WilsonTransfer.physicalSliceMultiplier_apply_ae
      (1 : C(_, ℂ)) h1 f] with V hV
  simpa using hV

private theorem physicalSliceMultiplier_mul
    {S : Fin 3 → ℕ} [∀ j, NeZero (S j)] {N : ℕ}
    (Φ Ψ : C(_root_.TruthMines.Core.MeasureTheory.GaugeTheory.WilsonTransfer.SliceSpace S N, ℂ))
    (hΦ : ∀ g V,
      Φ (_root_.TruthMines.Core.MeasureTheory.GaugeTheory.WilsonTransfer.sliceGauge g V) = Φ V)
    (hΨ : ∀ g V,
      Ψ (_root_.TruthMines.Core.MeasureTheory.GaugeTheory.WilsonTransfer.sliceGauge g V) = Ψ V)
    (hΦΨ : ∀ g V,
      (Φ * Ψ) (_root_.TruthMines.Core.MeasureTheory.GaugeTheory.WilsonTransfer.sliceGauge g V) =
        (Φ * Ψ) V) :
    _root_.TruthMines.Core.MeasureTheory.GaugeTheory.WilsonTransfer.physicalSliceMultiplier
        (Φ * Ψ) hΦΨ =
      _root_.TruthMines.Core.MeasureTheory.GaugeTheory.WilsonTransfer.physicalSliceMultiplier Φ hΦ *
        _root_.TruthMines.Core.MeasureTheory.GaugeTheory.WilsonTransfer.physicalSliceMultiplier Ψ hΨ := by
  refine ContinuousLinearMap.ext fun f => Subtype.ext (Lp.ext ?_)
  let gΨ := _root_.TruthMines.Core.MeasureTheory.GaugeTheory.WilsonTransfer.physicalSliceMultiplier Ψ hΨ f
  filter_upwards
    [_root_.TruthMines.Core.MeasureTheory.GaugeTheory.WilsonTransfer.physicalSliceMultiplier_apply_ae
      (Φ * Ψ) hΦΨ f,
     _root_.TruthMines.Core.MeasureTheory.GaugeTheory.WilsonTransfer.physicalSliceMultiplier_apply_ae
      Φ hΦ gΨ,
     _root_.TruthMines.Core.MeasureTheory.GaugeTheory.WilsonTransfer.physicalSliceMultiplier_apply_ae
      Ψ hΨ f] with V h1 h2 h3
  change ((_root_.TruthMines.Core.MeasureTheory.GaugeTheory.WilsonTransfer.physicalSliceMultiplier
      (Φ * Ψ) hΦΨ f).1 : _ → ℂ) V =
    ((_root_.TruthMines.Core.MeasureTheory.GaugeTheory.WilsonTransfer.physicalSliceMultiplier
      Φ hΦ gΨ).1 : _ → ℂ) V
  rw [h1, h2, h3, ContinuousMap.mul_apply, mul_assoc]

private theorem norm_physicalSliceMultiplier_apply_le
    {S : Fin 3 → ℕ} [∀ j, NeZero (S j)] {N : ℕ}
    (Φ : C(_root_.TruthMines.Core.MeasureTheory.GaugeTheory.WilsonTransfer.SliceSpace S N, ℂ))
    (hΦ : ∀ g V,
      Φ (_root_.TruthMines.Core.MeasureTheory.GaugeTheory.WilsonTransfer.sliceGauge g V) = Φ V)
    {B : ℝ} (hB_nn : 0 ≤ B) (hΦ_bd : ∀ V, ‖Φ V‖ ≤ B)
    (f : _root_.TruthMines.Core.MeasureTheory.GaugeTheory.WilsonTransfer.gaugeFixed
      (S := S) (N := N)) :
    ‖_root_.TruthMines.Core.MeasureTheory.GaugeTheory.WilsonTransfer.physicalSliceMultiplier
        Φ hΦ f‖ ≤ B * ‖f‖ := by
  let G := _root_.TruthMines.Core.MeasureTheory.GaugeTheory.WilsonTransfer.gaugeFixed (S := S) (N := N)
  set μ := _root_.TruthMines.Core.MeasureTheory.GaugeTheory.WilsonTransfer.sunProductHaar N
    (_root_.TruthMines.Core.MeasureTheory.GaugeTheory.WilsonTransfer.SliceLink S)
  let Mf := _root_.TruthMines.Core.MeasureTheory.GaugeTheory.WilsonTransfer.physicalSliceMultiplier Φ hΦ f
  have hsq_eq : ∀ w : G, ‖w‖ ^ 2 = ∫ V, ‖(w.1 : _ → ℂ) V‖ ^ 2 ∂μ := by
    intro w
    have hw_inner : ⟪w, w⟫_ℂ = ((‖w‖ ^ 2 : ℝ) : ℂ) := by
      rw [inner_self_eq_norm_sq_to_K]
      norm_cast
    have hre1 : (⟪w, w⟫_ℂ).re = ‖w‖ ^ 2 := by rw [hw_inner, Complex.ofReal_re]
    rw [← hre1, G.coe_inner, L2.inner_def]
    have hcomm := (Complex.reCLM.integral_comp_comm (L2.integrable_inner w.1 w.1)).symm
    change (Complex.reCLM (∫ a, ⟪(w.1 : _ → ℂ) a, (w.1 : _ → ℂ) a⟫_ℂ ∂μ)) = _
    rw [hcomm]
    refine integral_congr_ae (Filter.Eventually.of_forall fun V => ?_)
    change (⟪(w.1 : _ → ℂ) V, (w.1 : _ → ℂ) V⟫_ℂ).re = ‖(w.1 : _ → ℂ) V‖ ^ 2
    rw [inner_self_eq_norm_sq_to_K]
    norm_cast
  have hint_norm : ∀ w : G, Integrable (fun V => ‖(w.1 : _ → ℂ) V‖ ^ 2) μ := by
    intro w
    refine (Complex.reCLM.integrable_comp (L2.integrable_inner w.1 w.1)).congr
      (Filter.Eventually.of_forall fun V => ?_)
    change (⟪(w.1 : _ → ℂ) V, (w.1 : _ → ℂ) V⟫_ℂ).re = ‖(w.1 : _ → ℂ) V‖ ^ 2
    rw [inner_self_eq_norm_sq_to_K]
    norm_cast
  have hae : (fun V => ‖(Mf.1 : _ → ℂ) V‖ ^ 2) ≤ᵐ[μ]
      fun V => B ^ 2 * ‖(f.1 : _ → ℂ) V‖ ^ 2 := by
    filter_upwards
      [_root_.TruthMines.Core.MeasureTheory.GaugeTheory.WilsonTransfer.physicalSliceMultiplier_apply_ae
        Φ hΦ f] with V hV
    rw [hV, norm_mul, mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hΦ_bd V) 2) (sq_nonneg _)
  have hsq_le : ‖Mf‖ ^ 2 ≤ (B * ‖f‖) ^ 2 := by
    rw [hsq_eq Mf, mul_pow, hsq_eq f, ← integral_const_mul]
    exact integral_mono_ae (hint_norm Mf) ((hint_norm f).const_mul (B ^ 2)) hae
  have hsqrt := Real.sqrt_le_sqrt hsq_le
  rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (mul_nonneg hB_nn (norm_nonneg _))] at hsqrt

private theorem conj_mul_self_eq_norm_sq_ofReal (z : ℂ) :
    (starRingEnd ℂ) z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]

private theorem re_inner_smul_div_ofReal
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (x y : H) (c Z : ℝ) :
    (⟪x, (c : ℂ) • y⟫_ℂ / (Z : ℂ)).re = (c * (⟪x, y⟫_ℂ).re) / Z := by
  rw [inner_smul_right, div_eq_mul_inv, mul_comm _ (Z : ℂ)⁻¹, ← mul_assoc,
    ← Complex.ofReal_inv, ← Complex.ofReal_mul, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  ring

private theorem selfAdjoint_eigenbasis_quadratic_bounds
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {ι : Type*} (e : HilbertBasis ι ℂ H)
    (T_op : H →L[ℂ] H) (hT_sa : IsSelfAdjoint T_op)
    (lam : ι → ℝ) (hlam_nn : ∀ k, 0 ≤ lam k)
    (heig : ∀ k, T_op (e k) = (lam k : ℂ) • e k)
    {j₀ : ι} (hmax : ∀ k, lam k ≤ lam j₀)
    {q : ℝ} (hq_nn : 0 ≤ q) (hgap : ∀ k, k ≠ j₀ → lam k ≤ q * lam j₀)
    (τ : ℕ) (v : H) :
    0 ≤ (⟪v, (T_op ^ τ) v⟫_ℂ).re ∧
    (⟪v, (T_op ^ τ) v⟫_ℂ).re ≤ (lam j₀) ^ τ * ‖v‖ ^ 2 ∧
    (⟪v, (T_op ^ τ) v⟫_ℂ).re ≤
      (lam j₀) ^ τ * ‖⟪e j₀, v⟫_ℂ‖ ^ 2 + q ^ τ * (lam j₀) ^ τ * ‖v‖ ^ 2 := by
  have hT_symm : ∀ x y : H, ⟪T_op x, y⟫_ℂ = ⟪x, T_op y⟫_ℂ := fun x y => by
    have h := ContinuousLinearMap.adjoint_inner_right T_op x y
    rw [← ContinuousLinearMap.star_eq_adjoint, hT_sa.star_eq] at h
    exact h.symm
  have hinner_pow : ∀ (t : ℕ) (k : ι),
      ⟪e k, (T_op ^ t) v⟫_ℂ = (((lam k) ^ t : ℝ) : ℂ) * ⟪e k, v⟫_ℂ := by
    intro t k
    induction t with
    | zero => simp
    | succ t ih =>
        rw [pow_succ', mul_apply_eq_comp,
          ← hT_symm (e k) ((T_op ^ t) v),
          heig k, inner_smul_left, Complex.conj_ofReal, ih,
          ← mul_assoc, ← Complex.ofReal_mul, ← pow_succ']
  have hspec_C : HasSum
      (fun k : ι => ((((lam k) ^ τ * ‖⟪e k, v⟫_ℂ‖ ^ 2 : ℝ)) : ℂ))
      ⟪v, (T_op ^ τ) v⟫_ℂ := by
    refine (e.hasSum_inner_mul_inner v ((T_op ^ τ) v)).congr_fun fun k => ?_
    rw [hinner_pow τ k, ← inner_conj_symm v (e k)]
    have hrew :
        (starRingEnd ℂ) ⟪e k, v⟫_ℂ * ((((lam k) ^ τ : ℝ) : ℂ) * ⟪e k, v⟫_ℂ) =
          (((lam k) ^ τ : ℝ) : ℂ) * ((starRingEnd ℂ) ⟪e k, v⟫_ℂ * ⟪e k, v⟫_ℂ) := by ring
    rw [hrew, conj_mul_self_eq_norm_sq_ofReal, ← Complex.ofReal_mul]
  have hspec : HasSum (fun k : ι => (lam k) ^ τ * ‖⟪e k, v⟫_ℂ‖ ^ 2)
      (⟪v, (T_op ^ τ) v⟫_ℂ).re := by
    have hre := Complex.reCLM.hasSum hspec_C
    simpa only [Complex.reCLM_apply, Complex.ofReal_re] using hre
  have hparseval_C : HasSum (fun k : ι => ((‖⟪e k, v⟫_ℂ‖ ^ 2 : ℝ) : ℂ))
      ((‖v‖ ^ 2 : ℝ) : ℂ) := by
    have hvv : ⟪v, v⟫_ℂ = ((‖v‖ ^ 2 : ℝ) : ℂ) := by
      rw [inner_self_eq_norm_sq_to_K]
      norm_cast
    rw [← hvv]
    refine (e.hasSum_inner_mul_inner v v).congr_fun fun k => ?_
    rw [← inner_conj_symm v (e k), conj_mul_self_eq_norm_sq_ofReal]
  have hparseval : HasSum (fun k : ι => ‖⟪e k, v⟫_ℂ‖ ^ 2) (‖v‖ ^ 2) := by
    have hre := Complex.reCLM.hasSum hparseval_C
    simpa only [Complex.reCLM_apply, Complex.ofReal_re] using hre
  have hnn : 0 ≤ (⟪v, (T_op ^ τ) v⟫_ℂ).re :=
    ge_of_tendsto hspec (Filter.Eventually.of_forall fun F =>
      Finset.sum_nonneg fun k _ => mul_nonneg (pow_nonneg (hlam_nn k) τ) (sq_nonneg _))
  have hub_all : (⟪v, (T_op ^ τ) v⟫_ℂ).re ≤ (lam j₀) ^ τ * ‖v‖ ^ 2 := by
    refine hasSum_le (fun k => ?_) hspec (hparseval.mul_left ((lam j₀) ^ τ))
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (hlam_nn k) (hmax k) τ) (sq_nonneg _)
  have hub_gap : (⟪v, (T_op ^ τ) v⟫_ℂ).re ≤
      (lam j₀) ^ τ * ‖⟪e j₀, v⟫_ℂ‖ ^ 2 + q ^ τ * (lam j₀) ^ τ * ‖v‖ ^ 2 := by
    have hrhs := (hasSum_ite_eq j₀ ((lam j₀) ^ τ * ‖⟪e j₀, v⟫_ℂ‖ ^ 2)).add
      (hparseval.mul_left (q ^ τ * (lam j₀) ^ τ))
    refine hasSum_le (fun k => ?_) hspec hrhs
    by_cases hk : k = j₀
    · rw [hk]
      simp only [↓reduceIte]
      have hpos_term : 0 ≤ q ^ τ * (lam j₀) ^ τ * ‖⟪e j₀, v⟫_ℂ‖ ^ 2 :=
        mul_nonneg (mul_nonneg (pow_nonneg hq_nn τ) (pow_nonneg (hlam_nn j₀) τ)) (sq_nonneg _)
      linarith
    · simp only [hk, ↓reduceIte, zero_add]
      have hpow_le : (lam k) ^ τ ≤ (q * lam j₀) ^ τ :=
        pow_le_pow_left₀ (hlam_nn k) (hgap k hk) τ
      rw [mul_pow] at hpow_le
      exact mul_le_mul_of_nonneg_right hpow_le (sq_nonneg _)
  exact ⟨hnn, hub_all, hub_gap⟩

private lemma clm_three_mul_apply_smul
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (A B C : E →L[ℂ] E) (x y : E) (c : ℂ) (hx : C x = c • y) :
    ((A * B) * C) x = c • A (B y) := by
  change A (B (C x)) = c • A (B y)
  rw [hx, B.map_smul, A.map_smul]

private lemma clm_four_mul_apply_smul
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (A B C D : E →L[ℂ] E) (x y : E) (c : ℂ) (hx : D x = c • y) :
    (A * B * C * D) x = c • A (B (C y)) := by
  change A (B (C (D x))) = c • A (B (C y))
  rw [hx, C.map_smul, B.map_smul, A.map_smul]

private theorem abstract_transfer_trace_correlator_bounds
    {ι : Type*} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (e : HilbertBasis ι ℂ E) (T_op M_F : E →L[ℂ] E) (hT_sa : IsSelfAdjoint T_op)
    (lam : ι → ℝ) (hlam_nn : ∀ j, 0 ≤ lam j)
    {j₀ : ι} (hj₀_pos : 0 < lam j₀) (hmax : ∀ j, lam j ≤ lam j₀)
    (heig : ∀ j, T_op (e j) = (lam j : ℂ) • e j)
    {L0 T₀ τ : ℕ} (heven : L0 = 2 * T₀)
    (hτ1 : 1 ≤ τ) (hτT₀ : τ ≤ T₀)
    {Z_L q E₀ B V_F C_F : ℝ}
    (hZ_pos : 0 < Z_L) (hZ_ge_j₀ : (lam j₀) ^ L0 ≤ Z_L)
    (hq_nn : 0 ≤ q) (hgap : ∀ j, j ≠ j₀ → lam j ≤ q * lam j₀)
    (hE₀_sum : HasSum (fun j : ι => if j = j₀ then 0 else (lam j / lam j₀) ^ T₀) E₀)
    (hB_nn : 0 ≤ B) (hMF_norm : ∀ j : ι, ‖M_F (e j)‖ ≤ 2 * B)
    (hsum_mean : HasSum (fun j : ι => (((lam j) ^ L0 : ℝ) : ℂ) * ⟪e j, M_F (e j)⟫_ℂ) 0)
    (hsum_var : HasSum (fun j : ι => ((lam j) ^ L0 * ‖M_F (e j)‖ ^ 2) / Z_L) V_F)
    (hsum_corr : HasSum (fun j : ι =>
        ((lam j) ^ (L0 - τ) * (⟪M_F (e j), (T_op ^ τ) (M_F (e j))⟫_ℂ).re) / Z_L) C_F) :
    0 ≤ C_F ∧ C_F ≤ q ^ τ * V_F + 8 * E₀ * B ^ 2 := by
  classical
  have hτ_lt : τ < L0 := by omega
  have hj₀_diag_bound : ‖⟪e j₀, M_F (e j₀)⟫_ℂ‖ ≤ 2 * B * E₀ := by
    have hexc_mean :
        HasSum (fun j : ι => if j = j₀ then (0 : ℂ) else
          (((lam j / lam j₀) ^ L0 : ℝ) : ℂ) * ⟪e j, M_F (e j)⟫_ℂ)
          (-⟪e j₀, M_F (e j₀)⟫_ℂ) := by
      have hdiv := hsum_mean.mul_left ((((lam j₀) ^ L0 : ℝ) : ℂ)⁻¹)
      rw [mul_zero] at hdiv
      have hsub := hdiv.sub (hasSum_ite_eq j₀ ⟪e j₀, M_F (e j₀)⟫_ℂ)
      rw [zero_sub] at hsub
      refine hsub.congr_fun fun j => ?_
      by_cases hj : j = j₀
      · rw [hj]
        have hne : (((lam j₀) ^ L0 : ℝ) : ℂ) ≠ 0 :=
          Complex.ofReal_ne_zero.mpr (ne_of_gt (pow_pos hj₀_pos L0))
        simp only [↓reduceIte]
        rw [inv_mul_cancel_left₀ hne, sub_self]
      · simp only [hj, ↓reduceIte, sub_zero, ← mul_assoc, div_pow, Complex.ofReal_div]
        rw [inv_mul_eq_div]
    have hdom := hE₀_sum.mul_left (2 * B)
    have hterm_dom : ∀ j : ι,
        ‖if j = j₀ then (0 : ℂ) else (((lam j / lam j₀) ^ L0 : ℝ) : ℂ) * ⟪e j, M_F (e j)⟫_ℂ‖ ≤
          (2 * B) * (if j = j₀ then 0 else (lam j / lam j₀) ^ T₀) := by
      intro j
      by_cases hj : j = j₀
      · simp [hj]
      · simp only [hj, ↓reduceIte, norm_mul, Complex.norm_real, Real.norm_eq_abs]
        have hq_nn' : 0 ≤ lam j / lam j₀ := div_nonneg (hlam_nn j) (le_of_lt hj₀_pos)
        have hq_le1' : lam j / lam j₀ ≤ 1 := (div_le_one hj₀_pos).mpr (hmax j)
        rw [abs_of_nonneg (pow_nonneg hq_nn' L0)]
        have hpow_le : (lam j / lam j₀) ^ L0 ≤ (lam j / lam j₀) ^ T₀ :=
          pow_le_pow_of_le_one hq_nn' hq_le1' (by omega)
        have hcs : ‖⟪e j, M_F (e j)⟫_ℂ‖ ≤ 2 * B := by
          calc
            ‖⟪e j, M_F (e j)⟫_ℂ‖ ≤ ‖e j‖ * ‖M_F (e j)‖ := norm_inner_le_norm _ _
            _ = ‖M_F (e j)‖ := by rw [e.orthonormal.1 j, one_mul]
            _ ≤ 2 * B := hMF_norm j
        calc
          (lam j / lam j₀) ^ L0 * ‖⟪e j, M_F (e j)⟫_ℂ‖
              ≤ (lam j / lam j₀) ^ T₀ * (2 * B) :=
                mul_le_mul hpow_le hcs (norm_nonneg _) (pow_nonneg hq_nn' T₀)
          _ = (2 * B) * (lam j / lam j₀) ^ T₀ := mul_comm _ _
    have hle : ‖-⟪e j₀, M_F (e j₀)⟫_ℂ‖ ≤ (2 * B) * E₀ :=
      le_of_tendsto_of_tendsto hexc_mean.norm hdom
        (Filter.Eventually.of_forall fun F =>
          (norm_sum_le F _).trans (Finset.sum_le_sum fun j _ => hterm_dom j))
    simpa only [norm_neg, mul_assoc] using hle
  have hE₀_nn : 0 ≤ E₀ :=
    ge_of_tendsto hE₀_sum (Filter.Eventually.of_forall fun F =>
      Finset.sum_nonneg fun j _ => by
        by_cases hj : j = j₀
        · simp [hj]
        · simp only [hj, ↓reduceIte]
          exact pow_nonneg (div_nonneg (hlam_nn j) (le_of_lt hj₀_pos)) T₀)
  have hj₀_diag_sq : ‖⟪e j₀, M_F (e j₀)⟫_ℂ‖ ^ 2 ≤ 4 * E₀ * B ^ 2 := by
    have hcs0 : ‖⟪e j₀, M_F (e j₀)⟫_ℂ‖ ≤ 2 * B := by
      calc
        ‖⟪e j₀, M_F (e j₀)⟫_ℂ‖ ≤ ‖e j₀‖ * ‖M_F (e j₀)‖ := norm_inner_le_norm _ _
        _ = ‖M_F (e j₀)‖ := by rw [e.orthonormal.1 j₀, one_mul]
        _ ≤ 2 * B := hMF_norm j₀
    calc
      ‖⟪e j₀, M_F (e j₀)⟫_ℂ‖ ^ 2 = ‖⟪e j₀, M_F (e j₀)⟫_ℂ‖ * ‖⟪e j₀, M_F (e j₀)⟫_ℂ‖ := sq _
      _ ≤ (2 * B) * (2 * B * E₀) :=
        mul_le_mul hcs0 hj₀_diag_bound (norm_nonneg _) (by positivity)
      _ = 4 * E₀ * B ^ 2 := by ring
  have hj₀_var_le : ((lam j₀) ^ L0 * ‖M_F (e j₀)‖ ^ 2) / Z_L ≤ V_F := by
    simpa using sum_le_hasSum ({j₀} : Finset ι)
      (fun j _ => div_nonneg (mul_nonneg (pow_nonneg (hlam_nn j) L0) (sq_nonneg _))
        (le_of_lt hZ_pos)) hsum_var
  have hquad := fun j : ι =>
    selfAdjoint_eigenbasis_quadratic_bounds e T_op hT_sa lam hlam_nn heig hmax hq_nn hgap τ (M_F (e j))
  have hos_nn : 0 ≤ C_F :=
    ge_of_tendsto hsum_corr (Filter.Eventually.of_forall fun F_fin =>
      Finset.sum_nonneg fun j _ =>
        div_nonneg (mul_nonneg (pow_nonneg (hlam_nn j) _) (hquad j).1) (le_of_lt hZ_pos))
  let dom : ι → ℝ := fun j =>
    if j = j₀ then
      (((lam j₀) ^ L0 * ‖⟪e j₀, M_F (e j₀)⟫_ℂ‖ ^ 2) / Z_L +
        q ^ τ * (((lam j₀) ^ L0 * ‖M_F (e j₀)‖ ^ 2) / Z_L))
    else
      (4 * B ^ 2) * (if j = j₀ then 0 else (lam j / lam j₀) ^ T₀)
  have hdom_sum :
      HasSum dom
        ((((lam j₀) ^ L0 * ‖⟪e j₀, M_F (e j₀)⟫_ℂ‖ ^ 2) / Z_L +
            q ^ τ * (((lam j₀) ^ L0 * ‖M_F (e j₀)‖ ^ 2) / Z_L)) +
          (4 * B ^ 2) * E₀) := by
    have h1 := hasSum_ite_eq j₀
      ((((lam j₀) ^ L0 * ‖⟪e j₀, M_F (e j₀)⟫_ℂ‖ ^ 2) / Z_L +
        q ^ τ * (((lam j₀) ^ L0 * ‖M_F (e j₀)‖ ^ 2) / Z_L)))
    have h2 := hE₀_sum.mul_left (4 * B ^ 2)
    refine (h1.add h2).congr_fun fun j => ?_
    dsimp only [dom]
    by_cases hj : j = j₀ <;> simp [hj]
  have hterm_le : ∀ j : ι,
      ((lam j) ^ (L0 - τ) * (⟪M_F (e j), (T_op ^ τ) (M_F (e j))⟫_ℂ).re) / Z_L ≤ dom j := by
    intro j
    have hpow_split : (lam j₀) ^ (L0 - τ) * (lam j₀) ^ τ = (lam j₀) ^ L0 := by
      rw [← pow_add, Nat.sub_add_cancel (le_of_lt hτ_lt)]
    by_cases hj : j = j₀
    · rw [hj]
      dsimp only [dom]
      simp only [↓reduceIte]
      have hq0 := (hquad j₀).2.2
      have hmul := mul_le_mul_of_nonneg_left hq0 (pow_nonneg (le_of_lt hj₀_pos) (L0 - τ))
      have hdiv := div_le_div_of_nonneg_right hmul (le_of_lt hZ_pos)
      refine le_trans hdiv (le_of_eq ?_)
      have hrew :
          (lam j₀) ^ (L0 - τ) *
              ((lam j₀) ^ τ * ‖⟪e j₀, M_F (e j₀)⟫_ℂ‖ ^ 2 +
                q ^ τ * (lam j₀) ^ τ * ‖M_F (e j₀)‖ ^ 2) =
            (lam j₀) ^ L0 * ‖⟪e j₀, M_F (e j₀)⟫_ℂ‖ ^ 2 +
              q ^ τ * ((lam j₀) ^ L0 * ‖M_F (e j₀)‖ ^ 2) := by
        calc
          (lam j₀) ^ (L0 - τ) *
              ((lam j₀) ^ τ * ‖⟪e j₀, M_F (e j₀)⟫_ℂ‖ ^ 2 +
                q ^ τ * (lam j₀) ^ τ * ‖M_F (e j₀)‖ ^ 2)
              = ((lam j₀) ^ (L0 - τ) * (lam j₀) ^ τ) * ‖⟪e j₀, M_F (e j₀)⟫_ℂ‖ ^ 2 +
                  q ^ τ * (((lam j₀) ^ (L0 - τ) * (lam j₀) ^ τ) * ‖M_F (e j₀)‖ ^ 2) := by ring
          _ = (lam j₀) ^ L0 * ‖⟪e j₀, M_F (e j₀)⟫_ℂ‖ ^ 2 +
                q ^ τ * ((lam j₀) ^ L0 * ‖M_F (e j₀)‖ ^ 2) := by rw [hpow_split]
      rw [hrew]
      ring
    · dsimp only [dom]
      simp only [hj, ↓reduceIte]
      have hq_all := (hquad j).2.1
      have hnorm_sq : ‖M_F (e j)‖ ^ 2 ≤ 4 * B ^ 2 := by
        have h1 := pow_le_pow_left₀ (norm_nonneg _) (hMF_norm j) 2
        linarith
      have h1 : (lam j) ^ (L0 - τ) * (⟪M_F (e j), (T_op ^ τ) (M_F (e j))⟫_ℂ).re ≤
          (lam j) ^ (L0 - τ) * ((lam j₀) ^ τ * (4 * B ^ 2)) := by
        refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg (hlam_nn j) _)
        exact le_trans hq_all (mul_le_mul_of_nonneg_left hnorm_sq (pow_nonneg (le_of_lt hj₀_pos) τ))
      have h2 : ((lam j) ^ (L0 - τ) * ((lam j₀) ^ τ * (4 * B ^ 2))) / Z_L ≤
          ((lam j) ^ (L0 - τ) * ((lam j₀) ^ τ * (4 * B ^ 2))) / (lam j₀) ^ L0 :=
        div_le_div_of_nonneg_left
          (mul_nonneg (pow_nonneg (hlam_nn j) _)
            (mul_nonneg (pow_nonneg (le_of_lt hj₀_pos) τ) (by positivity)))
          (pow_pos hj₀_pos L0) hZ_ge_j₀
      have h3 : ((lam j) ^ (L0 - τ) * ((lam j₀) ^ τ * (4 * B ^ 2))) / (lam j₀) ^ L0 =
          (4 * B ^ 2) * (lam j / lam j₀) ^ (L0 - τ) := by
        rw [← hpow_split, div_pow]
        have hne1 : (lam j₀) ^ (L0 - τ) ≠ 0 := ne_of_gt (pow_pos hj₀_pos _)
        have hne2 : (lam j₀) ^ τ ≠ 0 := ne_of_gt (pow_pos hj₀_pos _)
        field_simp [hne1, hne2]
      have h4 : (lam j / lam j₀) ^ (L0 - τ) ≤ (lam j / lam j₀) ^ T₀ :=
        pow_le_pow_of_le_one (div_nonneg (hlam_nn j) (le_of_lt hj₀_pos))
          ((div_le_one hj₀_pos).mpr (hmax j)) (by omega)
      calc
        ((lam j) ^ (L0 - τ) * (⟪M_F (e j), (T_op ^ τ) (M_F (e j))⟫_ℂ).re) / Z_L
            ≤ ((lam j) ^ (L0 - τ) * ((lam j₀) ^ τ * (4 * B ^ 2))) / Z_L :=
              div_le_div_of_nonneg_right h1 (le_of_lt hZ_pos)
        _ ≤ ((lam j) ^ (L0 - τ) * ((lam j₀) ^ τ * (4 * B ^ 2))) / (lam j₀) ^ L0 := h2
        _ = (4 * B ^ 2) * (lam j / lam j₀) ^ (L0 - τ) := h3
        _ ≤ (4 * B ^ 2) * (lam j / lam j₀) ^ T₀ :=
              mul_le_mul_of_nonneg_left h4 (by positivity)
  have hcorr_le_sum := hasSum_le hterm_le hsum_corr hdom_sum
  have hratio_le1 : (lam j₀) ^ L0 / Z_L ≤ 1 :=
    (div_le_one hZ_pos).mpr hZ_ge_j₀
  have hfirst_term :
      ((lam j₀) ^ L0 * ‖⟪e j₀, M_F (e j₀)⟫_ℂ‖ ^ 2) / Z_L ≤ 4 * E₀ * B ^ 2 := by
    calc
      ((lam j₀) ^ L0 * ‖⟪e j₀, M_F (e j₀)⟫_ℂ‖ ^ 2) / Z_L
          = ((lam j₀) ^ L0 / Z_L) * ‖⟪e j₀, M_F (e j₀)⟫_ℂ‖ ^ 2 := by ring
      _ ≤ 1 * (4 * E₀ * B ^ 2) :=
            mul_le_mul hratio_le1 hj₀_diag_sq (sq_nonneg _) zero_le_one
      _ = 4 * E₀ * B ^ 2 := one_mul _
  have hsecond_term :
      q ^ τ * (((lam j₀) ^ L0 * ‖M_F (e j₀)‖ ^ 2) / Z_L) ≤ q ^ τ * V_F :=
    mul_le_mul_of_nonneg_left hj₀_var_le (pow_nonneg hq_nn τ)
  exact ⟨hos_nn, by linarith⟩

private theorem spatialWilsonOrderedTransfer_single_zero
    {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (hL0_ge1 : 1 ≤ L 0) (β : ℝ)
    (Φ : C(_root_.TruthMines.Core.MeasureTheory.GaugeTheory.WilsonTransfer.SliceSpace
      (fun j : Fin 3 => L j.succ) N, ℂ))
    (hΦ : ∀ g V,
      Φ (_root_.TruthMines.Core.MeasureTheory.GaugeTheory.WilsonTransfer.sliceGauge g V) = Φ V)
    (hF_g : ∀ (t : ZMod (L 0)) g V,
      (if t = 0 then Φ else 1)
        (_root_.TruthMines.Core.MeasureTheory.GaugeTheory.WilsonTransfer.sliceGauge g V) =
        (if t = 0 then Φ else 1) V) :
    _root_.TruthMines.Core.MeasureTheory.GaugeTheory.WilsonTransfer.spatialWilsonOrderedTransfer
      β (fun t => if t = 0 then Φ else 1) hF_g =
      _root_.TruthMines.Core.MeasureTheory.GaugeTheory.WilsonTransfer.physicalSliceMultiplier Φ hΦ *
        (_root_.TruthMines.Core.MeasureTheory.GaugeTheory.WilsonTransfer.spatialPhysicalWilsonTransfer
          (S := fun j : Fin 3 => L j.succ) (N := N) β) ^ (L 0) := by
  have h1 : ∀ g (V : _root_.TruthMines.Core.MeasureTheory.GaugeTheory.WilsonTransfer.SliceSpace
      (fun j : Fin 3 => L j.succ) N),
      (1 : C(_, ℂ))
        (_root_.TruthMines.Core.MeasureTheory.GaugeTheory.WilsonTransfer.sliceGauge g V) =
        (1 : C(_, ℂ)) V := fun _ _ => rfl
  unfold _root_.TruthMines.Core.MeasureTheory.GaugeTheory.WilsonTransfer.spatialWilsonOrderedTransfer
  refine list_ofFn_prod_single_zero hL0_ge1
    (_root_.TruthMines.Core.MeasureTheory.GaugeTheory.WilsonTransfer.physicalSliceMultiplier Φ hΦ)
    (_root_.TruthMines.Core.MeasureTheory.GaugeTheory.WilsonTransfer.spatialPhysicalWilsonTransfer
      (S := fun j : Fin 3 => L j.succ) (N := N) β) _
    (fun i hi0 => ?_) (fun i hine => ?_)
  · have ht0 : ZMod.finEquiv (L 0) i = 0 := by
      rw [finEquiv_apply_eq_natCast, hi0, Nat.cast_zero]
    have hF_eq : (if ZMod.finEquiv (L 0) i = 0 then Φ else 1) = Φ := by
      simp only [ht0, ↓reduceIte]
    rw [physicalSliceMultiplier_congr hF_eq _ hΦ]
  · have htne : ZMod.finEquiv (L 0) i ≠ 0 := by
      rw [finEquiv_apply_eq_natCast]
      intro h0
      have hv := congrArg ZMod.val h0
      rw [ZMod.val_natCast_of_lt i.2, ZMod.val_zero] at hv
      exact hine hv
    have hF_eq : (if ZMod.finEquiv (L 0) i = 0 then Φ else 1) = 1 := by
      simp only [htne, ↓reduceIte]
    rw [physicalSliceMultiplier_congr hF_eq _ h1, physicalSliceMultiplier_one, one_mul]

private theorem spatialWilsonOrderedTransfer_two_points
    {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    {τ : ℕ} (hτ1 : 1 ≤ τ) (hτ_lt : τ < L 0) (β : ℝ)
    (Φ : C(_root_.TruthMines.Core.MeasureTheory.GaugeTheory.WilsonTransfer.SliceSpace
      (fun j : Fin 3 => L j.succ) N, ℂ))
    (hΦ : ∀ g V,
      Φ (_root_.TruthMines.Core.MeasureTheory.GaugeTheory.WilsonTransfer.sliceGauge g V) = Φ V)
    (hF_g : ∀ (t : ZMod (L 0)) g V,
      (if t = 0 ∨ t = (τ : ZMod (L 0)) then Φ else 1)
        (_root_.TruthMines.Core.MeasureTheory.GaugeTheory.WilsonTransfer.sliceGauge g V) =
        (if t = 0 ∨ t = (τ : ZMod (L 0)) then Φ else 1) V) :
    _root_.TruthMines.Core.MeasureTheory.GaugeTheory.WilsonTransfer.spatialWilsonOrderedTransfer
      β (fun t => if t = 0 ∨ t = (τ : ZMod (L 0)) then Φ else 1) hF_g =
      _root_.TruthMines.Core.MeasureTheory.GaugeTheory.WilsonTransfer.physicalSliceMultiplier Φ hΦ *
        (_root_.TruthMines.Core.MeasureTheory.GaugeTheory.WilsonTransfer.spatialPhysicalWilsonTransfer
          (S := fun j : Fin 3 => L j.succ) (N := N) β) ^ τ *
        _root_.TruthMines.Core.MeasureTheory.GaugeTheory.WilsonTransfer.physicalSliceMultiplier Φ hΦ *
        (_root_.TruthMines.Core.MeasureTheory.GaugeTheory.WilsonTransfer.spatialPhysicalWilsonTransfer
          (S := fun j : Fin 3 => L j.succ) (N := N) β) ^ (L 0 - τ) := by
  have h1 : ∀ g (V : _root_.TruthMines.Core.MeasureTheory.GaugeTheory.WilsonTransfer.SliceSpace
      (fun j : Fin 3 => L j.succ) N),
      (1 : C(_, ℂ))
        (_root_.TruthMines.Core.MeasureTheory.GaugeTheory.WilsonTransfer.sliceGauge g V) =
        (1 : C(_, ℂ)) V := fun _ _ => rfl
  unfold _root_.TruthMines.Core.MeasureTheory.GaugeTheory.WilsonTransfer.spatialWilsonOrderedTransfer
  refine list_ofFn_prod_two_points hτ1 hτ_lt
    (_root_.TruthMines.Core.MeasureTheory.GaugeTheory.WilsonTransfer.physicalSliceMultiplier Φ hΦ)
    (_root_.TruthMines.Core.MeasureTheory.GaugeTheory.WilsonTransfer.spatialPhysicalWilsonTransfer
      (S := fun j : Fin 3 => L j.succ) (N := N) β) _
    (fun i hi0 => ?_) (fun i hiτ => ?_) (fun i hine0 hineτ => ?_)
  · have ht0 : ZMod.finEquiv (L 0) i = 0 := by
      rw [finEquiv_apply_eq_natCast, hi0, Nat.cast_zero]
    have hF_eq : (if ZMod.finEquiv (L 0) i = 0 ∨ ZMod.finEquiv (L 0) i = (τ : ZMod (L 0)) then Φ else 1) = Φ := by
      simp only [ht0, true_or, ↓reduceIte]
    rw [physicalSliceMultiplier_congr hF_eq _ hΦ]
  · have htτ : ZMod.finEquiv (L 0) i = (τ : ZMod (L 0)) := by
      rw [finEquiv_apply_eq_natCast, hiτ]
    have hF_eq : (if ZMod.finEquiv (L 0) i = 0 ∨ ZMod.finEquiv (L 0) i = (τ : ZMod (L 0)) then Φ else 1) = Φ := by
      simp only [htτ, or_true, ↓reduceIte]
    rw [physicalSliceMultiplier_congr hF_eq _ hΦ]
  · have ht0 : ZMod.finEquiv (L 0) i ≠ 0 := by
      rw [finEquiv_apply_eq_natCast]
      intro h0
      have hv := congrArg ZMod.val h0
      rw [ZMod.val_natCast_of_lt i.2, ZMod.val_zero] at hv
      exact hine0 hv
    have htτ : ZMod.finEquiv (L 0) i ≠ (τ : ZMod (L 0)) := by
      rw [finEquiv_apply_eq_natCast]
      intro h1'
      have hv := congrArg ZMod.val h1'
      rw [ZMod.val_natCast_of_lt i.2, ZMod.val_natCast_of_lt hτ_lt] at hv
      exact hineτ hv
    have hF_eq : (if ZMod.finEquiv (L 0) i = 0 ∨ ZMod.finEquiv (L 0) i = (τ : ZMod (L 0)) then Φ else 1) = 1 := by
      simp only [ht0, htτ, or_self, ↓reduceIte]
    rw [physicalSliceMultiplier_congr hF_eq _ h1, physicalSliceMultiplier_one, one_mul]

set_option maxHeartbeats 800000 in
/-- **General Finite-Torus Zero-Slice `osCorrelator` Exponential Decay from Transfer Spectral Gap**:
On any even-time 4D `SU(N)` periodic torus `L` (`L 0 = 2 * T₀`, `1 ≤ T₀`) at coupling `0 ≤ β`,
suppose `spatialPhysicalWilsonTransfer β` on `S = fun j => L j.succ` has eigenbasis `(e, lam)` with
maximum eigenvalue `0 < lam j₀` (`∀ j, lam j ≤ lam j₀`), excited-state ratio bound
`∀ j ≠ j₀, lam j ≤ q * lam j₀` (`0 ≤ q`), and half-torus excited trace bound
`HasSum (fun j => if j = j₀ then 0 else (lam j / lam j₀) ^ T₀) E₀`.
Then every continuous, gauge-invariant, bounded (`∀ U, |F U| ≤ B`, `0 ≤ B`) zero-slice spatial
observable `F` satisfies for all `1 ≤ τ ≤ T₀`:
`0 ≤ osCorrelator N L β F τ ≤ q ^ τ * wilsonVariance N L β F + 8 * E₀ * B ^ 2`. -/
theorem osCorrelator_zeroSlice_le_of_transferSpectralGap
    {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    {T₀ : ℕ} (hT₀ : 1 ≤ T₀) (heven : L 0 = 2 * T₀)
    {β : ℝ} (hβ : 0 ≤ β)
    {ι : Type*}
    (e : HilbertBasis ι ℂ
      (_root_.TruthMines.Core.MeasureTheory.GaugeTheory.WilsonTransfer.gaugeFixed
        (S := fun j : Fin 3 => L j.succ) (N := N)))
    (lam : ι → ℝ) (hlam_nn : ∀ j, 0 ≤ lam j)
    {j₀ : ι} (hj₀_pos : 0 < lam j₀) (hmax : ∀ j, lam j ≤ lam j₀)
    (heig : ∀ j,
      _root_.TruthMines.Core.MeasureTheory.GaugeTheory.WilsonTransfer.spatialPhysicalWilsonTransfer
        (S := fun j : Fin 3 => L j.succ) (N := N) β (e j) = (lam j : ℂ) • e j)
    (hZ_sum : HasSum (fun j => (lam j) ^ (L 0)) (partitionFunction N L β))
    {q E₀ : ℝ} (hq_nn : 0 ≤ q)
    (hgap : ∀ j, j ≠ j₀ → lam j ≤ q * lam j₀)
    (hE₀_sum : HasSum (fun j : ι => if j = j₀ then 0 else (lam j / lam j₀) ^ T₀) E₀)
    {F : GaugeConfig N L → ℝ}
    (hF_zero : IsZeroSliceSpatialObservable F)
    (hF_cont : Continuous F)
    (hF_gauge : ∀ (g : Site4D L → SUN N) (U : GaugeConfig N L), F (gaugeTransform g U) = F U)
    {B : ℝ} (hB_nn : 0 ≤ B) (hF_bd : ∀ U, |F U| ≤ B)
    {τ : ℕ} (hτ1 : 1 ≤ τ) (hτT₀ : τ ≤ T₀) :
    0 ≤ osCorrelator N L β F τ ∧
    osCorrelator N L β F τ ≤ q ^ τ * wilsonVariance N L β F + 8 * E₀ * B ^ 2 := by
  classical
  let S : Fin 3 → ℕ := fun j => L j.succ
  let G := _root_.TruthMines.Core.MeasureTheory.GaugeTheory.WilsonTransfer.gaugeFixed (S := S) (N := N)
  let T_op : G →L[ℂ] G :=
    _root_.TruthMines.Core.MeasureTheory.GaugeTheory.WilsonTransfer.spatialPhysicalWilsonTransfer
      (S := S) (N := N) β
  have hT_sa : IsSelfAdjoint T_op :=
    (_root_.TruthMines.Core.MeasureTheory.GaugeTheory.WilsonTransfer.spatialPhysicalWilsonTransfer_positive
      (S := S) (N := N) hβ).isSelfAdjoint
  have hT_pow_eig : ∀ (t : ℕ) (j : ι), (T_op ^ t) (e j) = (((lam j) ^ t : ℝ) : ℂ) • e j := by
    intro t j
    induction t with
    | zero => simp
    | succ t ih =>
        rw [pow_succ', mul_apply_eq_comp, ih, T_op.map_smul, heig j, smul_smul,
          ← Complex.ofReal_mul, ← pow_succ]
  let μF : ℝ := wilsonExpectation N L β F
  have hμF_abs : |μF| ≤ B := by
    unfold μF wilsonExpectation
    have hZ_pos : 0 < partitionFunction N L β := partitionFunction_pos N L β
    rw [abs_div, abs_of_pos hZ_pos, div_le_iff₀ hZ_pos]
    have hint_bw : Integrable (boltzmannWeight (N := N) (L := L) β) (configHaar N L) :=
      (continuous_boltzmannWeight β).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    calc
      |∫ U, F U * boltzmannWeight β U ∂(configHaar N L)|
          ≤ ∫ U, B * boltzmannWeight β U ∂(configHaar N L) := by
            rw [← Real.norm_eq_abs]
            refine norm_integral_le_of_norm_le (hint_bw.const_mul B)
              (Filter.Eventually.of_forall fun U => ?_)
            rw [Real.norm_eq_abs, abs_mul, abs_of_pos (boltzmannWeight_pos β U)]
            exact mul_le_mul_of_nonneg_right (hF_bd U) (le_of_lt (boltzmannWeight_pos β U))
      _ = B * partitionFunction N L β := by
            unfold partitionFunction
            exact integral_const_mul B _
  let Ftilde : GaugeConfig N L → ℝ := fun U => F U - μF
  have hFt_zero : IsZeroSliceSpatialObservable Ftilde := hF_zero.sub_const μF
  have hFt_cont : Continuous Ftilde := hF_cont.sub continuous_const
  have hFt_gauge : ∀ (g : Site4D L → SUN N) (U : GaugeConfig N L),
      Ftilde (gaugeTransform g U) = Ftilde U := by
    intro g U; dsimp only [Ftilde]; rw [hF_gauge g U]
  have hFt_bd : ∀ U, |Ftilde U| ≤ 2 * B := fun U => by
    dsimp only [Ftilde]
    exact le_trans (abs_sub (F U) μF) (by linarith [hF_bd U, hμF_abs])
  let Φ : C(_root_.TruthMines.Core.MeasureTheory.GaugeTheory.WilsonTransfer.SliceSpace S N, ℂ) :=
    zeroSliceToSliceMap Ftilde hFt_cont
  have hΦ_gauge : ∀ g V,
      Φ (_root_.TruthMines.Core.MeasureTheory.GaugeTheory.WilsonTransfer.sliceGauge g V) = Φ V :=
    zeroSliceToSliceMap_sliceGauge hFt_zero hFt_cont hFt_gauge
  have hΦ_star : star Φ = Φ := zeroSliceToSliceMap_star Ftilde hFt_cont
  have hΦ_bd : ∀ V, ‖Φ V‖ ≤ 2 * B := fun V => by
    change ‖((Ftilde (zeroSliceEmbed V) : ℝ) : ℂ)‖ ≤ 2 * B
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact hFt_bd (zeroSliceEmbed V)
  let M_F : G →L[ℂ] G :=
    _root_.TruthMines.Core.MeasureTheory.GaugeTheory.WilsonTransfer.physicalSliceMultiplier Φ hΦ_gauge
  have hMF_sa : star M_F = M_F := by
    dsimp only [M_F]
    rw [_root_.TruthMines.Core.MeasureTheory.GaugeTheory.WilsonTransfer.physicalSliceMultiplier_adjoint]
    exact physicalSliceMultiplier_congr hΦ_star _ _
  have hMF_symm : ∀ x y : G, ⟪M_F x, y⟫_ℂ = ⟪x, M_F y⟫_ℂ := fun x y => by
    have h := ContinuousLinearMap.adjoint_inner_right M_F x y
    rw [← ContinuousLinearMap.star_eq_adjoint, hMF_sa] at h
    exact h.symm
  have hMF_norm : ∀ j : ι, ‖M_F (e j)‖ ≤ 2 * B := fun j => by
    have h1 := norm_physicalSliceMultiplier_apply_le Φ hΦ_gauge (by positivity : 0 ≤ 2 * B) hΦ_bd (e j)
    rw [e.orthonormal.1 j, mul_one] at h1
    exact h1
  set Z_L : ℝ := partitionFunction N L β
  have hZ_pos : 0 < Z_L := partitionFunction_pos N L β
  have hZ_ge_j₀ : (lam j₀) ^ (L 0) ≤ Z_L := by
    simpa using sum_le_hasSum ({j₀} : Finset ι) (fun j _ => pow_nonneg (hlam_nn j) (L 0)) hZ_sum
  have hL0_ge1 : 1 ≤ L 0 := by omega
  have hτ_lt : τ < L 0 := by omega
  have hτ_ne0 : (τ : ZMod (L 0)) ≠ 0 := by
    intro h0
    have hv := congrArg ZMod.val h0
    rw [ZMod.val_natCast_of_lt hτ_lt, ZMod.val_zero] at hv
    omega
  -- 1. Zero-mean trace identity `∑' j, lam_j^(L 0) * ⟪e j, M_F (e j)⟫ = 0`
  let F_mean : ZMod (L 0) → C(_, ℂ) := fun t => if t = 0 then Φ else 1
  have hF_mean_g : ∀ t g V,
      F_mean t (_root_.TruthMines.Core.MeasureTheory.GaugeTheory.WilsonTransfer.sliceGauge g V) =
        F_mean t V := by
    intro t g V; dsimp only [F_mean]; split_ifs <;> [exact hΦ_gauge g V; rfl]
  have hOrd_mean :
      _root_.TruthMines.Core.MeasureTheory.GaugeTheory.WilsonTransfer.spatialWilsonOrderedTransfer
        β F_mean hF_mean_g = M_F * T_op ^ (L 0) :=
    spatialWilsonOrderedTransfer_single_zero hL0_ge1 β Φ hΦ_gauge hF_mean_g
  have hObs_mean :
      _root_.TruthMines.Core.MeasureTheory.GaugeTheory.WilsonTransfer.spatialWilsonPeriodicObservable
        F_mean = fun U => ((Ftilde U : ℝ) : ℂ) := by
    funext U
    unfold _root_.TruthMines.Core.MeasureTheory.GaugeTheory.WilsonTransfer.spatialWilsonPeriodicObservable
    rw [Finset.prod_eq_single (0 : ZMod (L 0))
      (fun t _ ht => by simp only [F_mean, ht, ↓reduceIte]; rfl)
      (fun h => absurd (Finset.mem_univ _) h)]
    simp only [F_mean, ↓reduceIte, Φ, zeroSliceToSliceMap_spatialSliceAt hFt_zero hFt_cont,
      timeShiftConfig_zero]
  have hexp_mean_zero : wilsonExpectationC N L β (fun U => ((Ftilde U : ℝ) : ℂ)) = 0 := by
    rw [wilsonExpectationC_ofReal]
    apply congrArg Complex.ofReal
    dsimp only [Ftilde, μF]
    rw [show (fun U => F U - wilsonExpectation N L β F) =
        fun U => F U + (-wilsonExpectation N L β F) by funext U; ring,
      wilsonExpectation_add β hF_cont continuous_const, wilsonExpectation_const]
    ring
  have hsum_mean_raw :=
    _root_.TruthMines.Core.MeasureTheory.GaugeTheory.WilsonTransfer.wilsonExpectationC_hasSum_spatialWilsonOrderedTransfer
      (N := N) (L := L) hβ F_mean hF_mean_g e
  rw [← wilsonExpectationC_eq_core, ← partitionFunction_eq_core, hObs_mean, hexp_mean_zero] at hsum_mean_raw
  have hsum_mean : HasSum (fun j : ι => (((lam j) ^ (L 0) : ℝ) : ℂ) * ⟪e j, M_F (e j)⟫_ℂ) 0 := by
    have hmul := hsum_mean_raw.mul_right (Z_L : ℂ)
    rw [zero_mul] at hmul
    refine hmul.congr_fun fun j => ?_
    symm
    rw [div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr (ne_of_gt hZ_pos)),
      hOrd_mean, mul_apply_eq_comp, hT_pow_eig (L 0) j, M_F.map_smul]
    exact inner_smul_right (e j) (M_F (e j)) (((lam j) ^ (L 0) : ℝ) : ℂ)
  -- 2. Variance trace identity
  let F_var : ZMod (L 0) → C(_, ℂ) := fun t => if t = 0 then Φ * Φ else 1
  have hΦ2_gauge : ∀ g V,
      (Φ * Φ) (_root_.TruthMines.Core.MeasureTheory.GaugeTheory.WilsonTransfer.sliceGauge g V) =
        (Φ * Φ) V := by
    intro g V; simp only [ContinuousMap.mul_apply, hΦ_gauge g V]
  have hF_var_g : ∀ t g V,
      F_var t (_root_.TruthMines.Core.MeasureTheory.GaugeTheory.WilsonTransfer.sliceGauge g V) =
        F_var t V := by
    intro t g V; dsimp only [F_var]; split_ifs <;> [exact hΦ2_gauge g V; rfl]
  have hOrd_var :
      _root_.TruthMines.Core.MeasureTheory.GaugeTheory.WilsonTransfer.spatialWilsonOrderedTransfer
        β F_var hF_var_g = (M_F * M_F) * T_op ^ (L 0) := by
    rw [spatialWilsonOrderedTransfer_single_zero hL0_ge1 β (Φ * Φ) hΦ2_gauge hF_var_g,
      physicalSliceMultiplier_mul Φ Φ hΦ_gauge hΦ_gauge hΦ2_gauge]
  have hObs_var :
      _root_.TruthMines.Core.MeasureTheory.GaugeTheory.WilsonTransfer.spatialWilsonPeriodicObservable
        F_var = fun U => (((Ftilde U) ^ 2 : ℝ) : ℂ) := by
    funext U
    unfold _root_.TruthMines.Core.MeasureTheory.GaugeTheory.WilsonTransfer.spatialWilsonPeriodicObservable
    rw [Finset.prod_eq_single (0 : ZMod (L 0))
      (fun t _ ht => by simp only [F_var, ht, ↓reduceIte]; rfl)
      (fun h => absurd (Finset.mem_univ _) h)]
    simp only [F_var, ↓reduceIte, ContinuousMap.mul_apply, Φ,
      zeroSliceToSliceMap_spatialSliceAt hFt_zero hFt_cont, timeShiftConfig_zero, sq,
      Complex.ofReal_mul]
  have hsum_var_raw :=
    _root_.TruthMines.Core.MeasureTheory.GaugeTheory.WilsonTransfer.wilsonExpectationC_hasSum_spatialWilsonOrderedTransfer
      (N := N) (L := L) hβ F_var hF_var_g e
  rw [← wilsonExpectationC_eq_core, ← partitionFunction_eq_core, hObs_var,
    wilsonExpectationC_ofReal] at hsum_var_raw
  have hsum_var : HasSum (fun j : ι => ((lam j) ^ (L 0) * ‖M_F (e j)‖ ^ 2) / Z_L)
      (wilsonVariance N L β F) := by
    have hre := Complex.reCLM.hasSum hsum_var_raw
    simp only [Complex.reCLM_apply, Complex.ofReal_re] at hre
    refine hre.congr_fun fun j => ?_
    symm
    have happ : ((M_F * M_F) * T_op ^ (L 0)) (e j) =
        (((lam j) ^ (L 0) : ℝ) : ℂ) • M_F (M_F (e j)) :=
      clm_three_mul_apply_smul M_F M_F (T_op ^ (L 0)) (e j) (e j) _ (hT_pow_eig (L 0) j)
    have hnorm_re : (⟪M_F (e j), M_F (e j)⟫_ℂ).re = ‖M_F (e j)‖ ^ 2 := by
      simpa using inner_self_eq_norm_sq (𝕜 := ℂ) (M_F (e j))
    rw [hOrd_var, happ, re_inner_smul_div_ofReal (e j) (M_F (M_F (e j))) ((lam j) ^ (L 0)) Z_L,
      ← hMF_symm (e j) (M_F (e j)), hnorm_re]
  -- 3. Two-point connected correlator trace expansion at separation `1 ≤ τ ≤ T₀`
  let F_corr : ZMod (L 0) → C(_, ℂ) :=
    fun t => if t = 0 ∨ t = (τ : ZMod (L 0)) then Φ else 1
  have hF_corr_g : ∀ t g V,
      F_corr t (_root_.TruthMines.Core.MeasureTheory.GaugeTheory.WilsonTransfer.sliceGauge g V) =
        F_corr t V := by
    intro t g V; dsimp only [F_corr]; split_ifs <;> [exact hΦ_gauge g V; rfl]
  have hOrd_corr :
      _root_.TruthMines.Core.MeasureTheory.GaugeTheory.WilsonTransfer.spatialWilsonOrderedTransfer
        β F_corr hF_corr_g = M_F * T_op ^ τ * M_F * T_op ^ (L 0 - τ) :=
    spatialWilsonOrderedTransfer_two_points hτ1 hτ_lt β Φ hΦ_gauge hF_corr_g
  have hObs_corr :
      _root_.TruthMines.Core.MeasureTheory.GaugeTheory.WilsonTransfer.spatialWilsonPeriodicObservable
        F_corr = fun U =>
          (((Ftilde U * Ftilde (timeShiftConfig (τ : ZMod (L 0)) U) : ℝ)) : ℂ) := by
    funext U
    unfold _root_.TruthMines.Core.MeasureTheory.GaugeTheory.WilsonTransfer.spatialWilsonPeriodicObservable
    let pairSet : Finset (ZMod (L 0)) := {0, (τ : ZMod (L 0))}
    have hsub : (∏ t : ZMod (L 0), F_corr t
        (_root_.TruthMines.Core.MeasureTheory.GaugeTheory.WilsonTransfer.spatialSliceAt U t)) =
      ∏ t ∈ pairSet, F_corr t
        (_root_.TruthMines.Core.MeasureTheory.GaugeTheory.WilsonTransfer.spatialSliceAt U t) := by
      refine (Finset.prod_subset (Finset.subset_univ pairSet) fun t _ ht => ?_).symm
      have ht0 : t ≠ 0 := fun h => ht (by simp [pairSet, h])
      have htτ : t ≠ (τ : ZMod (L 0)) := fun h => ht (by simp [pairSet, h])
      simp only [F_corr, ht0, htτ, or_self, ↓reduceIte]
      rfl
    rw [hsub, Finset.prod_pair hτ_ne0.symm]
    simp only [F_corr, true_or, or_true, ↓reduceIte, Φ,
      zeroSliceToSliceMap_spatialSliceAt hFt_zero hFt_cont, timeShiftConfig_zero,
      Complex.ofReal_mul]
  have hsum_corr_raw :=
    _root_.TruthMines.Core.MeasureTheory.GaugeTheory.WilsonTransfer.wilsonExpectationC_hasSum_spatialWilsonOrderedTransfer
      (N := N) (L := L) hβ F_corr hF_corr_g e
  rw [← wilsonExpectationC_eq_core, ← partitionFunction_eq_core, hObs_corr,
    wilsonExpectationC_ofReal] at hsum_corr_raw
  have hexp_eq_os :
      wilsonExpectation N L β (fun U => Ftilde U * Ftilde (timeShiftConfig (τ : ZMod (L 0)) U)) =
        osCorrelator N L β F τ := by
    rw [osCorrelator_eq_sliceConnectedCorrelator heven β hF_zero hF_cont τ]
    rfl
  rw [hexp_eq_os] at hsum_corr_raw
  have hsum_corr :
      HasSum (fun j : ι =>
          ((lam j) ^ (L 0 - τ) * (⟪M_F (e j), (T_op ^ τ) (M_F (e j))⟫_ℂ).re) / Z_L)
        (osCorrelator N L β F τ) := by
    have hre := Complex.reCLM.hasSum hsum_corr_raw
    simp only [Complex.reCLM_apply, Complex.ofReal_re] at hre
    refine hre.congr_fun fun j => ?_
    symm
    have happ : (M_F * T_op ^ τ * M_F * T_op ^ (L 0 - τ)) (e j) =
        (((lam j) ^ (L 0 - τ) : ℝ) : ℂ) • M_F ((T_op ^ τ) (M_F (e j))) :=
      clm_four_mul_apply_smul M_F (T_op ^ τ) M_F (T_op ^ (L 0 - τ)) (e j) (e j) _
        (hT_pow_eig (L 0 - τ) j)
    rw [hOrd_corr, happ,
      re_inner_smul_div_ofReal (e j) (M_F ((T_op ^ τ) (M_F (e j)))) ((lam j) ^ (L 0 - τ)) Z_L,
      ← hMF_symm (e j) ((T_op ^ τ) (M_F (e j)))]
  have _ := hT₀
  exact abstract_transfer_trace_correlator_bounds e T_op M_F hT_sa lam hlam_nn hj₀_pos hmax heig
    heven hτ1 hτT₀ hZ_pos hZ_ge_j₀ hq_nn hgap hE₀_sum hB_nn hMF_norm
    hsum_mean hsum_var hsum_corr

/-- **Boundary-Pin-Free Periodic `osCorrelator` Exponential Decay on `[2^(n + 1) * (2 * m)]⁴` from
`singleTorusPartitionDefect N (2 * m) β ≤ 1 / 100`**:
Whenever `singleTorusPartitionDefect N (2 * m) β ≤ 1 / 100` (`m ≥ 1`) and `0 ≤ β`, for every
generation `n : ℕ`, every bounded (`|F| ≤ B`, `0 ≤ B`) continuous gauge-invariant zero-slice
observable `F` on `L_n = isoDoubleTorusDim (2 ^ n * (2 * m))`, and every `1 ≤ τ ≤ 2 ^ n * (2 * m)`:
`0 ≤ osCorrelator N L_n β F τ ≤ ((22 / 25) ^ (1 / (2 * m : ℝ))) ^ τ * wilsonVariance N L_n β F + 8 * (exp((1 / 44) * (22 / 25)^(2^n)) - 1) * B ^ 2`. -/
theorem osCorrelator_isoDoubleTorus_le_of_singleTorusPartitionDefect_le
    (N m : ℕ) [NeZero m] {β : ℝ} (hβ : 0 ≤ β)
    (ha : singleTorusPartitionDefect N (2 * m) β ≤ 1 / 100)
    (n : ℕ)
    {F : GaugeConfig N (isoDoubleTorusDim (2 ^ n * (2 * m))) → ℝ}
    (hF_zero : IsZeroSliceSpatialObservable F)
    (hF_cont : Continuous F)
    (hF_gauge : ∀ (g : Site4D (isoDoubleTorusDim (2 ^ n * (2 * m))) → SUN N)
      (U : GaugeConfig N (isoDoubleTorusDim (2 ^ n * (2 * m)))),
      F (gaugeTransform g U) = F U)
    {B : ℝ} (hB_nn : 0 ≤ B) (hF_bd : ∀ U, |F U| ≤ B)
    {τ : ℕ} (hτ1 : 1 ≤ τ) (hτ_max : τ ≤ 2 ^ n * (2 * m)) :
    let L_n : Fin 4 → ℕ := isoDoubleTorusDim (2 ^ n * (2 * m))
    0 ≤ osCorrelator N L_n β F τ ∧
    osCorrelator N L_n β F τ ≤
      ((22 / 25 : ℝ) ^ (1 / ((2 * m : ℕ) : ℝ))) ^ τ * wilsonVariance N L_n β F +
        8 * (Real.exp ((1 / 44 : ℝ) * (22 / 25 : ℝ) ^ (2 ^ n)) - 1) * B ^ 2 := by
  let T₀ : ℕ := 2 ^ n * (2 * m)
  let L_n : Fin 4 → ℕ := isoDoubleTorusDim T₀
  have hT₀_ge1 : 1 ≤ T₀ := Nat.one_le_iff_ne_zero.mpr (NeZero.ne T₀)
  have heven : L_n 0 = 2 * T₀ := rfl
  have hS_eq : (fun j : Fin 3 => L_n j.succ) = dyadicSpatialCube m n := by
    funext j
    fin_cases j <;>
      (change 2 * (2 ^ n * (2 * m)) = 2 ^ (n + 1) * (2 * m); rw [pow_succ]; ring)
  have hcons_iso : Fin.cons (L_n 0) (dyadicSpatialCube m n) = L_n := by
    funext ν
    fin_cases ν
    · rfl
    · change 2 ^ (n + 1) * (2 * m) = 2 * (2 ^ n * (2 * m)); rw [pow_succ]; ring
    · change 2 ^ (n + 1) * (2 * m) = 2 * (2 ^ n * (2 * m)); rw [pow_succ]; ring
    · change 2 ^ (n + 1) * (2 * m) = 2 * (2 ^ n * (2 * m)); rw [pow_succ]; ring
  obtain ⟨ι, e_raw, lam, j₀, hlam_nn, hj₀_pos, hmax, heig_raw, hsum_raw, hgap, hexc_sum, hexc_le⟩ :=
    exists_uniqueVacuum_and_uniformTransferGap_of_singleTorusPartitionDefect_le N m hβ ha n
  have hZ_L : HasSum (fun j => (lam j) ^ (L_n 0)) (partitionFunction N L_n β) := by
    rw [← anisoPartitionFunction_congr_dim N hcons_iso β]
    exact hsum_raw (L_n 0)
  -- Transport `e_raw` and `heig_raw` across `hS_eq.symm : dyadicSpatialCube m n = fun j => L_n j.succ`
  have hspec_transport :
      ∃ (e : HilbertBasis ι ℂ
          (_root_.TruthMines.Core.MeasureTheory.GaugeTheory.WilsonTransfer.gaugeFixed
            (S := fun j : Fin 3 => L_n j.succ) (N := N))),
        ∀ j,
          _root_.TruthMines.Core.MeasureTheory.GaugeTheory.WilsonTransfer.spatialPhysicalWilsonTransfer
            (S := fun j : Fin 3 => L_n j.succ) (N := N) β (e j) = (lam j : ℂ) • e j := by
    let P (S' : Fin 3 → ℕ) : Prop :=
      ∀ [hS' : ∀ j, NeZero (S' j)],
        ∃ (e : HilbertBasis ι ℂ
            (_root_.TruthMines.Core.MeasureTheory.GaugeTheory.WilsonTransfer.gaugeFixed
              (S := S') (N := N))),
          ∀ j,
            _root_.TruthMines.Core.MeasureTheory.GaugeTheory.WilsonTransfer.spatialPhysicalWilsonTransfer
              (S := S') (N := N) β (e j) = (lam j : ℂ) • e j
    have hP_dyad : P (dyadicSpatialCube m n) := by
      intro hS'
      have hinst : hS' = instNeZeroDyadicSpatialCube m n := Subsingleton.elim _ _
      subst hinst
      exact ⟨e_raw, heig_raw⟩
    rw [← hS_eq] at hP_dyad
    exact @hP_dyad (fun j => inferInstance)
  obtain ⟨e, heig⟩ := hspec_transport
  set q_star : ℝ := (22 / 25 : ℝ) ^ (1 / ((2 * m : ℕ) : ℝ))
  have hq_nn : 0 ≤ q_star := by dsimp only [q_star]; positivity
  rcases osCorrelator_zeroSlice_le_of_transferSpectralGap
    hT₀_ge1 heven hβ e lam hlam_nn hj₀_pos hmax heig hZ_L hq_nn
    (fun j hj => (hgap j hj).1) hexc_sum hF_zero hF_cont hF_gauge hB_nn hF_bd hτ1 hτ_max with
    ⟨hos_nn, hos_le⟩
  refine ⟨hos_nn, le_trans hos_le ?_⟩
  have htail :
      8 * (partitionFunction N (Fin.cons T₀ (dyadicSpatialCube m n)) β / (lam j₀) ^ T₀ - 1) * B ^ 2 ≤
        8 * (Real.exp ((1 / 44 : ℝ) * (22 / 25 : ℝ) ^ (2 ^ n)) - 1) * B ^ 2 := by
    have h1 :
        8 * (partitionFunction N (Fin.cons T₀ (dyadicSpatialCube m n)) β / (lam j₀) ^ T₀ - 1) ≤
          8 * (Real.exp ((1 / 44 : ℝ) * (22 / 25 : ℝ) ^ (2 ^ n)) - 1) := by
      linarith [hexc_le]
    exact mul_le_mul_of_nonneg_right h1 (sq_nonneg B)
  linarith

/-! ## Section 4: End-to-End Boundary-Pin-Free Continuum OS Hilbert Space & Two-Sided Mass-Gap Bridge -/

/-- Universal pointwise `L^∞` bound `|smoothedMarginalRankWitness N L β ε Y U| ≤ √3`. -/
theorem abs_smoothedMarginalRankWitness_le_sqrt_three
    (N : ℕ) (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)]
    (β ε : ℝ) {Y : GaugeConfig N L → ℝ} (_hY : Continuous Y) (U : GaugeConfig N L) :
    |smoothedMarginalRankWitness N L β ε Y U| ≤ Real.sqrt 3 := by
  unfold smoothedMarginalRankWitness wilsonExpectation
  have hZ_pos : 0 < partitionFunction N L β := partitionFunction_pos N L β
  rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg 3), abs_div, abs_of_pos hZ_pos]
  have hint_bw : Integrable (boltzmannWeight (N := N) (L := L) β) (configHaar N L) :=
    (continuous_boltzmannWeight β).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hint_le :
      |∫ U', smoothRankKernel ε (Y U - Y U') * boltzmannWeight β U' ∂(configHaar N L)| ≤
        partitionFunction N L β := by
    calc
      |∫ U', smoothRankKernel ε (Y U - Y U') * boltzmannWeight β U' ∂(configHaar N L)|
          ≤ ∫ U', 1 * boltzmannWeight β U' ∂(configHaar N L) := by
            rw [← Real.norm_eq_abs]
            refine norm_integral_le_of_norm_le (hint_bw.const_mul 1)
              (Filter.Eventually.of_forall fun U' => ?_)
            rw [Real.norm_eq_abs, abs_mul, abs_of_pos (boltzmannWeight_pos β U')]
            exact mul_le_mul_of_nonneg_right (abs_smoothRankKernel_le_one ε _)
              (le_of_lt (boltzmannWeight_pos β U'))
      _ = partitionFunction N L β := by
            simp [partitionFunction]
  have hdiv_le :
      |∫ U', smoothRankKernel ε (Y U - Y U') * boltzmannWeight β U' ∂(configHaar N L)| /
          partitionFunction N L β ≤ 1 :=
    (div_le_one hZ_pos).mpr hint_le
  nlinarith [Real.sqrt_nonneg 3]

/-- Universal pointwise `L^∞` bound `|zeroSliceFlowSmoothedRankWitness … U| ≤ √3`. -/
theorem abs_zeroSliceFlowSmoothedRankWitness_le_sqrt_three
    {N : ℕ} (hN : 1 ≤ N) (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)]
    (β ε dt : ℝ) (S : ℕ) {P_sub : Finset (Plaquette4D L)}
    (hP : P_sub ⊆ zeroSliceSpatialPlaquettes L) (U : GaugeConfig N L) :
    |zeroSliceFlowSmoothedRankWitness hN L β ε dt S P_sub U| ≤ Real.sqrt 3 :=
  abs_smoothedMarginalRankWitness_le_sqrt_three N L β ε
    (isMultiTimePosWindowObservable_zero_zeroSliceFlowMagneticEnergy hN dt S hP).continuous U

set_option maxHeartbeats 800000 in
/-- **Boundary-Pin-Free Single-Torus Multi-Channel Continuum OS Semigroup Contraction Theorem**:
Along any asymptotically free sequence `βseq k → ∞` with physical crossover scales `2 * mstar k`
satisfying `singleTorusPartitionDefect N (2 * mstar k) (βseq k) ≤ 1 / 100` and
`D_min ≤ (2 * mstar k) * a(βseq k) ≤ D_phys` (`0 < D_min ≤ D_phys`), growing dyadic generations
`nseq k → ∞` (`Lseq k = isoDoubleTorusDim (2 ^ (nseq k) * (2 * mstar k))`), physical time mesh
`mseq k * a(βseq k) → δ > 0`, and zero-slice multi-channel observables `Fseq k α`
(`IsMultiTimePosWindowObservable 0 (Fseq k α)`, `|Fseq k α| ≤ Bseq k α`) with OS variance bound
`(Zseq k α)^2 * osCorrelator … 0 ≤ B_os` and finite-volume tail
`(Zseq k α * Bseq k α)^2 * (22 / 25)^(2^(nseq k)) → 0`, there exists a common subsequence `φ` and
joint continuum OS Gram quotient `OSQuotientSpace hΓ` whose self-adjoint semigroup
`osQuotientShift` contracts exponentially at physical mass gap `log(25 / 22) / D_phys > 0`. -/
theorem exists_subseq_continuum_osQuotient_massGap_of_singleTorusPartitionDefect
    {N : ℕ} (hN : 1 ≤ N) {Λ_L δ D_min D_phys : ℝ}
    (hΛ : 0 < Λ_L) (hδ : 0 < δ) (hD_min : 0 < D_min) (hD_le : D_min ≤ D_phys)
    {ι : Type*} [Fintype ι]
    (βseq : ℕ → ℝ) (hβ_top : Tendsto βseq atTop atTop)
    (mstar : ℕ → ℕ) [∀ k, NeZero (mstar k)]
    (nseq : ℕ → ℕ) (hn_top : Tendsto nseq atTop atTop)
    (ha_ev : ∀ᶠ k in atTop, singleTorusPartitionDefect N (2 * mstar k) (βseq k) ≤ 1 / 100)
    (hphys_scale : ∀ᶠ k in atTop,
      D_min ≤ ((2 * mstar k : ℕ) : ℝ) * twoLoopLatticeSpacing N Λ_L (βseq k) ∧
        ((2 * mstar k : ℕ) : ℝ) * twoLoopLatticeSpacing N Λ_L (βseq k) ≤ D_phys)
    (mseq : ℕ → ℕ)
    (hmesh : Tendsto (fun k => (mseq k : ℝ) * twoLoopLatticeSpacing N Λ_L (βseq k))
      atTop (nhds δ))
    (Fseq : ∀ k, ι → GaugeConfig N (isoDoubleTorusDim (2 ^ (nseq k) * (2 * mstar k))) → ℝ)
    (hF : ∀ (k : ℕ) (α : ι), IsMultiTimePosWindowObservable 0 (Fseq k α))
    (Zseq : ℕ → ι → ℝ)
    (Bseq : ℕ → ι → ℝ) (hB_nn : ∀ k α, 0 ≤ Bseq k α)
    (hF_bd : ∀ k α U, |Fseq k α U| ≤ Bseq k α)
    (hos_bd : ∃ B_os : ℝ, 0 ≤ B_os ∧ ∀ᶠ k in atTop,
      ∀ α : ι,
        (Zseq k α) ^ 2 *
          osCorrelator N (isoDoubleTorusDim (2 ^ (nseq k) * (2 * mstar k)))
            (βseq k) (Fseq k α) 0 ≤ B_os)
    (htail_zero : ∀ α : ι,
      Tendsto
        (fun k => (Zseq k α * Bseq k α) ^ 2 * (22 / 25 : ℝ) ^ (2 ^ (nseq k)))
        atTop (nhds 0)) :
    let Lseq : ℕ → Fin 4 → ℕ := fun k => isoDoubleTorusDim (2 ^ (nseq k) * (2 * mstar k))
    let m_gap : ℝ := Real.log (25 / 22 : ℝ) / D_phys
    ∃ (φ : ℕ → ℕ) (Γ : ι → ι → ℕ → ℝ)
      (hΓ : IsJointMultiChannelOSGramFamily Γ)
      (hbd : ∀ α γ : ι, ∃ B : ℝ, ∀ n : ℕ, |Γ α γ n| ≤ B),
      StrictMono φ ∧
      0 < m_gap ∧
      (∀ (α γ : ι) (n : ℕ),
        Tendsto
          (fun j =>
            (Zseq (φ j) α * Zseq (φ j) γ) *
              osCrossCorrelator N (Lseq (φ j)) (βseq (φ j))
                (Fseq (φ j) α) (Fseq (φ j) γ) (n * mseq (φ j)))
          atTop (nhds (Γ α γ n))) ∧
      (∀ α : ι,
        IsStieltjesHankelPositiveCorrelator (Γ α α) ∧
          IsContinuumOSCorrelator (Γ α α) ∧
          Antitone (Γ α α)) ∧
      (∀ Ψ : OSQuotientSpace hΓ,
        0 ≤ osQuotientNormSq hΓ Ψ ∧ (osQuotientNormSq hΓ Ψ = 0 ↔ Ψ = 0)) ∧
      (∀ Ψ : OSQuotientSpace hΓ, osQuotientShift hΓ hbd 0 Ψ = Ψ) ∧
      (∀ (τ₁ τ₂ : ℕ) (Ψ : OSQuotientSpace hΓ),
        osQuotientShift hΓ hbd τ₁ (osQuotientShift hΓ hbd τ₂ Ψ) =
          osQuotientShift hΓ hbd (τ₁ + τ₂) Ψ) ∧
      (∀ (τ : ℕ) (Ψ Φ : OSQuotientSpace hΓ),
        osQuotientInner hΓ (osQuotientShift hΓ hbd τ Ψ) Φ =
          osQuotientInner hΓ Ψ (osQuotientShift hΓ hbd τ Φ)) ∧
      (∀ (α γ : ι) (n : ℕ),
        osQuotientInner hΓ (osChannelClass hΓ α)
          (osQuotientShift hΓ hbd n (osChannelClass hΓ γ)) = (Γ α γ n : ℂ)) ∧
      (∀ (n : ℕ) (Ψ Φ : OSQuotientSpace hΓ),
        ‖osQuotientInner hΓ Ψ (osQuotientShift hΓ hbd n Φ)‖ ≤
          Real.sqrt (osQuotientNormSq hΓ Ψ * osQuotientNormSq hΓ Φ) *
            Real.exp (-m_gap * ((n : ℝ) * δ))) ∧
      (∀ (n : ℕ) (Ψ : OSQuotientSpace hΓ),
        osQuotientNormSq hΓ (osQuotientShift hΓ hbd n Ψ) ≤
          osQuotientNormSq hΓ Ψ *
            Real.exp (-2 * m_gap * ((n : ℝ) * δ))) ∧
      (∀ (α γ : ι) (n : ℕ),
        |Γ α γ n| ≤
          Real.sqrt (Γ α α 0 * Γ γ γ 0) *
            Real.exp (-m_gap * ((n : ℝ) * δ))) := by
  let Mseq : ℕ → ℕ := fun k => 2 ^ (nseq k) * (2 * mstar k)
  let Lseq : ℕ → Fin 4 → ℕ := fun k => isoDoubleTorusDim (Mseq k)
  have heven : ∀ k, Lseq k 0 = 2 * Mseq k := fun _ => rfl
  have hD_pos : 0 < D_phys := lt_of_lt_of_le hD_min hD_le
  set m_gap : ℝ := Real.log (25 / 22 : ℝ) / D_phys
  have hmgap_pos : 0 < m_gap :=
    div_pos (Real.log_pos (by norm_num : (1 : ℝ) < 25 / 22)) hD_pos
  have hphys_vol : ∀ μ : Fin 4,
      Tendsto (fun k => (Lseq k μ : ℝ) * twoLoopLatticeSpacing N Λ_L (βseq k)) atTop atTop := by
    intro μ
    rw [Filter.tendsto_atTop]
    intro B_vol
    let K_thr : ℕ := Nat.ceil (max B_vol 1 / D_min) + 1
    filter_upwards [hphys_scale, hn_top.eventually_ge_atTop K_thr] with k ⟨hk_min, _⟩ hnk
    have hLμ : (Lseq k μ : ℝ) = (2 : ℝ) * ((2 ^ (nseq k) : ℕ) : ℝ) * ((2 * mstar k : ℕ) : ℝ) := by
      fin_cases μ <;> (change ((2 * (2 ^ (nseq k) * (2 * mstar k)) : ℕ) : ℝ) = _; push_cast; ring)
    have hpow_ge : (K_thr : ℝ) ≤ ((2 ^ (nseq k) : ℕ) : ℝ) := by
      have h1 : K_thr ≤ nseq k := hnk
      have h2 : nseq k ≤ 2 ^ (nseq k) := le_of_lt (Nat.lt_pow_self (by norm_num : 1 < 2))
      exact_mod_cast le_trans h1 h2
    have hK_mul : max B_vol 1 ≤ (K_thr : ℝ) * D_min := by
      have hc : max B_vol 1 / D_min ≤ (Nat.ceil (max B_vol 1 / D_min) : ℝ) := Nat.le_ceil _
      have h1 := (div_le_iff₀ hD_min).mp hc
      dsimp only [K_thr]; push_cast; linarith
    have hB_le : B_vol ≤ max B_vol 1 := le_max_left _ _
    rw [hLμ, mul_assoc]
    calc
      B_vol ≤ (K_thr : ℝ) * D_min := le_trans hB_le hK_mul
      _ ≤ ((2 ^ (nseq k) : ℕ) : ℝ) *
            (((2 * mstar k : ℕ) : ℝ) * twoLoopLatticeSpacing N Λ_L (βseq k)) :=
          mul_le_mul hpow_ge hk_min (le_of_lt hD_min) (by positivity)
      _ ≤ (2 : ℝ) * ((2 ^ (nseq k) : ℕ) : ℝ) *
            (((2 * mstar k : ℕ) : ℝ) * twoLoopLatticeSpacing N Λ_L (βseq k)) := by
          have hpos_prod :
              0 ≤ ((2 ^ (nseq k) : ℕ) : ℝ) *
                (((2 * mstar k : ℕ) : ℝ) * twoLoopLatticeSpacing N Λ_L (βseq k)) :=
            mul_nonneg (by positivity) (le_trans (le_of_lt hD_min) hk_min)
          linarith
  have hm_over_M : Tendsto (fun k => (mseq k : ℝ) / (Mseq k : ℝ)) atTop (nhds 0) := by
    have hMa_top : Tendsto (fun k => (Mseq k : ℝ) * twoLoopLatticeSpacing N Λ_L (βseq k))
        atTop atTop := by
      rw [Filter.tendsto_atTop]
      intro B
      filter_upwards [(hphys_vol 0).eventually_ge_atTop (2 * B)] with k hk
      have hL0 : (Lseq k 0 : ℝ) * twoLoopLatticeSpacing N Λ_L (βseq k) =
          2 * ((Mseq k : ℝ) * twoLoopLatticeSpacing N Λ_L (βseq k)) := by
        rw [heven k]; push_cast; ring
      linarith
    have hprod : Tendsto
        (fun k => ((mseq k : ℝ) * twoLoopLatticeSpacing N Λ_L (βseq k)) *
          ((Mseq k : ℝ) * twoLoopLatticeSpacing N Λ_L (βseq k))⁻¹)
        atTop (nhds 0) := by
      simpa only [mul_zero, Function.comp_def] using hmesh.mul (tendsto_inv_atTop_zero.comp hMa_top)
    refine hprod.congr' ?_
    filter_upwards [hβ_top.eventually_gt_atTop 0] with k hβk
    have ha_ne : twoLoopLatticeSpacing N Λ_L (βseq k) ≠ 0 :=
      ne_of_gt (twoLoopLatticeSpacing_pos hN hΛ hβk)
    field_simp [ha_ne]
  have hF_zero : ∀ k α, IsZeroSliceSpatialObservable (Fseq k α) := fun k α =>
    isZeroSliceSpatialObservable_of_isMultiTimePosWindowObservable_zero (hF k α)
  have hos0_eq_var : ∀ k α,
      osCorrelator N (Lseq k) (βseq k) (Fseq k α) 0 =
        wilsonVariance N (Lseq k) (βseq k) (Fseq k α) := fun k α => by
    rw [osCorrelator_eq_sliceConnectedCorrelator (heven k) (βseq k) (hF_zero k α)
        (hF k α).continuous 0,
      sliceConnectedCorrelator_zero_eq_wilsonVariance]
  rcases hos_bd with ⟨B_os, hBos_nn, hos_ev⟩
  have huv_os : ∀ α : ι,
      Tendsto
        (fun k =>
          ((mseq k : ℝ) *
            Real.log (max 1 ((Zseq k α) ^ 2 * wilsonVariance N (Lseq k) (βseq k) (Fseq k α)))) /
            (Mseq k : ℝ))
        atTop (nhds 0) := by
    intro α
    set C_log : ℝ := Real.log (max 1 B_os)
    have hC_nn : 0 ≤ C_log := Real.log_nonneg (le_max_left 1 B_os)
    have hub_lim : Tendsto (fun k => C_log * ((mseq k : ℝ) / (Mseq k : ℝ))) atTop (nhds 0) := by
      simpa only [mul_zero] using hm_over_M.const_mul C_log
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hub_lim ?_ ?_
    · filter_upwards with k
      exact div_nonneg
        (mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (le_max_left 1 _)))
        (Nat.cast_nonneg _)
    · filter_upwards [hos_ev] with k hk
      have hvar_le : (Zseq k α) ^ 2 * wilsonVariance N (Lseq k) (βseq k) (Fseq k α) ≤ B_os := by
        rw [← hos0_eq_var k α]; exact hk α
      have hlog_le :
          Real.log (max 1 ((Zseq k α) ^ 2 * wilsonVariance N (Lseq k) (βseq k) (Fseq k α))) ≤
            C_log :=
        Real.log_le_log (lt_of_lt_of_le zero_lt_one (le_max_left 1 _))
          (max_le_max_left 1 hvar_le)
      have hrew :
          ((mseq k : ℝ) *
              Real.log (max 1 ((Zseq k α) ^ 2 * wilsonVariance N (Lseq k) (βseq k) (Fseq k α)))) /
              (Mseq k : ℝ) =
            Real.log (max 1 ((Zseq k α) ^ 2 * wilsonVariance N (Lseq k) (βseq k) (Fseq k α))) *
              ((mseq k : ℝ) / (Mseq k : ℝ)) := by
        ring
      rw [hrew]
      exact mul_le_mul_of_nonneg_right hlog_le
        (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
  have hR_phys : ∃ R_phys : ℝ, 0 ≤ R_phys ∧ ∀ᶠ k in atTop,
      ∀ _α : ι, ((0 : ℕ) : ℝ) * twoLoopLatticeSpacing N Λ_L (βseq k) ≤ R_phys :=
    ⟨0, le_rfl, Filter.Eventually.of_forall fun _ _ => by simp⟩
  rcases exists_subseq_continuum_jointMultiChannel_osQuotient_of_osNormBound
    hN hΛ hδ Lseq Mseq heven βseq hβ_top hphys_vol mseq hmesh (fun _ _ => 0) hR_phys
    Fseq hF Zseq ⟨B_os, hBos_nn, hos_ev⟩ huv_os with
    ⟨φ, Γ, hΓ, hbd, hφ_mono, hlim, hdiag_props, hq_pd, _, _, _, _, _, _, _⟩
  set B₁ : ℝ := max B_os 1
  have hB₁_nn : 0 ≤ B₁ := le_trans zero_le_one (le_max_right _ _)
  have ha0 : Tendsto (fun k => twoLoopLatticeSpacing N Λ_L (βseq k)) atTop (nhds 0) :=
    (tendsto_twoLoopLatticeSpacing_zero hN hΛ).comp hβ_top
  have hm1_ev : ∀ᶠ k in atTop, 1 ≤ mseq k := by
    filter_upwards [hmesh.eventually (lt_mem_nhds (half_lt_self hδ))] with k hkm
    have hm_pos : 0 < mseq k := by
      by_contra h0
      have hm0 : mseq k = 0 := by omega
      rw [hm0, Nat.cast_zero, zero_mul] at hkm
      linarith [half_pos hδ]
    omega
  have hM2_ev : ∀ᶠ k in atTop, 2 ≤ Mseq k := by
    filter_upwards [hn_top.eventually_ge_atTop 1] with k hnk
    have h1 : 2 ≤ 2 ^ (nseq k) := by
      have hp := Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) hnk
      simpa using hp
    have h2 : 2 ≤ 2 * mstar k := by have := NeZero.pos (mstar k); omega
    dsimp only [Mseq]
    nlinarith
  have hhor_ev : ∀ n : ℕ, ∀ᶠ k in atTop, n * mseq k ≤ Mseq k := by
    intro n
    filter_upwards [hmesh.eventually (gt_mem_nhds (by linarith : δ < δ + 1)),
      (hphys_vol 0).eventually_ge_atTop (2 * ((n : ℝ) * (δ + 1) + 1)),
      hβ_top.eventually_gt_atTop 0] with k hkm hk0 hβk
    have ha_pos : 0 < twoLoopLatticeSpacing N Λ_L (βseq k) :=
      twoLoopLatticeSpacing_pos hN hΛ hβk
    have hL0 : (Lseq k 0 : ℝ) * twoLoopLatticeSpacing N Λ_L (βseq k) =
        2 * ((Mseq k : ℝ) * twoLoopLatticeSpacing N Λ_L (βseq k)) := by
      rw [heven k]; push_cast; ring
    have hprod_lt :
        ((n * mseq k : ℕ) : ℝ) * twoLoopLatticeSpacing N Λ_L (βseq k) <
          (Mseq k : ℝ) * twoLoopLatticeSpacing N Λ_L (βseq k) := by
      have hrew : ((n * mseq k : ℕ) : ℝ) * twoLoopLatticeSpacing N Λ_L (βseq k) =
          (n : ℝ) * ((mseq k : ℝ) * twoLoopLatticeSpacing N Λ_L (βseq k)) := by push_cast; ring
      have hBm : (n : ℝ) * ((mseq k : ℝ) * twoLoopLatticeSpacing N Λ_L (βseq k)) ≤
          (n : ℝ) * (δ + 1) :=
        mul_le_mul_of_nonneg_left (le_of_lt hkm) (Nat.cast_nonneg n)
      linarith
    exact le_of_lt (Nat.cast_lt.mp (lt_of_mul_lt_mul_right hprod_lt (le_of_lt ha_pos)))
  have hdiag_dec : ∀ (α : ι) (n : ℕ),
      ∃ u : ℕ → ℝ,
        Tendsto u atTop (nhds (B₁ * Real.exp (-m_gap * ((n : ℝ) * δ)))) ∧
        ∀ᶠ k in atTop,
          0 ≤ (Zseq k α) ^ 2 * osCorrelator N (Lseq k) (βseq k) (Fseq k α) (n * mseq k) ∧
            (Zseq k α) ^ 2 * osCorrelator N (Lseq k) (βseq k) (Fseq k α) (n * mseq k) ≤ u k := by
    intro α n
    by_cases hn0 : n = 0
    · subst hn0
      refine ⟨fun _ => B₁, ?_, ?_⟩
      · simp
      · filter_upwards [hos_ev, hM2_ev, hβ_top.eventually_gt_atTop 0] with k hosk hM2k hβk
        simp only [Nat.zero_mul]
        have hnn : 0 ≤ osCorrelator N (Lseq k) (βseq k) (Fseq k α) 0 :=
          osCorrelator_nonneg (heven k) hM2k (le_of_lt hβk) (hF k α)
            (Nat.zero_le _) (Nat.zero_le _)
        exact ⟨mul_nonneg (sq_nonneg _) hnn,
          le_trans (hosk α) (le_max_left B_os 1)⟩
    · have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn0
      let u : ℕ → ℝ := fun k =>
        B₁ * Real.exp (-m_gap * ((n : ℝ) * ((mseq k : ℝ) * twoLoopLatticeSpacing N Λ_L (βseq k)))) +
          (Zseq k α * Bseq k α) ^ 2 * (22 / 25 : ℝ) ^ (2 ^ (nseq k))
      have hu_lim : Tendsto u atTop (nhds (B₁ * Real.exp (-m_gap * ((n : ℝ) * δ)))) := by
        have h1 : Tendsto
            (fun k => B₁ * Real.exp (-m_gap *
              ((n : ℝ) * ((mseq k : ℝ) * twoLoopLatticeSpacing N Λ_L (βseq k)))))
            atTop (nhds (B₁ * Real.exp (-m_gap * ((n : ℝ) * δ)))) := by
          have harg := (hmesh.const_mul (n : ℝ)).const_mul (-m_gap)
          exact (Real.continuous_exp.continuousAt.tendsto.comp harg).const_mul B₁
        simpa only [u, add_zero] using h1.add (htail_zero α)
      refine ⟨u, hu_lim, ?_⟩
      filter_upwards [ha_ev, hphys_scale, hos_ev, hm1_ev, hhor_ev n,
        hβ_top.eventually_gt_atTop 0] with k hak ⟨_, hk_max⟩ hosk hm1k hhorn hβk
      have hτ1 : 1 ≤ n * mseq k := Nat.mul_le_mul hn1 hm1k
      rcases osCorrelator_isoDoubleTorus_le_of_singleTorusPartitionDefect_le
        N (mstar k) (le_of_lt hβk) hak (nseq k)
        (hF_zero k α) (hF k α).continuous (hF k α).gaugeInvariant
        (hB_nn k α) (hF_bd k α) hτ1 hhorn with ⟨hos_nn, hos_le⟩
      refine ⟨mul_nonneg (sq_nonneg _) hos_nn, ?_⟩
      have hmul := mul_le_mul_of_nonneg_left hos_le (sq_nonneg (Zseq k α))
      -- Bound the exponential transfer term
      have ha_pos : 0 < twoLoopLatticeSpacing N Λ_L (βseq k) :=
        twoLoopLatticeSpacing_pos hN hΛ hβk
      have h2m_pos : (0 : ℝ) < ((2 * mstar k : ℕ) : ℝ) :=
        Nat.cast_pos.mpr (by have := NeZero.pos (mstar k); omega)
      have hratio_ge :
          ((n : ℝ) * ((mseq k : ℝ) * twoLoopLatticeSpacing N Λ_L (βseq k))) / D_phys ≤
            ((n * mseq k : ℕ) : ℝ) / ((2 * mstar k : ℕ) : ℝ) := by
        rw [div_le_div_iff₀ hD_pos h2m_pos]
        have h1 :
            ((n : ℝ) * ((mseq k : ℝ) * twoLoopLatticeSpacing N Λ_L (βseq k))) *
              ((2 * mstar k : ℕ) : ℝ) =
            ((n * mseq k : ℕ) : ℝ) *
              (((2 * mstar k : ℕ) : ℝ) * twoLoopLatticeSpacing N Λ_L (βseq k)) := by
          push_cast; ring
        rw [h1]
        exact mul_le_mul_of_nonneg_left hk_max (Nat.cast_nonneg _)
      have hq_pow_le :
          (((22 / 25 : ℝ) ^ (1 / ((2 * mstar k : ℕ) : ℝ))) ^ (n * mseq k)) ≤
            Real.exp (-m_gap *
              ((n : ℝ) * ((mseq k : ℝ) * twoLoopLatticeSpacing N Λ_L (βseq k)))) := by
        rw [← Real.rpow_natCast _ (n * mseq k),
          ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 22 / 25),
          Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 22 / 25)]
        have hlog_eq : Real.log (22 / 25 : ℝ) = -Real.log (25 / 22 : ℝ) := by
          have hinv : (22 / 25 : ℝ) = (25 / 22 : ℝ)⁻¹ := by norm_num
          rw [hinv, Real.log_inv]
        rw [hlog_eq]
        refine Real.exp_le_exp.mpr ?_
        have hlog_pos : 0 ≤ Real.log (25 / 22 : ℝ) :=
          le_of_lt (Real.log_pos (by norm_num : (1 : ℝ) < 25 / 22))
        have hmul_log := mul_le_mul_of_nonneg_left hratio_ge hlog_pos
        have hrew1 :
            -Real.log (25 / 22 : ℝ) *
              (1 / ((2 * mstar k : ℕ) : ℝ) * ((n * mseq k : ℕ) : ℝ)) =
            -(Real.log (25 / 22 : ℝ) *
              (((n * mseq k : ℕ) : ℝ) / ((2 * mstar k : ℕ) : ℝ))) := by ring
        have hrew2 :
            -m_gap * ((n : ℝ) * ((mseq k : ℝ) * twoLoopLatticeSpacing N Λ_L (βseq k))) =
            -(Real.log (25 / 22 : ℝ) *
              (((n : ℝ) * ((mseq k : ℝ) * twoLoopLatticeSpacing N Λ_L (βseq k))) / D_phys)) := by
          dsimp only [m_gap]; ring
        rw [hrew1, hrew2]
        linarith
      have hvar_B₁ : (Zseq k α) ^ 2 * wilsonVariance N (Lseq k) (βseq k) (Fseq k α) ≤ B₁ := by
        rw [← hos0_eq_var k α]
        exact le_trans (hosk α) (le_max_left B_os 1)
      have hvar_nn : 0 ≤ (Zseq k α) ^ 2 * wilsonVariance N (Lseq k) (βseq k) (Fseq k α) := by
        rw [← hos0_eq_var k α]
        have hM2_now : 2 ≤ Mseq k := by
          have := NeZero.pos (mstar k)
          have : 1 ≤ 2 ^ (nseq k) := Nat.one_le_two_pow
          dsimp only [Mseq]; nlinarith
        exact mul_nonneg (sq_nonneg _)
          (osCorrelator_nonneg (heven k) hM2_now (le_of_lt hβk) (hF k α)
            (Nat.zero_le _) (Nat.zero_le _))
      have hterm1 :
          (Zseq k α) ^ 2 *
              ((((22 / 25 : ℝ) ^ (1 / ((2 * mstar k : ℕ) : ℝ))) ^ (n * mseq k)) *
                wilsonVariance N (Lseq k) (βseq k) (Fseq k α)) ≤
            B₁ * Real.exp (-m_gap *
              ((n : ℝ) * ((mseq k : ℝ) * twoLoopLatticeSpacing N Λ_L (βseq k)))) := by
        calc
          (Zseq k α) ^ 2 *
              ((((22 / 25 : ℝ) ^ (1 / ((2 * mstar k : ℕ) : ℝ))) ^ (n * mseq k)) *
                wilsonVariance N (Lseq k) (βseq k) (Fseq k α))
              = (((Zseq k α) ^ 2 * wilsonVariance N (Lseq k) (βseq k) (Fseq k α)) *
                  (((22 / 25 : ℝ) ^ (1 / ((2 * mstar k : ℕ) : ℝ))) ^ (n * mseq k))) := by ring
          _ ≤ B₁ * Real.exp (-m_gap *
                ((n : ℝ) * ((mseq k : ℝ) * twoLoopLatticeSpacing N Λ_L (βseq k)))) :=
              mul_le_mul hvar_B₁ hq_pow_le (by positivity) hB₁_nn
      -- Bound the finite-volume tail term via `exp u - 1 ≤ 2 u` on `[0, 1 / 2]`
      have hu_small : (1 / 44 : ℝ) * (22 / 25 : ℝ) ^ (2 ^ (nseq k)) ≤ 1 / 2 := by
        have hp : (22 / 25 : ℝ) ^ (2 ^ (nseq k)) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
        linarith
      have hexp_tail :
          8 * (Real.exp ((1 / 44 : ℝ) * (22 / 25 : ℝ) ^ (2 ^ (nseq k))) - 1) ≤
            (22 / 25 : ℝ) ^ (2 ^ (nseq k)) := by
        have h1 := exp_sub_one_le_two_mul_of_le_half (by positivity) hu_small
        have hp_nn : 0 ≤ (22 / 25 : ℝ) ^ (2 ^ (nseq k)) := by positivity
        linarith
      have hterm2 :
          (Zseq k α) ^ 2 *
              (8 * (Real.exp ((1 / 44 : ℝ) * (22 / 25 : ℝ) ^ (2 ^ (nseq k))) - 1) *
                (Bseq k α) ^ 2) ≤
            (Zseq k α * Bseq k α) ^ 2 * (22 / 25 : ℝ) ^ (2 ^ (nseq k)) := by
        calc
          (Zseq k α) ^ 2 *
              (8 * (Real.exp ((1 / 44 : ℝ) * (22 / 25 : ℝ) ^ (2 ^ (nseq k))) - 1) *
                (Bseq k α) ^ 2)
              = (Zseq k α * Bseq k α) ^ 2 *
                  (8 * (Real.exp ((1 / 44 : ℝ) * (22 / 25 : ℝ) ^ (2 ^ (nseq k))) - 1)) := by ring
          _ ≤ (Zseq k α * Bseq k α) ^ 2 * (22 / 25 : ℝ) ^ (2 ^ (nseq k)) :=
              mul_le_mul_of_nonneg_left hexp_tail (sq_nonneg _)
      dsimp only [u]
      linarith
  have hdec : ∀ α γ : ι, ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ n : ℕ,
      |Γ α γ n| ≤ C₀ * Real.exp (-(m_gap * δ) * (n : ℝ)) := by
    intro α γ
    refine ⟨B₁, hB₁_nn, fun n => ?_⟩
    have harg : -(m_gap * δ) * (n : ℝ) = -m_gap * ((n : ℝ) * δ) := by ring
    rw [harg]
    rcases hdiag_dec α n with ⟨uα, huα_lim, huα_ev⟩
    rcases hdiag_dec γ n with ⟨uγ, huγ_lim, huγ_ev⟩
    let w : ℕ → ℝ := fun k => Real.sqrt (uα k * uγ k)
    have htarget_nn : 0 ≤ B₁ * Real.exp (-m_gap * ((n : ℝ) * δ)) :=
      mul_nonneg hB₁_nn (le_of_lt (Real.exp_pos _))
    have hw_lim : Tendsto w atTop (nhds (B₁ * Real.exp (-m_gap * ((n : ℝ) * δ)))) := by
      have h1 := (Real.continuous_sqrt.continuousAt.tendsto).comp (huα_lim.mul huγ_lim)
      simpa only [w, Function.comp_def, ← sq, Real.sqrt_sq htarget_nn] using h1
    have hev_w : ∀ᶠ k in atTop,
        |(Zseq k α * Zseq k γ) *
            osCrossCorrelator N (Lseq k) (βseq k) (Fseq k α) (Fseq k γ) (n * mseq k)| ≤ w k := by
      filter_upwards [huα_ev, huγ_ev, hM2_ev, hhor_ev n,
        hβ_top.eventually_gt_atTop 0] with k ⟨hα_nn, hα_le⟩ ⟨hγ_nn, hγ_le⟩ hM2k hhorn hβk
      have hτ_cs : (n * mseq k + 1) / 2 + max (0 : ℕ) 0 ≤ Mseq k := by omega
      have hcs := osCrossCorrelator_sq_le_mul (heven k) hM2k (le_of_lt hβk)
        (hF k α) (hF k γ) hτ_cs
      have hsq :
          ((Zseq k α * Zseq k γ) *
              osCrossCorrelator N (Lseq k) (βseq k) (Fseq k α) (Fseq k γ) (n * mseq k)) ^ 2 ≤
            uα k * uγ k := by
        calc
          ((Zseq k α * Zseq k γ) *
              osCrossCorrelator N (Lseq k) (βseq k) (Fseq k α) (Fseq k γ) (n * mseq k)) ^ 2
              = ((Zseq k α) ^ 2 * (Zseq k γ) ^ 2) *
                  (osCrossCorrelator N (Lseq k) (βseq k) (Fseq k α) (Fseq k γ) (n * mseq k)) ^ 2 := by
                ring
          _ ≤ ((Zseq k α) ^ 2 * (Zseq k γ) ^ 2) *
                (osCorrelator N (Lseq k) (βseq k) (Fseq k α) (n * mseq k) *
                  osCorrelator N (Lseq k) (βseq k) (Fseq k γ) (n * mseq k)) :=
              mul_le_mul_of_nonneg_left hcs (mul_nonneg (sq_nonneg _) (sq_nonneg _))
          _ = ((Zseq k α) ^ 2 * osCorrelator N (Lseq k) (βseq k) (Fseq k α) (n * mseq k)) *
                ((Zseq k γ) ^ 2 * osCorrelator N (Lseq k) (βseq k) (Fseq k γ) (n * mseq k)) := by
              ring
          _ ≤ uα k * uγ k := mul_le_mul hα_le hγ_le hγ_nn (le_trans hα_nn hα_le)
      have h := Real.sqrt_le_sqrt hsq
      rwa [Real.sqrt_sq_eq_abs] at h
    exact le_of_tendsto_of_tendsto
      (continuous_abs.continuousAt.tendsto.comp (hlim α γ n))
      (hw_lim.comp hφ_mono.tendsto_atTop)
      (hφ_mono.tendsto_atTop.eventually hev_w)
  rcases osQuotientShift_semigroup_and_contraction hΓ hbd
    (mul_nonneg (le_of_lt hmgap_pos) (le_of_lt hδ)) hdec with
    ⟨hT0, hTcomp, hTsa, hTch, hTcs, hTnorm⟩
  have hexp_rw1 : ∀ n : ℕ,
      Real.exp (-(m_gap * δ) * (n : ℝ)) = Real.exp (-m_gap * ((n : ℝ) * δ)) :=
    fun n => by congr 1; ring
  have hexp_rw2 : ∀ n : ℕ,
      Real.exp (-2 * (m_gap * δ) * (n : ℝ)) = Real.exp (-2 * m_gap * ((n : ℝ) * δ)) :=
    fun n => by congr 1; ring
  refine ⟨φ, Γ, hΓ, hbd, hφ_mono, hmgap_pos, hlim, hdiag_props, hq_pd, hT0, hTcomp, hTsa, hTch,
    fun n Ψ Φ => by simpa only [hexp_rw1 n] using hTcs n Ψ Φ,
    fun n Ψ => by simpa only [hexp_rw2 n] using hTnorm n Ψ,
    fun α γ n => ?_⟩
  have hcs_ch := hTcs n (osChannelClass hΓ α) (osChannelClass hΓ γ)
  rw [hTch α γ n, Complex.norm_real, Real.norm_eq_abs, hexp_rw1 n] at hcs_ch
  have hnorm_eq : ∀ β : ι, osQuotientNormSq hΓ (osChannelClass hΓ β) = Γ β β 0 := by
    intro β
    unfold osQuotientNormSq
    have h := hTch β β 0
    rw [hT0] at h
    rw [h, Complex.ofReal_re]
  rwa [hnorm_eq α, hnorm_eq γ] at hcs_ch

set_option maxHeartbeats 800000 in
/-- **Boundary-Pin-Free Two-Sided Continuum OS Mass-Gap Theorem (`singleTorusPartitionDefect ≤ 1 / 100`
+ Zero-Slice 3D Spatial Lie-Exponential Flow Lag-1 Regularity)**:
Unites `exists_subseq_continuum_osQuotient_massGap_of_singleTorusPartitionDefect` with the bounded
(`|W_k| ≤ √3`, `Var ≤ 1`) zero-slice 3D spatial Lie-exponential stout/Wilson-flowed rank witness
`zeroSliceFlowSmoothedRankWitness` and `osCorrelator_zeroSlice_ge_of_lagOneDeficit` (`v₀ ≤ Var`,
`Var - C(1) ≤ B / mseq k`) to produce a **non-trivial continuum state `osChannelClass hΓ () ≠ 0`**
(`c₀ ≤ Γ () () 1 ≤ Γ () () 0 ≤ 1`) together with **strict exponential semigroup contraction at
physical mass gap `log(25 / 22) / D_phys > 0`**, requiring **zero** frozen-exterior Direct-`(J)`
boundary-pin hypotheses. -/
theorem exists_continuum_osQuotient_twoSidedMassGap_of_singleTorusPartitionDefect_and_zeroSliceFlow
    {N : ℕ} (hN : 1 ≤ N) {Λ_L δ D_min D_phys v₀ B : ℝ}
    (hΛ : 0 < Λ_L) (hδ : 0 < δ) (hD_min : 0 < D_min) (hD_le : D_min ≤ D_phys)
    (hv₀_pos : 0 < v₀) (_hv₀_le1 : v₀ ≤ 1) (hB_nn : 0 ≤ B)
    (βseq : ℕ → ℝ) (hβ_top : Tendsto βseq atTop atTop)
    (mstar : ℕ → ℕ) [∀ k, NeZero (mstar k)]
    (nseq : ℕ → ℕ) (hn_top : Tendsto nseq atTop atTop)
    (ha_ev : ∀ᶠ k in atTop, singleTorusPartitionDefect N (2 * mstar k) (βseq k) ≤ 1 / 100)
    (hphys_scale : ∀ᶠ k in atTop,
      D_min ≤ ((2 * mstar k : ℕ) : ℝ) * twoLoopLatticeSpacing N Λ_L (βseq k) ∧
        ((2 * mstar k : ℕ) : ℝ) * twoLoopLatticeSpacing N Λ_L (βseq k) ≤ D_phys)
    (mseq : ℕ → ℕ)
    (hmesh : Tendsto (fun k => (mseq k : ℝ) * twoLoopLatticeSpacing N Λ_L (βseq k))
      atTop (nhds δ))
    (εseq : ℕ → ℝ) (hε_pos : ∀ k, 0 < εseq k)
    (dtseq : ℕ → ℝ) (Sseq : ℕ → ℕ)
    (Pseq : ∀ k, Finset (Plaquette4D (isoDoubleTorusDim (2 ^ (nseq k) * (2 * mstar k)))))
    (hPseq : ∀ k,
      Pseq k ⊆ zeroSliceSpatialPlaquettes (isoDoubleTorusDim (2 ^ (nseq k) * (2 * mstar k))))
    (hvar_lb : ∀ᶠ k in atTop,
      v₀ ≤ wilsonVariance N (isoDoubleTorusDim (2 ^ (nseq k) * (2 * mstar k))) (βseq k)
        (zeroSliceFlowSmoothedRankWitness hN
          (isoDoubleTorusDim (2 ^ (nseq k) * (2 * mstar k)))
          (βseq k) (εseq k) (dtseq k) (Sseq k) (Pseq k)))
    (hdef : ∀ᶠ k in atTop,
      wilsonVariance N (isoDoubleTorusDim (2 ^ (nseq k) * (2 * mstar k))) (βseq k)
          (zeroSliceFlowSmoothedRankWitness hN
            (isoDoubleTorusDim (2 ^ (nseq k) * (2 * mstar k)))
            (βseq k) (εseq k) (dtseq k) (Sseq k) (Pseq k)) -
        osCorrelator N (isoDoubleTorusDim (2 ^ (nseq k) * (2 * mstar k))) (βseq k)
          (zeroSliceFlowSmoothedRankWitness hN
            (isoDoubleTorusDim (2 ^ (nseq k) * (2 * mstar k)))
            (βseq k) (εseq k) (dtseq k) (Sseq k) (Pseq k)) 1 ≤ B / (mseq k : ℝ)) :
    let Lseq : ℕ → Fin 4 → ℕ := fun k => isoDoubleTorusDim (2 ^ (nseq k) * (2 * mstar k))
    let Wseq : ∀ k, GaugeConfig N (Lseq k) → ℝ := fun k =>
      zeroSliceFlowSmoothedRankWitness hN (Lseq k) (βseq k) (εseq k) (dtseq k) (Sseq k) (Pseq k)
    let m_gap : ℝ := Real.log (25 / 22 : ℝ) / D_phys
    let c₀ : ℝ := v₀ * Real.exp (-2 * B / v₀)
    ∃ (φ : ℕ → ℕ) (Γ : Unit → Unit → ℕ → ℝ)
      (hΓ : IsJointMultiChannelOSGramFamily Γ)
      (hbd : ∀ α' γ' : Unit, ∃ B_bd : ℝ, ∀ n : ℕ, |Γ α' γ' n| ≤ B_bd),
      StrictMono φ ∧
      0 < m_gap ∧
      (∀ (α' γ' : Unit) (n : ℕ),
        Tendsto
          (fun j =>
            osCrossCorrelator N (Lseq (φ j)) (βseq (φ j))
              (Wseq (φ j)) (Wseq (φ j)) (n * mseq (φ j)))
          atTop (nhds (Γ α' γ' n))) ∧
      v₀ ≤ Γ () () 0 ∧
      Γ () () 0 ≤ 1 ∧
      0 < c₀ ∧
      c₀ ≤ Γ () () 1 ∧
      osChannelClass hΓ () ≠ 0 ∧
      (∀ (n : ℕ) (Ψ : OSQuotientSpace hΓ),
        osQuotientNormSq hΓ (osQuotientShift hΓ hbd n Ψ) ≤
          osQuotientNormSq hΓ Ψ *
            Real.exp (-2 * m_gap * ((n : ℝ) * δ))) := by
  let Mseq : ℕ → ℕ := fun k => 2 ^ (nseq k) * (2 * mstar k)
  let Lseq : ℕ → Fin 4 → ℕ := fun k => isoDoubleTorusDim (Mseq k)
  let Wseq : ∀ k, GaugeConfig N (Lseq k) → ℝ := fun k =>
    zeroSliceFlowSmoothedRankWitness hN (Lseq k) (βseq k) (εseq k) (dtseq k) (Sseq k) (Pseq k)
  set c₀ : ℝ := v₀ * Real.exp (-2 * B / v₀)
  have hc₀_pos : 0 < c₀ := mul_pos hv₀_pos (Real.exp_pos _)
  have hF : ∀ (k : ℕ) (_ : Unit), IsMultiTimePosWindowObservable 0 (Wseq k) := fun k _ =>
    isMultiTimePosWindowObservable_zero_zeroSliceFlowSmoothedRankWitness hN (βseq k)
      (hε_pos k) (dtseq k) (Sseq k) (hPseq k)
  have hW_zero : ∀ k, IsZeroSliceSpatialObservable (Wseq k) := fun k =>
    isZeroSliceSpatialObservable_of_isMultiTimePosWindowObservable_zero (hF k ())
  have heven : ∀ k, Lseq k 0 = 2 * Mseq k := fun _ => rfl
  have hos0_eq_var : ∀ k,
      osCorrelator N (Lseq k) (βseq k) (Wseq k) 0 =
        wilsonVariance N (Lseq k) (βseq k) (Wseq k) := fun k => by
    rw [osCorrelator_eq_sliceConnectedCorrelator (heven k) (βseq k) (hW_zero k)
        (hF k ()).continuous 0,
      sliceConnectedCorrelator_zero_eq_wilsonVariance]
  have hos_bd : ∃ B_os : ℝ, 0 ≤ B_os ∧ ∀ᶠ k in atTop,
      ∀ _ : Unit, (1 : ℝ) ^ 2 * osCorrelator N (Lseq k) (βseq k) (Wseq k) 0 ≤ B_os := by
    refine ⟨1, zero_le_one, Filter.Eventually.of_forall fun k _ => ?_⟩
    rw [one_pow, one_mul, hos0_eq_var k]
    exact wilsonVariance_zeroSliceFlowSmoothedRankWitness_le_one hN (βseq k)
      (hε_pos k) (dtseq k) (Sseq k) (hPseq k)
  have htail_zero : ∀ _ : Unit,
      Tendsto
        (fun k => ((1 : ℝ) * Real.sqrt 3) ^ 2 * (22 / 25 : ℝ) ^ (2 ^ (nseq k)))
        atTop (nhds 0) := by
    intro _
    have hpow0 : Tendsto (fun m : ℕ => (22 / 25 : ℝ) ^ m) atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    have h2pow : Tendsto (fun m : ℕ => 2 ^ m) atTop atTop :=
      tendsto_pow_atTop_atTop_of_one_lt (by norm_num : 1 < (2 : ℕ))
    simpa only [mul_zero, Function.comp_def] using
      ((hpow0.comp h2pow).comp hn_top).const_mul (((1 : ℝ) * Real.sqrt 3) ^ 2)
  rcases exists_subseq_continuum_osQuotient_massGap_of_singleTorusPartitionDefect
    hN hΛ hδ hD_min hD_le βseq hβ_top mstar nseq hn_top ha_ev hphys_scale mseq hmesh
    (fun k _ => Wseq k) hF (fun _ _ => 1) (fun _ _ => Real.sqrt 3)
    (fun _ _ => Real.sqrt_nonneg 3)
    (fun k _ U => abs_zeroSliceFlowSmoothedRankWitness_le_sqrt_three hN (Lseq k) (βseq k)
      (εseq k) (dtseq k) (Sseq k) (hPseq k) U)
    hos_bd htail_zero with
    ⟨φ, Γ, hΓ, hbd, hφ_mono, hmgap_pos, hlim, hdiag_props, hq_pd, hT0, _, _, hTch, _, hTnorm, _⟩
  have hlim1 : ∀ (α' γ' : Unit) (n : ℕ),
      Tendsto
        (fun j =>
          osCrossCorrelator N (Lseq (φ j)) (βseq (φ j))
            (Wseq (φ j)) (Wseq (φ j)) (n * mseq (φ j)))
        atTop (nhds (Γ α' γ' n)) := by
    intro α' γ' n
    simpa using hlim α' γ' n
  have hcross_eq_os : ∀ k τ,
      osCrossCorrelator N (Lseq k) (βseq k) (Wseq k) (Wseq k) τ =
        osCorrelator N (Lseq k) (βseq k) (Wseq k) τ := fun _ _ => rfl
  -- Prove `v₀ ≤ Γ () () 0 ≤ 1` and `c₀ ≤ Γ () () 1`
  have hΓ0_lb : v₀ ≤ Γ () () 0 := by
    have hev : ∀ᶠ j in atTop,
        v₀ ≤ osCrossCorrelator N (Lseq (φ j)) (βseq (φ j)) (Wseq (φ j)) (Wseq (φ j)) (0 * mseq (φ j)) := by
      filter_upwards [hφ_mono.tendsto_atTop.eventually hvar_lb] with j hj
      rw [Nat.zero_mul, hcross_eq_os, hos0_eq_var]
      exact hj
    exact ge_of_tendsto (hlim1 () () 0) hev
  have hΓ0_ub : Γ () () 0 ≤ 1 := by
    refine le_of_tendsto (hlim1 () () 0) (Filter.Eventually.of_forall fun j => ?_)
    rw [Nat.zero_mul, hcross_eq_os, hos0_eq_var]
    exact wilsonVariance_zeroSliceFlowSmoothedRankWitness_le_one hN (βseq (φ j))
      (hε_pos (φ j)) (dtseq (φ j)) (Sseq (φ j)) (hPseq (φ j))
  -- Lower bound `c₀ ≤ osCorrelator … (mseq k)` eventually via `osCorrelator_zeroSlice_ge_of_lagOneDeficit`
  have ha0 : Tendsto (fun k => twoLoopLatticeSpacing N Λ_L (βseq k)) atTop (nhds 0) :=
    (tendsto_twoLoopLatticeSpacing_zero hN hΛ).comp hβ_top
  have hm_top : ∀ R_thr : ℝ, ∀ᶠ k in atTop, R_thr ≤ (mseq k : ℝ) := by
    intro R_thr
    let R1 : ℝ := max R_thr 1
    have hR1_pos : 0 < R1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    filter_upwards [hβ_top.eventually_gt_atTop 0,
      ha0.eventually (gt_mem_nhds (div_pos (half_pos hδ) hR1_pos)),
      hmesh.eventually (lt_mem_nhds (half_lt_self hδ))] with k hβk ha_lt hm_gt
    have ha_pos : 0 < twoLoopLatticeSpacing N Λ_L (βseq k) :=
      twoLoopLatticeSpacing_pos hN hΛ hβk
    have h1 : R1 * twoLoopLatticeSpacing N Λ_L (βseq k) < δ / 2 := by
      have := (lt_div_iff₀ hR1_pos).mp ha_lt
      linarith
    have hR1_lt : R1 < (mseq k : ℝ) :=
      (mul_lt_mul_iff_left₀ ha_pos).mp (lt_trans h1 hm_gt)
    exact le_trans (le_max_left R_thr 1) (le_of_lt hR1_lt)
  have hm_le_M : ∀ᶠ k in atTop, 2 ≤ Mseq k ∧ 1 ≤ mseq k ∧ mseq k ≤ Mseq k := by
    let K_thr : ℕ := Nat.ceil ((δ + 2) / D_min) + 1
    filter_upwards [hβ_top.eventually_gt_atTop 0, hm_top 1,
      hmesh.eventually (gt_mem_nhds (by linarith : δ < δ + 1)),
      hphys_scale, hn_top.eventually_ge_atTop K_thr] with k hβk hm1 hm_u ⟨hk_min, _⟩ hnk
    have ha_pos : 0 < twoLoopLatticeSpacing N Λ_L (βseq k) :=
      twoLoopLatticeSpacing_pos hN hΛ hβk
    have hM2 : 2 ≤ Mseq k := by
      have h1 : 1 ≤ K_thr := by dsimp [K_thr]; omega
      have h2 : 2 ≤ 2 ^ (nseq k) := by
        have hp := Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) (le_trans h1 hnk)
        simpa using hp
      have h3 : 2 ≤ 2 * mstar k := by have := NeZero.pos (mstar k); omega
      dsimp only [Mseq]; nlinarith
    have hMa_ge : δ + 2 ≤ (Mseq k : ℝ) * twoLoopLatticeSpacing N Λ_L (βseq k) := by
      have hpow_ge : (K_thr : ℝ) ≤ ((2 ^ (nseq k) : ℕ) : ℝ) := by
        have h2 : nseq k ≤ 2 ^ (nseq k) := le_of_lt (Nat.lt_pow_self (by norm_num : 1 < 2))
        exact_mod_cast le_trans hnk h2
      have hK_mul : δ + 2 ≤ (K_thr : ℝ) * D_min := by
        have hc : (δ + 2) / D_min ≤ (Nat.ceil ((δ + 2) / D_min) : ℝ) := Nat.le_ceil _
        have h1 := (div_le_iff₀ hD_min).mp hc
        dsimp only [K_thr]; push_cast; linarith
      have hM_cast : (Mseq k : ℝ) = ((2 ^ (nseq k) : ℕ) : ℝ) * ((2 * mstar k : ℕ) : ℝ) := by
        dsimp only [Mseq]; push_cast; rfl
      rw [hM_cast, mul_assoc]
      exact le_trans hK_mul (mul_le_mul hpow_ge hk_min (le_of_lt hD_min) (by positivity))
    have hmM_real : (mseq k : ℝ) < (Mseq k : ℝ) :=
      (mul_lt_mul_iff_left₀ ha_pos).mp (by linarith)
    exact ⟨hM2, by exact_mod_cast hm1, by exact_mod_cast (le_of_lt hmM_real)⟩
  have hexp_neg_two_le : ∀ {u : ℝ}, 0 ≤ u → u ≤ 1 / 2 → Real.exp (-2 * u) ≤ 1 - u := by
    intro u hu0 hu_half
    have h1 : 1 + 2 * u ≤ Real.exp (2 * u) := by
      have h := Real.add_one_le_exp (2 * u); linarith
    have hexp_pos : 0 < Real.exp (-2 * u) := Real.exp_pos (-2 * u)
    have hprod_le : Real.exp (-2 * u) * (1 + 2 * u) ≤ 1 := by
      calc
        Real.exp (-2 * u) * (1 + 2 * u) ≤ Real.exp (-2 * u) * Real.exp (2 * u) :=
          mul_le_mul_of_nonneg_left h1 (le_of_lt hexp_pos)
        _ = Real.exp (-2 * u + 2 * u) := (Real.exp_add (-2 * u) (2 * u)).symm
        _ = 1 := by simp
    have hpoly : 1 ≤ (1 + 2 * u) * (1 - u) := by nlinarith
    calc
      Real.exp (-2 * u) = Real.exp (-2 * u) * 1 := (mul_one _).symm
      _ ≤ Real.exp (-2 * u) * ((1 + 2 * u) * (1 - u)) :=
        mul_le_mul_of_nonneg_left hpoly (le_of_lt hexp_pos)
      _ = (Real.exp (-2 * u) * (1 + 2 * u)) * (1 - u) := by ring
      _ ≤ 1 * (1 - u) := mul_le_mul_of_nonneg_right hprod_le (by linarith)
      _ = 1 - u := one_mul _
  have hU_ev : ∀ᶠ k in atTop, c₀ ≤ osCorrelator N (Lseq k) (βseq k) (Wseq k) (mseq k) := by
    filter_upwards [hβ_top.eventually_gt_atTop 0, hm_le_M, hm_top (2 * B / v₀), hvar_lb, hdef] with
      k hβk ⟨hM2, hm1, hmM⟩ hm_B hvlb hdef_k
    have hm_pos : (0 : ℝ) < (mseq k : ℝ) := by
      exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hm1)
    let δ₁ : ℝ := B / (mseq k : ℝ)
    have hδ_nn : 0 ≤ δ₁ := div_nonneg hB_nn (le_of_lt hm_pos)
    have hu_half : δ₁ / v₀ ≤ 1 / 2 := by
      dsimp only [δ₁]
      rw [div_div, div_le_iff₀ (mul_pos hm_pos hv₀_pos)]
      have := (div_le_iff₀ hv₀_pos).mp hm_B
      linarith
    have hδ_le_v₀ : δ₁ ≤ v₀ := by
      have := (div_le_iff₀ hv₀_pos).mp (le_trans hu_half (by norm_num : (1 : ℝ) / 2 ≤ 1))
      linarith
    have hstep_lb := osCorrelator_zeroSlice_ge_of_lagOneDeficit
      (heven k) hM2 (le_of_lt hβk) (hW_zero k) (hF k ()).gaugeInvariant (hF k ()).continuous
      hv₀_pos hvlb hδ_nn hδ_le_v₀ hdef_k hm1 hmM
    have hexp_pow : Real.exp (-2 * B / v₀) ≤ (1 - δ₁ / v₀) ^ (mseq k) := by
      have h1 : (Real.exp (-2 * (δ₁ / v₀))) ^ (mseq k) ≤ (1 - δ₁ / v₀) ^ (mseq k) :=
        pow_le_pow_left₀ (le_of_lt (Real.exp_pos _))
          (hexp_neg_two_le (div_nonneg hδ_nn (le_of_lt hv₀_pos)) hu_half) (mseq k)
      have h2 : (Real.exp (-2 * (δ₁ / v₀))) ^ (mseq k) = Real.exp (-2 * B / v₀) := by
        rw [← Real.exp_nat_mul]
        congr 1
        dsimp only [δ₁]
        field_simp [ne_of_gt hm_pos, ne_of_gt hv₀_pos]
      rwa [h2] at h1
    exact le_trans (mul_le_mul_of_nonneg_left hexp_pow (le_of_lt hv₀_pos)) hstep_lb
  have hΓ1_lb : c₀ ≤ Γ () () 1 := by
    refine ge_of_tendsto (hlim1 () () 1) ?_
    filter_upwards [hφ_mono.tendsto_atTop.eventually hU_ev] with j hj
    simpa [hcross_eq_os] using hj
  have hne0 : osChannelClass hΓ () ≠ 0 := by
    intro h0
    have hnorm0 : osQuotientNormSq hΓ (osChannelClass hΓ ()) = 0 :=
      (hq_pd (osChannelClass hΓ ())).2.mpr h0
    have hnorm_eq : osQuotientNormSq hΓ (osChannelClass hΓ ()) = Γ () () 0 := by
      unfold osQuotientNormSq
      have h := hTch () () 0
      rw [hT0] at h
      rw [h, Complex.ofReal_re]
    linarith [hv₀_pos, hΓ0_lb]
  exact ⟨φ, Γ, hΓ, hbd, hφ_mono, hmgap_pos, hlim1, hΓ0_lb, hΓ0_ub, hc₀_pos, hΓ1_lb, hne0, hTnorm⟩

end TruthMines.YangMills4DMassGap
