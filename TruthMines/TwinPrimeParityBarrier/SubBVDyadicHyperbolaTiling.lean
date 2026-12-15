module

public import TruthMines.TwinPrimeParityBarrier.ConcreteDyadicHyperbolaTiling
public import TruthMines.TwinPrimeParityBarrier.TypeIBombieriVinogradovDischarge
public import TruthMines.TwinPrimeParityBarrier.SwitchedLinearSieveAndSmoothFourthMoment
public import TruthMines.TwinPrimeParityBarrier.ResidueAveragedShiftCollapse
public import TruthMines.TwinPrimeParityBarrier.RegimeIICrossingCollarCollapse
public import TruthMines.TwinPrimeParityBarrier.DecoupledTriprimeLinearSieve

/-!
# Unified Sub-BV Dyadic Hyperbola Tiling & Crossing-Collar Master Reduction for $H_1 = 2$

This module unifies the entire $H_1 = 2$ Vaughan–Hyperbola parity-barrier architecture at the
certified sub-BV exponent tuple
`(\theta_E, \theta_{U_0}, \theta_{V_0}, \beta) = (10/100, 14/100, 14/100, 27/100)`:

1. **Concrete Sub-BV Fine-Box Tiling (`subBVFineBoxes N`, `subBVLongInnerFineBoxes N`)**:
   - Aligns both Vaughan cutoffs `U_0(N) = V_0(N) = subBVCutoff N = 2^{\lfloor 0.14 \log_2 N \rfloor}`
     with dyadic shell boundaries (`0.10 < 0.14 < 0.27 < 2 \times 0.14 = 0.28`,
     `3 \times (0.14 + 0.14) = 0.84 < 0.90 = 1 - 0.10`), discharging **all** geometric fine-box
     conditions (`eventually_subBVCutoff_UV₀`, `eventually_subBVFineBoxes_tiling`,
     `eventually_subBVFineBoxes_mass`, `eventually_subBVFineBoxes_cover`,
     `eventually_subBVFineBoxes_nonempty`, `eventually_subBVFineBoxes_fine`) unconditionally.
   - Proves the dual-diagonal transfer ratio bound
     `(4 * e) / (V_2 - V_1) \le 1 / (1 + \log N)^{59}` on every `b \in subBVFineBoxes N` and
     `e \le R_scale (10/100) N`, eliminating all asymmetric short-inner-sum boxes (`V_2 < U_2`) so
     the positive-shift 2-point Chowla fourth-moment bound is required **only on long-inner-sum
     boxes `b \in subBVLongInnerFineBoxes N` (`U_2 \le V_2`)**.
2. **Monotonicity & Diverging-Scale Nontrivial Witness for `IsWellFactorable`
   (`isWellFactorable_mono`, `eventually_brunPairSieveWeight_subBV_witness`)**:
   - Proves `IsWellFactorable Q lam \implies IsWellFactorable Q' lam` for `1 \le Q \le Q'`.
   - Constructs a diverging-level (`y(N) = \lfloor N^{(\theta_{\mathrm{switch}} - \varepsilon)/4} \rfloor \to \infty`)
     nontrivial 2-step Brun witness (`brunPairSieveWeight (y N)`) tied directly to
     `D_switch N = \lfloor N^{\theta_{\mathrm{switch}}} \rfloor` that annihilates 1- and 2-prime
     small factors while satisfying `IsWellFactorable ((N : \mathbb{R})^{\theta_{\mathrm{switch}}})`.
3. **Unified Box-Free Master Theorem (`twinPrimeConjecture_of_unified_subBV_crossingCollar`)**:
   - **Eliminates `vaughanTypeIOddSmoothSum` completely from `hfreq`** via level-`X^{1/3}` 1-point
     Bombieri–Vinogradov for `liouvilleSign`;
   - **Collapses widened Regime II (`e > N^{0.10}`)** identically onto short crossing-collar moduli
     `(d, q) \in regimeIICrossingPairs \lfloor N^{0.27} \rfloor (R_scale 0.10 N)` where every
     modulus satisfies `d * q < N^{0.37} < N^{1/2}`;
   - **Decouples switched triprimes** into an unconditionally discharged `O(N / (\log N)^{16})`
     boundary, the `1 / \varphi(d)` linear-sieve main term, and a pure uncoupled rectangular
     Type-II bilinear discrepancy gated by load-bearing `IsWellFactorable` and explicit
     `N^{\theta_{\mathrm{switch}} - \varepsilon} \le D_{\mathrm{switch}}(N) \le N^{\theta_{\mathrm{switch}}}`
     scale linkage.
-/

@[expose] public section

namespace TruthMines.TwinPrimeParityBarrier

open scoped BigOperators

/-! ### Part 1: Concrete Sub-BV Fine-Box Family & Coordinate-Swap Symmetry -/

open Classical in
/-- **Explicit Concrete Sub-BV Fine-Box Family `subBVFineBoxes N`**:
All power-of-2 subdivided dyadic cells `(ℓ_u, i_u) × (ℓ_v, i_v)` above `subBVCutoffExp N`
(`subBVCutoff N = 2^{\lfloor 0.14 \log_2 N \rfloor}`) that fit inside
`typeIIHyperbolaSet (subBVCutoff N) (subBVCutoff N) ⌊N^{27/100}⌋₊ N`. -/
noncomputable def subBVFineBoxes (N : ℕ) : Finset ℕ :=
  let shells := Finset.Icc (subBVCutoffExp N) (Nat.log 2 N)
  let subs := Finset.range (fineSubdivStep N)
  let grid :=
    (shells.sigma fun _ => subs.sigma fun _ => shells.sigma fun _ => subs).image
      (fun x => encodeBoxIdx x.1 x.2.1 x.2.2.1 x.2.2.2)
  grid.filter fun b =>
    ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ < (concreteU₁ N b + 1) * (concreteV₁ N b + 1) ∧
      concreteU₂ N b * concreteV₂ N b ≤ N

open Classical in
/-- **Long-Inner-Sum Sub-BV Fine Boxes (`U₂ ≤ V₂`)**:
After coordinate-swap elimination of `V₂ < U₂`, the positive-shift 2-point Chowla fourth-moment
bound is required exclusively on `subBVLongInnerFineBoxes N`. -/
noncomputable def subBVLongInnerFineBoxes (N : ℕ) : Finset ℕ :=
  (subBVFineBoxes N).filter fun b => concreteU₂ N b ≤ concreteV₂ N b

/-- Coordinate-swap involution `(ℓ_u, i_u, ℓ_v, i_v) ↦ (ℓ_v, i_v, ℓ_u, i_u)` on encoded 2D cells. -/
def swapBoxIdx (b : ℕ) : ℕ :=
  let q := decodeBoxIdx b
  encodeBoxIdx q.2.1 q.2.2 q.1.1 q.1.2

@[simp]
theorem swapBoxIdx_encodeBoxIdx (ℓ_u i_u ℓ_v i_v : ℕ) :
    swapBoxIdx (encodeBoxIdx ℓ_u i_u ℓ_v i_v) = encodeBoxIdx ℓ_v i_v ℓ_u i_u := by
  simp [swapBoxIdx]

@[simp]
theorem concreteU₁_swapBoxIdx (N b : ℕ) :
    concreteU₁ N (swapBoxIdx b) = concreteV₁ N b := by
  simp [concreteU₁, concreteV₁, swapBoxIdx]

@[simp]
theorem concreteU₂_swapBoxIdx (N b : ℕ) :
    concreteU₂ N (swapBoxIdx b) = concreteV₂ N b := by
  simp [concreteU₂, concreteV₂, swapBoxIdx]

@[simp]
theorem concreteV₁_swapBoxIdx (N b : ℕ) :
    concreteV₁ N (swapBoxIdx b) = concreteU₁ N b := by
  simp [concreteV₁, concreteU₁, swapBoxIdx]

@[simp]
theorem concreteV₂_swapBoxIdx (N b : ℕ) :
    concreteV₂ N (swapBoxIdx b) = concreteU₂ N b := by
  simp [concreteV₂, concreteU₂, swapBoxIdx]

open Classical in
theorem mem_subBVFineBoxes_unpack {N b : ℕ} (hb : b ∈ subBVFineBoxes N) :
    ∃ ℓ_u i_u ℓ_v i_v : ℕ,
      b = encodeBoxIdx ℓ_u i_u ℓ_v i_v ∧
      ℓ_u ∈ Finset.Icc (subBVCutoffExp N) (Nat.log 2 N) ∧
      i_u < fineSubdivStep N ∧
      ℓ_v ∈ Finset.Icc (subBVCutoffExp N) (Nat.log 2 N) ∧
      i_v < fineSubdivStep N ∧
      ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ < (concreteU₁ N b + 1) * (concreteV₁ N b + 1) ∧
      concreteU₂ N b * concreteV₂ N b ≤ N := by
  unfold subBVFineBoxes at hb
  rcases Finset.mem_filter.mp hb with ⟨hgrid, hlo, hhi⟩
  rcases Finset.mem_image.mp hgrid with ⟨⟨ℓ_u, i_u, ℓ_v, i_v⟩, hsig, hbeq⟩
  rcases Finset.mem_sigma.mp hsig with ⟨hℓu, hsig2⟩
  rcases Finset.mem_sigma.mp hsig2 with ⟨hiu, hsig3⟩
  rcases Finset.mem_sigma.mp hsig3 with ⟨hℓv, hiv⟩
  refine ⟨ℓ_u, i_u, ℓ_v, i_v, hbeq.symm, hℓu, Finset.mem_range.mp hiu,
    hℓv, Finset.mem_range.mp hiv, hlo, hhi⟩

open Classical in
theorem swapBoxIdx_mem_subBVFineBoxes {N b : ℕ} (hb : b ∈ subBVFineBoxes N) :
    swapBoxIdx b ∈ subBVFineBoxes N := by
  rcases mem_subBVFineBoxes_unpack hb with
    ⟨ℓ_u, i_u, ℓ_v, i_v, hbeq, hℓu, hiu, hℓv, hiv, hlo, hhi⟩
  unfold subBVFineBoxes
  refine Finset.mem_filter.mpr ⟨?_, ?_, ?_⟩
  · rw [hbeq, swapBoxIdx_encodeBoxIdx]
    refine Finset.mem_image.mpr ⟨⟨ℓ_v, i_v, ℓ_u, i_u⟩, ?_, rfl⟩
    exact Finset.mem_sigma.mpr ⟨hℓv, Finset.mem_sigma.mpr ⟨Finset.mem_range.mpr hiv,
      Finset.mem_sigma.mpr ⟨hℓu, Finset.mem_range.mpr hiu⟩⟩⟩
  · rw [concreteU₁_swapBoxIdx, concreteV₁_swapBoxIdx, mul_comm]
    exact hlo
  · rw [concreteU₂_swapBoxIdx, concreteV₂_swapBoxIdx, mul_comm]
    exact hhi

/-! ### Part 2: Power-Law Bounds & Unconditional Geometric Discharge for `subBVFineBoxes N` -/

/-- Exact power-law brackets `(1 / 4) * N^{14/100} ≤ subBVCutoff N ≤ N^{14/100}` for all `1 ≤ N`. -/
theorem subBVCutoff_bounds {N : ℕ} (hN : 1 ≤ N) :
    1 ≤ subBVCutoff N ∧
      (subBVCutoff N : ℝ) ≤ (N : ℝ) ^ (14 / 100 : ℝ) ∧
      (1 / 4 : ℝ) * (N : ℝ) ^ (14 / 100 : ℝ) ≤ (subBVCutoff N : ℝ) := by
  set L := Nat.log 2 N
  set k₀ := (14 * L) / 100
  have h1 : 1 ≤ subBVCutoff N := Nat.one_le_two_pow
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hN_lt_2L1 : N < 2 ^ (L + 1) := Nat.lt_pow_succ_log_self (by norm_num) N
  have hk_gt : 14 * L < 100 * (k₀ + 1) := by
    have hmod := Nat.div_add_mod (14 * L) 100
    have hlt := Nat.mod_lt (14 * L) (by norm_num : 0 < 100)
    change 14 * L < 100 * ((14 * L) / 100 + 1)
    omega
  have hlog2_pos : 0 < Real.log 2 := lt_of_lt_of_le (by norm_num) two_div_three_le_log_two
  have hcut_cast : (subBVCutoff N : ℝ) = (2 : ℝ) ^ k₀ := by
    unfold subBVCutoff subBVCutoffExp
    exact_mod_cast rfl
  refine ⟨h1, subBVCutoff_cast_le_rpow hN, ?_⟩
  have hlog_L1 : Real.log (N : ℝ) ≤ ((L : ℝ) + 1) * Real.log 2 := by
    have h := Real.log_le_log hN_pos
      (by exact_mod_cast hN_lt_2L1.le : (N : ℝ) ≤ ((2 ^ (L + 1) : ℕ) : ℝ))
    have hcast : ((2 ^ (L + 1) : ℕ) : ℝ) = (2 : ℝ) ^ (L + 1) := by exact_mod_cast rfl
    rw [hcast, Real.log_pow] at h
    have hL1 : ((L + 1 : ℕ) : ℝ) = (L : ℝ) + 1 := by push_cast; ring
    rw [hL1] at h
    exact h
  have hk_real2 : (14 / 100 : ℝ) * ((L : ℝ) + 1) ≤ (k₀ : ℝ) + 2 := by
    have : (14 : ℝ) * (L : ℝ) < (100 : ℝ) * ((k₀ : ℝ) + 1) := by exact_mod_cast hk_gt
    linarith
  have h4cut : 4 * (subBVCutoff N : ℝ) = (2 : ℝ) ^ (k₀ + 2) := by
    rw [hcut_cast]; ring
  have hlog_le :
      Real.log ((N : ℝ) ^ (14 / 100 : ℝ)) ≤ Real.log (4 * (subBVCutoff N : ℝ)) := by
    rw [Real.log_rpow hN_pos, h4cut, Real.log_pow]
    have hk2 : ((k₀ + 2 : ℕ) : ℝ) = (k₀ : ℝ) + 2 := by push_cast; ring
    rw [hk2]
    nlinarith
  have hrpow_le : (N : ℝ) ^ (14 / 100 : ℝ) ≤ 4 * (subBVCutoff N : ℝ) := by
    rw [← Real.exp_log (Real.rpow_pos_of_pos hN_pos _),
      ← Real.exp_log (by positivity : 0 < 4 * (subBVCutoff N : ℝ))]
    exact Real.exp_le_exp.mpr hlog_le
  linarith

/-- Unconditional verification of `hUV₀` for `U₀ = V₀ = subBVCutoff` (`2 * 0.14 = 0.28 > 0.27`). -/
theorem eventually_subBVCutoff_UV₀ :
    ∀ᶠ N : ℕ in Filter.atTop,
      1 ≤ subBVCutoff N ∧
      subBVCutoff N ≤ ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ ∧
      1 ≤ subBVCutoff N ∧
      subBVCutoff N ≤ ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ ∧
      ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ < (subBVCutoff N + 1) * (subBVCutoff N + 1) ∧
      (1 / 4 : ℝ) * (N : ℝ) ^ (14 / 100 : ℝ) ≤ (subBVCutoff N : ℝ) := by
  have hrpow : Filter.Tendsto (fun N : ℕ => (N : ℝ) ^ (1 / 100 : ℝ))
      Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 100)).comp tendsto_natCast_atTop_atTop
  filter_upwards [Filter.eventually_ge_atTop 2, hrpow.eventually_gt_atTop 16] with N hN2 hN01
  have hN1 : 1 ≤ N := by omega
  rcases subBVCutoff_bounds hN1 with ⟨hpos, hhi, hlo⟩
  have hN1_r : (1 : ℝ) ≤ (N : ℝ) := Nat.one_le_cast.mpr hN1
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN1
  have hle_D : subBVCutoff N ≤ ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ := by
    refine Nat.le_floor ?_
    exact hhi.trans (Real.rpow_le_rpow_of_exponent_le hN1_r (by norm_num))
  have hgt_D : ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ < (subBVCutoff N + 1) * (subBVCutoff N + 1) := by
    have hfl : (⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ : ℝ) ≤ (N : ℝ) ^ (27 / 100 : ℝ) :=
      Nat.floor_le (Real.rpow_nonneg hN_pos.le _)
    have hsq : (1 / 16 : ℝ) * (N : ℝ) ^ (28 / 100 : ℝ) ≤ (subBVCutoff N : ℝ) ^ 2 := by
      have h1 : ((1 / 4 : ℝ) * (N : ℝ) ^ (14 / 100 : ℝ)) ^ 2 ≤ (subBVCutoff N : ℝ) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hlo 2
      have h2 : ((1 / 4 : ℝ) * (N : ℝ) ^ (14 / 100 : ℝ)) ^ 2 =
          (1 / 16 : ℝ) * (N : ℝ) ^ (28 / 100 : ℝ) := by
        rw [mul_pow, ← Real.rpow_natCast ((N : ℝ) ^ (14 / 100 : ℝ)) 2,
          ← Real.rpow_mul hN_pos.le]
        norm_num
      linarith
    have hsplit : (N : ℝ) ^ (28 / 100 : ℝ) =
        (N : ℝ) ^ (27 / 100 : ℝ) * (N : ℝ) ^ (1 / 100 : ℝ) := by
      rw [← Real.rpow_add hN_pos]; congr 1; norm_num
    have hN27_pos : 0 < (N : ℝ) ^ (27 / 100 : ℝ) := Real.rpow_pos_of_pos hN_pos _
    have hgt_r : (N : ℝ) ^ (27 / 100 : ℝ) <
        (((subBVCutoff N + 1) * (subBVCutoff N + 1) : ℕ) : ℝ) := by
      have hcast : (((subBVCutoff N + 1) * (subBVCutoff N + 1) : ℕ) : ℝ) =
          ((subBVCutoff N : ℝ) + 1) ^ 2 := by push_cast; ring
      rw [hcast]
      have hstrict : (subBVCutoff N : ℝ) ^ 2 < ((subBVCutoff N : ℝ) + 1) ^ 2 := by
        have : (0 : ℝ) ≤ (subBVCutoff N : ℝ) := Nat.cast_nonneg _
        nlinarith
      have h16 : (N : ℝ) ^ (27 / 100 : ℝ) < (1 / 16 : ℝ) * (N : ℝ) ^ (28 / 100 : ℝ) := by
        rw [hsplit]; nlinarith
      linarith
    exact_mod_cast (hfl.trans_lt hgt_r)
  exact ⟨hpos, hle_D, hpos, hle_D, hgt_D, hlo⟩

private theorem linear_130_add_200_le_two_pow :
    ∀ k : ℕ, 130 * (k + 11) + 200 ≤ 2 ^ (k + 11)
  | 0 => by decide
  | k + 1 => by
      have ih := linear_130_add_200_le_two_pow k
      have hge : 2048 ≤ 2 ^ (k + 11) := by
        calc (2048 : ℕ) = 2 ^ 11 := by decide
          _ ≤ 2 ^ (k + 11) := Nat.pow_le_pow_right (by norm_num) (by omega)
      have hpow : 2 ^ (k + 1 + 11) = 2 ^ (k + 11) + 2 ^ (k + 11) := by ring
      omega

/-- Eventual inclusion `fineSubdivExp N ≤ subBVCutoffExp N`. -/
theorem eventually_fineSubdivExp_le_subBVCutoffExp :
    ∀ᶠ N : ℕ in Filter.atTop, fineSubdivExp N ≤ subBVCutoffExp N := by
  have hev_log : ∀ᶠ N : ℕ in Filter.atTop, (2049 : ℝ) ≤ Real.log (N : ℝ) :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 2049
  filter_upwards [Filter.eventually_ge_atTop 2, hev_log] with N hN2 hlogN
  unfold fineSubdivExp fineSubdivUnitExp subBVCutoffExp
  set L := Nat.log 2 N
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hN_lt : N < 2 ^ (L + 1) := Nat.lt_pow_succ_log_self (by norm_num) N
  have hlog_le : Real.log (N : ℝ) ≤ ((L + 1 : ℕ) : ℝ) * Real.log 2 := by
    have h := Real.log_le_log hN_pos
      (by exact_mod_cast hN_lt.le : (N : ℝ) ≤ ((2 ^ (L + 1) : ℕ) : ℝ))
    simpa [Nat.cast_pow, Real.log_pow] using h
  have hL_real : (2048 : ℝ) ≤ (L : ℝ) := by
    have hcast : ((L + 1 : ℕ) : ℝ) = (L : ℝ) + 1 := by push_cast; ring
    rw [hcast] at hlog_le
    nlinarith [hlogN, hlog_le, log_two_le_three_div_four]
  have hL : 2048 ≤ L := by exact_mod_cast hL_real
  set e := Nat.log 2 (L + 2)
  have h2e : 2 ^ e ≤ L + 2 := Nat.pow_log_le_self 2 (by omega)
  by_cases he : e < 11
  · omega
  · have hexp := linear_130_add_200_le_two_pow (e - 11)
    have hsub : e - 11 + 11 = e := by omega
    rw [hsub] at hexp
    omega

/-- **Strong Sub-BV Width & Dual-Diagonal Ratio Dominance**:
Since `subBVCutoff N ≍ N^{14/100}` exceeds `R_scale (10/100) N ≤ N^{10/100}` by a full power
`N^{4/100}`, the minimum subdivided cell width `2 ^ (subBVCutoffExp N - fineSubdivExp N)` eventually
exceeds `4 * R_scale (10/100) N * (1 + Real.log N)^59`. -/
theorem eventually_four_mul_R_scale_10_mul_log59_le_min_subBV_width :
    ∀ᶠ N : ℕ in Filter.atTop,
      4 * ((R_scale (10 / 100) N : ℕ) : ℝ) * (1 + Real.log (N : ℝ)) ^ 59 ≤
        ((2 ^ (subBVCutoffExp N - fineSubdivExp N) : ℕ) : ℝ) := by
  let η : ℝ := (4 / 100 : ℝ) / 78
  have hη_pos : 0 < η := by dsimp [η]; norm_num
  let K_η : ℝ := 16 * (2 : ℝ) ^ 18 * (2 / η) ^ 77
  have hrpow : Filter.Tendsto (fun N : ℕ => (N : ℝ) ^ η) Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop hη_pos).comp tendsto_natCast_atTop_atTop
  have hev_log1 : ∀ᶠ N : ℕ in Filter.atTop, (1 : ℝ) ≤ Real.log (N : ℝ) :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 1
  filter_upwards [Filter.eventually_ge_atTop 3, hev_log1,
    eventually_fineSubdivExp_le_subBVCutoffExp,
    hrpow.eventually_gt_atTop K_η]
    with N hN3 hlog1 hrk hNη
  have hN1 : 1 ≤ N := by omega
  have hN2 : 2 ≤ N := by omega
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN1
  rcases subBVCutoff_bounds hN1 with ⟨_, _, hcut_lo⟩
  rcases fineSubdivStep_bounds hN2 with ⟨hstep_hi, _⟩
  have hpow_mul :
      ((2 ^ (subBVCutoffExp N - fineSubdivExp N) : ℕ) : ℝ) * (fineSubdivStep N : ℝ) =
        (subBVCutoff N : ℝ) := by
    unfold fineSubdivStep subBVCutoff
    have hnat :
        2 ^ (subBVCutoffExp N - fineSubdivExp N) * 2 ^ fineSubdivExp N =
          2 ^ subBVCutoffExp N := by
      rw [← Nat.pow_add]; congr 1; omega
    exact_mod_cast hnat
  set L : ℝ := 1 + Real.log (N : ℝ)
  have hL_nn : 0 ≤ L := by dsimp [L]; linarith only [hlog1]
  have h1log_le : L ≤ (2 / η) * (N : ℝ) ^ η := by
    have hexp := Real.add_one_le_exp (η * Real.log (N : ℝ))
    have hr : Real.exp (η * Real.log (N : ℝ)) = (N : ℝ) ^ η := by
      rw [Real.rpow_def_of_pos hN_pos, mul_comm]
    rw [hr] at hexp
    have hlog_le : Real.log (N : ℝ) ≤ (1 / η) * (N : ℝ) ^ η := by
      rw [one_div, inv_mul_eq_div, le_div_iff₀ hη_pos]; linarith only [hexp]
    have hrew : (2 / η) * (N : ℝ) ^ η = (1 / η) * (N : ℝ) ^ η + (1 / η) * (N : ℝ) ^ η := by ring
    have h1_le : (1 : ℝ) ≤ (1 / η) * (N : ℝ) ^ η := by
      linarith only [hlog1, hlog_le]
    dsimp [L]
    linarith only [hlog_le, h1_le, hrew]
  have hL77 : L ^ 77 ≤ (2 / η) ^ 77 * (N : ℝ) ^ ((77 : ℝ) * η) := by
    calc
      L ^ 77 ≤ ((2 / η) * (N : ℝ) ^ η) ^ 77 := pow_le_pow_left₀ hL_nn h1log_le 77
      _ = (2 / η) ^ 77 * ((N : ℝ) ^ η) ^ 77 := mul_pow _ _ _
      _ = (2 / η) ^ 77 * (N : ℝ) ^ ((77 : ℝ) * η) := by
            rw [← Real.rpow_natCast ((N : ℝ) ^ η) 77, ← Real.rpow_mul hN_pos.le]
            congr 2; norm_num
  have hE_rpow : ((R_scale (10 / 100) N : ℕ) : ℝ) ≤ (N : ℝ) ^ (10 / 100 : ℝ) :=
    R_scale_cast_le_rpow (by norm_num) hN1
  have hsplit :
      (N : ℝ) ^ (14 / 100 : ℝ) =
        (N : ℝ) ^ (10 / 100 : ℝ) * (N : ℝ) ^ ((77 : ℝ) * η) * (N : ℝ) ^ η := by
    rw [← Real.rpow_add hN_pos, ← Real.rpow_add hN_pos]
    congr 1; dsimp [η]; norm_num
  have hK_quarter : 4 * (2 : ℝ) ^ 18 * (2 / η) ^ 77 ≤ (1 / 4 : ℝ) * (N : ℝ) ^ η := by
    calc
      4 * (2 : ℝ) ^ 18 * (2 / η) ^ 77 = (1 / 4 : ℝ) * K_η := by dsimp [K_η]; ring
      _ ≤ (1 / 4 : ℝ) * (N : ℝ) ^ η := mul_le_mul_of_nonneg_left hNη.le (by norm_num)
  have hprod_le :
      (4 * ((R_scale (10 / 100) N : ℕ) : ℝ) * L ^ 59) * (fineSubdivStep N : ℝ) ≤
        (subBVCutoff N : ℝ) := by
    have hL59_18 : L ^ 59 * L ^ 18 = L ^ 77 := by rw [← pow_add]
    have h1 :
        (4 * ((R_scale (10 / 100) N : ℕ) : ℝ) * L ^ 59) * (fineSubdivStep N : ℝ) ≤
          (4 * (N : ℝ) ^ (10 / 100 : ℝ) * L ^ 59) * ((2 : ℝ) ^ 18 * L ^ 18) := by
      refine mul_le_mul ?_ hstep_hi (Nat.cast_nonneg _) (by positivity)
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hE_rpow (by norm_num)) (pow_nonneg hL_nn 59)
    calc
      (4 * ((R_scale (10 / 100) N : ℕ) : ℝ) * L ^ 59) * (fineSubdivStep N : ℝ)
          ≤ (4 * (N : ℝ) ^ (10 / 100 : ℝ) * L ^ 59) * ((2 : ℝ) ^ 18 * L ^ 18) := h1
      _ = (4 * (2 : ℝ) ^ 18 * (N : ℝ) ^ (10 / 100 : ℝ)) * (L ^ 59 * L ^ 18) := by ring
      _ = (4 * (2 : ℝ) ^ 18 * (N : ℝ) ^ (10 / 100 : ℝ)) * L ^ 77 := by rw [hL59_18]
      _ ≤ (4 * (2 : ℝ) ^ 18 * (N : ℝ) ^ (10 / 100 : ℝ)) *
            ((2 / η) ^ 77 * (N : ℝ) ^ ((77 : ℝ) * η)) :=
            mul_le_mul_of_nonneg_left hL77 (by positivity)
      _ = ((N : ℝ) ^ (10 / 100 : ℝ) * (N : ℝ) ^ ((77 : ℝ) * η)) *
            (4 * (2 : ℝ) ^ 18 * (2 / η) ^ 77) := by ring
      _ ≤ ((N : ℝ) ^ (10 / 100 : ℝ) * (N : ℝ) ^ ((77 : ℝ) * η)) *
            ((1 / 4 : ℝ) * (N : ℝ) ^ η) :=
            mul_le_mul_of_nonneg_left hK_quarter (by positivity)
      _ = (1 / 4 : ℝ) * (N : ℝ) ^ (14 / 100 : ℝ) := by rw [hsplit]; ring
      _ ≤ (subBVCutoff N : ℝ) := hcut_lo
  rw [← hpow_mul] at hprod_le
  have hstep_pos : (0 : ℝ) < (fineSubdivStep N : ℝ) := by
    unfold fineSubdivStep; positivity
  exact le_of_mul_le_mul_right hprod_le hstep_pos

/-- Corollary: `R_scale (10 / 100) N ≤ 2 ^ (subBVCutoffExp N - fineSubdivExp N)` eventually. -/
theorem eventually_R_scale_10_le_min_subBV_width :
    ∀ᶠ N : ℕ in Filter.atTop,
      R_scale (10 / 100) N ≤ 2 ^ (subBVCutoffExp N - fineSubdivExp N) := by
  filter_upwards [Filter.eventually_ge_atTop 2,
    eventually_four_mul_R_scale_10_mul_log59_le_min_subBV_width] with N hN2 h4
  have hlog_nn : (0 : ℝ) ≤ Real.log (N : ℝ) :=
    Real.log_nonneg (Nat.one_le_cast.mpr (by omega : 1 ≤ N))
  have h1_le : (1 : ℝ) ≤ (1 + Real.log (N : ℝ)) ^ 59 :=
    one_le_pow₀ (by linarith only [hlog_nn])
  have hE_nn : (0 : ℝ) ≤ ((R_scale (10 / 100) N : ℕ) : ℝ) := Nat.cast_nonneg _
  have hle_r : ((R_scale (10 / 100) N : ℕ) : ℝ) ≤
      ((2 ^ (subBVCutoffExp N - fineSubdivExp N) : ℕ) : ℝ) := by
    calc
      ((R_scale (10 / 100) N : ℕ) : ℝ)
          ≤ 4 * ((R_scale (10 / 100) N : ℕ) : ℝ) * 1 := by linarith only [hE_nn]
      _ ≤ 4 * ((R_scale (10 / 100) N : ℕ) : ℝ) * (1 + Real.log (N : ℝ)) ^ 59 :=
            mul_le_mul_of_nonneg_left h1_le (by positivity)
      _ ≤ ((2 ^ (subBVCutoffExp N - fineSubdivExp N) : ℕ) : ℝ) := h4
  exact_mod_cast hle_r

open Classical in
/-- Unconditional verification of `hbox_tiling` for `subBVFineBoxes N`. -/
theorem eventually_subBVFineBoxes_tiling :
    ∀ᶠ N : ℕ in Filter.atTop,
      (∀ b ∈ subBVFineBoxes N,
        typeIIBox (concreteU₁ N) (concreteU₂ N) (concreteV₁ N) (concreteV₂ N) b ⊆
          typeIIHyperbolaSet (subBVCutoff N) (subBVCutoff N)
            ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ N) ∧
      Set.PairwiseDisjoint (subBVFineBoxes N : Set ℕ)
        (typeIIBox (concreteU₁ N) (concreteU₂ N) (concreteV₁ N) (concreteV₂ N)) := by
  filter_upwards [eventually_fineSubdivExp_le_subBVCutoffExp] with N hrk
  constructor
  · intro b hb uv huv
    rcases mem_subBVFineBoxes_unpack hb with
      ⟨ℓ_u, i_u, ℓ_v, i_v, hbeq, hℓu, _, hℓv, _, hD_lt, hUV_le⟩
    unfold typeIIBox at huv
    rcases Finset.mem_product.mp huv with ⟨hu_mem, hv_mem⟩
    rcases Finset.mem_Ioc.mp hu_mem with ⟨hu_gt, hu_le⟩
    rcases Finset.mem_Ioc.mp hv_mem with ⟨hv_gt, hv_le⟩
    have hU₁_ge : subBVCutoff N ≤ concreteU₁ N b := by
      rw [hbeq]; unfold concreteU₁ dyadSubLo subBVCutoff
      simp only [decodeBoxIdx_encodeBoxIdx]
      have : 2 ^ subBVCutoffExp N ≤ 2 ^ ℓ_u :=
        Nat.pow_le_pow_right (by norm_num) (Finset.mem_Icc.mp hℓu).1
      omega
    have hV₁_ge : subBVCutoff N ≤ concreteV₁ N b := by
      rw [hbeq]; unfold concreteV₁ dyadSubLo subBVCutoff
      simp only [decodeBoxIdx_encodeBoxIdx]
      have : 2 ^ subBVCutoffExp N ≤ 2 ^ ℓ_v :=
        Nat.pow_le_pow_right (by norm_num) (Finset.mem_Icc.mp hℓv).1
      omega
    have hU₂_pos : 1 ≤ concreteU₂ N b := lt_of_le_of_lt (Nat.zero_le _) (hu_gt.trans_le hu_le)
    have hV₂_pos : 1 ≤ concreteV₂ N b := lt_of_le_of_lt (Nat.zero_le _) (hv_gt.trans_le hv_le)
    have hU₂_leN : concreteU₂ N b ≤ N := (Nat.le_mul_of_pos_right _ hV₂_pos).trans hUV_le
    have hV₂_leN : concreteV₂ N b ≤ N := (Nat.le_mul_of_pos_left _ hU₂_pos).trans hUV_le
    unfold typeIIHyperbolaSet
    refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨?_, ?_⟩, ?_, ?_⟩
    · exact Finset.mem_Ioc.mpr ⟨lt_of_le_of_lt hU₁_ge hu_gt, hu_le.trans hU₂_leN⟩
    · exact Finset.mem_Ioc.mpr ⟨lt_of_le_of_lt hV₁_ge hv_gt, hv_le.trans hV₂_leN⟩
    · have : (concreteU₁ N b + 1) * (concreteV₁ N b + 1) ≤ uv.1 * uv.2 :=
        Nat.mul_le_mul hu_gt hv_gt
      omega
    · exact (Nat.mul_le_mul hu_le hv_le).trans hUV_le
  · intro b₁ hb₁ b₂ hb₂ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro uv huv₁ huv₂
    rcases mem_subBVFineBoxes_unpack hb₁ with
      ⟨ℓ_u₁, i_u₁, ℓ_v₁, i_v₁, hbeq₁, hℓu₁, hiu₁, hℓv₁, hiv₁, _, _⟩
    rcases mem_subBVFineBoxes_unpack hb₂ with
      ⟨ℓ_u₂, i_u₂, ℓ_v₂, i_v₂, hbeq₂, hℓu₂, hiu₂, hℓv₂, hiv₂, _, _⟩
    unfold typeIIBox at huv₁ huv₂
    rcases Finset.mem_product.mp huv₁ with ⟨hu₁, hv₁⟩
    rcases Finset.mem_product.mp huv₂ with ⟨hu₂, hv₂⟩
    rw [hbeq₁] at hu₁ hv₁
    rw [hbeq₂] at hu₂ hv₂
    unfold concreteU₁ concreteU₂ at hu₁ hu₂
    unfold concreteV₁ concreteV₂ at hv₁ hv₂
    rw [decodeBoxIdx_encodeBoxIdx] at hu₁ hv₁ hu₂ hv₂
    have hru₁ : fineSubdivExp N ≤ ℓ_u₁ := hrk.trans (Finset.mem_Icc.mp hℓu₁).1
    have hru₂ : fineSubdivExp N ≤ ℓ_u₂ := hrk.trans (Finset.mem_Icc.mp hℓu₂).1
    have hrv₁ : fineSubdivExp N ≤ ℓ_v₁ := hrk.trans (Finset.mem_Icc.mp hℓv₁).1
    have hrv₂ : fineSubdivExp N ≤ ℓ_v₂ := hrk.trans (Finset.mem_Icc.mp hℓv₂).1
    unfold fineSubdivStep at hiu₁ hiu₂ hiv₁ hiv₂
    have h1 := eq_log_and_div_of_mem_dyadSub hru₁ hiu₁ hu₁
    have h2 := eq_log_and_div_of_mem_dyadSub hru₂ hiu₂ hu₂
    have h3 := eq_log_and_div_of_mem_dyadSub hrv₁ hiv₁ hv₁
    have h4 := eq_log_and_div_of_mem_dyadSub hrv₂ hiv₂ hv₂
    have hlu : ℓ_u₁ = ℓ_u₂ := h1.1.trans h2.1.symm
    subst hlu
    have hiu : i_u₁ = i_u₂ := h1.2.trans h2.2.symm
    subst hiu
    have hlv : ℓ_v₁ = ℓ_v₂ := h3.1.trans h4.1.symm
    subst hlv
    have hiv : i_v₁ = i_v₂ := h3.2.trans h4.2.symm
    subst hiv
    exact hne (hbeq₁.trans hbeq₂.symm)

open Classical in
/-- Unconditional verification of `hbox_mass` (`A = 1, C_box = 1`) for `subBVFineBoxes N`. -/
theorem eventually_subBVFineBoxes_mass :
    ∀ᶠ N : ℕ in Filter.atTop,
      (∑ b ∈ subBVFineBoxes N,
        ((concreteU₂ N b - concreteU₁ N b : ℕ) : ℝ) *
          ((concreteV₂ N b - concreteV₁ N b : ℕ) : ℝ)) ≤
        (1 : ℝ) * (N : ℝ) * (1 + Real.log (N : ℝ)) ^ 1 := by
  filter_upwards [Filter.eventually_ge_atTop 2, eventually_subBVFineBoxes_tiling]
    with N hN2 ⟨hsub, hdisj⟩
  have hN1 : 1 ≤ N := by omega
  have hcard_box : ∀ b ∈ subBVFineBoxes N,
      ((concreteU₂ N b - concreteU₁ N b : ℕ) : ℝ) *
        ((concreteV₂ N b - concreteV₁ N b : ℕ) : ℝ) =
        ((typeIIBox (concreteU₁ N) (concreteU₂ N) (concreteV₁ N) (concreteV₂ N) b).card : ℝ) := by
    intro b _
    unfold typeIIBox
    rw [Finset.card_product, Nat.card_Ioc, Nat.card_Ioc]
    push_cast; ring
  rw [Finset.sum_congr rfl hcard_box, ← Nat.cast_sum, ← Finset.card_biUnion hdisj]
  have hbi_sub :
      (subBVFineBoxes N).biUnion
        (typeIIBox (concreteU₁ N) (concreteU₂ N) (concreteV₁ N) (concreteV₂ N)) ⊆
        (((Finset.Icc 1 N).sigma (fun u => Finset.Icc 1 (N / u))).image
          (fun x => (x.1, x.2))) := by
    intro uv huv
    have hmem := (Finset.biUnion_subset.mpr hsub) huv
    unfold typeIIHyperbolaSet at hmem
    rcases Finset.mem_filter.mp hmem with ⟨hprod, _, hmul_le⟩
    rcases Finset.mem_product.mp hprod with ⟨hu, hv⟩
    rcases Finset.mem_Ioc.mp hu with ⟨hu_gt, hu_le⟩
    rcases Finset.mem_Ioc.mp hv with ⟨hv_gt, _⟩
    have hu1 : 1 ≤ uv.1 := by omega
    have hv1 : 1 ≤ uv.2 := by omega
    have hv_div : uv.2 ≤ N / uv.1 :=
      (Nat.le_div_iff_mul_le (by omega : 0 < uv.1)).mpr (by rw [mul_comm]; exact hmul_le)
    refine Finset.mem_image.mpr ⟨⟨uv.1, uv.2⟩, ?_, rfl⟩
    exact Finset.mem_sigma.mpr ⟨Finset.mem_Icc.mpr ⟨hu1, hu_le⟩, Finset.mem_Icc.mpr ⟨hv1, hv_div⟩⟩
  have hcard_le_nat :
      ((subBVFineBoxes N).biUnion
        (typeIIBox (concreteU₁ N) (concreteU₂ N) (concreteV₁ N) (concreteV₂ N))).card ≤
        ∑ u ∈ Finset.Icc 1 N, (N / u) := by
    calc
      ((subBVFineBoxes N).biUnion
        (typeIIBox (concreteU₁ N) (concreteU₂ N) (concreteV₁ N) (concreteV₂ N))).card
          ≤ (((Finset.Icc 1 N).sigma (fun u => Finset.Icc 1 (N / u))).image
              (fun x => (x.1, x.2))).card := Finset.card_le_card hbi_sub
      _ ≤ ((Finset.Icc 1 N).sigma (fun u => Finset.Icc 1 (N / u))).card := Finset.card_image_le
      _ = ∑ u ∈ Finset.Icc 1 N, (N / u) := by
            rw [Finset.card_sigma]
            refine Finset.sum_congr rfl fun u _ => ?_
            simp
  have hcast_le :
      (((subBVFineBoxes N).biUnion
        (typeIIBox (concreteU₁ N) (concreteU₂ N) (concreteV₁ N) (concreteV₂ N))).card : ℝ) ≤
        ∑ u ∈ Finset.Icc 1 N, ((N / u : ℕ) : ℝ) := by
    exact_mod_cast hcard_le_nat
  calc
    (((subBVFineBoxes N).biUnion
      (typeIIBox (concreteU₁ N) (concreteU₂ N) (concreteV₁ N) (concreteV₂ N))).card : ℝ)
        ≤ ∑ u ∈ Finset.Icc 1 N, (N : ℝ) * (1 / (u : ℝ)) := by
          refine hcast_le.trans (Finset.sum_le_sum fun u hu => ?_)
          have hu_pos : (0 : ℝ) < (u : ℝ) := Nat.cast_pos.mpr (Finset.mem_Icc.mp hu).1
          rw [mul_one_div, le_div_iff₀ hu_pos]
          exact_mod_cast Nat.div_mul_le_self N u
    _ = (N : ℝ) * ∑ u ∈ Finset.Icc 1 N, (1 / (u : ℝ)) := (Finset.mul_sum _ _ _).symm
    _ ≤ (N : ℝ) * (1 + Real.log (N : ℝ)) :=
          mul_le_mul_of_nonneg_left (harmonicSum_Icc_le_one_add_log hN1) (Nat.cast_nonneg _)
    _ = (1 : ℝ) * (N : ℝ) * (1 + Real.log (N : ℝ)) ^ 1 := by ring

open Classical in
/-- Unconditional verification of `hbox_cover` (`C_unc = 4 * 3^18`) for `subBVFineBoxes N`. -/
theorem eventually_subBVFineBoxes_cover :
    ∀ᶠ N : ℕ in Filter.atTop,
      (∀ uv ∈ typeIIUncoveredSet (subBVCutoff N) (subBVCutoff N)
          ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ N (subBVFineBoxes N)
          (concreteU₁ N) (concreteU₂ N) (concreteV₁ N) (concreteV₂ N),
        uv.1 ∈ Finset.Ioc (subBVCutoff N) (N / subBVCutoff N) ∧
          uv.2 ∈ Finset.Ioc (concreteW₁ N uv.1) (concreteW₂ N uv.1)) ∧
      (∀ u ∈ Finset.Ioc (subBVCutoff N) (N / subBVCutoff N),
        ((concreteW₂ N u - concreteW₁ N u : ℕ) : ℝ) ≤
          ((4 * (3 : ℝ) ^ 18) / (1 + Real.log (N : ℝ)) ^ 6) * ((N : ℝ) / (u : ℝ))) := by
  filter_upwards [Filter.eventually_ge_atTop 3,
    eventually_fineSubdivExp_le_subBVCutoffExp,
    eventually_subBVCutoff_UV₀] with N hN3 hrk ⟨hcut_pos, _, _, _, hD_lt, _⟩
  have hN2 : 2 ≤ N := by omega
  constructor
  · intro uv huv
    unfold typeIIUncoveredSet at huv
    rcases Finset.mem_sdiff.mp huv with ⟨hmem, hnot_bi⟩
    unfold typeIIHyperbolaSet at hmem
    rcases Finset.mem_filter.mp hmem with ⟨hprod, _, hmul_le⟩
    rcases Finset.mem_product.mp hprod with ⟨hu_mem, hv_mem⟩
    rcases Finset.mem_Ioc.mp hu_mem with ⟨hu_gt, hu_leN⟩
    rcases Finset.mem_Ioc.mp hv_mem with ⟨hv_gt, hv_leN⟩
    have hu_div : uv.1 ≤ N / subBVCutoff N := by
      rw [Nat.le_div_iff_mul_le hcut_pos]
      have : uv.1 * subBVCutoff N ≤ uv.1 * uv.2 := Nat.mul_le_mul_left _ (by omega)
      exact this.trans hmul_le
    have hv_div : uv.2 ≤ concreteW₂ N uv.1 := by
      unfold concreteW₂
      rw [Nat.le_div_iff_mul_le (by omega : 0 < uv.1)]
      rw [mul_comm]; exact hmul_le
    have hcell_u := mem_dyadSub_of_gt_two_pow hrk hu_gt hu_leN
    have hcell_v := mem_dyadSub_of_gt_two_pow hrk hv_gt hv_leN
    set ℓ_u := Nat.log 2 (uv.1 - 1)
    set i_u := ((uv.1 - 1) - 2 ^ ℓ_u) / 2 ^ (ℓ_u - fineSubdivExp N)
    set ℓ_v := Nat.log 2 (uv.2 - 1)
    set i_v := ((uv.2 - 1) - 2 ^ ℓ_v) / 2 ^ (ℓ_v - fineSubdivExp N)
    rcases hcell_u with ⟨hℓu_mem, hiu_lt, hU₁_ge, hu_in⟩
    rcases hcell_v with ⟨hℓv_mem, hiv_lt, hV₁_ge, hv_in⟩
    let b := encodeBoxIdx ℓ_u i_u ℓ_v i_v
    have hb_not : b ∉ subBVFineBoxes N := by
      intro hb_in
      apply hnot_bi
      refine Finset.mem_biUnion.mpr ⟨b, hb_in, ?_⟩
      unfold typeIIBox concreteU₁ concreteU₂ concreteV₁ concreteV₂
      dsimp only [b]; rw [decodeBoxIdx_encodeBoxIdx]
      exact Finset.mem_product.mpr ⟨hu_in, hv_in⟩
    have hN_lt_U₂V₂ : N < concreteU₂ N b * concreteV₂ N b := by
      by_contra hnot_lt
      have hle_UV : concreteU₂ N b * concreteV₂ N b ≤ N := not_lt.mp hnot_lt
      apply hb_not
      unfold subBVFineBoxes
      refine Finset.mem_filter.mpr ⟨?_, ?_, hle_UV⟩
      · refine Finset.mem_image.mpr ⟨⟨ℓ_u, i_u, ℓ_v, i_v⟩, ?_, rfl⟩
        unfold fineSubdivStep
        exact Finset.mem_sigma.mpr ⟨hℓu_mem, Finset.mem_sigma.mpr ⟨Finset.mem_range.mpr hiu_lt,
          Finset.mem_sigma.mpr ⟨hℓv_mem, Finset.mem_range.mpr hiv_lt⟩⟩⟩
      · unfold concreteU₁ concreteV₁; dsimp only [b]; rw [decodeBoxIdx_encodeBoxIdx]
        unfold subBVCutoff at hD_lt
        have : (2 ^ subBVCutoffExp N + 1) * (2 ^ subBVCutoffExp N + 1) ≤
            (dyadSubLo (fineSubdivExp N) ℓ_u i_u + 1) *
              (dyadSubLo (fineSubdivExp N) ℓ_v i_v + 1) :=
          Nat.mul_le_mul (Nat.succ_le_succ hU₁_ge) (Nat.succ_le_succ hV₁_ge)
        exact lt_of_lt_of_le hD_lt this
    have hru : fineSubdivExp N ≤ ℓ_u := hrk.trans (Finset.mem_Icc.mp hℓu_mem).1
    have hrv : fineSubdivExp N ≤ ℓ_v := hrk.trans (Finset.mem_Icc.mp hℓv_mem).1
    have hU₂M : concreteU₂ N b * fineSubdivStep N < uv.1 * (fineSubdivStep N + 1) := by
      unfold concreteU₂ fineSubdivStep; dsimp only [b]; rw [decodeBoxIdx_encodeBoxIdx]
      have h1 := dyadSubHi_mul_two_pow_le (i := i_u) hru
      have h2 : dyadSubLo (fineSubdivExp N) ℓ_u i_u < uv.1 := (Finset.mem_Ioc.mp hu_in).1
      exact lt_of_le_of_lt h1 (Nat.mul_lt_mul_of_pos_right h2 (by positivity))
    have hV₂M : concreteV₂ N b * fineSubdivStep N < uv.2 * (fineSubdivStep N + 1) := by
      unfold concreteV₂ fineSubdivStep; dsimp only [b]; rw [decodeBoxIdx_encodeBoxIdx]
      have h1 := dyadSubHi_mul_two_pow_le (i := i_v) hrv
      have h2 : dyadSubLo (fineSubdivExp N) ℓ_v i_v < uv.2 := (Finset.mem_Ioc.mp hv_in).1
      exact lt_of_le_of_lt h1 (Nat.mul_lt_mul_of_pos_right h2 (by positivity))
    have hW₁_lt : concreteW₁ N uv.1 < uv.2 := by
      unfold concreteW₁
      have hden_pos : 0 < (fineSubdivStep N + 1) ^ 2 * uv.1 := by
        have : 0 < uv.1 := by omega
        positivity
      rw [Nat.div_lt_iff_lt_mul hden_pos]
      have hM_pos : 0 < fineSubdivStep N ^ 2 := by unfold fineSubdivStep; positivity
      have h1 : N * fineSubdivStep N ^ 2 <
          (concreteU₂ N b * fineSubdivStep N) * (concreteV₂ N b * fineSubdivStep N) := by
        calc
          N * fineSubdivStep N ^ 2 <
              (concreteU₂ N b * concreteV₂ N b) * fineSubdivStep N ^ 2 :=
            Nat.mul_lt_mul_of_pos_right hN_lt_U₂V₂ hM_pos
          _ = (concreteU₂ N b * fineSubdivStep N) * (concreteV₂ N b * fineSubdivStep N) := by ring
      have h2 : (concreteU₂ N b * fineSubdivStep N) * (concreteV₂ N b * fineSubdivStep N) <
          (uv.1 * (fineSubdivStep N + 1)) * (uv.2 * (fineSubdivStep N + 1)) :=
        Nat.mul_lt_mul'' hU₂M hV₂M
      calc
        N * fineSubdivStep N ^ 2 <
            (uv.1 * (fineSubdivStep N + 1)) * (uv.2 * (fineSubdivStep N + 1)) := h1.trans h2
        _ = uv.2 * ((fineSubdivStep N + 1) ^ 2 * uv.1) := by ring
    exact ⟨Finset.mem_Ioc.mpr ⟨hu_gt, hu_div⟩, Finset.mem_Ioc.mpr ⟨hW₁_lt, hv_div⟩⟩
  · intro u hu_mem
    rcases Finset.mem_Ioc.mp hu_mem with ⟨hu_gt, hu_div⟩
    have hu_pos : (0 : ℝ) < (u : ℝ) :=
      Nat.cast_pos.mpr (lt_of_le_of_lt (Nat.zero_le _) hu_gt)
    set M := fineSubdivStep N
    have hM_pos_nat : 1 ≤ M := Nat.one_le_two_pow
    have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM_pos_nat
    have hM_le_cut : M ≤ subBVCutoff N := Nat.pow_le_pow_right (by norm_num) hrk
    have hM_le_Nu : (M : ℝ) ≤ (N : ℝ) / (u : ℝ) := by
      rw [le_div_iff₀ hu_pos]
      have h1 : M * u ≤ subBVCutoff N * u := Nat.mul_le_mul_right u hM_le_cut
      have h2 : subBVCutoff N * u ≤ N := by
        rw [mul_comm]; exact (Nat.le_div_iff_mul_le hcut_pos).mp hu_div
      exact_mod_cast (h1.trans h2)
    have h1_le_NuM : (1 : ℝ) ≤ (1 / (M : ℝ)) * ((N : ℝ) / (u : ℝ)) := by
      rw [one_div, inv_mul_eq_div, one_le_div hM_pos]; exact hM_le_Nu
    have hW₂_le : (concreteW₂ N u : ℝ) ≤ (N : ℝ) / (u : ℝ) := by
      unfold concreteW₂; rw [le_div_iff₀ hu_pos]; exact_mod_cast Nat.div_mul_le_self N u
    have hW₁_ge :
        ((N : ℝ) * (M : ℝ) ^ 2) / (((M : ℝ) + 1) ^ 2 * (u : ℝ)) - 1 ≤
          (concreteW₁ N u : ℝ) := by
      unfold concreteW₁
      set num := N * M ^ 2
      set den := (M + 1) ^ 2 * u
      have hden_pos_nat : 0 < den := by
        dsimp [den]; have : 0 < u := lt_of_le_of_lt (Nat.zero_le _) hu_gt; positivity
      have hden_pos : (0 : ℝ) < (den : ℝ) := Nat.cast_pos.mpr hden_pos_nat
      have hlt_nat : num < (num / den + 1) * den := by
        have hmod := Nat.div_add_mod num den
        have hrem := Nat.mod_lt num hden_pos_nat
        have hrew : (num / den + 1) * den = den * (num / den) + den := by ring
        omega
      have hlt_r : (num : ℝ) ≤ (((num / den : ℕ) : ℝ) + 1) * (den : ℝ) := by
        have : (num : ℝ) < (((num / den + 1) * den : ℕ) : ℝ) := by exact_mod_cast hlt_nat
        push_cast at this; linarith only [this]
      have hdiv_r : (num : ℝ) / (den : ℝ) ≤ ((num / den : ℕ) : ℝ) + 1 :=
        (div_le_iff₀ hden_pos).mpr hlt_r
      have hnum_eq : (num : ℝ) = (N : ℝ) * (M : ℝ) ^ 2 := by dsimp [num]; push_cast; ring
      have hden_eq : (den : ℝ) = ((M : ℝ) + 1) ^ 2 * (u : ℝ) := by dsimp [den]; push_cast; ring
      rw [← hnum_eq, ← hden_eq]; linarith only [hdiv_r]
    have hsub_le :
        ((concreteW₂ N u - concreteW₁ N u : ℕ) : ℝ) ≤
          (4 / (M : ℝ)) * ((N : ℝ) / (u : ℝ)) := by
      by_cases hle : concreteW₁ N u ≤ concreteW₂ N u
      · rw [Nat.cast_sub hle]
        have hrat :
            (N : ℝ) / (u : ℝ) - ((N : ℝ) * (M : ℝ) ^ 2) / (((M : ℝ) + 1) ^ 2 * (u : ℝ)) ≤
              (3 / (M : ℝ)) * ((N : ℝ) / (u : ℝ)) := by
          have h1 :
              (N : ℝ) / (u : ℝ) - ((N : ℝ) * (M : ℝ) ^ 2) / (((M : ℝ) + 1) ^ 2 * (u : ℝ)) =
                ((2 * (M : ℝ) + 1) / ((M : ℝ) + 1) ^ 2) * ((N : ℝ) / (u : ℝ)) := by
            have hMp : (M : ℝ) + 1 ≠ 0 := by positivity
            have hup : (u : ℝ) ≠ 0 := ne_of_gt hu_pos
            field_simp [hMp, hup]; ring
          rw [h1]
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          rw [div_le_div_iff₀ (by positivity) hM_pos]
          have : (1 : ℝ) ≤ (M : ℝ) := Nat.one_le_cast.mpr hM_pos_nat
          nlinarith
        have hdiff_le :
            (concreteW₂ N u : ℝ) - (concreteW₁ N u : ℝ) ≤
              ((N : ℝ) / (u : ℝ) -
                ((N : ℝ) * (M : ℝ) ^ 2) / (((M : ℝ) + 1) ^ 2 * (u : ℝ))) + 1 := by
          linarith only [hW₂_le, hW₁_ge]
        have h4 :
            (3 / (M : ℝ)) * ((N : ℝ) / (u : ℝ)) + (1 / (M : ℝ)) * ((N : ℝ) / (u : ℝ)) =
              (4 / (M : ℝ)) * ((N : ℝ) / (u : ℝ)) := by ring
        linarith only [hdiff_le, hrat, h1_le_NuM, h4]
      · have hzero : concreteW₂ N u - concreteW₁ N u = 0 :=
          Nat.sub_eq_zero_of_le (le_of_not_ge hle)
        rw [hzero, Nat.cast_zero]; positivity
    rcases fineSubdivStep_bounds hN2 with ⟨_, hstep_lo⟩
    have h1log_ge1 : (1 : ℝ) ≤ 1 + Real.log (N : ℝ) :=
      le_add_of_nonneg_right (Real.log_nonneg (Nat.one_le_cast.mpr (by omega : 1 ≤ N)))
    have hpow6_le : (1 + Real.log (N : ℝ)) ^ 6 ≤ (1 + Real.log (N : ℝ)) ^ 18 :=
      pow_le_pow_right₀ h1log_ge1 (by decide)
    have hinv_M :
        4 / (M : ℝ) ≤ (4 * (3 : ℝ) ^ 18) / (1 + Real.log (N : ℝ)) ^ 6 := by
      rw [div_le_div_iff₀ hM_pos (by positivity)]
      have h1 : 4 * (1 + Real.log (N : ℝ)) ^ 6 ≤ 4 * (1 + Real.log (N : ℝ)) ^ 18 :=
        mul_le_mul_of_nonneg_left hpow6_le (by norm_num)
      have h2 : 4 * (1 + Real.log (N : ℝ)) ^ 18 ≤ 4 * ((3 : ℝ) ^ 18 * (M : ℝ)) :=
        mul_le_mul_of_nonneg_left hstep_lo (by norm_num)
      exact (h1.trans h2).trans_eq (mul_assoc (4 : ℝ) ((3 : ℝ) ^ 18) (M : ℝ)).symm
    exact hsub_le.trans (mul_le_mul_of_nonneg_right hinv_M (by positivity))

open Classical in
/-- Unconditional eventual nonemptiness of `subBVFineBoxes N`. -/
theorem eventually_subBVFineBoxes_nonempty :
    ∀ᶠ N : ℕ in Filter.atTop, (subBVFineBoxes N).Nonempty := by
  let Dfn : ℕ → ℕ := fun N => ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊
  have hgeom : ∀ᶠ N : ℕ in Filter.atTop,
      1 ≤ subBVCutoff N ∧
      Dfn N < (subBVCutoff N + 1) * (subBVCutoff N + 1) ∧
      (subBVCutoff N + 1) * (2 * subBVCutoff N + 2) ≤ N := by
    have hrpow : Filter.Tendsto (fun N : ℕ => (N : ℝ) ^ (72 / 100 : ℝ))
        Filter.atTop Filter.atTop :=
      (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 72 / 100)).comp tendsto_natCast_atTop_atTop
    filter_upwards [Filter.eventually_ge_atTop 2, eventually_subBVCutoff_UV₀,
      hrpow.eventually_gt_atTop 16] with N hN2 ⟨h1, _, _, _, hD_lt, _⟩ hN72
    have hN1 : 1 ≤ N := by omega
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN1
    rcases subBVCutoff_bounds hN1 with ⟨_, hcut_hi, _⟩
    have hle_N : (subBVCutoff N + 1) * (2 * subBVCutoff N + 2) ≤ N := by
      have h1_le : (1 : ℝ) ≤ (N : ℝ) ^ (14 / 100 : ℝ) :=
        Real.one_le_rpow (Nat.one_le_cast.mpr hN1) (by norm_num)
      have hcut1 : (subBVCutoff N : ℝ) + 1 ≤ 2 * (N : ℝ) ^ (14 / 100 : ℝ) := by
        linarith only [hcut_hi, h1_le]
      have hprod_r :
          (((subBVCutoff N + 1) * (2 * subBVCutoff N + 2) : ℕ) : ℝ) ≤
            8 * (N : ℝ) ^ (28 / 100 : ℝ) := by
        have hcast : (((subBVCutoff N + 1) * (2 * subBVCutoff N + 2) : ℕ) : ℝ) =
            2 * ((subBVCutoff N : ℝ) + 1) ^ 2 := by push_cast; ring
        rw [hcast]
        have hsq : ((subBVCutoff N : ℝ) + 1) ^ 2 ≤ (2 * (N : ℝ) ^ (14 / 100 : ℝ)) ^ 2 :=
          pow_le_pow_left₀ (by positivity) hcut1 2
        have hsq_eq : (2 * (N : ℝ) ^ (14 / 100 : ℝ)) ^ 2 =
            4 * (N : ℝ) ^ (28 / 100 : ℝ) := by
          rw [mul_pow, ← Real.rpow_natCast ((N : ℝ) ^ (14 / 100 : ℝ)) 2,
            ← Real.rpow_mul hN_pos.le]
          norm_num
        linarith only [hsq, hsq_eq]
      have hsplit : (N : ℝ) = (N : ℝ) ^ (28 / 100 : ℝ) * (N : ℝ) ^ (72 / 100 : ℝ) := by
        conv_lhs => rw [← Real.rpow_one (N : ℝ)]
        rw [← Real.rpow_add hN_pos]; congr 1; norm_num
      have hN28_pos : 0 < (N : ℝ) ^ (28 / 100 : ℝ) := Real.rpow_pos_of_pos hN_pos _
      have hlt_N : 8 * (N : ℝ) ^ (28 / 100 : ℝ) < (N : ℝ) := by
        calc
          8 * (N : ℝ) ^ (28 / 100 : ℝ)
              < (N : ℝ) ^ (28 / 100 : ℝ) * (N : ℝ) ^ (72 / 100 : ℝ) := by nlinarith
          _ = (N : ℝ) := hsplit.symm
      exact_mod_cast (hprod_r.trans_lt hlt_N).le
    exact ⟨h1, hD_lt, hle_N⟩
  exact eventually_boxes_nonempty_of_strip_cover
    (C_unc := 4 * (3 : ℝ) ^ 18) Dfn Dfn subBVCutoff subBVCutoff
    subBVFineBoxes concreteU₁ concreteU₂ concreteV₁ concreteV₂ concreteW₁ concreteW₂
    hgeom eventually_subBVFineBoxes_cover

open Classical in
/-- Unconditional verification of all 12 fine-box conditions `hbox_fine` (`A = 1, H_dyad = 9`,
`C_dyad = 2^19, C_log = 3 * 3^18, c_box = 1/4, θ_U = 14/100, θ_E = 10/100`) for `subBVFineBoxes N`. -/
theorem eventually_subBVFineBoxes_fine :
    ∀ᶠ N : ℕ in Filter.atTop,
      ∀ b ∈ subBVFineBoxes N,
        1 ≤ concreteU₁ N b ∧
        concreteU₁ N b ≤ concreteU₂ N b ∧
        concreteU₂ N b ≤ N ∧
        (1 / 4 : ℝ) * (N : ℝ) ^ (14 / 100 : ℝ) ≤ (concreteU₂ N b : ℝ) ∧
        1 ≤ concreteV₁ N b ∧
        2 ≤ concreteV₂ N b ∧
        concreteV₁ N b ≤ concreteV₂ N b ∧
        concreteV₂ N b ≤ N ∧
        2 ≤ (concreteU₁ N b + 1) * (concreteV₁ N b + 1) ∧
        R_scale (10 / 100) N ≤ concreteV₂ N b - concreteV₁ N b ∧
        (concreteU₂ N b : ℝ) ≤
          (2 : ℝ) ^ 19 * (1 + Real.log (N : ℝ)) ^ (2 * 9) *
            ((concreteU₂ N b - concreteU₁ N b : ℕ) : ℝ) ∧
        Real.log (((concreteU₂ N b * concreteV₂ N b : ℕ) : ℝ) /
            (((concreteU₁ N b + 1) * (concreteV₁ N b + 1) : ℕ) : ℝ)) /
          (Real.log (((concreteU₁ N b + 1) * (concreteV₁ N b + 1) : ℕ) : ℝ)) ^ 2 ≤
          (3 * (3 : ℝ) ^ 18) / (1 + Real.log (N : ℝ)) ^ (1 + 9 + 7) := by
  filter_upwards [Filter.eventually_ge_atTop 3,
    eventually_fineSubdivExp_le_subBVCutoffExp,
    eventually_R_scale_10_le_min_subBV_width] with N hN3 hrk hR_min b hb
  have hN1 : 1 ≤ N := by omega
  have hN2 : 2 ≤ N := by omega
  rcases mem_subBVFineBoxes_unpack hb with
    ⟨ℓ_u, i_u, ℓ_v, i_v, hbeq, hℓu, hiu, hℓv, hiv, _, hUV_leN⟩
  have hk_lu : subBVCutoffExp N ≤ ℓ_u := (Finset.mem_Icc.mp hℓu).1
  have hk_lv : subBVCutoffExp N ≤ ℓ_v := (Finset.mem_Icc.mp hℓv).1
  have hru : fineSubdivExp N ≤ ℓ_u := hrk.trans hk_lu
  have hrv : fineSubdivExp N ≤ ℓ_v := hrk.trans hk_lv
  have hU₁_eq : concreteU₁ N b = dyadSubLo (fineSubdivExp N) ℓ_u i_u := by
    rw [hbeq]; unfold concreteU₁; rw [decodeBoxIdx_encodeBoxIdx]
  have hU₂_eq : concreteU₂ N b = dyadSubHi (fineSubdivExp N) ℓ_u i_u := by
    rw [hbeq]; unfold concreteU₂; rw [decodeBoxIdx_encodeBoxIdx]
  have hV₁_eq : concreteV₁ N b = dyadSubLo (fineSubdivExp N) ℓ_v i_v := by
    rw [hbeq]; unfold concreteV₁; rw [decodeBoxIdx_encodeBoxIdx]
  have hV₂_eq : concreteV₂ N b = dyadSubHi (fineSubdivExp N) ℓ_v i_v := by
    rw [hbeq]; unfold concreteV₂; rw [decodeBoxIdx_encodeBoxIdx]
  have hU₁_pos : 1 ≤ concreteU₁ N b := by rw [hU₁_eq]; exact one_le_dyadSubLo _ _ _
  have hU₁₂ : concreteU₁ N b ≤ concreteU₂ N b := by
    rw [hU₁_eq, hU₂_eq]; exact dyadSubLo_le_dyadSubHi _ _ _
  have hU₂_ge2 : 2 ≤ concreteU₂ N b := by rw [hU₂_eq]; exact two_le_dyadSubHi _ _ _
  have hV₁_pos : 1 ≤ concreteV₁ N b := by rw [hV₁_eq]; exact one_le_dyadSubLo _ _ _
  have hV₁₂ : concreteV₁ N b ≤ concreteV₂ N b := by
    rw [hV₁_eq, hV₂_eq]; exact dyadSubLo_le_dyadSubHi _ _ _
  have hV₂_ge2 : 2 ≤ concreteV₂ N b := by rw [hV₂_eq]; exact two_le_dyadSubHi _ _ _
  have hU₂_leN : concreteU₂ N b ≤ N :=
    (Nat.le_mul_of_pos_right _ (lt_of_lt_of_le (by decide : 0 < 2) hV₂_ge2)).trans hUV_leN
  have hV₂_leN : concreteV₂ N b ≤ N :=
    (Nat.le_mul_of_pos_left _ (lt_of_lt_of_le (by decide : 0 < 2) hU₂_ge2)).trans hUV_leN
  have hU₂_lo : (1 / 4 : ℝ) * (N : ℝ) ^ (14 / 100 : ℝ) ≤ (concreteU₂ N b : ℝ) := by
    rcases subBVCutoff_bounds hN1 with ⟨_, _, hcut_lo⟩
    have hnat : subBVCutoff N ≤ concreteU₂ N b := by
      have h1 : subBVCutoff N ≤ concreteU₁ N b := by
        rw [hU₁_eq]; unfold dyadSubLo subBVCutoff
        have : 2 ^ subBVCutoffExp N ≤ 2 ^ ℓ_u := Nat.pow_le_pow_right (by norm_num) hk_lu
        omega
      exact h1.trans hU₁₂
    exact hcut_lo.trans (Nat.cast_le.mpr hnat)
  have hprod2 : 2 ≤ (concreteU₁ N b + 1) * (concreteV₁ N b + 1) :=
    Nat.le_trans (by decide : 2 ≤ 2 * 2)
      (Nat.mul_le_mul (Nat.succ_le_succ hU₁_pos) (Nat.succ_le_succ hV₁_pos))
  have hR_le : R_scale (10 / 100) N ≤ concreteV₂ N b - concreteV₁ N b := by
    rw [hV₁_eq, hV₂_eq, dyadSubHi_sub_dyadSubLo]
    exact hR_min.trans (Nat.pow_le_pow_right (by norm_num) (by omega))
  rcases fineSubdivStep_bounds hN2 with ⟨hstep_hi, hstep_lo⟩
  have hdyad_bound :
      (concreteU₂ N b : ℝ) ≤
        (2 : ℝ) ^ 19 * (1 + Real.log (N : ℝ)) ^ (2 * 9) *
          ((concreteU₂ N b - concreteU₁ N b : ℕ) : ℝ) := by
    have hnat : concreteU₂ N b ≤
        2 * fineSubdivStep N * (concreteU₂ N b - concreteU₁ N b) := by
      rw [hU₁_eq, hU₂_eq]; unfold fineSubdivStep at hiu ⊢
      exact dyadSubHi_le_two_mul_step hru hiu
    have hcast : (concreteU₂ N b : ℝ) ≤
        2 * (fineSubdivStep N : ℝ) * ((concreteU₂ N b - concreteU₁ N b : ℕ) : ℝ) := by
      have h1 : (concreteU₂ N b : ℝ) ≤
          ((2 * fineSubdivStep N * (concreteU₂ N b - concreteU₁ N b) : ℕ) : ℝ) :=
        Nat.cast_le.mpr hnat
      simpa only [Nat.cast_mul, Nat.cast_ofNat] using h1
    have h2_19 : (2 : ℝ) * ((2 : ℝ) ^ 18 * (1 + Real.log (N : ℝ)) ^ 18) =
        (2 : ℝ) ^ 19 * (1 + Real.log (N : ℝ)) ^ (2 * 9) := by
      have hp : (2 : ℝ) * (2 : ℝ) ^ 18 = (2 : ℝ) ^ 19 := by
        calc (2 : ℝ) * (2 : ℝ) ^ 18 = (2 : ℝ) ^ 1 * (2 : ℝ) ^ 18 := by rw [pow_one]
          _ = (2 : ℝ) ^ (1 + 18) := (pow_add (2 : ℝ) 1 18).symm
      rw [← mul_assoc, hp]
    calc
      (concreteU₂ N b : ℝ) ≤
          (2 * ((2 : ℝ) ^ 18 * (1 + Real.log (N : ℝ)) ^ 18)) *
            ((concreteU₂ N b - concreteU₁ N b : ℕ) : ℝ) :=
        hcast.trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hstep_hi zero_le_two) (Nat.cast_nonneg _))
      _ = (2 : ℝ) ^ 19 * (1 + Real.log (N : ℝ)) ^ (2 * 9) *
            ((concreteU₂ N b - concreteU₁ N b : ℕ) : ℝ) := by rw [h2_19]
  have hlog_osc :
      Real.log (((concreteU₂ N b * concreteV₂ N b : ℕ) : ℝ) /
          (((concreteU₁ N b + 1) * (concreteV₁ N b + 1) : ℕ) : ℝ)) /
        (Real.log (((concreteU₁ N b + 1) * (concreteV₁ N b + 1) : ℕ) : ℝ)) ^ 2 ≤
        (3 * (3 : ℝ) ^ 18) / (1 + Real.log (N : ℝ)) ^ (1 + 9 + 7) := by
    have hM_pos_nat : 1 ≤ fineSubdivStep N := Nat.one_le_two_pow
    have hM_pos : (0 : ℝ) < (fineSubdivStep N : ℝ) := Nat.cast_pos.mpr hM_pos_nat
    have hU_rat_nat :
        concreteU₂ N b * fineSubdivStep N ≤ (concreteU₁ N b + 1) * (fineSubdivStep N + 1) := by
      rw [hU₁_eq, hU₂_eq]
      exact (dyadSubHi_mul_two_pow_le (i := i_u) hru).trans
        (Nat.mul_le_mul_right _ (by omega))
    have hV_rat_nat :
        concreteV₂ N b * fineSubdivStep N ≤ (concreteV₁ N b + 1) * (fineSubdivStep N + 1) := by
      rw [hV₁_eq, hV₂_eq]
      exact (dyadSubHi_mul_two_pow_le (i := i_v) hrv).trans
        (Nat.mul_le_mul_right _ (by omega))
    have hquot_le_3M := log_osc_le_three_div_step
      hU₁_pos hV₁_pos (by omega) (by omega) hM_pos_nat hU_rat_nat hV_rat_nat
    have hlogN_nn : (0 : ℝ) ≤ Real.log (N : ℝ) := Real.log_nonneg (Nat.one_le_cast.mpr hN1)
    have h1log_ge1 : (1 : ℝ) ≤ 1 + Real.log (N : ℝ) := le_add_of_nonneg_right hlogN_nn
    have h1log_pos : (0 : ℝ) < (1 + Real.log (N : ℝ)) ^ (1 + 9 + 7) :=
      pow_pos (lt_of_lt_of_le zero_lt_one h1log_ge1) _
    have hpow17_le : (1 + Real.log (N : ℝ)) ^ (1 + 9 + 7) ≤ (1 + Real.log (N : ℝ)) ^ 18 :=
      pow_le_pow_right₀ h1log_ge1 (by decide)
    have h3M_le :
        3 / (fineSubdivStep N : ℝ) ≤
          (3 * (3 : ℝ) ^ 18) / (1 + Real.log (N : ℝ)) ^ (1 + 9 + 7) := by
      rw [div_le_div_iff₀ hM_pos h1log_pos]
      have h1 : 3 * (1 + Real.log (N : ℝ)) ^ (1 + 9 + 7) ≤ 3 * (1 + Real.log (N : ℝ)) ^ 18 :=
        mul_le_mul_of_nonneg_left hpow17_le zero_le_three
      have h2 : 3 * (1 + Real.log (N : ℝ)) ^ 18 ≤
          3 * ((3 : ℝ) ^ 18 * (fineSubdivStep N : ℝ)) :=
        mul_le_mul_of_nonneg_left hstep_lo zero_le_three
      exact (h1.trans h2).trans_eq (mul_assoc (3 : ℝ) ((3 : ℝ) ^ 18) (fineSubdivStep N : ℝ)).symm
    exact hquot_le_3M.trans h3M_le
  exact ⟨hU₁_pos, hU₁₂, hU₂_leN, hU₂_lo, hV₁_pos, hV₂_ge2, hV₁₂, hV₂_leN,
    hprod2, hR_le, hdyad_bound, hlog_osc⟩

/-! ### Part 3: Asymmetric Box Elimination on `subBVFineBoxes N` & Load-Bearing `IsWellFactorable` Monotonicity -/

open Classical in
/-- **Uniform Residue-Averaged Fourth-Moment Discharge from Long-Inner-Sum Boxes Only**:
Eventually, for every `η_shift` bounding `positiveShiftBoxFourthMoment` on `b ∈ subBVLongInnerFineBoxes N`
(`concreteU₂ N b ≤ concreteV₂ N b`), the residue-averaged Type-II fourth moment holds across **all**
`b ∈ subBVFineBoxes N` (including `V₂ < U₂`) with factor `η_shift + 1 / (1 + Real.log N)^59`. -/
theorem eventually_subBV_residueAvg_of_longInnerPositiveShift :
    ∀ᶠ N : ℕ in Filter.atTop,
      ∀ (η_shift : ℝ),
        (∀ b ∈ subBVLongInnerFineBoxes N,
          ∀ e ∈ smoothShortOddModuli ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ (R_scale (10 / 100) N),
            positiveShiftBoxFourthMoment
              (concreteU₁ N b) (concreteU₂ N b) (concreteV₁ N b) (concreteV₂ N b) e ≤
              η_shift *
                (((concreteU₂ N b - concreteU₁ N b : ℕ) : ℝ) ^ 2 *
                  ((concreteV₂ N b - concreteV₁ N b : ℕ) : ℝ) ^ 2) / (e : ℝ) ^ 3) →
        ∀ b ∈ subBVFineBoxes N,
          ∀ e ∈ smoothShortOddModuli ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ (R_scale (10 / 100) N),
            (∑ a ∈ unitResiduesMod e,
              fourthMomentProgressionOffDiag
                (residueFiber (Finset.Ioc (concreteU₁ N b) (concreteU₂ N b)) e a)
                (residueFiber (Finset.Ioc (concreteV₁ N b) (concreteV₂ N b)) e (partnerModTwo e a))) ≤
              (η_shift + 1 / (1 + Real.log (N : ℝ)) ^ 59) *
                (((concreteU₂ N b - concreteU₁ N b : ℕ) : ℝ) ^ 2 *
                  ((concreteV₂ N b - concreteV₁ N b : ℕ) : ℝ) ^ 2) / (e : ℝ) ^ 3 := by
  filter_upwards [Filter.eventually_ge_atTop 3,
    eventually_fineSubdivExp_le_subBVCutoffExp,
    eventually_R_scale_10_le_min_subBV_width,
    eventually_four_mul_R_scale_10_mul_log59_le_min_subBV_width]
    with N hN3 hrk hR_min h4_min η_shift hlong_hyp b hb e he
  have hN1 : 1 ≤ N := by omega
  have he_short := smoothShortOddModuli_subset_shortOddModuli
    ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ (R_scale (10 / 100) N) he
  rcases Finset.mem_filter.mp he_short with ⟨he_Icc, hodd⟩
  rcases Finset.mem_Icc.mp he_Icc with ⟨he1, he_hi⟩
  rcases mem_subBVFineBoxes_unpack hb with
    ⟨ℓ_u, i_u, ℓ_v, i_v, hbeq, hℓu, _, hℓv, _, _, _⟩
  have hk_lu : subBVCutoffExp N ≤ ℓ_u := (Finset.mem_Icc.mp hℓu).1
  have hk_lv : subBVCutoffExp N ≤ ℓ_v := (Finset.mem_Icc.mp hℓv).1
  have hU₁_pos : 1 ≤ concreteU₁ N b := by
    rw [hbeq]; unfold concreteU₁; rw [decodeBoxIdx_encodeBoxIdx]; exact one_le_dyadSubLo _ _ _
  have hV₁_pos : 1 ≤ concreteV₁ N b := by
    rw [hbeq]; unfold concreteV₁; rw [decodeBoxIdx_encodeBoxIdx]; exact one_le_dyadSubLo _ _ _
  have hΔU_ge : 2 ^ (subBVCutoffExp N - fineSubdivExp N) ≤ concreteU₂ N b - concreteU₁ N b := by
    rw [hbeq]; unfold concreteU₁ concreteU₂
    simp only [decodeBoxIdx_encodeBoxIdx, dyadSubHi_sub_dyadSubLo]
    exact Nat.pow_le_pow_right (by norm_num) (Nat.sub_le_sub_right hk_lu _)
  have hΔV_ge : 2 ^ (subBVCutoffExp N - fineSubdivExp N) ≤ concreteV₂ N b - concreteV₁ N b := by
    rw [hbeq]; unfold concreteV₁ concreteV₂
    simp only [decodeBoxIdx_encodeBoxIdx, dyadSubHi_sub_dyadSubLo]
    exact Nat.pow_le_pow_right (by norm_num) (Nat.sub_le_sub_right hk_lv _)
  have heU : e ≤ concreteU₂ N b - concreteU₁ N b := he_hi.trans (hR_min.trans hΔU_ge)
  have heV : e ≤ concreteV₂ N b - concreteV₁ N b := he_hi.trans (hR_min.trans hΔV_ge)
  have hstep1 := residueAvg_le_of_longInnerSide_positiveShift
    (η_shift := η_shift) hodd hU₁_pos hV₁_pos heU heV
    ⟨fun hUV => hlong_hyp b (Finset.mem_filter.mpr ⟨hb, hUV⟩) e he,
     fun hVU => by
      have hbs : swapBoxIdx b ∈ subBVLongInnerFineBoxes N := by
        refine Finset.mem_filter.mpr ⟨swapBoxIdx_mem_subBVFineBoxes hb, ?_⟩
        simpa only [concreteU₂_swapBoxIdx, concreteV₂_swapBoxIdx] using hVU
      have hsw := hlong_hyp (swapBoxIdx b) hbs e he
      simpa only [concreteU₁_swapBoxIdx, concreteU₂_swapBoxIdx,
        concreteV₁_swapBoxIdx, concreteV₂_swapBoxIdx] using hsw⟩
  -- Bound `(4 * e) / (concreteV₂ N b - concreteV₁ N b) ≤ 1 / (1 + Real.log N)^59`:
  have hΔV_pos : (0 : ℝ) < ((concreteV₂ N b - concreteV₁ N b : ℕ) : ℝ) :=
    Nat.cast_pos.mpr (le_trans he1 heV)
  have h1log_pos : (0 : ℝ) < (1 + Real.log (N : ℝ)) ^ 59 := by
    have hlog_nn : (0 : ℝ) ≤ Real.log (N : ℝ) := Real.log_nonneg (Nat.one_le_cast.mpr hN1)
    exact pow_pos (by linarith only [hlog_nn]) 59
  have hratio_le :
      (4 * (e : ℝ)) / ((concreteV₂ N b - concreteV₁ N b : ℕ) : ℝ) ≤
        1 / (1 + Real.log (N : ℝ)) ^ 59 := by
    rw [div_le_div_iff₀ hΔV_pos h1log_pos, one_mul]
    calc
      4 * (e : ℝ) * (1 + Real.log (N : ℝ)) ^ 59
          ≤ 4 * ((R_scale (10 / 100) N : ℕ) : ℝ) * (1 + Real.log (N : ℝ)) ^ 59 :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr he_hi) (by norm_num)) h1log_pos.le
      _ ≤ ((2 ^ (subBVCutoffExp N - fineSubdivExp N) : ℕ) : ℝ) := h4_min
      _ ≤ ((concreteV₂ N b - concreteV₁ N b : ℕ) : ℝ) := Nat.cast_le.mpr hΔV_ge
  have hmass_nn :
      (0 : ℝ) ≤ (((concreteU₂ N b - concreteU₁ N b : ℕ) : ℝ) ^ 2 *
        ((concreteV₂ N b - concreteV₁ N b : ℕ) : ℝ) ^ 2) / (e : ℝ) ^ 3 := by
    positivity
  have hcoef_le :
      η_shift + (4 * (e : ℝ)) / ((concreteV₂ N b - concreteV₁ N b : ℕ) : ℝ) ≤
        η_shift + 1 / (1 + Real.log (N : ℝ)) ^ 59 := by
    linarith only [hratio_le]
  have hrew1 :
      (η_shift + (4 * (e : ℝ)) / ((concreteV₂ N b - concreteV₁ N b : ℕ) : ℝ)) *
        (((concreteU₂ N b - concreteU₁ N b : ℕ) : ℝ) ^ 2 *
          ((concreteV₂ N b - concreteV₁ N b : ℕ) : ℝ) ^ 2) / (e : ℝ) ^ 3 =
      (η_shift + (4 * (e : ℝ)) / ((concreteV₂ N b - concreteV₁ N b : ℕ) : ℝ)) *
        ((((concreteU₂ N b - concreteU₁ N b : ℕ) : ℝ) ^ 2 *
          ((concreteV₂ N b - concreteV₁ N b : ℕ) : ℝ) ^ 2) / (e : ℝ) ^ 3) :=
    mul_div_assoc _ _ _
  have hrew2 :
      (η_shift + 1 / (1 + Real.log (N : ℝ)) ^ 59) *
        (((concreteU₂ N b - concreteU₁ N b : ℕ) : ℝ) ^ 2 *
          ((concreteV₂ N b - concreteV₁ N b : ℕ) : ℝ) ^ 2) / (e : ℝ) ^ 3 =
      (η_shift + 1 / (1 + Real.log (N : ℝ)) ^ 59) *
        ((((concreteU₂ N b - concreteU₁ N b : ℕ) : ℝ) ^ 2 *
          ((concreteV₂ N b - concreteV₁ N b : ℕ) : ℝ) ^ 2) / (e : ℝ) ^ 3) :=
    mul_div_assoc _ _ _
  rw [hrew1] at hstep1
  rw [hrew2]
  exact hstep1.trans (mul_le_mul_of_nonneg_right hcoef_le hmass_nn)

/-- **Level Monotonicity of `IsWellFactorable`**:
Whenever `1 ≤ Q ≤ Q'`, every weight `lam` well-factorable at level `Q` is also well-factorable at
level `Q'`. -/
theorem isWellFactorable_mono
    {Q Q' : ℝ} {lam : ℕ → ℝ} (hQ1 : 1 ≤ Q) (hQQ' : Q ≤ Q')
    (hwf : IsWellFactorable Q lam) :
    IsWellFactorable Q' lam := by
  refine ⟨?_, ?_⟩
  · intro d hd
    apply hwf.1 d
    rcases hd with rfl | hgt
    · exact Or.inl rfl
    · exact Or.inr (lt_of_le_of_lt hQQ' hgt)
  · intro Q₁' Q₂' hQ₁' hQ₂' hmul'
    let Q₁ : ℝ := min Q Q₁'
    have hQ₁_ge1 : 1 ≤ Q₁ := le_min hQ1 hQ₁'
    have hQ₁_pos : 0 < Q₁ := lt_of_lt_of_le zero_lt_one hQ₁_ge1
    have hQ₁_le_Q : Q₁ ≤ Q := min_le_left Q Q₁'
    have hQ₁_le_Q₁' : Q₁ ≤ Q₁' := min_le_right Q Q₁'
    let Q₂ : ℝ := Q / Q₁
    have hQ₂_ge1 : 1 ≤ Q₂ := (one_le_div hQ₁_pos).mpr hQ₁_le_Q
    have hQ_eq : Q = Q₁ * Q₂ := by
      dsimp [Q₂]
      exact (mul_div_cancel₀ Q (ne_of_gt hQ₁_pos)).symm
    have hQ₂_le_Q₂' : Q₂ ≤ Q₂' := by
      dsimp [Q₂, Q₁]
      by_cases hle : Q ≤ Q₁'
      · rw [min_eq_left hle, div_self (ne_of_gt (lt_of_lt_of_le zero_lt_one hQ1))]
        exact hQ₂'
      · have hgt : Q₁' ≤ Q := le_of_not_ge hle
        rw [min_eq_right hgt, div_le_iff₀ (lt_of_lt_of_le zero_lt_one hQ₁')]
        linarith only [hQQ', hmul']
    rcases hwf.2 Q₁ Q₂ hQ₁_ge1 hQ₂_ge1 hQ_eq with ⟨γ₁, γ₂, hγ₁, hγ₂, hconv⟩
    refine ⟨γ₁, γ₂, ?_, ?_, hconv⟩
    · intro d₁
      refine ⟨(hγ₁ d₁).1, fun hd => (hγ₁ d₁).2 ?_⟩
      rcases hd with rfl | hgt
      · exact Or.inl rfl
      · exact Or.inr (lt_of_le_of_lt hQ₁_le_Q₁' hgt)
    · intro d₂
      refine ⟨(hγ₂ d₂).1, fun hd => (hγ₂ d₂).2 ?_⟩
      rcases hd with rfl | hgt
      · exact Or.inl rfl
      · exact Or.inr (lt_of_le_of_lt hQ₂_le_Q₂' hgt)

/-- **Diverging-Scale Nontrivial Well-Factorable Upper-Bound Sieve Witness Tied to `θ_switch`**:
For any `54/100 ≤ θ_switch - ε`, `0 < ε`, and `θ_switch - ε ≤ 1`, setting
`y(N) := ⌊N^{(θ_switch - ε)/4}⌋₊ → ∞` and `D_switch(N) := ⌊N^{θ_switch}⌋₊` gives a genuinely
nontrivial upper-bound sieve `brunPairSieveWeight (y N)` that:
- brackets `N^{θ_switch - ε} ≤ D_switch(N) ≤ N^{θ_switch}`,
- satisfies `IsOddWellFactorable (D_switch N : ℝ) (brunPairSieveWeight (y N))`,
- is `≥ 0` on all integers and `= 1` on all primes `p > ⌊N^{27/100}⌋₊`, and
- **strictly annihilates (`= 0`)** every integer having `1` or `2` odd prime factors in `[3, y(N)]`
  (with `y(N) ≥ 3` eventually, so `3` and `15` are genuinely annihilated, unlike `1_{d = 1}`).
  (Note: `brunPairSieveWeight` is a structural non-vacuity witness only; its 2-step Brun main term
  grows like `(log log y)² / 2`, whereas achieving `E_switch_main = o(W)` requires the full
  odd-supported Rosser–Iwaniec linear upper-bound sieve.) -/
theorem eventually_brunPairSieveWeight_subBV_witness
    {θ_switch ε : ℝ}
    (hθ_lo : 54 / 100 ≤ θ_switch - ε) (hε_pos : 0 < ε) (hθ_hi : θ_switch - ε ≤ 1) :
    let y : ℕ → ℕ := fun N => ⌊(N : ℝ) ^ ((θ_switch - ε) / 4)⌋₊
    let D_switch : ℕ → ℕ := fun N => ⌊(N : ℝ) ^ θ_switch⌋₊
    ∀ᶠ N : ℕ in Filter.atTop,
      3 ≤ y N ∧
      1 ≤ D_switch N ∧
      (N : ℝ) ^ (θ_switch - ε) ≤ (D_switch N : ℝ) ∧
      (D_switch N : ℝ) ≤ (N : ℝ) ^ θ_switch ∧
      IsOddWellFactorable (D_switch N : ℝ) (brunPairSieveWeight (y N)) ∧
      (∀ n : ℕ, 0 ≤ ∑ d ∈ Finset.Icc 1 (D_switch N),
        if d ∣ n then brunPairSieveWeight (y N) d else 0) ∧
      (∀ p : ℕ, Nat.Prime p → ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ < p →
        1 ≤ ∑ d ∈ Finset.Icc 1 (D_switch N),
          if d ∣ p then brunPairSieveWeight (y N) d else 0) ∧
      (∑ d ∈ Finset.Icc 1 (D_switch N),
        if d ∣ 3 then brunPairSieveWeight (y N) d else 0) = 0 := by
  dsimp only
  have hy_exp_pos : 0 < (θ_switch - ε) / 4 := by linarith
  have hr_y : Filter.Tendsto (fun N : ℕ => (N : ℝ) ^ ((θ_switch - ε) / 4))
      Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop hy_exp_pos).comp tendsto_natCast_atTop_atTop
  have hr_ε : Filter.Tendsto (fun N : ℕ => (N : ℝ) ^ ε)
      Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop hε_pos).comp tendsto_natCast_atTop_atTop
  filter_upwards [Filter.eventually_ge_atTop 2,
    hr_y.eventually_ge_atTop 3,
    hr_ε.eventually_ge_atTop 2] with N hN2 hy3 hNε
  have hN1_r : (1 : ℝ) ≤ (N : ℝ) := Nat.one_le_cast.mpr (by omega : 1 ≤ N)
  have hN_pos : (0 : ℝ) < (N : ℝ) := lt_of_lt_of_le zero_lt_one hN1_r
  let yN : ℕ := ⌊(N : ℝ) ^ ((θ_switch - ε) / 4)⌋₊
  let DsN : ℕ := ⌊(N : ℝ) ^ θ_switch⌋₊
  have hyN_ge3 : 3 ≤ yN := Nat.le_floor hy3
  have hyN_ge1 : 1 ≤ yN := by omega
  have hDs_hi : (DsN : ℝ) ≤ (N : ℝ) ^ θ_switch :=
    Nat.floor_le (Real.rpow_nonneg hN_pos.le _)
  have hDs_lo : (N : ℝ) ^ (θ_switch - ε) ≤ (DsN : ℝ) := by
    have hsplit : (N : ℝ) ^ θ_switch = (N : ℝ) ^ (θ_switch - ε) * (N : ℝ) ^ ε := by
      rw [← Real.rpow_add hN_pos]; congr 1; ring
    have h1_le_base : (1 : ℝ) ≤ (N : ℝ) ^ (θ_switch - ε) :=
      Real.one_le_rpow hN1_r (by linarith)
    have hgap : (N : ℝ) ^ (θ_switch - ε) + 1 ≤ (N : ℝ) ^ θ_switch := by
      rw [hsplit]; nlinarith
    have hlt : (N : ℝ) ^ θ_switch - 1 < (DsN : ℝ) := Nat.sub_one_lt_floor _
    linarith
  have hDs_ge1 : 1 ≤ DsN := by
    have h1 : (1 : ℝ) ≤ (DsN : ℝ) :=
      (Real.one_le_rpow hN1_r (by linarith)).trans hDs_lo
    exact_mod_cast h1
  have hy4_le_Ds : (yN : ℝ) ^ 4 ≤ (DsN : ℝ) := by
    have hy_hi : (yN : ℝ) ≤ (N : ℝ) ^ ((θ_switch - ε) / 4) :=
      Nat.floor_le (Real.rpow_nonneg hN_pos.le _)
    calc
      (yN : ℝ) ^ 4 ≤ ((N : ℝ) ^ ((θ_switch - ε) / 4)) ^ 4 :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) hy_hi 4
      _ = (N : ℝ) ^ (θ_switch - ε) := by
            rw [← Real.rpow_natCast ((N : ℝ) ^ ((θ_switch - ε) / 4)) 4,
              ← Real.rpow_mul hN_pos.le]
            congr 1; ring
      _ ≤ (DsN : ℝ) := hDs_lo
  have hy2_le_Ds_nat : yN ^ 2 ≤ DsN := by
    have hy_r : (1 : ℝ) ≤ (yN : ℝ) := Nat.one_le_cast.mpr hyN_ge1
    have h24 : (yN : ℝ) ^ 2 ≤ (yN : ℝ) ^ 4 := pow_le_pow_right₀ hy_r (by decide)
    have hcast : ((yN ^ 2 : ℕ) : ℝ) ≤ (DsN : ℝ) := by
      push_cast; exact h24.trans hy4_le_Ds
    exact_mod_cast hcast
  have hy_le_D27 : yN ≤ ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ := by
    refine Nat.floor_mono ?_
    exact Real.rpow_le_rpow_of_exponent_le hN1_r (by linarith)
  refine ⟨hyN_ge3, hDs_ge1, hDs_lo, hDs_hi,
    isOddWellFactorable_brunPairSieveWeight hyN_ge1 hy4_le_Ds,
    brunPairSieveWeight_sieve_nonneg hDs_ge1 hy2_le_Ds_nat, ?_, ?_⟩
  · intro p hp hgt
    rw [brunPairSieveWeight_sieve_eq_one_of_prime_gt hDs_ge1 hy2_le_Ds_nat hp
      (lt_of_le_of_lt hy_le_D27 hgt)]
  · refine brunPairSieveWeight_sieve_eq_zero_of_card_one_or_two hDs_ge1 hy2_le_Ds_nat (Or.inl ?_)
    have hset : smallOddPrimeFactors yN 3 = {3} := by
      ext q
      simp only [smallOddPrimeFactors, Finset.mem_filter, Finset.mem_Icc, Finset.mem_singleton]
      constructor
      · rintro ⟨⟨hq3, _⟩, hqp, hqdvd⟩
        rcases (Nat.dvd_prime (by decide : Nat.Prime 3)).mp hqdvd with rfl | rfl
        · omega
        · rfl
      · rintro rfl
        exact ⟨⟨le_rfl, hyN_ge3⟩, by decide, dvd_refl 3⟩
    rw [hset, Finset.card_singleton]

/-! ### Part 4: Unified Sub-BV Crossing-Collar Master Reduction to `TwinPrimeConjecture` ($H_1 = 2$) -/

/-- Exact short-modulus crossing-collar quotient form of `oddRegimeIIVonMangoldtSum z E₀ D N`
(`E₀ < d * q < E₀ * z`, so `d * q < N^{37/100} < N^{1/2}` at `(θ_E, β) = (10/100, 27/100)`). -/
noncomputable def crossingCollarRegimeIISum (z E₀ D N : ℕ) : ℝ :=
  ∑ dq ∈ regimeIICrossingPairs z E₀,
    ∑ m ∈ crossingCollarQuotients E₀ D N dq.1 dq.2,
      (liouvilleSign m : ℝ) *
        ((ArithmeticFunction.vonMangoldt (dq.1 * dq.2 * m - 2) : ℝ) /
          Real.log ((dq.1 * dq.2 * m - 2 : ℕ) : ℝ))

theorem oddRegimeIIVonMangoldtSum_eq_crossingCollarRegimeIISum
    {E₀ : ℕ} (z D N : ℕ) (hE₀ : 1 ≤ E₀) :
    oddRegimeIIVonMangoldtSum z E₀ D N = crossingCollarRegimeIISum z E₀ D N :=
  oddRegimeIIVonMangoldtSum_eq_crossingCollar_quotientSum z D N hE₀

open Classical in
/-- **Unified Concrete Sub-BV & Crossing-Collar Master Reduction to `TwinPrimeConjecture` ($H_1 = 2$)**:
At the single unified exponent tuple `(θ_E, θ_{U₀}, θ_{V₀}, β) = (10/100, 14/100, 14/100, 27/100)`:
- **Discharged unconditionally inside Lean 4**:
  1. All 6 geometric fine-box properties of `subBVFineBoxes N`,
  2. Proper prime powers (`oddRoughNonPrimeVonMangoldtSum`),
  3. Un-normalized multi-box Type-II diagonal (`0.10 < 0.14`),
  4. Fine-box `1 / log(u * v)` discretization (`vaughanTypeIILogDiscSum`),
  5. Uncovered Type-II hyperbola boundary (`vaughanTypeIIUncoveredSum`),
  6. Switched-triprime 2D decoupling boundary (`triprimeUncoveredTriples`),
  7. Asymmetric short-inner-sum Type-II boxes (`V₂ < U₂`, via coordinate swap + dual-diagonal
     `(4 * e) / (V₂ - V₁) ≤ (1 + log N)^{-59}`).
- **Discharged inside Lean 4 from explicit analytic hypotheses**:
  8. **All Type-I smooth progressions (`vaughanTypeIOddSmoothSum`)** — completely absent from
     `hfreq` and discharged from level-`X^{1/3}` 1-point Bombieri–Vinogradov `hbv_liouville`;
  9. **Smooth-modulus Type-II fourth-moment off-diagonal budget** — discharged assuming saving
     `η_shift N ≤ C_shift / (1 + log N)^59` on `positiveShiftBoxFourthMoment` over
     **long-inner-sum boxes `b ∈ subBVLongInnerFineBoxes N` (`U₂ ≤ V₂`) only**;
  10. **Decoupled switched-triprime linear sieve** — explicitly linking
      `N^{θ_switch - ε} ≤ D_switch N ≤ N^{θ_switch}` (`θ_switch - ε ≥ 54/100`) and applying
      `IsWellFactorable` to bound the uncoupled rectangular Type-II bilinear remainder
      `triprimeDecoupledDiscrepancy` separately from `triprimeDecoupledMainTerm`;
  11. **Widened Regime II (`e > N^{10/100}`)** — collapsed with zero error onto
      `crossingCollarRegimeIISum` where **every modulus satisfies `d * q < N^{37/100} < N^{1/2}`**. -/
theorem twinPrimeConjecture_of_unified_subBV_crossingCollar
    {C₂ C_BV C_shift θ_switch ε : ℝ}
    (hC₂ : 0 < C₂) (hCBV : 0 ≤ C_BV) (hCsh : 0 ≤ C_shift)
    (hθ : 54 / 100 ≤ θ_switch - ε) (hε_hi : ε ≤ 1 / 1000)
    (M_BV : ℕ → ℕ → ℝ)
    (hM_nn : ∀ X d : ℕ, 0 ≤ M_BV X d)
    (hM_ap : ∀ X A d r : ℕ, 1 ≤ d →
      ∀ K ∈ Finset.Ioc A X,
        |∑ k ∈ apIoc A K d r, (liouvilleSign k : ℝ)| ≤ M_BV X d)
    (hbv_liouville : ∀ᶠ X : ℕ in Filter.atTop,
      (∑ d ∈ (Finset.Icc 1 X).filter (fun d => d ^ 3 ≤ X), M_BV X d) ≤
        C_BV * (X : ℝ) / (Real.log (X : ℝ)) ^ 4)
    (η_shift : ℕ → ℝ)
    (D_switch : ℕ → ℕ) (lamPlus : ℕ → ℕ → ℝ)
    (E_disc E_switch_main E_switch_rem : ℕ → ℝ)
    (hη_nn : ∀ᶠ N : ℕ in Filter.atTop, 0 ≤ η_shift N)
    (hη_exp59 : ∀ᶠ N : ℕ in Filter.atTop,
      η_shift N ≤ C_shift / (1 + Real.log (N : ℝ)) ^ 59)
    (hfreq : ∃ᶠ N : ℕ in Filter.atTop,
      (N : ℝ) ^ (θ_switch - ε) ≤ (D_switch N : ℝ) ∧
      (D_switch N : ℝ) ≤ (N : ℝ) ^ θ_switch ∧
      IsOddWellFactorable (D_switch N : ℝ) (lamPlus N) ∧
      (∀ n : ℕ, 1 ≤ n →
        0 ≤ ∑ d ∈ Finset.Icc 1 (D_switch N), if d ∣ n then lamPlus N d else 0) ∧
      (∀ p : ℕ, Nat.Prime p → ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ < p →
        1 ≤ ∑ d ∈ Finset.Icc 1 (D_switch N), if d ∣ p then lamPlus N d else 0) ∧
      ((pascadiBuchstabDensity (27 / 100) - 4 * ε) * twinSieveScale C₂ N - E_disc N) ≤
        ((siftedTwinCandidates ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊
          ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ N).card : ℝ) ∧
      (∑ d ∈ Finset.Icc 1 (D_switch N),
        lamPlus N d *
          ∑ b ∈ triprimeDecoupledBoxes ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ N,
            triprimeDecoupledMainTerm ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ N b d) ≤
        (2 / (θ_switch - ε)) *
          (triprimeSimpsonAntideriv (1 / 3) - triprimeSimpsonAntideriv (27 / 100)) *
          twinSieveScale C₂ N + E_switch_main N ∧
      (∀ lam : ℕ → ℝ, IsOddWellFactorable ((N : ℝ) ^ θ_switch) lam →
        |∑ d ∈ Finset.Icc 1 ⌊(N : ℝ) ^ θ_switch⌋₊,
          lam d *
            ∑ b ∈ triprimeDecoupledBoxes ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ N,
              triprimeDecoupledDiscrepancy ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ N b d| ≤
          E_switch_rem N) ∧
      (∀ b ∈ subBVLongInnerFineBoxes N,
        ∀ e ∈ smoothShortOddModuli ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ (R_scale (10 / 100) N),
          positiveShiftBoxFourthMoment
            (concreteU₁ N b) (concreteU₂ N b) (concreteV₁ N b) (concreteV₂ N b) e ≤
            η_shift N *
              (((concreteU₂ N b - concreteU₁ N b : ℕ) : ℝ) ^ 2 *
                ((concreteV₂ N b - concreteV₁ N b : ℕ) : ℝ) ^ 2) / (e : ℝ) ^ 3) ∧
      (crossingCollarRegimeIISum ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ (R_scale (10 / 100) N)
          ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ N +
        E_disc N + 2 * (E_switch_main N + E_switch_rem N)) ≤
        (1 / 2000 : ℝ) * twinSieveScale C₂ N) :
    TwinPrimeConjecture := by
  let Dfn : ℕ → ℕ := fun N => ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊
  let η₄ : ℕ → ℝ := fun N => η_shift N + 1 / (1 + Real.log (N : ℝ)) ^ 59
  have hη₄_nn : ∀ᶠ N : ℕ in Filter.atTop, 0 ≤ η₄ N := by
    filter_upwards [Filter.eventually_ge_atTop 1, hη_nn] with N hN1 h0
    have hlog_nn : (0 : ℝ) ≤ Real.log (N : ℝ) := Real.log_nonneg (Nat.one_le_cast.mpr hN1)
    dsimp [η₄]
    positivity
  have hη₄_hi : ∀ᶠ N : ℕ in Filter.atTop,
      η₄ N ≤ (C_shift + 1) / (1 + Real.log (N : ℝ)) ^ (4 * (1 + 9) + 19) := by
    have hexp : 4 * (1 + 9) + 19 = 59 := by decide
    rw [hexp]
    filter_upwards [hη_exp59] with N hhi
    dsimp [η₄]
    rw [add_div]
    linarith only [hhi]
  have hev_D2 : ∀ᶠ N : ℕ in Filter.atTop, 2 ≤ Dfn N := by
    have hrpow : Filter.Tendsto (fun N : ℕ => (N : ℝ) ^ (27 / 100 : ℝ))
        Filter.atTop Filter.atTop :=
      (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 27 / 100)).comp tendsto_natCast_atTop_atTop
    filter_upwards [hrpow.eventually_ge_atTop 2] with N hN
    exact Nat.le_floor hN
  have hev_pp := oddRoughNonPrimeVonMangoldtSum_eventually_lt_twinSieveScale
    (C₂ := C₂) (ε := (1 / 1000 : ℝ)) hC₂ (by norm_num) Dfn Dfn (hev_D2.mono fun _ h => by omega)
  have hev_typeI := vaughanTypeIOddSmoothSum_eventually_lt_of_levelThird_liouville_bv
    (C₂ := C₂) (C_BV := C_BV) (ε₀ := (1 / 1000 : ℝ))
    hC₂ hCBV (by norm_num) M_BV hM_nn hM_ap hbv_liouville
  have hev_tri_unc := eventually_triprimeUncoveredTriples_card_lt
    (C₂ := C₂) (ε₀ := (1 / 2000 : ℝ)) hC₂ (by norm_num)
  have hev_swap := eventually_subBV_residueAvg_of_longInnerPositiveShift
  -- Diagonal, log-discretization, uncovered Type-II boundary, and fourth-moment off-diagonal budget:
  have hCd : (0 : ℝ) ≤ (2 : ℝ) ^ 19 := pow_nonneg zero_le_two 19
  have hCl : (0 : ℝ) ≤ 3 * (3 : ℝ) ^ 18 :=
    mul_nonneg zero_le_three (pow_nonneg zero_le_three 18)
  have hCunc : (0 : ℝ) ≤ 4 * (3 : ℝ) ^ 18 :=
    mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) (pow_nonneg zero_le_three 18)
  have hbox_mass_zero : ∀ᶠ N : ℕ in Filter.atTop,
      (∑ b ∈ subBVFineBoxes N,
        ((concreteU₂ N b - 0 : ℕ) : ℝ) * ((concreteV₂ N b - concreteV₁ N b : ℕ) : ℝ)) ≤
        ((2 : ℝ) ^ 19 * 1) * (N : ℝ) * (1 + Real.log (N : ℝ)) ^ (1 + 2 * 9) := by
    filter_upwards [Filter.eventually_ge_atTop 1, eventually_subBVFineBoxes_mass,
      eventually_subBVFineBoxes_fine] with N hN1 hmassN hfineN
    have h1log_nn : 0 ≤ 1 + Real.log (N : ℝ) :=
      add_nonneg zero_le_one (Real.log_nonneg (Nat.one_le_cast.mpr hN1))
    calc
      (∑ b ∈ subBVFineBoxes N,
        ((concreteU₂ N b - 0 : ℕ) : ℝ) * ((concreteV₂ N b - concreteV₁ N b : ℕ) : ℝ))
          ≤ ∑ b ∈ subBVFineBoxes N, ((2 : ℝ) ^ 19 * (1 + Real.log (N : ℝ)) ^ (2 * 9)) *
              (((concreteU₂ N b - concreteU₁ N b : ℕ) : ℝ) *
                ((concreteV₂ N b - concreteV₁ N b : ℕ) : ℝ)) := by
            refine Finset.sum_le_sum fun b hb => ?_
            rcases hfineN b hb with ⟨_, _, _, _, _, _, _, _, _, _, hdy, _⟩
            simp only [Nat.sub_zero]
            calc
              (concreteU₂ N b : ℝ) * ((concreteV₂ N b - concreteV₁ N b : ℕ) : ℝ)
                  ≤ ((2 : ℝ) ^ 19 * (1 + Real.log (N : ℝ)) ^ (2 * 9) *
                      ((concreteU₂ N b - concreteU₁ N b : ℕ) : ℝ)) *
                      ((concreteV₂ N b - concreteV₁ N b : ℕ) : ℝ) :=
                    mul_le_mul_of_nonneg_right hdy (Nat.cast_nonneg _)
              _ = ((2 : ℝ) ^ 19 * (1 + Real.log (N : ℝ)) ^ (2 * 9)) *
                    (((concreteU₂ N b - concreteU₁ N b : ℕ) : ℝ) *
                      ((concreteV₂ N b - concreteV₁ N b : ℕ) : ℝ)) := by ring
      _ = ((2 : ℝ) ^ 19 * (1 + Real.log (N : ℝ)) ^ (2 * 9)) *
            ∑ b ∈ subBVFineBoxes N,
              ((concreteU₂ N b - concreteU₁ N b : ℕ) : ℝ) *
                ((concreteV₂ N b - concreteV₁ N b : ℕ) : ℝ) := (Finset.mul_sum _ _ _).symm
      _ ≤ ((2 : ℝ) ^ 19 * (1 + Real.log (N : ℝ)) ^ (2 * 9)) *
            ((1 : ℝ) * (N : ℝ) * (1 + Real.log (N : ℝ)) ^ 1) :=
          mul_le_mul_of_nonneg_left hmassN (mul_nonneg hCd (pow_nonneg h1log_nn _))
      _ = ((2 : ℝ) ^ 19 * 1) * (N : ℝ) * (1 + Real.log (N : ℝ)) ^ (1 + 2 * 9) := by
          rw [pow_add]; ring
  have hbox_u_zero : ∀ᶠ N : ℕ in Filter.atTop,
      ∀ b ∈ subBVFineBoxes N,
        concreteU₂ N b ≤ N ∧
        (1 / 4 : ℝ) * (N : ℝ) ^ (14 / 100 : ℝ) ≤ (concreteU₂ N b : ℝ) ∧
        (concreteU₂ N b : ℝ) ≤ (1 : ℝ) * ((concreteU₂ N b - 0 : ℕ) : ℝ) :=
    eventually_subBVFineBoxes_fine.mono fun _ hfine b hb => by
      rcases hfine b hb with ⟨_, _, hUleN, hUlo, _, _, _, _, _, _, _, _⟩
      exact ⟨hUleN, hUlo, by simp⟩
  have hbox_fine_strip : ∀ᶠ N : ℕ in Filter.atTop,
      ∀ b ∈ subBVFineBoxes N,
        1 ≤ concreteU₁ N b ∧ concreteU₁ N b ≤ concreteU₂ N b ∧ concreteU₂ N b ≤ N ∧
        1 ≤ concreteV₁ N b ∧ 2 ≤ concreteV₂ N b ∧ concreteV₁ N b ≤ concreteV₂ N b ∧
        concreteV₂ N b ≤ N ∧ 2 ≤ (concreteU₁ N b + 1) * (concreteV₁ N b + 1) ∧
        R_scale (10 / 100) N ≤ concreteV₂ N b - concreteV₁ N b ∧
        (concreteU₂ N b : ℝ) ≤
          (2 : ℝ) ^ 19 * (1 + Real.log (N : ℝ)) ^ (2 * 9) *
            ((concreteU₂ N b - concreteU₁ N b : ℕ) : ℝ) ∧
        Real.log (((concreteU₂ N b * concreteV₂ N b : ℕ) : ℝ) /
            (((concreteU₁ N b + 1) * (concreteV₁ N b + 1) : ℕ) : ℝ)) /
          (Real.log (((concreteU₁ N b + 1) * (concreteV₁ N b + 1) : ℕ) : ℝ)) ^ 2 ≤
          (3 * (3 : ℝ) ^ 18) / (1 + Real.log (N : ℝ)) ^ (1 + 9 + 7) :=
    eventually_subBVFineBoxes_fine.mono fun _ hfine b hb => by
      rcases hfine b hb with ⟨h1, h2, h3, _, h4, h5, h6, h7, h8, h9, h10, h11⟩
      exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩
  have hU₀_geom : ∀ᶠ N : ℕ in Filter.atTop,
      1 ≤ subBVCutoff N ∧ subBVCutoff N ≤ N ∧ 1 ≤ subBVCutoff N ∧
        (1 / 4 : ℝ) * (N : ℝ) ^ (14 / 100 : ℝ) ≤ (subBVCutoff N : ℝ) := by
    filter_upwards [Filter.eventually_ge_atTop 2, eventually_subBVCutoff_UV₀]
      with N hN2 ⟨h1, hUD, hV1, _, _, hlo⟩
    have hDN : Dfn N ≤ N := by
      dsimp [Dfn]
      have hN1 : (1 : ℝ) ≤ (N : ℝ) := Nat.one_le_cast.mpr (by omega : 1 ≤ N)
      exact Nat.floor_le_of_le
        ((Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)).trans_eq (Real.rpow_one _))
    exact ⟨h1, hUD.trans hDN, hV1, hlo⟩
  have hev_diag := unnormalizedVaughan_diagonal_eventually_lt_twinSieveScale
    hC₂ (mul_nonneg hCd zero_le_one) zero_le_one (by norm_num : (0 : ℝ) < 1 / 4)
    (by norm_num : (0 : ℝ) ≤ 10 / 100) (by norm_num : (10 / 100 : ℝ) < 14 / 100)
    (by norm_num : (0 : ℝ) < 1 / 1000)
    (1 + 2 * 9) subBVFineBoxes (fun _ _ => 0) concreteU₂ concreteV₁ concreteV₂
    hbox_mass_zero hbox_u_zero
  have hev_logDisc := vaughanTypeIILogDiscSum_eventually_lt_twinSieveScale
    hC₂ zero_le_one hCd hCl (by norm_num : (0 : ℝ) ≤ 10 / 100) (by norm_num : (10 / 100 : ℝ) ≤ 1)
    (by norm_num : (0 : ℝ) < 1 / 1000)
    1 9 Dfn subBVCutoff subBVCutoff subBVFineBoxes
    concreteU₁ concreteU₂ concreteV₁ concreteV₂ eventually_subBVFineBoxes_mass hbox_fine_strip
  have hev_unc := vaughanTypeIIUncoveredSum_eventually_lt_twinSieveScale
    hC₂ hCunc (by norm_num : (0 : ℝ) < 1 / 4)
    (by norm_num : (0 : ℝ) ≤ 10 / 100) (by norm_num : (10 / 100 : ℝ) < 14 / 100)
    (by norm_num : (10 / 100 : ℝ) ≤ 1) (by norm_num : (0 : ℝ) < 1 / 1000)
    Dfn Dfn subBVCutoff subBVCutoff subBVFineBoxes
    concreteU₁ concreteU₂ concreteV₁ concreteV₂ concreteW₁ concreteW₂
    hU₀_geom eventually_subBVFineBoxes_cover
  have hev_off := fourthMomentOffDiagBudget_eventually_lt_twinSieveScale
    hC₂ hCd zero_le_one (by linarith only [hCsh] : 0 ≤ C_shift + 1)
    (by norm_num : (0 : ℝ) ≤ 10 / 100) (by norm_num : (10 / 100 : ℝ) ≤ 1)
    (by norm_num : (0 : ℝ) < 1 / 2000)
    1 9 η₄ hη₄_nn hη₄_hi
  have hnet_pos : (13 / 1000 : ℝ) <
      pascadiBuchstabDensity (27 / 100) -
        (4 / (θ_switch - ε)) *
          (triprimeSimpsonAntideriv (1 / 3) - triprimeSimpsonAntideriv (27 / 100)) :=
    pascadiQuarterRoughNetBudget_unsplit54_gt_pos hθ
  refine twinPrimeConjecture_of_macroScale_quarterRough_liouville
    (β := 27 / 100) (c₀ := 2 / 1000) (C₂ := C₂) (by norm_num) (by norm_num) hC₂ ?_
  refine (hfreq.and_eventually
    (Filter.Eventually.and (Filter.eventually_ge_atTop 1)
      (Filter.Eventually.and hev_D2
        (Filter.Eventually.and eventually_subBVCutoff_UV₀
          (Filter.Eventually.and eventually_subBVFineBoxes_tiling
            (Filter.Eventually.and hev_pp
              (Filter.Eventually.and hev_typeI
                (Filter.Eventually.and hev_tri_unc
                  (Filter.Eventually.and hev_swap
                    (Filter.Eventually.and hev_diag
                      (Filter.Eventually.and hev_logDisc
                        (Filter.Eventually.and hev_unc
                          (Filter.Eventually.and hev_off
                            (Filter.Eventually.and hη₄_nn
                              (Filter.Eventually.and eventually_subBVFineBoxes_mass
                                eventually_subBVFineBoxes_fine))))))))))))))).mono ?_
  rintro N ⟨⟨hDs_lo, hDs_hi, hwf, hlam_nn, hlam_pr, hcand_hi, hsw_main, hbfi, hlong_pos, hbud⟩,
    hN1_ge, hD2_N, ⟨hU₀1, hU₀D, hV₀1, _, _, _⟩, ⟨hbox_sub, hbox_disj⟩,
    hpp_lt, htypeI_lt, htri_unc_lt, hswap_fn, hdiag_lt, hlog_lt, hunc_lt, hoff_lt,
    hη0, hmassN, hfineN⟩
  have hN1_r : (1 : ℝ) ≤ (N : ℝ) := Nat.one_le_cast.mpr hN1_ge
  -- Deduce `1 ≤ D_switch N`, `D_switch N ≤ ⌊N^{θ_switch}⌋₊`, and lift `IsOddWellFactorable` to `N^{θ_switch}`:
  have hDs1_r : (1 : ℝ) ≤ (D_switch N : ℝ) :=
    (Real.one_le_rpow hN1_r (by linarith only [hθ])).trans hDs_lo
  have hDs1 : 1 ≤ D_switch N := by exact_mod_cast hDs1_r
  have hDs_le_fl : D_switch N ≤ ⌊(N : ℝ) ^ θ_switch⌋₊ := Nat.le_floor hDs_hi
  have hwf_lift : IsOddWellFactorable ((N : ℝ) ^ θ_switch) (lamPlus N) :=
    ⟨isWellFactorable_mono hDs1_r hDs_hi hwf.1, hwf.2⟩
  have hrem_eq :
      (∑ d ∈ Finset.Icc 1 (D_switch N),
        lamPlus N d *
          ∑ b ∈ triprimeDecoupledBoxes (Dfn N) N,
            triprimeDecoupledDiscrepancy (Dfn N) N b d) =
      (∑ d ∈ Finset.Icc 1 ⌊(N : ℝ) ^ θ_switch⌋₊,
        lamPlus N d *
          ∑ b ∈ triprimeDecoupledBoxes (Dfn N) N,
            triprimeDecoupledDiscrepancy (Dfn N) N b d) := by
    refine Finset.sum_subset (Finset.Icc_subset_Icc_right hDs_le_fl) fun d hd hnot => ?_
    rcases Finset.mem_Icc.mp hd with ⟨hd1, _⟩
    have hgt_nat : D_switch N < d := by
      by_contra hle
      exact hnot (Finset.mem_Icc.mpr ⟨hd1, not_lt.mp hle⟩)
    have hzero : lamPlus N d = 0 := hwf.1.1 d (Or.inr (Nat.cast_lt.mpr hgt_nat))
    rw [hzero, zero_mul]
  have hrem_hi :
      (∑ d ∈ Finset.Icc 1 (D_switch N),
        lamPlus N d *
          ∑ b ∈ triprimeDecoupledBoxes (Dfn N) N,
            triprimeDecoupledDiscrepancy (Dfn N) N b d) ≤ E_switch_rem N := by
    rw [hrem_eq]
    exact (le_abs_self _).trans (hbfi (lamPlus N) hwf_lift)
  -- Decoupled switched-triprime upper bound:
  have hT_dec := siftedTriprimeShifts_card_le_decoupledMain_add_discrepancy
    (z := Dfn N) (D := Dfn N) (N := N) hDs1 (lamPlus N) hlam_nn hlam_pr
  have hT_hi :
      ((siftedTriprimeShifts (Dfn N) (Dfn N) N).card : ℝ) ≤
        (1 / 2000 : ℝ) * twinSieveScale C₂ N +
          (2 / (θ_switch - ε)) *
            (triprimeSimpsonAntideriv (1 / 3) - triprimeSimpsonAntideriv (27 / 100)) *
            twinSieveScale C₂ N +
          E_switch_main N + E_switch_rem N := by
    dsimp [Dfn] at hT_dec htri_unc_lt hrem_hi ⊢
    linarith only [hT_dec, htri_unc_lt, hsw_main, hrem_hi]
  -- Smooth-modulus Type-II dispersion with asymmetric boxes eliminated:
  have havg_all := hswap_fn (η_shift N) hlong_pos
  have h1log_nn : 0 ≤ 1 + Real.log (N : ℝ) :=
    add_nonneg zero_le_one (Real.log_nonneg hN1_r)
  let C_dyadN : ℝ := (2 : ℝ) ^ 19 * (1 + Real.log (N : ℝ)) ^ (2 * 9)
  have hCdN_nn : 0 ≤ C_dyadN := mul_nonneg hCd (pow_nonneg h1log_nn _)
  have hsqrt_CdN : Real.sqrt C_dyadN = Real.sqrt ((2 : ℝ) ^ 19) * (1 + Real.log (N : ℝ)) ^ 9 := by
    dsimp [C_dyadN]
    rw [Real.sqrt_mul hCd]
    congr 1
    have hpow2 : (1 + Real.log (N : ℝ)) ^ (2 * 9) = ((1 + Real.log (N : ℝ)) ^ 9) ^ 2 := by
      rw [mul_comm, pow_mul]
    rw [hpow2, Real.sqrt_sq (pow_nonneg h1log_nn _)]
  have hbox_cond : ∀ b ∈ subBVFineBoxes N,
      1 ≤ concreteU₂ N b ∧ 2 ≤ concreteV₂ N b ∧
        R_scale (10 / 100) N ≤ concreteV₂ N b - concreteV₁ N b ∧
        (concreteU₂ N b : ℝ) ≤ C_dyadN * ((concreteU₂ N b - concreteU₁ N b : ℕ) : ℝ) := by
    intro b hb
    rcases hfineN b hb with ⟨h1, h12, _, _, _, hV2, _, _, _, hEV, hdy, _⟩
    exact ⟨h1.trans h12, hV2, hEV, hdy⟩
  have htypeII_abs := abs_vaughanTypeIISmoothBoxFiberSum_le_of_residueAvg
    (subBVFineBoxes N) (z := Dfn N) (E₀ := R_scale (10 / 100) N)
    (U₀ := subBVCutoff N) (V₀ := subBVCutoff N)
    (one_le_R_scale (10 / 100) N) hCdN_nn hη0
    (concreteU₁ N) (concreteU₂ N) (concreteV₁ N) (concreteV₂ N) hbox_cond havg_all
  rw [Finset.sum_add_distrib] at htypeII_abs
  have hoff_sum_le :
      (∑ b ∈ subBVFineBoxes N,
        2 * Real.sqrt C_dyadN * Real.sqrt (Real.sqrt (η₄ N)) *
          (1 + Real.log ((R_scale (10 / 100) N : ℕ) : ℝ)) *
          ((concreteU₂ N b - concreteU₁ N b : ℕ) : ℝ) *
          ((concreteV₂ N b - concreteV₁ N b : ℕ) : ℝ) *
          Real.sqrt ((1 + Real.log (concreteU₂ N b : ℝ)) ^ 3)) ≤
        2 * Real.sqrt ((2 : ℝ) ^ 19) * 1 * Real.sqrt (Real.sqrt (η₄ N)) *
          (N : ℝ) * (1 + Real.log (N : ℝ)) ^ (1 + 9) *
          (1 + Real.log ((R_scale (10 / 100) N : ℕ) : ℝ)) *
          Real.sqrt ((1 + Real.log (N : ℝ)) ^ 3) := by
    have h1logE_nn : 0 ≤ 1 + Real.log ((R_scale (10 / 100) N : ℕ) : ℝ) :=
      add_nonneg zero_le_one
        (Real.log_nonneg (Nat.one_le_cast.mpr (one_le_R_scale (10 / 100) N)))
    calc
      (∑ b ∈ subBVFineBoxes N,
        2 * Real.sqrt C_dyadN * Real.sqrt (Real.sqrt (η₄ N)) *
          (1 + Real.log ((R_scale (10 / 100) N : ℕ) : ℝ)) *
          ((concreteU₂ N b - concreteU₁ N b : ℕ) : ℝ) *
          ((concreteV₂ N b - concreteV₁ N b : ℕ) : ℝ) *
          Real.sqrt ((1 + Real.log (concreteU₂ N b : ℝ)) ^ 3))
          ≤ ∑ b ∈ subBVFineBoxes N,
              (2 * Real.sqrt C_dyadN * Real.sqrt (Real.sqrt (η₄ N)) *
                (1 + Real.log ((R_scale (10 / 100) N : ℕ) : ℝ)) *
                Real.sqrt ((1 + Real.log (N : ℝ)) ^ 3)) *
                (((concreteU₂ N b - concreteU₁ N b : ℕ) : ℝ) *
                  ((concreteV₂ N b - concreteV₁ N b : ℕ) : ℝ)) := by
            refine Finset.sum_le_sum fun b hb => ?_
            rcases hfineN b hb with ⟨h1, h12, hUleN, _, _, _, _, _, _, _, _, _⟩
            have hU2_1 : 1 ≤ concreteU₂ N b := h1.trans h12
            have h1logU_nn : 0 ≤ 1 + Real.log (concreteU₂ N b : ℝ) :=
              add_nonneg zero_le_one (Real.log_nonneg (Nat.one_le_cast.mpr hU2_1))
            have hlogU_le : 1 + Real.log (concreteU₂ N b : ℝ) ≤ 1 + Real.log (N : ℝ) := by
              linarith [Real.log_le_log (Nat.cast_pos.mpr hU2_1) (Nat.cast_le.mpr hUleN)]
            have hsqrt_le : Real.sqrt ((1 + Real.log (concreteU₂ N b : ℝ)) ^ 3) ≤
                Real.sqrt ((1 + Real.log (N : ℝ)) ^ 3) :=
              Real.sqrt_le_sqrt (pow_le_pow_left₀ h1logU_nn hlogU_le 3)
            calc
              2 * Real.sqrt C_dyadN * Real.sqrt (Real.sqrt (η₄ N)) *
                  (1 + Real.log ((R_scale (10 / 100) N : ℕ) : ℝ)) *
                  ((concreteU₂ N b - concreteU₁ N b : ℕ) : ℝ) *
                  ((concreteV₂ N b - concreteV₁ N b : ℕ) : ℝ) *
                  Real.sqrt ((1 + Real.log (concreteU₂ N b : ℝ)) ^ 3)
                  = (2 * Real.sqrt C_dyadN * Real.sqrt (Real.sqrt (η₄ N)) *
                      (1 + Real.log ((R_scale (10 / 100) N : ℕ) : ℝ)) *
                      (((concreteU₂ N b - concreteU₁ N b : ℕ) : ℝ) *
                        ((concreteV₂ N b - concreteV₁ N b : ℕ) : ℝ))) *
                      Real.sqrt ((1 + Real.log (concreteU₂ N b : ℝ)) ^ 3) := by ring
              _ ≤ (2 * Real.sqrt C_dyadN * Real.sqrt (Real.sqrt (η₄ N)) *
                      (1 + Real.log ((R_scale (10 / 100) N : ℕ) : ℝ)) *
                      (((concreteU₂ N b - concreteU₁ N b : ℕ) : ℝ) *
                        ((concreteV₂ N b - concreteV₁ N b : ℕ) : ℝ))) *
                      Real.sqrt ((1 + Real.log (N : ℝ)) ^ 3) :=
                    mul_le_mul_of_nonneg_left hsqrt_le (by positivity)
              _ = (2 * Real.sqrt C_dyadN * Real.sqrt (Real.sqrt (η₄ N)) *
                    (1 + Real.log ((R_scale (10 / 100) N : ℕ) : ℝ)) *
                    Real.sqrt ((1 + Real.log (N : ℝ)) ^ 3)) *
                    (((concreteU₂ N b - concreteU₁ N b : ℕ) : ℝ) *
                      ((concreteV₂ N b - concreteV₁ N b : ℕ) : ℝ)) := by ring
      _ = (2 * Real.sqrt C_dyadN * Real.sqrt (Real.sqrt (η₄ N)) *
            (1 + Real.log ((R_scale (10 / 100) N : ℕ) : ℝ)) *
            Real.sqrt ((1 + Real.log (N : ℝ)) ^ 3)) *
            ∑ b ∈ subBVFineBoxes N,
              ((concreteU₂ N b - concreteU₁ N b : ℕ) : ℝ) *
                ((concreteV₂ N b - concreteV₁ N b : ℕ) : ℝ) := (Finset.mul_sum _ _ _).symm
      _ ≤ (2 * Real.sqrt C_dyadN * Real.sqrt (Real.sqrt (η₄ N)) *
            (1 + Real.log ((R_scale (10 / 100) N : ℕ) : ℝ)) *
            Real.sqrt ((1 + Real.log (N : ℝ)) ^ 3)) *
            ((1 : ℝ) * (N : ℝ) * (1 + Real.log (N : ℝ)) ^ 1) :=
          mul_le_mul_of_nonneg_left hmassN (by positivity)
      _ = 2 * Real.sqrt ((2 : ℝ) ^ 19) * 1 * Real.sqrt (Real.sqrt (η₄ N)) *
            (N : ℝ) * (1 + Real.log (N : ℝ)) ^ (1 + 9) *
            (1 + Real.log ((R_scale (10 / 100) N : ℕ) : ℝ)) *
            Real.sqrt ((1 + Real.log (N : ℝ)) ^ 3) := by
          rw [hsqrt_CdN, pow_add]; ring
  -- Exact 6-term Vaughan–Hyperbola identity + Crossing-Collar Regime-II identity:
  have hexact := sum_siftedTwinCandidates_liouville_exact_vaughan_hyperbola
    (Dfn N) (R_scale (10 / 100) N) (subBVCutoff N) (subBVCutoff N) (Dfn N) N
    hD2_N hU₀1 hU₀D hV₀1 (subBVFineBoxes N)
    (concreteU₁ N) (concreteU₂ N) (concreteV₁ N) (concreteV₂ N) hbox_sub hbox_disj
  have hcollar := oddRegimeIIVonMangoldtSum_eq_crossingCollarRegimeIISum
    (Dfn N) (Dfn N) N (one_le_R_scale (10 / 100) N)
  have htypeI_hi : vaughanTypeIOddSmoothSum (Dfn N) (R_scale (10 / 100) N)
      (subBVCutoff N) (subBVCutoff N) (Dfn N) N ≤ (1 / 1000 : ℝ) * twinSieveScale C₂ N :=
    (le_abs_self _).trans htypeI_lt.le
  have htypeII_box_hi :
      vaughanTypeIISmoothBoxFiberSum (Dfn N) (R_scale (10 / 100) N)
        (subBVCutoff N) (subBVCutoff N) (subBVFineBoxes N)
        (concreteU₁ N) (concreteU₂ N) (concreteV₁ N) (concreteV₂ N) ≤
        (3 / 2000 : ℝ) * twinSieveScale C₂ N := by
    have h1 := (le_abs_self _).trans htypeII_abs
    linarith only [h1, hdiag_lt, hoff_sum_le, hoff_lt]
  have hlog_hi := (le_abs_self _).trans hlog_lt.le
  have hunc_hi := (le_abs_self _).trans hunc_lt.le
  have hpp_lo := (abs_lt.mp hpp_lt).1
  have hcast_sum :
      ((∑ p ∈ siftedTwinCandidates (Dfn N) (Dfn N) N, liouvilleSign (p + 2) : ℤ) : ℝ) =
        ∑ p ∈ siftedTwinCandidates (Dfn N) (Dfn N) N, (liouvilleSign (p + 2) : ℝ) := by
    push_cast; rfl
  have hliouv_upper :
      ((∑ p ∈ siftedTwinCandidates (Dfn N) (Dfn N) N, liouvilleSign (p + 2) : ℤ) : ℝ) +
          E_disc N + 2 * (E_switch_main N + E_switch_rem N) ≤
        (6 / 1000 : ℝ) * twinSieveScale C₂ N := by
    rw [hcast_sum, hexact, hcollar]
    dsimp [Dfn] at htypeI_hi htypeII_box_hi hlog_hi hunc_hi hpp_lo ⊢
    linarith only [htypeI_hi, htypeII_box_hi, hlog_hi, hunc_hi, hpp_lo, hbud]
  have hW_nn : 0 ≤ twinSieveScale C₂ N := by
    unfold twinSieveScale
    exact div_nonneg (by positivity) (sq_nonneg _)
  have h2T : 2 * ((siftedTriprimeShifts (Dfn N) (Dfn N) N).card : ℝ) ≤
      (1 / 1000 : ℝ) * twinSieveScale C₂ N +
        (4 / (θ_switch - ε)) *
          (triprimeSimpsonAntideriv (1 / 3) - triprimeSimpsonAntideriv (27 / 100)) *
          twinSieveScale C₂ N +
        2 * (E_switch_main N + E_switch_rem N) := by
    have hrew :
        2 * ((2 / (θ_switch - ε)) *
          (triprimeSimpsonAntideriv (1 / 3) - triprimeSimpsonAntideriv (27 / 100)) *
          twinSieveScale C₂ N) =
        (4 / (θ_switch - ε)) *
          (triprimeSimpsonAntideriv (1 / 3) - triprimeSimpsonAntideriv (27 / 100)) *
          twinSieveScale C₂ N := by ring
    dsimp [Dfn] at hT_hi ⊢
    linarith only [hT_hi, hrew]
  have hnet_eps : (9 / 1000 : ℝ) ≤
      (pascadiBuchstabDensity (27 / 100) - 4 * ε) -
        (4 / (θ_switch - ε)) *
          (triprimeSimpsonAntideriv (1 / 3) - triprimeSimpsonAntideriv (27 / 100)) := by
    linarith only [hnet_pos, hε_hi]
  have hmargin_W : (9 / 1000 : ℝ) * twinSieveScale C₂ N ≤
      ((pascadiBuchstabDensity (27 / 100) - 4 * ε) -
        (4 / (θ_switch - ε)) *
          (triprimeSimpsonAntideriv (1 / 3) - triprimeSimpsonAntideriv (27 / 100))) *
        twinSieveScale C₂ N :=
    mul_le_mul_of_nonneg_right hnet_eps hW_nn
  dsimp [Dfn] at hcand_hi h2T hliouv_upper ⊢
  linarith only [hcand_hi, h2T, hliouv_upper, hmargin_W]

end TruthMines.TwinPrimeParityBarrier
