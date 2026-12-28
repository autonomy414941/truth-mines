module

public import TruthMines.Results.TuranPowerSum.CertAssembly

/-!
# Unconditional Uniform Lower Bound `R_n ≥ 101 / 200` and `C_42 ≥ 101 / 200`

Combines the analytic first-escape, Newton-sum, discrete Gronwall, Apollonius circle, and
three-disk Cauchy–Schwarz theory (`Definitions`..`DiskSeparation`), the soundness of the
fixed-point interval evaluator (`CertSoundness`), four `v`-complement root-pruning checks, and
the sixteen pure-kernel `decide +kernel` certificate shards (`CertShard00`..`CertShard15`) to
prove:

* `no_escapeData`: no `EscapeData` witness can exist at `q = 101 / 200`, `r = 139 / 200`;
* `maxPowerSum_gt_101_200`: for every `n ≥ 1` and `z : Fin n → ℂ` with `z_0 = 1`,
  `101 / 200 < max_{1 ≤ k ≤ n} ‖∑_i z_i^k‖`;
* `maxPowerSum_gt_101_200_of_maxCoordNorm`: for every `n ≥ 1` and `z : Fin n → ℂ` with
  `max_i ‖z_i‖ = 1`, `101 / 200 < max_{1 ≤ k ≤ n} ‖∑_i z_i^k‖`;
* `turanR_ge_101_200`: `101 / 200 ≤ R_n` uniformly for all `n ≥ 1`;
* `turanC42_ge_101_200`: `101 / 200 ≤ C_42 = limsup_{n → ∞} R_n`.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.TuranPowerSum

/-! ### Four `v`-Complement Root-Pruning Checks (`v ∈ [0, 3/8] ∪ [5/8, 1]`) -/

private theorem vComp0_pruned :
    evalOuter mkEvalCtx ⟨0, SC⟩ ⟨0, SC⟩ ⟨0, SC⟩ ⟨0, 17179869184⟩ = .pruned := by
  decide +kernel

private theorem vComp1_pruned :
    evalOuter mkEvalCtx ⟨0, SC⟩ ⟨0, SC⟩ ⟨0, SC⟩ ⟨17179869184, 25769803776⟩ = .pruned := by
  decide +kernel

private theorem vComp2_pruned :
    evalOuter mkEvalCtx ⟨0, SC⟩ ⟨0, SC⟩ ⟨0, SC⟩ ⟨42949672960, 51539607552⟩ = .pruned := by
  decide +kernel

private theorem vComp3_pruned :
    evalOuter mkEvalCtx ⟨0, SC⟩ ⟨0, SC⟩ ⟨0, SC⟩ ⟨51539607552, SC⟩ = .pruned := by
  decide +kernel

private theorem unitIv_in01 : Iv.in01 ⟨0, SC⟩ := by
  unfold Iv.in01 SC; decide

/-- Every `EscapeData` witness has `v ∈ [3/8, 5/8]`. -/
private theorem v_in_active {n : ℕ} {hn : 1 ≤ n} {z : Fin n → ℂ}
    (E : EscapeData hn z) :
    inIv ⟨25769803776, 42949672960⟩ E.v := by
  have hu : inIv ⟨0, SC⟩ (E.t / tMaxVal) := by
    have htMax_pos : 0 < tMaxVal := by unfold tMaxVal; norm_num
    unfold inIv; simp only [Int.cast_zero, zero_div, div_self SC_ne_zero]
    exact ⟨div_nonneg E.t_pos.le htMax_pos.le, (div_le_one htMax_pos).2 E.t_lt_max.le⟩
  have hw : inIv ⟨0, SC⟩ E.w := by
    unfold inIv; simp only [Int.cast_zero, zero_div, div_self SC_ne_zero]
    exact E.w_mem
  have hrho : inIv ⟨0, SC⟩ E.rho := by
    unfold inIv; simp only [Int.cast_zero, zero_div, div_self SC_ne_zero]
    exact E.rho_mem
  have hv0 : 0 ≤ E.v := E.v_pos.le
  have hv1 : E.v ≤ (SC : ℝ) / (SC : ℝ) := by
    rw [div_self SC_ne_zero]; exact E.v_le_s.trans E.s_le_one
  have hlo : ((25769803776 : Int) : ℝ) / (SC : ℝ) ≤ E.v := by
    by_contra hlt; push Not at hlt
    by_cases hq1 : E.v ≤ ((17179869184 : Int) : ℝ) / (SC : ℝ)
    · have hvC : inIv ⟨0, 17179869184⟩ E.v := ⟨by simpa using hv0, hq1⟩
      exact (evalOuter_sound E unitIv_in01 unitIv_in01 unitIv_in01 hu hw hrho hvC).1 vComp0_pruned
    · have hvC : inIv ⟨17179869184, 25769803776⟩ E.v := ⟨le_of_not_ge hq1, hlt.le⟩
      exact (evalOuter_sound E unitIv_in01 unitIv_in01 unitIv_in01 hu hw hrho hvC).1 vComp1_pruned
  have hhi : E.v ≤ ((42949672960 : Int) : ℝ) / (SC : ℝ) := by
    by_contra hgt; push Not at hgt
    by_cases hq3 : ((51539607552 : Int) : ℝ) / (SC : ℝ) ≤ E.v
    · have hvC : inIv ⟨51539607552, SC⟩ E.v := ⟨hq3, hv1⟩
      exact (evalOuter_sound E unitIv_in01 unitIv_in01 unitIv_in01 hu hw hrho hvC).1 vComp3_pruned
    · have hvC : inIv ⟨42949672960, 51539607552⟩ E.v := ⟨hgt.le, le_of_not_ge hq3⟩
      exact (evalOuter_sound E unitIv_in01 unitIv_in01 unitIv_in01 hu hw hrho hvC).1 vComp2_pruned
  exact ⟨hlo, hhi⟩

/-! ### Sixteen-Shard Exhaustive Exclusion of `EscapeData` -/

/-- No `EscapeData` witness can exist at `q = 101 / 200`, `r = 139 / 200`. -/
theorem no_escapeData {n : ℕ} {hn : 1 ≤ n} {z : Fin n → ℂ}
    (E₀ : EscapeData hn z) : False := by
  obtain ⟨z', E, him⟩ := exists_escapeData_im_nonneg hn E₀
  have hv : inIv ⟨25769803776, 42949672960⟩ E.v := v_in_active E
  have hv_min : (1000000000 : Int) ≤ (⟨25769803776, 42949672960⟩ : Iv).lo := by decide
  have hw : inIv ⟨0, SC⟩ E.w := by
    unfold inIv; simp only [Int.cast_zero, zero_div, div_self SC_ne_zero]; exact E.w_mem
  have hrho : inIv ⟨0, SC⟩ E.rho := by
    unfold inIv; simp only [Int.cast_zero, zero_div, div_self SC_ne_zero]; exact E.rho_mem
  set u := E.t / tMaxVal
  have htMax_pos : 0 < tMaxVal := by unfold tMaxVal; norm_num
  have hu0 : ((0 : Int) : ℝ) / (SC : ℝ) ≤ u := by
    simpa using div_nonneg E.t_pos.le htMax_pos.le
  have hu16 : u ≤ ((68719476736 : Int) : ℝ) / (SC : ℝ) := by
    have : ((68719476736 : Int) : ℝ) / (SC : ℝ) = 1 := by unfold SC; norm_num
    rw [this]; exact (div_le_one htMax_pos).2 E.t_lt_max.le
  have runShard : ∀ {lo hi : Int},
      Iv.in01 ⟨lo, hi⟩ →
      (lo : ℝ) / (SC : ℝ) ≤ u → u ≤ (hi : ℝ) / (SC : ℝ) →
      BoxExcluded ⟨lo, hi⟩ ⟨0, SC⟩ ⟨0, SC⟩ ⟨25769803776, 42949672960⟩ →
      False := by
    intro lo hi h01 hlo hhi hexcl
    exact hexcl E him h01 unitIv_in01 unitIv_in01 hv_min ⟨hlo, hhi⟩ hw hrho hv
  by_cases h1 : u ≤ ((4294967296 : Int) : ℝ) / (SC : ℝ)
  · exact runShard (by unfold Iv.in01 SC; decide) hu0 h1 shard00_excluded
  · by_cases h2 : u ≤ ((8589934592 : Int) : ℝ) / (SC : ℝ)
    · exact runShard (by unfold Iv.in01 SC; decide) (le_of_not_ge h1) h2 shard01_excluded
    · by_cases h3 : u ≤ ((12884901888 : Int) : ℝ) / (SC : ℝ)
      · exact runShard (by unfold Iv.in01 SC; decide) (le_of_not_ge h2) h3 shard02_excluded
      · by_cases h4 : u ≤ ((17179869184 : Int) : ℝ) / (SC : ℝ)
        · exact runShard (by unfold Iv.in01 SC; decide) (le_of_not_ge h3) h4 shard03_excluded
        · by_cases h5 : u ≤ ((21474836480 : Int) : ℝ) / (SC : ℝ)
          · exact runShard (by unfold Iv.in01 SC; decide) (le_of_not_ge h4) h5 shard04_excluded
          · by_cases h6 : u ≤ ((25769803776 : Int) : ℝ) / (SC : ℝ)
            · exact runShard (by unfold Iv.in01 SC; decide) (le_of_not_ge h5) h6 shard05_excluded
            · by_cases h7 : u ≤ ((30064771072 : Int) : ℝ) / (SC : ℝ)
              · exact runShard (by unfold Iv.in01 SC; decide) (le_of_not_ge h6) h7 shard06_excluded
              · by_cases h8 : u ≤ ((34359738368 : Int) : ℝ) / (SC : ℝ)
                · exact runShard (by unfold Iv.in01 SC; decide) (le_of_not_ge h7) h8 shard07_excluded
                · by_cases h9 : u ≤ ((38654705664 : Int) : ℝ) / (SC : ℝ)
                  · exact runShard (by unfold Iv.in01 SC; decide) (le_of_not_ge h8) h9 shard08_excluded
                  · by_cases h10 : u ≤ ((42949672960 : Int) : ℝ) / (SC : ℝ)
                    · exact runShard (by unfold Iv.in01 SC; decide) (le_of_not_ge h9) h10 shard09_excluded
                    · by_cases h11 : u ≤ ((47244640256 : Int) : ℝ) / (SC : ℝ)
                      · exact runShard (by unfold Iv.in01 SC; decide) (le_of_not_ge h10) h11 shard10_excluded
                      · by_cases h12 : u ≤ ((51539607552 : Int) : ℝ) / (SC : ℝ)
                        · exact runShard (by unfold Iv.in01 SC; decide) (le_of_not_ge h11) h12 shard11_excluded
                        · by_cases h13 : u ≤ ((55834574848 : Int) : ℝ) / (SC : ℝ)
                          · exact runShard (by unfold Iv.in01 SC; decide) (le_of_not_ge h12) h13 shard12_excluded
                          · by_cases h14 : u ≤ ((60129542144 : Int) : ℝ) / (SC : ℝ)
                            · exact runShard (by unfold Iv.in01 SC; decide) (le_of_not_ge h13) h14 shard13_excluded
                            · by_cases h15 : u ≤ ((64424509440 : Int) : ℝ) / (SC : ℝ)
                              · exact runShard (by unfold Iv.in01 SC; decide) (le_of_not_ge h14) h15 shard14_excluded
                              · exact runShard (by unfold Iv.in01 SC; decide) (le_of_not_ge h15) hu16 shard15_excluded

/-! ### Main Theorems on Pure Power Sums, `R_n`, and `C_42` -/

/-- **Strict Power-Sum Lower Bound for Normalized Complex Tuples (`z_0 = 1`)**:
for every `n ≥ 1` and every `z : Fin n → ℂ` with `z_0 = 1`, there exists `1 ≤ k ≤ n`
with `‖∑_{i=0}^{n-1} z_i^k‖ > 101 / 200`. -/
theorem maxPowerSum_gt_101_200 {n : ℕ} (hn : 1 ≤ n) (z : Fin n → ℂ)
    (hz0 : z ⟨0, hn⟩ = 1) :
    (101 / 200 : ℝ) < maxPowerSum hn z := by
  by_contra hle
  push Not at hle
  have hS : ∀ l ∈ Finset.Icc 1 n, ‖powerSum z l‖ ≤ qVal := by
    intro l hl
    obtain ⟨hl1, hln⟩ := Finset.mem_Icc.1 hl
    have h1 := (norm_powerSum_le_maxPowerSum hn z hl1 hln).trans hle
    simpa [qVal] using h1
  obtain ⟨E⟩ := nonempty_escapeData hn z hz0 hS
  exact no_escapeData E

/-- **Strict Power-Sum Lower Bound under Unit Maximum Coordinate Modulus (`max_i ‖z_i‖ = 1`)**:
for every `n ≥ 1` and every `z : Fin n → ℂ` with `max_i ‖z_i‖ = 1`,
`101 / 200 < max_{1 ≤ k ≤ n} ‖∑_{i=0}^{n-1} z_i^k‖`. -/
theorem maxPowerSum_gt_101_200_of_maxCoordNorm {n : ℕ} (hn : 1 ≤ n) (z : Fin n → ℂ)
    (hz : maxCoordNorm hn z = 1) :
    (101 / 200 : ℝ) < maxPowerSum hn z := by
  obtain ⟨w, hw0, -, hwm⟩ := exists_normalized_tuple hn z hz
  rw [← hwm]
  exact maxPowerSum_gt_101_200 hn w hw0

/-- **Uniform World-Record Lower Bound on Turán's Minimax Constant `R_n`**:
for every integer `n ≥ 1`, `101 / 200 ≤ R_n ≤ 1`. -/
theorem turanR_ge_101_200 (n : ℕ) (hn : 1 ≤ n) :
    (101 / 200 : ℝ) ≤ turanR n hn :=
  le_turanR_of_normalized_strict hn fun z hz0 _ => maxPowerSum_gt_101_200 hn z hz0

/-- **World-Record Lower Bound on Turán's Asymptotic Pure Power-Sum Constant `C_42`**
(Turán 1953/1984; Erdős Problem #519; `teorth/optimizationproblems` Constant `42a`):
`101 / 200 ≤ C_42 = limsup_{n → ∞} R_n`. -/
theorem turanC42_ge_101_200 :
    (101 / 200 : ℝ) ≤ turanC42 :=
  le_turanC42_of_forall_le_turanR turanR_ge_101_200

/-- Universal upper bound `C_42 ≤ 1` confirming finiteness and non-degeneracy of `turanC42`. -/
theorem turanC42_le_one : turanC42 ≤ 1 := by
  unfold turanC42
  refine Filter.limsup_le_of_le ?_ ?_
  · refine ⟨0, fun y hy => ?_⟩
    rcases Filter.eventually_atTop.1 (Filter.eventually_map.1 hy) with ⟨N, hN⟩
    have h1 := hN (max 1 N) (le_max_right 1 N)
    have hm1 : 1 ≤ max 1 N := le_max_left 1 N
    simp only [hm1, ↓reduceDIte] at h1
    exact ((by norm_num : (0 : ℝ) ≤ 101 / 200).trans (turanR_ge_101_200 _ hm1)).trans h1
  · filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    simp only [hn, ↓reduceDIte]
    exact turanR_le_one hn

end TruthMines.TuranPowerSum
