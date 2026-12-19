import TruthMines.LonelyRunnerCodimensionThree.Questions

set_option autoImplicit false

/-!
# Endpoint `1 / 4`, Universal `k = 2`, Simultaneous-Pinch Collinearity & Full-Spectrum Bridge

This module consolidates the full-spectrum reduction of `CodimensionThreeSubtorusSpectrumConjecture`
(`∀ n ≥ 4, S_{n - 3}(𝕋^n) = S_1(𝕋^4)`) and `FiveRunnerAccumulationPointConjecture`
(`acc(S_1(𝕋^5)) = S_1(𝕋^4)`) across `[0, 1 / 2]`:

1. **Endpoint `D = 1 / 4` & Universal `k = 2` Realizations
   (`quarter_mem_lonelyRunnerSpectrum_one_four`,
   `two_div_two_mul_even_mem_lonelyRunnerSpectrum_one_four`,
   `lonelyRunnerSpectrum_one_four_subset_codim_three`)**:
   Explicitly realizes `1 / 4 ∈ S_1(𝕋^4)` via speeds `(1, 2, 3, 3)`, proves that every even modulus
   `N = 2 + 2 * kp` (`1 ≤ kp`) satisfies `2 / (2 * N) ∈ S_1(𝕋^4)`, and proves the reverse inclusion
   `S_1(𝕋^4) ⊆ S_{n - 3}(𝕋^n)` for all `n ≥ 4`.
2. **Simultaneous-Pinch Antitonicity & Multi-Column Detuning Collinearity
   (`fourColCompression_std_simultaneous_pinch_antitone`,
   `simultaneous_pinch_detuning_collinear`)**:
   Resolves interior slices `kp < j < N - kp` where *both* coordinates simultaneously pinch
   (`distInt (j * Q 0 / N) = kp / N` and `distInt (j * Q 1 / N) = kp / N`, such as
   `N = 15, kp = 5, k = 5, Q = (5, 5)` at `j = 7` or `N = 11, kp = 3, k = 5, Q = (2, 2)` at `j = 4`),
   proving `(σ_0 W_0) * (σ_1 W_1) ≤ 0` on every admissible `4`-column compression and pairwise
   collinearity `det2Int W_{i₁} W_{i₂} = 0` across all positive transverse columns of `C₂`.
3. **Switched Unimodular Surjective `4`-Column Realization
   (`unimodular_switched_fourCol_surjective_realization`)**:
   Constructs surjective unimodular `4`-column realizations `fourColCompression A' N q' Q' ![d, b] ![e, c]`
   (`Int.gcd A' N = 1`, `d * c - e * b = 1`) whose column-sublattice parity coset coincides with
   `fullParityCoset`, covering non-unimodular tangential determinants `ds > 1` (e.g.
   `N = 20, kp = 7, k = 6, ds = 4`) and multi-prime switched facets.
4. **Master Full-Spectrum Induction & Interval-Splitting Wrapper
   (`HnfTileRealizationBridge`, `codimensionThreeSubtorusSpectrumConjecture_of_hnfTileBridge`,
   `fiveRunnerAccumulationPointConjecture_of_hnfTileBridge`)**:
   Combines strong induction on `n ≥ 4`, free-coordinate dropping, `TopBandStabilization` on
   `(1 / 4, 1 / 2]`, `D = 1 / 4`, `D = 0`, `k = 1`, and `k = 2` to reduce both headline conjectures
   across all `[0, 1 / 2]` to `HnfTileRealizationBridge` taking the complete output of
   `exists_primitive_hnf_two_tangential_tile_3d` at `3 ≤ k < 2 * kp`.
-/

namespace TruthMines.LonelyRunnerCodimensionThree

open scoped BigOperators
open TruthMines.LonelyRunnerSpectralGap

/-! ### Section 1: Endpoint `1 / 4 ∈ S_1(𝕋^4)`, Universal `k = 2`, and `S_1(𝕋^4) ⊆ S_{n - 3}(𝕋^n)` -/

/-- `1 / 4 ∈ S_1(𝕋^4)` witnessed explicitly by speeds `(1, 2, 3, 3)` at `t = 1 / 4`. -/
theorem quarter_mem_lonelyRunnerSpectrum_one_four :
    (1 : ℝ) / 4 ∈ lonelyRunnerSpectrum 1 4 := by
  let u : Fin 1 → Fin 4 → ℤ := fun _ ↦ ![1, 2, 3, 3]
  have hlin : LinearIndependent ℝ (fun r : Fin 1 ↦ fun i : Fin 4 ↦ (u r i : ℝ)) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc r
    fin_cases r
    have h0 := congrArg (fun f : Fin 4 → ℝ ↦ f 0) hc
    simpa [u] using h0
  have hdim : IsSubtorusOfDim 1 4 (subtorusFromGenerators u) := ⟨u, hlin, rfl⟩
  have hprop : IsProperSubtorus (subtorusFromGenerators u) := by
    rw [isProperSubtorus_subtorusFromGenerators_iff]
    intro i
    refine ⟨0, ?_⟩
    fin_cases i <;> decide
  refine ⟨subtorusFromGenerators u, hdim, hprop, ?_⟩
  apply le_antisymm
  · refine le_csInf ⟨pointCenterDist 0, 0, zero_mem_subtorusFromGenerators u, rfl⟩ ?_
    rintro _ ⟨y, ⟨α, z, hyz⟩, rfl⟩
    let t : ℝ := α 0
    have hy_dist : ∀ i : Fin 4, distInt (y i - 1 / 2) = 1 / 2 - distInt (t * (u 0 i : ℝ)) := by
      intro i
      have hyi : y i = t * (u 0 i : ℝ) + (z i : ℝ) := by
        simpa [Fin.sum_univ_one, t] using hyz i
      have hsub : y i - 1 / 2 = (t * (u 0 i : ℝ) - 1 / 2) + (z i : ℝ) := by linarith
      rw [hsub, distInt_add_int, distInt_sub_half]
    suffices hex : ∃ i : Fin 4, distInt (t * (u 0 i : ℝ)) ≤ 1 / 4 by
      rcases hex with ⟨i, hi⟩
      have hle_pcd : distInt (y i - 1 / 2) ≤ pointCenterDist y := le_pointCenterDist y i
      rw [hy_dist i] at hle_pcd
      linarith
    let f : ℝ := Int.fract t
    have hf0 : 0 ≤ f := Int.fract_nonneg t
    have hf1 : f < 1 := Int.fract_lt_one t
    have ht_eq : (⌊t⌋ : ℝ) + f = t := Int.floor_add_fract t
    have hd1 : distInt (t * (u 0 0 : ℝ)) = min f (1 - f) := by
      have h1 : t * (u 0 0 : ℝ) = f + (⌊t⌋ : ℝ) := by dsimp [u]; push_cast; linarith
      rw [h1, distInt_add_int]
      unfold distInt
      rw [Int.fract_eq_iff.mpr ⟨hf0, hf1, ⟨0, by push_cast; ring⟩⟩]
    have hd2 : distInt (t * (u 0 1 : ℝ)) = distInt (2 * f) := by
      have h2 : t * (u 0 1 : ℝ) = 2 * f + (((2 * ⌊t⌋ : ℤ) : ℝ)) := by
        dsimp [u]; push_cast; linarith
      rw [h2, distInt_add_int]
    have hd3 : distInt (t * (u 0 2 : ℝ)) = distInt (3 * f) := by
      have h3 : t * (u 0 2 : ℝ) = 3 * f + (((3 * ⌊t⌋ : ℤ) : ℝ)) := by
        dsimp [u]; push_cast; linarith
      rw [h3, distInt_add_int]
    by_cases h_lo : f ≤ 1 / 4
    · exact ⟨0, by rw [hd1]; exact le_trans (min_le_left _ _) h_lo⟩
    · by_cases h_hi : 3 / 4 ≤ f
      · exact ⟨0, by rw [hd1]; exact le_trans (min_le_right _ _) (by linarith)⟩
      · by_cases h_38 : f ≤ 3 / 8
        · refine ⟨2, ?_⟩
          rw [hd3]
          by_cases h3f1 : 3 * f < 1
          · unfold distInt
            rw [Int.fract_eq_iff.mpr ⟨by linarith, h3f1, ⟨0, by push_cast; ring⟩⟩]
            exact le_trans (min_le_right _ _) (by linarith)
          · unfold distInt
            have hfr : Int.fract (3 * f) = 3 * f - 1 :=
              Int.fract_eq_iff.mpr ⟨by linarith, by linarith, ⟨1, by push_cast; ring⟩⟩
            rw [hfr]
            exact le_trans (min_le_left _ _) (by linarith)
        · by_cases h_58 : f < 5 / 8
          · refine ⟨1, ?_⟩
            rw [hd2]
            by_cases h2f1 : 2 * f < 1
            · unfold distInt
              rw [Int.fract_eq_iff.mpr ⟨by linarith, h2f1, ⟨0, by push_cast; ring⟩⟩]
              exact le_trans (min_le_right _ _) (by linarith)
            · unfold distInt
              have hfr : Int.fract (2 * f) = 2 * f - 1 :=
                Int.fract_eq_iff.mpr ⟨by linarith, by linarith, ⟨1, by push_cast; ring⟩⟩
              rw [hfr]
              exact le_trans (min_le_left _ _) (by linarith)
          · refine ⟨2, ?_⟩
            rw [hd3]
            by_cases h3f2 : 3 * f < 2
            · unfold distInt
              have hfr : Int.fract (3 * f) = 3 * f - 1 :=
                Int.fract_eq_iff.mpr ⟨by linarith, by linarith, ⟨1, by push_cast; ring⟩⟩
              rw [hfr]
              exact le_trans (min_le_right _ _) (by linarith)
            · unfold distInt
              have hfr : Int.fract (3 * f) = 3 * f - 2 :=
                Int.fract_eq_iff.mpr ⟨by linarith, by linarith, ⟨2, by push_cast; ring⟩⟩
              rw [hfr]
              exact le_trans (min_le_left _ _) (by linarith)
  · have hq : (1 : ℝ) / 4 = 1 / 2 - 1 / 4 := by ring
    conv_rhs => rw [hq]
    rw [subtorusCenterDist_le_iff_exists (by decide : 0 < 4) hdim]
    refine ⟨fun i ↦ (1 / 4 : ℝ) * (u 0 i : ℝ),
      ⟨fun _ ↦ (1 : ℝ) / 4, 0, fun i ↦ by simp [u]⟩, ?_⟩
    intro i
    fin_cases i
    · dsimp [u]
      have hfr : Int.fract ((1 : ℝ) / 4 * 1) = 1 / 4 :=
        Int.fract_eq_iff.mpr ⟨by norm_num, by norm_num, ⟨0, by push_cast; ring⟩⟩
      unfold distInt; push_cast; rw [hfr]; norm_num
    · dsimp [u]
      have hfr : Int.fract ((1 : ℝ) / 4 * 2) = 1 / 2 :=
        Int.fract_eq_iff.mpr ⟨by norm_num, by norm_num, ⟨0, by push_cast; ring⟩⟩
      unfold distInt; push_cast; rw [hfr]; norm_num
    · dsimp [u]
      have hfr : Int.fract ((1 : ℝ) / 4 * 3) = 3 / 4 :=
        Int.fract_eq_iff.mpr ⟨by norm_num, by norm_num, ⟨0, by push_cast; ring⟩⟩
      unfold distInt; push_cast; rw [hfr]; norm_num
    · dsimp [u]
      have hfr : Int.fract ((1 : ℝ) / 4 * 3) = 3 / 4 :=
        Int.fract_eq_iff.mpr ⟨by norm_num, by norm_num, ⟨0, by push_cast; ring⟩⟩
      unfold distInt; push_cast; rw [hfr]; norm_num

/-- Universal `k = 2` Even-Modulus Realization: for every `1 ≤ kp` and `N = 2 + 2 * kp`,
`2 / (2 * N) ∈ lonelyRunnerSpectrum 1 4`. -/
theorem two_div_two_mul_even_mem_lonelyRunnerSpectrum_one_four
    {N kp : ℤ} (hkp : 1 ≤ kp) (hN_eq : N = 2 + 2 * kp) :
    (2 : ℝ) / (2 * (N : ℝ)) ∈ lonelyRunnerSpectrum 1 4 := by
  by_cases h2 : 2 ∣ kp
  · rcases h2 with ⟨m, rfl⟩
    have hm1 : 1 ≤ m := by omega
    have hodd := one_div_two_mul_odd_mem_lonelyRunnerSpectrum_one_four hm1 (rfl : 1 + 2 * m = 1 + 2 * m)
    have hNR : (N : ℝ) = 2 * ((1 + 2 * m : ℤ) : ℝ) := by
      have : N = 2 * (1 + 2 * m) := by omega
      exact_mod_cast this
    have hpos : (0 : ℝ) < ((1 + 2 * m : ℤ) : ℝ) := by exact_mod_cast (by omega : 0 < 1 + 2 * m)
    have hrat : (2 : ℝ) / (2 * (N : ℝ)) = 1 / (2 * ((1 + 2 * m : ℤ) : ℝ)) := by
      rw [hNR]; field_simp [ne_of_gt hpos]
    rwa [hrat]
  · have hodd_kp : kp % 2 = 1 := by omega
    let m : ℤ := (kp + 1) / 2
    have hkp_m : kp = 2 * m - 1 := by omega
    have hm1 : 1 ≤ m := by omega
    have hN_4m : N = 4 * m := by omega
    by_cases hm_eq1 : m = 1
    · have hN4 : N = 4 := by omega
      subst hN4
      have hrat : (2 : ℝ) / (2 * ((4 : ℤ) : ℝ)) = 1 / 4 := by norm_num
      rw [hrat]
      exact quarter_mem_lonelyRunnerSpectrum_one_four
    · have hm2 : 2 ≤ m := by omega
      have hN_pos : 0 < N := by omega
      have hNR : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN_pos
      have hgN : Int.gcd 1 N = 1 := by simp
      let d : ℤ := 2 * m
      have hd1 : 1 ≤ d := by omega
      have hdN : d ∣ N := ⟨2, by dsimp [d]; omega⟩
      have hQ : N ∣ (1 * d + d) := ⟨1, by dsimp [d]; omega⟩
      have hslack : d * 2 ≤ N * (((kp - 1) % d) + 1) := by
        have hrem : (kp - 1) % d = 2 * m - 2 := by
          have : kp - 1 = 2 * m - 2 := by omega
          rw [this, Int.emod_eq_of_lt (by omega) (by dsimp [d]; omega)]
        rw [hrem]
        have : 1 ≤ 2 * m - 1 := by omega
        nlinarith [hN_4m]
      have hbot : (kp : ℝ) / (N : ℝ) ≤ distInt (((kp * d : ℤ) : ℝ) / (N : ℝ)) := by
        have hmul : (N : ℝ) * distInt (((kp * d : ℤ) : ℝ) / (N : ℝ)) = (d : ℝ) := by
          rw [mul_distInt_int_div_eq hN_pos]
          have hmod : (kp * d) % N = d := by
            have heq : kp * d = d + N * (m - 1) := by dsimp [d]; rw [hkp_m, hN_4m]; ring
            rw [heq, Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by omega) (by omega)]
          rw [hmod]
          have hmin : min d (N - d) = d := min_eq_left (by omega)
          exact_mod_cast hmin
        rw [div_le_iff₀ hNR, mul_comm, hmul]
        exact_mod_cast (by omega : kp ≤ d)
      have hbot' : (kp : ℝ) / (N : ℝ) ≤ distInt ((kp : ℝ) * (d : ℝ) / (N : ℝ)) := by
        simpa [Int.cast_mul] using hbot
      have hcontact : ∀ j : ℤ, kp < j → j < N - kp →
          distInt ((j * d : ℝ) / (N : ℝ)) < (kp : ℝ) / (N : ℝ) ∨
          distInt ((j * d : ℝ) / (N : ℝ)) < (kp : ℝ) / (N : ℝ) := by
        intro j hj1 hj2
        have hj_eq : j = 2 * m := by omega
        left
        have hjd : (j * d : ℝ) / (N : ℝ) = ((m : ℤ) : ℝ) := by
          rw [div_eq_iff (ne_of_gt hNR), hj_eq, hN_4m]; dsimp [d]; push_cast; ring
        rw [hjd]
        have hd_int : distInt ((m : ℤ) : ℝ) = 0 := by
          have : ((m : ℤ) : ℝ) = 0 + (m : ℝ) := by ring
          rw [this, distInt_add_int]
          unfold distInt
          rw [Int.fract_zero]; norm_num
        rw [hd_int]
        exact div_pos (by exact_mod_cast (by omega : 0 < kp)) hNR
      exact four_runner_two_divisor_spectrum_mem_of_contact
        (by decide : 1 ≤ (2 : ℤ)) hkp hN_eq (le_refl 1) (by omega) hgN hd1 hd1 hdN hdN hQ hQ
        hslack hslack hbot' hbot' hcontact

/-- Reverse spectrum inclusion `S_1(𝕋^4) ⊆ S_{n - 3}(𝕋^n)` for every `n ≥ 4`. -/
theorem lonelyRunnerSpectrum_one_four_subset_codim_three (n : ℕ) (hn : 4 ≤ n) :
    lonelyRunnerSpectrum 1 4 ⊆ lonelyRunnerSpectrum (n - 3) n := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = 4 + m := ⟨n - 4, by omega⟩
  induction m with
  | zero => intro d hd; simpa using hd
  | succ m ih =>
    intro d hd
    have hprev := ih (by omega) hd
    have hstep := lonelyRunnerSpectrum_mono_succ ((4 + m) - 3) (by omega : 0 < 4 + m) hprev
    have hk : ((4 + m) - 3) + 1 = (4 + (m + 1)) - 3 := by omega
    have hn_eq : (4 + m) + 1 = 4 + (m + 1) := by omega
    rwa [hk, hn_eq] at hstep

/-! ### Section 2: Simultaneous-Pinch Antitonicity and Multi-Column Detuning Collinearity -/

/-- **Simultaneous-Pinch Quadrant Antitonicity**:
if `fourColCompression A N q Q ![1, 0] ![0, 1]` (`1 ≤ A ≤ N - 1`, `N = k + 2 * kp`, `1 ≤ k`,
`1 ≤ kp`) avoids `fullParityCoset` on `openZonotope (k / N)`, and at an interior slice
`kp < j < N - kp` *both* coordinates simultaneously hit `distInt (j * Q r / N) = kp / N` with
boundary signs `σ_r = if 0 ≤ 2 * (j * Q r / N) - 2 * ⌊j * Q r / N⌋ - 1 then 1 else -1`, then
`(σ_0 * (A * Q 0 - N * q 0)) * (σ_1 * (A * Q 1 - N * q 1)) ≤ 0`. -/
theorem fourColCompression_std_simultaneous_pinch_antitone
    {N k kp A : ℤ} (hk : 1 ≤ k) (_hkp : 1 ≤ kp) (hN_eq : N = k + 2 * kp)
    (hA1 : 1 ≤ A) (hA2 : A ≤ N - 1)
    {q Q : Fin 2 → ℤ}
    (hdisj : fullParityCoset (fourColCompression A N q Q ![1, 0] ![0, 1]) ∩
      openZonotope ((k : ℝ) / (N : ℝ)) (fourColCompression A N q Q ![1, 0] ![0, 1]) = ∅)
    {j : ℤ} (hj1 : kp < j) (hj2 : j < N - kp)
    (hpinch0 : distInt (((j * Q 0 : ℤ) : ℝ) / (N : ℝ)) = (kp : ℝ) / (N : ℝ))
    (hpinch1 : distInt (((j * Q 1 : ℤ) : ℝ) / (N : ℝ)) = (kp : ℝ) / (N : ℝ)) :
    let x : Fin 2 → ℝ := fun r ↦ ((j * Q r : ℤ) : ℝ) / (N : ℝ)
    let σ : Fin 2 → ℤ := fun r ↦ if 0 ≤ 2 * x r - 2 * (⌊x r⌋ : ℝ) - 1 then 1 else -1
    (σ 0 * (A * Q 0 - N * q 0)) * (σ 1 * (A * Q 1 - N * q 1)) ≤ 0 := by
  intro x σ
  by_contra hpos_prod
  push Not at hpos_prod
  have hN_pos : 0 < N := by omega
  have hNR : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN_pos
  have hkR_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  let B : ℤ := N - A
  have hAR : (0 : ℝ) < (A : ℝ) := by exact_mod_cast (by omega : 0 < A)
  have hBR : (0 : ℝ) < (B : ℝ) := by exact_mod_cast (by omega : 0 < B)
  let W : Fin 2 → ℤ := fun r ↦ A * Q r - N * q r
  have hW0_ne : W 0 ≠ 0 := by
    intro h0; dsimp [W] at h0; rw [h0, mul_zero, zero_mul] at hpos_prod; omega
  have hW1_ne : W 1 ≠ 0 := by
    intro h1; dsimp [W] at h1; rw [h1, mul_zero, mul_zero] at hpos_prod; omega
  let ρ : ℝ := (k : ℝ) / (N : ℝ)
  have hρ_pos : 0 < ρ := div_pos hkR_pos hNR
  have hNR_eq : (N : ℝ) = (k : ℝ) + 2 * (kp : ℝ) := by exact_mod_cast hN_eq
  have hρ_id : 1 - 2 * ((kp : ℝ) / (N : ℝ)) = ρ := by
    dsimp [ρ]; field_simp [ne_of_gt hNR]; linarith
  let fl : Fin 2 → ℤ := fun r ↦ ⌊x r⌋
  let u₀ : ℝ := ((N - 2 * j : ℤ) : ℝ) / (N : ℝ)
  let ub : Fin 2 → ℝ := fun r ↦ 2 * x r - 2 * (fl r : ℝ) - 1
  have hu₀_lt : |u₀| < ρ := by
    dsimp [u₀, ρ]
    rw [abs_div, abs_of_pos hNR, div_lt_div_iff_of_pos_right hNR]
    have : |N - 2 * j| < k := by rw [abs_lt]; omega
    exact_mod_cast this
  have hub_val : ∀ r : Fin 2, ub r = (σ r : ℝ) * ρ := by
    intro r
    have habs : |ub r| = ρ := by
      have : ub r = -(1 + 2 * (⌊x r⌋ : ℝ) - 2 * x r) := by dsimp [ub, fl]; ring
      rw [this, abs_neg, abs_one_add_two_floor_sub_two_mul]
      fin_cases r
      · dsimp [x]; rw [hpinch0, hρ_id]
      · dsimp [x]; rw [hpinch1, hρ_id]
    dsimp [σ, ub, fl]
    split_ifs with h0
    · have h1 : |2 * x r - 2 * (⌊x r⌋ : ℝ) - 1| = 2 * x r - 2 * (⌊x r⌋ : ℝ) - 1 :=
        abs_of_nonneg h0
      push_cast; linarith [habs]
    · push Not at h0
      have h1 : |2 * x r - 2 * (⌊x r⌋ : ℝ) - 1| = -(2 * x r - 2 * (⌊x r⌋ : ℝ) - 1) :=
        abs_of_neg h0
      push_cast; linarith [habs]
  have hσ_abs : ∀ r : Fin 2, |(σ r : ℝ)| = 1 := by
    intro r; dsimp [σ]; split_ifs <;> norm_num
  have hW0_abs_pos : (0 : ℝ) < |(W 0 : ℝ)| := abs_pos.mpr (by exact_mod_cast hW0_ne)
  have hW1_abs_pos : (0 : ℝ) < |(W 1 : ℝ)| := abs_pos.mpr (by exact_mod_cast hW1_ne)
  let η₀ : ℝ := ρ - |u₀|
  have hη₀ : 0 < η₀ := by dsimp [η₀]; linarith
  let eps : ℝ := (1 / 2) * min ρ
    (min (ρ * |(W 0 : ℝ)| / |(W 1 : ℝ)|)
      (min (|(W 0 : ℝ)| * η₀ / (B : ℝ)) (|(W 0 : ℝ)| * η₀ / (A : ℝ))))
  have heps_pos : 0 < eps := by
    dsimp [eps]
    refine mul_pos (by norm_num) (lt_min hρ_pos (lt_min ?_ (lt_min ?_ ?_)))
    · exact div_pos (mul_pos hρ_pos hW0_abs_pos) hW1_abs_pos
    · exact div_pos (mul_pos hW0_abs_pos hη₀) hBR
    · exact div_pos (mul_pos hW0_abs_pos hη₀) hAR
  have heps_lt_ρ : eps < ρ := by
    have : eps ≤ (1 / 2) * ρ := mul_le_mul_of_nonneg_left (min_le_left _ _) (by norm_num)
    linarith
  have heps_W1 : eps * |(W 1 : ℝ)| / |(W 0 : ℝ)| < ρ := by
    have h1 : eps ≤ (1 / 2) * (ρ * |(W 0 : ℝ)| / |(W 1 : ℝ)|) :=
      mul_le_mul_of_nonneg_left (le_trans (min_le_right _ _) (min_le_left _ _)) (by norm_num)
    rw [div_lt_iff₀ hW0_abs_pos]
    have h2 : eps * |(W 1 : ℝ)| ≤ (1 / 2) * (ρ * |(W 0 : ℝ)|) := by
      have := mul_le_mul_of_nonneg_right h1 (le_of_lt hW1_abs_pos)
      have hsimpl : (1 / 2) * (ρ * |(W 0 : ℝ)| / |(W 1 : ℝ)|) * |(W 1 : ℝ)| =
          (1 / 2) * (ρ * |(W 0 : ℝ)|) := by field_simp [ne_of_gt hW1_abs_pos]
      linarith
    nlinarith [mul_pos hρ_pos hW0_abs_pos]
  have heps_B : eps < |(W 0 : ℝ)| * η₀ / (B : ℝ) := by
    have h1 : eps ≤ (1 / 2) * (|(W 0 : ℝ)| * η₀ / (B : ℝ)) :=
      mul_le_mul_of_nonneg_left
        (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _))) (by norm_num)
    have hp : 0 < |(W 0 : ℝ)| * η₀ / (B : ℝ) := div_pos (mul_pos hW0_abs_pos hη₀) hBR
    linarith
  have heps_A : eps < |(W 0 : ℝ)| * η₀ / (A : ℝ) := by
    have h1 : eps ≤ (1 / 2) * (|(W 0 : ℝ)| * η₀ / (A : ℝ)) :=
      mul_le_mul_of_nonneg_left
        (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _))) (by norm_num)
    have hp : 0 < |(W 0 : ℝ)| * η₀ / (A : ℝ) := div_pos (mul_pos hW0_abs_pos hη₀) hAR
    linarith
  have hW0R_ne : (W 0 : ℝ) ≠ 0 := by exact_mod_cast hW0_ne
  let δ : ℝ := -(σ 0 : ℝ) * ((A : ℝ) * (B : ℝ) / (W 0 : ℝ)) * eps
  let u_pert : Fin 4 → ℝ :=
    ![u₀ + δ / (A : ℝ), u₀ - δ / (B : ℝ),
      ub 0 + δ * (W 0 : ℝ) / ((A : ℝ) * (B : ℝ)),
      ub 1 + δ * (W 1 : ℝ) / ((A : ℝ) * (B : ℝ))]
  have hu_pert_lt : ∀ i : Fin 4, |u_pert i| < ρ := by
    intro i; fin_cases i
    · dsimp [u_pert]
      have hdA : |δ / (A : ℝ)| < η₀ := by
        dsimp [δ]
        have hsimpl : -(σ 0 : ℝ) * ((A : ℝ) * (B : ℝ) / (W 0 : ℝ)) * eps / (A : ℝ) =
            -(σ 0 : ℝ) * ((B : ℝ) * eps / (W 0 : ℝ)) := by field_simp [ne_of_gt hAR, hW0R_ne]
        rw [hsimpl, abs_mul, abs_neg, hσ_abs 0, one_mul, abs_div, abs_mul, abs_of_pos hBR,
          abs_of_pos heps_pos, div_lt_iff₀ hW0_abs_pos]
        have := (lt_div_iff₀ hBR).mp heps_B
        linarith
      linarith [abs_add_le u₀ (δ / (A : ℝ))]
    · dsimp [u_pert]
      have hdB : |-(δ / (B : ℝ))| < η₀ := by
        rw [abs_neg]
        dsimp [δ]
        have hsimpl : -(σ 0 : ℝ) * ((A : ℝ) * (B : ℝ) / (W 0 : ℝ)) * eps / (B : ℝ) =
            -(σ 0 : ℝ) * ((A : ℝ) * eps / (W 0 : ℝ)) := by field_simp [ne_of_gt hBR, hW0R_ne]
        rw [hsimpl, abs_mul, abs_neg, hσ_abs 0, one_mul, abs_div, abs_mul, abs_of_pos hAR,
          abs_of_pos heps_pos, div_lt_iff₀ hW0_abs_pos]
        have := (lt_div_iff₀ hAR).mp heps_A
        linarith
      have hsub : u₀ - δ / (B : ℝ) = u₀ + -(δ / (B : ℝ)) := by ring
      rw [hsub]
      linarith [abs_add_le u₀ (-(δ / (B : ℝ)))]
    · dsimp [u_pert]
      have hsimpl : δ * (W 0 : ℝ) / ((A : ℝ) * (B : ℝ)) = -(σ 0 : ℝ) * eps := by
        dsimp [δ]; field_simp [ne_of_gt hAR, ne_of_gt hBR, hW0R_ne]
      rw [hsimpl, hub_val 0]
      have hfac : (σ 0 : ℝ) * ρ + -(σ 0 : ℝ) * eps = (σ 0 : ℝ) * (ρ - eps) := by ring
      rw [hfac, abs_mul, hσ_abs 0, one_mul, abs_of_pos (by linarith)]
      linarith
    · dsimp [u_pert]
      have hprodR : (0 : ℝ) < ((σ 0 : ℝ) * (W 0 : ℝ)) * ((σ 1 : ℝ) * (W 1 : ℝ)) := by
        exact_mod_cast hpos_prod
      have hratio_pos : (0 : ℝ) < ((σ 0 : ℝ) * (σ 1 : ℝ)) * ((W 1 : ℝ) / (W 0 : ℝ)) := by
        have hsq : (0 : ℝ) < (W 0 : ℝ) ^ 2 := sq_pos_of_ne_zero hW0R_ne
        have heq : ((σ 0 : ℝ) * (σ 1 : ℝ)) * ((W 1 : ℝ) / (W 0 : ℝ)) =
            (((σ 0 : ℝ) * (W 0 : ℝ)) * ((σ 1 : ℝ) * (W 1 : ℝ))) / ((W 0 : ℝ) ^ 2) := by
          field_simp [hW0R_ne]
        rw [heq]
        exact div_pos hprodR hsq
      have hratio_eq : ((σ 0 : ℝ) * (σ 1 : ℝ)) * ((W 1 : ℝ) / (W 0 : ℝ)) =
          |(W 1 : ℝ)| / |(W 0 : ℝ)| := by
        have habs_eq : |((σ 0 : ℝ) * (σ 1 : ℝ)) * ((W 1 : ℝ) / (W 0 : ℝ))| =
            |(W 1 : ℝ)| / |(W 0 : ℝ)| := by
          rw [abs_mul, abs_mul, hσ_abs 0, hσ_abs 1, one_mul, one_mul, abs_div]
        rwa [abs_of_pos hratio_pos] at habs_eq
      have hσ1_sq : (σ 1 : ℝ) * (σ 1 : ℝ) = 1 := by
        dsimp [σ]; split_ifs <;> norm_num
      have hsimpl : ub 1 + δ * (W 1 : ℝ) / ((A : ℝ) * (B : ℝ)) =
          (σ 1 : ℝ) * (ρ - eps * |(W 1 : ℝ)| / |(W 0 : ℝ)|) := by
        have hAB_ne : (A : ℝ) * (B : ℝ) ≠ 0 := mul_ne_zero (ne_of_gt hAR) (ne_of_gt hBR)
        calc
          ub 1 + δ * (W 1 : ℝ) / ((A : ℝ) * (B : ℝ))
            = (σ 1 : ℝ) * ρ +
                ((A : ℝ) * (B : ℝ)) * (-(σ 0 : ℝ) * eps * ((W 1 : ℝ) / (W 0 : ℝ))) /
                  ((A : ℝ) * (B : ℝ)) := by rw [hub_val 1]; dsimp [δ]; ring
          _ = (σ 1 : ℝ) * ρ + (-(σ 0 : ℝ) * eps * ((W 1 : ℝ) / (W 0 : ℝ))) := by
                rw [mul_div_cancel_left₀ _ hAB_ne]
          _ = (σ 1 : ℝ) * ρ -
                ((σ 1 : ℝ) * (σ 1 : ℝ)) * (σ 0 : ℝ) * eps * ((W 1 : ℝ) / (W 0 : ℝ)) := by
                rw [hσ1_sq]; ring
          _ = (σ 1 : ℝ) *
                (ρ - eps * (((σ 0 : ℝ) * (σ 1 : ℝ)) * ((W 1 : ℝ) / (W 0 : ℝ)))) := by ring
          _ = (σ 1 : ℝ) * (ρ - eps * (|(W 1 : ℝ)| / |(W 0 : ℝ)|)) := by rw [hratio_eq]
          _ = (σ 1 : ℝ) * (ρ - eps * |(W 1 : ℝ)| / |(W 0 : ℝ)|) := by rw [← mul_div_assoc]
      rw [hsimpl, abs_mul, hσ_abs 1, one_mul, abs_of_pos (by linarith)]
      have hpos_step : 0 < eps * |(W 1 : ℝ)| / |(W 0 : ℝ)| :=
        div_pos (mul_pos heps_pos hW1_abs_pos) hW0_abs_pos
      linarith
  let t_hit : Fin 3 → ℝ := fun s ↦
    ∑ i : Fin 4, (fourColCompression A N q Q ![1, 0] ![0, 1] s i : ℝ) * u_pert i
  have hmem_open : t_hit ∈ openZonotope ρ (fourColCompression A N q Q ![1, 0] ![0, 1]) :=
    ⟨u_pert, hu_pert_lt, fun _ ↦ rfl⟩
  have hmem_par : t_hit ∈ fullParityCoset (fourColCompression A N q Q ![1, 0] ![0, 1]) := by
    have hNsubA_pos : (0 : ℝ) < (N : ℝ) - (A : ℝ) := by
      dsimp [B] at hBR; push_cast at hBR; linarith
    have hNsubA : (N : ℝ) - (A : ℝ) ≠ 0 := ne_of_gt hNsubA_pos
    have hnegAaddN : -(A : ℝ) + (N : ℝ) ≠ 0 := ne_of_gt (by linarith)
    rw [fullParityCoset_fourColCompression]
    refine ⟨![-j, -(fl 0) - 1, -(fl 1) - 1], fun s ↦ ?_⟩
    dsimp [t_hit, u_pert, u₀, ub, x, B, W]
    rw [Fin.sum_univ_four]
    fin_cases s
    · dsimp [fourColCompression]
      rw [zonotopeParity_tileMatrix3D_zero]
      push_cast; field_simp [ne_of_gt hAR, hNsubA, hnegAaddN, ne_of_gt hNR]; ring
    · change (fourColCompression A N q Q ![1, 0] ![0, 1] 1 0 : ℝ) * _ +
        (fourColCompression A N q Q ![1, 0] ![0, 1] 1 1 : ℝ) * _ +
        (fourColCompression A N q Q ![1, 0] ![0, 1] 1 2 : ℝ) * _ +
        (fourColCompression A N q Q ![1, 0] ![0, 1] 1 3 : ℝ) * _ =
        ((zonotopeParity (tileMatrix3D N Q ![1, 0] ![0, 1]) (0 : Fin 2).succ +
          2 * (-(fl 0) - 1) : ℤ) : ℝ)
      rw [zonotopeParity_tileMatrix3D_succ]
      dsimp [fourColCompression]
      push_cast; field_simp [ne_of_gt hAR, hNsubA, hnegAaddN, ne_of_gt hNR]; ring
    · change (fourColCompression A N q Q ![1, 0] ![0, 1] 2 0 : ℝ) * _ +
        (fourColCompression A N q Q ![1, 0] ![0, 1] 2 1 : ℝ) * _ +
        (fourColCompression A N q Q ![1, 0] ![0, 1] 2 2 : ℝ) * _ +
        (fourColCompression A N q Q ![1, 0] ![0, 1] 2 3 : ℝ) * _ =
        ((zonotopeParity (tileMatrix3D N Q ![1, 0] ![0, 1]) (1 : Fin 2).succ +
          2 * (-(fl 1) - 1) : ℤ) : ℝ)
      rw [zonotopeParity_tileMatrix3D_succ]
      dsimp [fourColCompression]
      push_cast; field_simp [ne_of_gt hAR, hNsubA, hnegAaddN, ne_of_gt hNR]; ring
  have hhit : t_hit ∈ fullParityCoset (fourColCompression A N q Q ![1, 0] ![0, 1]) ∩
      openZonotope ρ (fourColCompression A N q Q ![1, 0] ![0, 1]) :=
    ⟨hmem_par, hmem_open⟩
  rw [hdisj] at hhit
  exact hhit

/-- **Rank-2 Detuning Eliminates All Interior Tile Boundary/Pinch Points (`ds ≥ 1`)**:
whenever two positive-row-`0` columns `i₁, i₂ ∈ I_pos` have non-collinear detuning vectors
`det2Int (W i₁) (W i₂) ≠ 0` (`W i r = C₂ 0 i * Q r - N * q_nt i r`), no point in the half-open
interior tile slice `{|u₀| < ρ, |u_a0| ≤ ρ, |u_b0| ≤ ρ}` of `tileMatrix3D N Q ![1, 0] ![h, ds]`
can lie in `fullParityCoset C₂`. -/
theorem no_interior_tile_hit_of_detuning_det_ne_zero
    {n : ℕ} {N h ds : ℤ} (hN_pos : 0 < N) {ρ : ℝ} (hρ_pos : 0 < ρ)
    {C₂ : Fin 3 → Fin n → ℤ} {q_nt : Fin n → Fin 2 → ℤ}
    (hN_Ipos : N = ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ 1 ≤ C₂ 0 i), C₂ 0 i)
    (hdisj₂ : fullParityCoset C₂ ∩ openZonotope ρ C₂ = ∅)
    (hmulti : ∀ (u_pos : Fin n → ℝ) (u_a u_b : ℝ),
      (∀ i ∈ Finset.univ.filter (fun i : Fin n ↦ 1 ≤ C₂ 0 i), |u_pos i| < ρ) →
      |u_a| < ρ → |u_b| < ρ →
      ![∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ 1 ≤ C₂ 0 i), (C₂ 0 i : ℝ) * u_pos i,
        (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ 1 ≤ C₂ 0 i), (q_nt i 0 : ℝ) * u_pos i) +
          u_a + (h : ℝ) * u_b,
        (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ 1 ≤ C₂ 0 i), (q_nt i 1 : ℝ) * u_pos i) +
          (ds : ℝ) * u_b] ∈ openZonotope ρ C₂)
    {i₁ i₂ : Fin n}
    (hi₁ : i₁ ∈ Finset.univ.filter (fun i : Fin n ↦ 1 ≤ C₂ 0 i))
    (hi₂ : i₂ ∈ Finset.univ.filter (fun i : Fin n ↦ 1 ≤ C₂ 0 i))
    (hdetW : det2Int
      (fun r ↦ C₂ 0 i₁ * (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ 1 ≤ C₂ 0 i), q_nt i r) -
        N * q_nt i₁ r)
      (fun r ↦ C₂ 0 i₂ * (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ 1 ≤ C₂ 0 i), q_nt i r) -
        N * q_nt i₂ r) ≠ 0)
    {u₀ u_a0 u_b0 : ℝ} (hu₀ : |u₀| < ρ) (hua : |u_a0| ≤ ρ) (hub : |u_b0| ≤ ρ) :
    ![(N : ℝ) * u₀,
      ((∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ 1 ≤ C₂ 0 i), q_nt i 0 : ℤ) : ℝ) * u₀ +
        u_a0 + (h : ℝ) * u_b0,
      ((∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ 1 ≤ C₂ 0 i), q_nt i 1 : ℤ) : ℝ) * u₀ +
        (ds : ℝ) * u_b0] ∉ fullParityCoset C₂ := by
  intro ht_par
  let I_pos := Finset.univ.filter (fun i : Fin n ↦ 1 ≤ C₂ 0 i)
  let Q : Fin 2 → ℤ := fun r ↦ ∑ i ∈ I_pos, q_nt i r
  let W : Fin n → Fin 2 → ℤ := fun i r ↦ C₂ 0 i * Q r - N * q_nt i r
  let D : ℤ := det2Int (W i₁) (W i₂)
  have hD_ne : D ≠ 0 := hdetW
  have hDR_ne : (D : ℝ) ≠ 0 := by exact_mod_cast hD_ne
  have hNR : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN_pos
  have hNR_ne : (N : ℝ) ≠ 0 := ne_of_gt hNR
  let sa : ℝ := if 0 ≤ u_a0 then -1 else 1
  let sb : ℝ := if 0 ≤ u_b0 then -1 else 1
  let τ₀ : ℝ := sa + (h : ℝ) * sb
  let τ₁ : ℝ := (ds : ℝ) * sb
  let c₁ : ℝ := (N : ℝ) * ((W i₂ 1 : ℝ) * τ₀ - (W i₂ 0 : ℝ) * τ₁) / (D : ℝ)
  let c₂ : ℝ := (N : ℝ) * (-(W i₁ 1 : ℝ) * τ₀ + (W i₁ 0 : ℝ) * τ₁) / (D : ℝ)
  have hCramer0 : (W i₁ 0 : ℝ) * c₁ + (W i₂ 0 : ℝ) * c₂ = (N : ℝ) * τ₀ := by
    dsimp [c₁, c₂]
    have hD_val : (D : ℝ) = (W i₁ 0 : ℝ) * (W i₂ 1 : ℝ) - (W i₂ 0 : ℝ) * (W i₁ 1 : ℝ) := by
      dsimp [D, det2Int]; push_cast; ring
    calc
      (W i₁ 0 : ℝ) * ((N : ℝ) * ((W i₂ 1 : ℝ) * τ₀ - (W i₂ 0 : ℝ) * τ₁) / (D : ℝ)) +
          (W i₂ 0 : ℝ) * ((N : ℝ) * (-(W i₁ 1 : ℝ) * τ₀ + (W i₁ 0 : ℝ) * τ₁) / (D : ℝ))
        = (D : ℝ) * ((N : ℝ) * τ₀) / (D : ℝ) := by rw [hD_val]; ring
      _ = (N : ℝ) * τ₀ := mul_div_cancel_left₀ _ hDR_ne
  have hCramer1 : (W i₁ 1 : ℝ) * c₁ + (W i₂ 1 : ℝ) * c₂ = (N : ℝ) * τ₁ := by
    dsimp [c₁, c₂]
    have hD_val : (D : ℝ) = (W i₁ 0 : ℝ) * (W i₂ 1 : ℝ) - (W i₂ 0 : ℝ) * (W i₁ 1 : ℝ) := by
      dsimp [D, det2Int]; push_cast; ring
    calc
      (W i₁ 1 : ℝ) * ((N : ℝ) * ((W i₂ 1 : ℝ) * τ₀ - (W i₂ 0 : ℝ) * τ₁) / (D : ℝ)) +
          (W i₂ 1 : ℝ) * ((N : ℝ) * (-(W i₁ 1 : ℝ) * τ₀ + (W i₁ 0 : ℝ) * τ₁) / (D : ℝ))
        = (D : ℝ) * ((N : ℝ) * τ₁) / (D : ℝ) := by rw [hD_val]; ring
      _ = (N : ℝ) * τ₁ := mul_div_cancel_left₀ _ hDR_ne
  let β : ℝ := -((C₂ 0 i₁ : ℝ) * c₁ + (C₂ 0 i₂ : ℝ) * c₂) / (N : ℝ)
  let γ : Fin n → ℝ := fun i ↦
    β + (if i = i₁ then c₁ else 0) + (if i = i₂ then c₂ else 0)
  let M : ℝ := 1 + |β| + |c₁| + |c₂|
  have hM_pos : 0 < M := by
    dsimp [M]; linarith [abs_nonneg β, abs_nonneg c₁, abs_nonneg c₂]
  have hγ_le : ∀ i : Fin n, |γ i| ≤ M := by
    intro i
    have h1 : |if i = i₁ then c₁ else 0| ≤ |c₁| := by split_ifs <;> simp [abs_nonneg]
    have h2 : |if i = i₂ then c₂ else 0| ≤ |c₂| := by split_ifs <;> simp [abs_nonneg]
    have htri1 := abs_add_le (β + (if i = i₁ then c₁ else 0)) (if i = i₂ then c₂ else 0)
    have htri2 := abs_add_le β (if i = i₁ then c₁ else 0)
    dsimp [γ, M]
    linarith
  let η₀ : ℝ := ρ - |u₀|
  have hη₀ : 0 < η₀ := by dsimp [η₀]; linarith
  let ε : ℝ := (1 / 2) * min ρ (η₀ / M)
  have hε_pos : 0 < ε :=
    mul_pos (by norm_num) (lt_min hρ_pos (div_pos hη₀ hM_pos))
  have hε_lt_ρ : ε < ρ := by
    have : ε ≤ (1 / 2) * ρ := mul_le_mul_of_nonneg_left (min_le_left _ _) (by norm_num)
    linarith
  have hεM_lt : ε * M < η₀ := by
    have h1 : ε ≤ (1 / 2) * (η₀ / M) :=
      mul_le_mul_of_nonneg_left (min_le_right _ _) (by norm_num)
    have h2 : ε * M ≤ (1 / 2) * (η₀ / M) * M :=
      mul_le_mul_of_nonneg_right h1 (le_of_lt hM_pos)
    have h3 : (1 / 2) * (η₀ / M) * M = (1 / 2) * (M * (η₀ / M)) := by ring
    rw [h3, mul_div_cancel₀ _ (ne_of_gt hM_pos)] at h2
    linarith
  let u_pos : Fin n → ℝ := fun i ↦ u₀ + ε * γ i
  let u_a : ℝ := u_a0 + sa * ε
  let u_b : ℝ := u_b0 + sb * ε
  have hu_pos_lt : ∀ i ∈ I_pos, |u_pos i| < ρ := by
    intro i _
    have h1 := abs_add_le u₀ (ε * γ i)
    rw [abs_mul, abs_of_pos hε_pos] at h1
    have h2 : ε * |γ i| ≤ ε * M := mul_le_mul_of_nonneg_left (hγ_le i) (le_of_lt hε_pos)
    dsimp [u_pos]; dsimp [η₀] at hεM_lt; linarith
  have hua_lt : |u_a| < ρ := by
    have hua_bounds := abs_le.mp hua
    dsimp [u_a, sa]
    split_ifs with h0
    · exact abs_lt.mpr ⟨by linarith, by linarith⟩
    · exact abs_lt.mpr ⟨by linarith, by linarith⟩
  have hub_lt : |u_b| < ρ := by
    have hub_bounds := abs_le.mp hub
    dsimp [u_b, sb]
    split_ifs with h0
    · exact abs_lt.mpr ⟨by linarith, by linarith⟩
    · exact abs_lt.mpr ⟨by linarith, by linarith⟩
  have hmul_ite : ∀ (f : Fin n → ℝ) (i₀ : Fin n) (c : ℝ), i₀ ∈ I_pos →
      (∑ i ∈ I_pos, f i * (if i = i₀ then c else 0)) = f i₀ * c := by
    intro f i₀ c hi₀
    have h1 : (∑ i ∈ I_pos, f i * (if i = i₀ then c else 0)) =
        ∑ i ∈ I_pos, (if i = i₀ then f i * c else 0) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      split_ifs <;> ring
    rw [h1, Finset.sum_ite_eq']
    simp [hi₀]
  have hNR_sum : (∑ i ∈ I_pos, (C₂ 0 i : ℝ)) = (N : ℝ) := by
    have : ((∑ i ∈ I_pos, C₂ 0 i : ℤ) : ℝ) = (N : ℝ) := by exact_mod_cast hN_Ipos.symm
    simpa using this
  have hsum_γ0 : (∑ i ∈ I_pos, (C₂ 0 i : ℝ) * γ i) = 0 := by
    have hexp : (∑ i ∈ I_pos, (C₂ 0 i : ℝ) * γ i) =
        (∑ i ∈ I_pos, (C₂ 0 i : ℝ) * β) +
        (∑ i ∈ I_pos, (C₂ 0 i : ℝ) * (if i = i₁ then c₁ else 0)) +
        (∑ i ∈ I_pos, (C₂ 0 i : ℝ) * (if i = i₂ then c₂ else 0)) := by
      simp only [γ, mul_add, Finset.sum_add_distrib]
    rw [hexp, ← Finset.sum_mul, hNR_sum, hmul_ite _ i₁ c₁ hi₁, hmul_ite _ i₂ c₂ hi₂]
    dsimp [β]
    have hcancel : (N : ℝ) * (-((C₂ 0 i₁ : ℝ) * c₁ + (C₂ 0 i₂ : ℝ) * c₂) / (N : ℝ)) =
        -((C₂ 0 i₁ : ℝ) * c₁ + (C₂ 0 i₂ : ℝ) * c₂) := mul_div_cancel₀ _ hNR_ne
    linarith
  have hsum_γq : ∀ r : Fin 2,
      (∑ i ∈ I_pos, (q_nt i r : ℝ) * γ i) =
        -((W i₁ r : ℝ) * c₁ + (W i₂ r : ℝ) * c₂) / (N : ℝ) := by
    intro r
    have hQr_sum : (∑ i ∈ I_pos, (q_nt i r : ℝ)) = (Q r : ℝ) := by dsimp [Q]; push_cast; rfl
    have hexp : (∑ i ∈ I_pos, (q_nt i r : ℝ) * γ i) =
        (∑ i ∈ I_pos, (q_nt i r : ℝ) * β) +
        (∑ i ∈ I_pos, (q_nt i r : ℝ) * (if i = i₁ then c₁ else 0)) +
        (∑ i ∈ I_pos, (q_nt i r : ℝ) * (if i = i₂ then c₂ else 0)) := by
      simp only [γ, mul_add, Finset.sum_add_distrib]
    rw [hexp, ← Finset.sum_mul, hQr_sum, hmul_ite _ i₁ c₁ hi₁, hmul_ite _ i₂ c₂ hi₂]
    rw [eq_div_iff hNR_ne]
    dsimp [β, W]
    have hcancel : (Q r : ℝ) * (-((C₂ 0 i₁ : ℝ) * c₁ + (C₂ 0 i₂ : ℝ) * c₂) / (N : ℝ)) * (N : ℝ) =
        -(Q r : ℝ) * ((C₂ 0 i₁ : ℝ) * c₁ + (C₂ 0 i₂ : ℝ) * c₂) := by
      calc
        (Q r : ℝ) * (-((C₂ 0 i₁ : ℝ) * c₁ + (C₂ 0 i₂ : ℝ) * c₂) / (N : ℝ)) * (N : ℝ)
          = (Q r : ℝ) * ((N : ℝ) * (-((C₂ 0 i₁ : ℝ) * c₁ + (C₂ 0 i₂ : ℝ) * c₂) / (N : ℝ))) := by
              ring
        _ = (Q r : ℝ) * (-((C₂ 0 i₁ : ℝ) * c₁ + (C₂ 0 i₂ : ℝ) * c₂)) := by
              rw [mul_div_cancel₀ _ hNR_ne]
        _ = -(Q r : ℝ) * ((C₂ 0 i₁ : ℝ) * c₁ + (C₂ 0 i₂ : ℝ) * c₂) := by ring
    push_cast
    linarith
  have hrow0_eq : (∑ i ∈ I_pos, (C₂ 0 i : ℝ) * u_pos i) = (N : ℝ) * u₀ := by
    have h1 : (∑ i ∈ I_pos, (C₂ 0 i : ℝ) * u_pos i) =
        (∑ i ∈ I_pos, (C₂ 0 i : ℝ)) * u₀ + ∑ i ∈ I_pos, ε * ((C₂ 0 i : ℝ) * γ i) := by
      simp only [u_pos, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul]
      refine congrArg₂ (· + ·) rfl (Finset.sum_congr rfl fun i _ ↦ by ring)
    rw [h1, ← Finset.mul_sum, hNR_sum, hsum_γ0, mul_zero, add_zero]
  have hrow1_eq : (∑ i ∈ I_pos, (q_nt i 0 : ℝ) * u_pos i) + u_a + (h : ℝ) * u_b =
      (Q 0 : ℝ) * u₀ + u_a0 + (h : ℝ) * u_b0 := by
    have hQr_sum : (∑ i ∈ I_pos, (q_nt i 0 : ℝ)) = (Q 0 : ℝ) := by dsimp [Q]; push_cast; rfl
    have h1 : (∑ i ∈ I_pos, (q_nt i 0 : ℝ) * u_pos i) =
        (∑ i ∈ I_pos, (q_nt i 0 : ℝ)) * u₀ + ∑ i ∈ I_pos, ε * ((q_nt i 0 : ℝ) * γ i) := by
      simp only [u_pos, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul]
      refine congrArg₂ (· + ·) rfl (Finset.sum_congr rfl fun i _ ↦ by ring)
    rw [h1, ← Finset.mul_sum, hQr_sum, hsum_γq 0, hCramer0]
    have hτ : -((N : ℝ) * τ₀) / (N : ℝ) = -τ₀ := by
      have : -((N : ℝ) * τ₀) = (N : ℝ) * (-τ₀) := by ring
      rw [this, mul_div_cancel_left₀ _ hNR_ne]
    rw [hτ]; dsimp [u_a, u_b, τ₀]; ring
  have hrow2_eq : (∑ i ∈ I_pos, (q_nt i 1 : ℝ) * u_pos i) + (ds : ℝ) * u_b =
      (Q 1 : ℝ) * u₀ + (ds : ℝ) * u_b0 := by
    have hQr_sum : (∑ i ∈ I_pos, (q_nt i 1 : ℝ)) = (Q 1 : ℝ) := by dsimp [Q]; push_cast; rfl
    have h1 : (∑ i ∈ I_pos, (q_nt i 1 : ℝ) * u_pos i) =
        (∑ i ∈ I_pos, (q_nt i 1 : ℝ)) * u₀ + ∑ i ∈ I_pos, ε * ((q_nt i 1 : ℝ) * γ i) := by
      simp only [u_pos, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul]
      refine congrArg₂ (· + ·) rfl (Finset.sum_congr rfl fun i _ ↦ by ring)
    rw [h1, ← Finset.mul_sum, hQr_sum, hsum_γq 1, hCramer1]
    have hτ : -((N : ℝ) * τ₁) / (N : ℝ) = -τ₁ := by
      have : -((N : ℝ) * τ₁) = (N : ℝ) * (-τ₁) := by ring
      rw [this, mul_div_cancel_left₀ _ hNR_ne]
    rw [hτ]; dsimp [u_b, τ₁]; ring
  have hmem_open := hmulti u_pos u_a u_b hu_pos_lt hua_lt hub_lt
  rw [hrow0_eq, hrow1_eq, hrow2_eq] at hmem_open
  have hhit : ![(N : ℝ) * u₀, (Q 0 : ℝ) * u₀ + u_a0 + (h : ℝ) * u_b0,
      (Q 1 : ℝ) * u₀ + (ds : ℝ) * u_b0] ∈ fullParityCoset C₂ ∩ openZonotope ρ C₂ :=
    ⟨ht_par, hmem_open⟩
  rw [hdisj₂] at hhit
  exact hhit

/-- **Interior Pinch / Simultaneous-Pinch Multi-Column Detuning Collinearity (`ds = 1`)**:
whenever a unimodular (`h = 0, ds = 1`) HNF `3`D tile has *any* interior slice `kp < j < N - kp`
where both coordinates satisfy `kp / N ≤ distInt (j * Q r / N)` (covering both single-coordinate
pinches and simultaneous two-coordinate pinches such as `N = 15, kp = 5, k = 5, Q = (5, 5)` at
`j = 7`), all positive-row-`0` detuning vectors `W i r = C₂ 0 i * Q r - N * q_nt i r` (`i ∈ I_pos`)
are pairwise collinear (`det2Int (W i₁) (W i₂) = 0`). -/
theorem simultaneous_pinch_detuning_collinear
    {n : ℕ} {N k kp : ℤ} (hk : 1 ≤ k) (_hkp : 1 ≤ kp) (hN_eq : N = k + 2 * kp)
    {C₂ : Fin 3 → Fin n → ℤ} {q_nt : Fin n → Fin 2 → ℤ}
    (hN_Ipos : N = ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ 1 ≤ C₂ 0 i), C₂ 0 i)
    (hdisj₂ : fullParityCoset C₂ ∩ openZonotope ((k : ℝ) / (N : ℝ)) C₂ = ∅)
    (hpar_tile : fullParityCoset
      (tileMatrix3D N (fun r ↦ ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ 1 ≤ C₂ 0 i), q_nt i r)
        ![1, 0] ![0, 1]) = fullParityCoset C₂)
    (hmulti : ∀ (u_pos : Fin n → ℝ) (u_a u_b : ℝ),
      (∀ i ∈ Finset.univ.filter (fun i : Fin n ↦ 1 ≤ C₂ 0 i),
        |u_pos i| < (k : ℝ) / (N : ℝ)) →
      |u_a| < (k : ℝ) / (N : ℝ) → |u_b| < (k : ℝ) / (N : ℝ) →
      ![∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ 1 ≤ C₂ 0 i), (C₂ 0 i : ℝ) * u_pos i,
        (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ 1 ≤ C₂ 0 i), (q_nt i 0 : ℝ) * u_pos i) +
          u_a + ((0 : ℤ) : ℝ) * u_b,
        (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ 1 ≤ C₂ 0 i), (q_nt i 1 : ℝ) * u_pos i) +
          ((1 : ℤ) : ℝ) * u_b] ∈ openZonotope ((k : ℝ) / (N : ℝ)) C₂)
    {j : ℤ} (hj1 : kp < j) (hj2 : j < N - kp)
    (hge0 : (kp : ℝ) / (N : ℝ) ≤
      distInt (((j * (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ 1 ≤ C₂ 0 i), q_nt i 0) : ℤ) : ℝ) /
        (N : ℝ)))
    (hge1 : (kp : ℝ) / (N : ℝ) ≤
      distInt (((j * (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ 1 ≤ C₂ 0 i), q_nt i 1) : ℤ) : ℝ) /
        (N : ℝ)))
    {i₁ i₂ : Fin n}
    (hi₁ : i₁ ∈ Finset.univ.filter (fun i : Fin n ↦ 1 ≤ C₂ 0 i))
    (hi₂ : i₂ ∈ Finset.univ.filter (fun i : Fin n ↦ 1 ≤ C₂ 0 i)) :
    det2Int
      (fun r ↦ C₂ 0 i₁ * (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ 1 ≤ C₂ 0 i), q_nt i r) -
        N * q_nt i₁ r)
      (fun r ↦ C₂ 0 i₂ * (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ 1 ≤ C₂ 0 i), q_nt i r) -
        N * q_nt i₂ r) = 0 := by
  by_contra hdet_ne
  have hN_pos : 0 < N := by omega
  have hNR : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN_pos
  have hkR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  let ρ : ℝ := (k : ℝ) / (N : ℝ)
  have hρ_pos : 0 < ρ := div_pos hkR hNR
  let I_pos := Finset.univ.filter (fun i : Fin n ↦ 1 ≤ C₂ 0 i)
  let Q : Fin 2 → ℤ := fun r ↦ ∑ i ∈ I_pos, q_nt i r
  let x : Fin 2 → ℝ := fun r ↦ ((j * Q r : ℤ) : ℝ) / (N : ℝ)
  let fl : Fin 2 → ℤ := fun r ↦ ⌊x r⌋
  let u₀ : ℝ := ((N - 2 * j : ℤ) : ℝ) / (N : ℝ)
  let ub : Fin 2 → ℝ := fun r ↦ 2 * x r - 2 * (fl r : ℝ) - 1
  have hu₀_lt : |u₀| < ρ := by
    dsimp [u₀, ρ]
    rw [abs_div, abs_of_pos hNR, div_lt_div_iff_of_pos_right hNR]
    have : |N - 2 * j| < k := by rw [abs_lt]; omega
    exact_mod_cast this
  have hNR_eq : (N : ℝ) = (k : ℝ) + 2 * (kp : ℝ) := by exact_mod_cast hN_eq
  have hρ_id : 1 - 2 * ((kp : ℝ) / (N : ℝ)) = ρ := by
    dsimp [ρ]; field_simp [ne_of_gt hNR]; linarith
  have hub_le : ∀ r : Fin 2, |ub r| ≤ ρ := by
    intro r
    have heq : |ub r| = 1 - 2 * distInt (x r) := by
      have : ub r = -(1 + 2 * (⌊x r⌋ : ℝ) - 2 * x r) := by dsimp [ub, fl]; ring
      rw [this, abs_neg, abs_one_add_two_floor_sub_two_mul]
    rw [heq, ← hρ_id]
    fin_cases r
    · dsimp [x, Q, I_pos]; linarith [hge0]
    · dsimp [x, Q, I_pos]; linarith [hge1]
  have ht_par : ![(N : ℝ) * u₀, (Q 0 : ℝ) * u₀ + ub 0 + ((0 : ℤ) : ℝ) * ub 1,
      (Q 1 : ℝ) * u₀ + ((1 : ℤ) : ℝ) * ub 1] ∈ fullParityCoset C₂ := by
    rw [← hpar_tile]
    refine ⟨![-j, -(fl 0) - 1, -(fl 1) - 1], fun s ↦ ?_⟩
    fin_cases s
    · dsimp [u₀]
      rw [zonotopeParity_tileMatrix3D_zero]
      push_cast; field_simp [ne_of_gt hNR]; ring
    · change (Q 0 : ℝ) * u₀ + ub 0 + ((0 : ℤ) : ℝ) * ub 1 =
        ((zonotopeParity (tileMatrix3D N Q ![1, 0] ![0, 1]) (0 : Fin 2).succ +
          2 * (-(fl 0) - 1) : ℤ) : ℝ)
      rw [zonotopeParity_tileMatrix3D_succ]
      dsimp [u₀, ub, x]
      push_cast; field_simp [ne_of_gt hNR]; ring
    · change (Q 1 : ℝ) * u₀ + ((1 : ℤ) : ℝ) * ub 1 =
        ((zonotopeParity (tileMatrix3D N Q ![1, 0] ![0, 1]) (1 : Fin 2).succ +
          2 * (-(fl 1) - 1) : ℤ) : ℝ)
      rw [zonotopeParity_tileMatrix3D_succ]
      dsimp [u₀, ub, x]
      push_cast; field_simp [ne_of_gt hNR]; ring
  exact no_interior_tile_hit_of_detuning_det_ne_zero hN_pos hρ_pos hN_Ipos hdisj₂ hmulti hi₁ hi₂
    hdet_ne hu₀_lt (hub_le 0) (hub_le 1) ht_par

/-! ### Section 3: Switched Unimodular Surjective `4`-Column Realization (`ds ≥ 1`) -/

/-- Whenever `1 ≤ A' ≤ N - 1` satisfies `Int.gcd A' N = 1` and `d * c - e * b = 1`, the switched
`4`-column matrix `C' := fourColCompression A' N q' Q' ![d, b] ![e, c]` has surjective
`intMatVec C'` (hence `colLatticeCoset C' = fullParityCoset C'`), and any tile boundary point
`t' ∈ fullParityCoset C' ∩ closedZonotope ρ (tileMatrix3D N Q' ![d, b] ![e, c])` with
`fullParityCoset C' ∩ openZonotope ρ C' = ∅` (`0 ≤ ρ < 1`) realizes
`ρ / 2 ∈ lonelyRunnerSpectrum 1 4`. -/
theorem unimodular_switched_fourCol_surjective_realization
    {A' N d e b c : ℤ} (hA1 : 1 ≤ A') (_hA2 : A' ≤ N - 1) (hcop : Int.gcd A' N = 1)
    (hdet_unimod : d * c - e * b = 1) (q' Q' : Fin 2 → ℤ)
    {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) {t' : Fin 3 → ℤ}
    (ht'_par : (fun s ↦ (t' s : ℝ)) ∈
      fullParityCoset (fourColCompression A' N q' Q' ![d, b] ![e, c]))
    (ht'_tile : (fun s ↦ (t' s : ℝ)) ∈
      closedZonotope ρ (tileMatrix3D N Q' ![d, b] ![e, c]))
    (hdisj : fullParityCoset (fourColCompression A' N q' Q' ![d, b] ![e, c]) ∩
      openZonotope ρ (fourColCompression A' N q' Q' ![d, b] ![e, c]) = ∅) :
    Function.Surjective (intMatVec (fourColCompression A' N q' Q' ![d, b] ![e, c])) ∧
    ρ / 2 ∈ lonelyRunnerSpectrum 1 4 := by
  let C' := fourColCompression A' N q' Q' ![d, b] ![e, c]
  have hsurj : Function.Surjective (intMatVec C') := by
    intro y
    let z₁ : ℤ := Int.gcdB A' N * y 0
    let z₀ : ℤ := z₁ + Int.gcdA A' N * y 0
    have hrow0 : A' * z₀ + (N - A') * z₁ = y 0 := by
      have hbez : ((Int.gcd A' N : ℕ) : ℤ) = A' * Int.gcdA A' N + N * Int.gcdB A' N :=
        Int.gcd_eq_gcd_ab A' N
      rw [hcop] at hbez
      have h1 : (1 : ℤ) = A' * Int.gcdA A' N + N * Int.gcdB A' N := by simpa using hbez
      calc
        A' * z₀ + (N - A') * z₁ = (A' * Int.gcdA A' N + N * Int.gcdB A' N) * y 0 := by
          dsimp [z₀, z₁]; ring
        _ = 1 * y 0 := by rw [← h1]
        _ = y 0 := one_mul _
    let r₀ : ℤ := y 1 - (q' 0 * z₀ + (Q' 0 - q' 0) * z₁)
    let r₁ : ℤ := y 2 - (q' 1 * z₀ + (Q' 1 - q' 1) * z₁)
    let z₂ : ℤ := c * r₀ - e * r₁
    let z₃ : ℤ := -b * r₀ + d * r₁
    refine ⟨![z₀, z₁, z₂, z₃], ?_⟩
    ext s
    dsimp [intMatVec, C']
    rw [Fin.sum_univ_four]
    fin_cases s
    · simp only [Fin.zero_eta, fourColCompression, ↓reduceDIte, zero_mul, add_zero,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      exact hrow0
    · dsimp [fourColCompression]
      calc
        q' 0 * z₀ + (Q' 0 - q' 0) * z₁ + d * z₂ + e * z₃
          = q' 0 * z₀ + (Q' 0 - q' 0) * z₁ + (d * c - e * b) * r₀ := by
              dsimp [z₂, z₃]; ring
        _ = y 1 := by rw [hdet_unimod]; dsimp [r₀]; ring
    · dsimp [fourColCompression]
      calc
        q' 1 * z₀ + (Q' 1 - q' 1) * z₁ + b * z₂ + c * z₃
          = q' 1 * z₀ + (Q' 1 - q' 1) * z₁ + (d * c - e * b) * r₁ := by
              dsimp [z₂, z₃]; ring
        _ = y 2 := by rw [hdet_unimod]; dsimp [r₁]; ring
  have hcos_eq : fullParityCoset C' = colLatticeCoset C' :=
    fullParityCoset_eq_colLatticeCoset_of_surjective hsurj
  have hdet_ne : det2Int ![d, b] ![e, c] ≠ 0 := by
    have : det2Int ![d, b] ![e, c] = 1 := by dsimp [det2Int]; linarith
    omega
  refine ⟨hsurj, fourColCompression_realization_of_disjoint (by omega : A' ≠ 0) hdet_ne hρ0 hρ1
    ht'_tile (hcos_eq ▸ ht'_par) (hcos_eq ▸ hdisj)⟩

/-! ### Section 4: Master Full-Spectrum Bridge from `exists_primitive_hnf_two_tangential_tile_3d` -/

/-- Exact switched-contact bridge predicate taking the complete output of
`exists_primitive_hnf_two_tangential_tile_3d` in the remaining sub-quarter regime
`3 ≤ k < 2 * kp` (`N = k + 2 * kp`, `ρ = k / N ∈ (0, 1 / 2)`). -/
def HnfTileRealizationBridge : Prop :=
  ∀ {n : ℕ}, 5 ≤ n →
  ∀ {N k kp h ds : ℤ}, 3 ≤ k → 1 ≤ kp → k < 2 * kp → N = k + 2 * kp →
  ∀ {C₂ : Fin 3 → Fin n → ℤ} {t₂ : Fin 3 → ℤ} {j₀ : Fin n} {q_nt : Fin n → Fin 2 → ℤ},
    let ρ : ℝ := (k : ℝ) / (N : ℝ)
    let I_pos := Finset.univ.filter (fun j : Fin n ↦ 1 ≤ C₂ 0 j)
    let Q : Fin 2 → ℤ := fun r ↦ ∑ j ∈ I_pos, q_nt j r
    (∀ j : Fin n, 0 ≤ C₂ 0 j) →
    (∃ z : Fin n → ℤ, (∑ j : Fin n, C₂ 0 j * z j) = 1) →
    t₂ 0 = k →
    Function.Surjective (intMatVec C₂) →
    fullParityCoset C₂ ∩ openZonotope ρ C₂ = ∅ →
    (fun s ↦ (t₂ s : ℝ)) ∈ fullParityCoset C₂ →
    j₀ ∈ I_pos → 2 ≤ I_pos.card →
    1 ≤ ds → 0 ≤ h → h < ds → Int.gcd h ds = 1 →
    N = ∑ j ∈ I_pos, C₂ 0 j →
    N = ∑ j : Fin n, C₂ 0 j →
    fullParityCoset (tileMatrix3D N Q ![1, 0] ![h, ds]) = fullParityCoset C₂ →
    (fun s ↦ (t₂ s : ℝ)) ∈ closedZonotope ρ (tileMatrix3D N Q ![1, 0] ![h, ds]) →
    (∀ (u_pos : Fin n → ℝ) (u_a u_b : ℝ),
      (∀ j ∈ I_pos, |u_pos j| < ρ) → |u_a| < ρ → |u_b| < ρ →
      ![∑ j ∈ I_pos, (C₂ 0 j : ℝ) * u_pos j,
        (∑ j ∈ I_pos, (q_nt j 0 : ℝ) * u_pos j) + u_a + (h : ℝ) * u_b,
        (∑ j ∈ I_pos, (q_nt j 1 : ℝ) * u_pos j) + (ds : ℝ) * u_b] ∈ openZonotope ρ C₂) →
    (∀ (A : ℤ) (q : Fin 2 → ℤ) (μ : Fin n → ℝ),
      (∀ j ∈ I_pos, 0 ≤ μ j ∧ μ j ≤ 1) →
      (A : ℝ) = (∑ j ∈ I_pos, μ j * (C₂ 0 j : ℝ)) →
      (∀ r : Fin 2, (q r : ℝ) = ∑ j ∈ I_pos, μ j * (q_nt j r : ℝ)) →
      openZonotope ρ (fourColCompression A N q Q ![1, 0] ![h, ds]) ⊆ openZonotope ρ C₂) →
    (k : ℝ) / (2 * (N : ℝ)) ∈ lonelyRunnerSpectrum 1 4

private theorem sub_quarter_no_free_coord_mem_one_four
    (hbridge : HnfTileRealizationBridge)
    {n : ℕ} (hn5 : 5 ≤ n) {U : Set (Fin n → ℝ)}
    (hU_dim : IsSubtorusOfDim (n - 3) n U) (hprop : IsProperSubtorus U)
    (hd_pos : 0 < subtorusCenterDist U) (hd_lt_q : subtorusCenterDist U < 1 / 4) :
    subtorusCenterDist U ∈ lonelyRunnerSpectrum 1 4 := by
  rcases exists_surjective_charMatrix_of_isSubtorusOfDim hU_dim with
    ⟨_, C0, hC0_surj, hU_eq, _, hproper_not_unit⟩
  have hd3 : n - (n - 3) = 3 := by omega
  let eR : Fin 3 ≃ Fin (n - (n - 3)) := finCongr hd3.symm
  let C : Fin 3 → Fin n → ℤ := fun s j ↦ C0 (eR s) j
  have hC_surj : Function.Surjective (intMatVec C) := by
    intro y
    rcases hC0_surj (fun s0 ↦ y (eR.symm s0)) with ⟨z, hz⟩
    refine ⟨z, ?_⟩
    ext s
    have hs := congrArg (fun f ↦ f (eR s)) hz
    simpa [intMatVec, C, eR.symm_apply_apply] using hs
  have hU_char : U = charSubtorus C := by
    rw [hU_eq]
    ext x
    constructor
    · intro hx s; exact hx (eR s)
    · intro hx s0
      have hs0 : s0 = eR (eR.symm s0) := (eR.apply_symm_apply s0).symm
      rw [hs0]; exact hx (eR.symm s0)
  have hnot_unit : ∀ j : Fin n,
      ¬ ∃ lam : Fin 3 → ℚ, ∀ l : Fin n,
        (∑ s : Fin 3, lam s * (C s l : ℚ)) = if l = j then 1 else 0 := by
    intro j ⟨lam, hlam⟩
    apply hproper_not_unit hprop j
    refine ⟨fun s0 ↦ lam (eR.symm s0), fun l ↦ ?_⟩
    rw [← hlam l]
    exact Fintype.sum_equiv eR.symm
      (fun s0 ↦ lam (eR.symm s0) * (C0 s0 l : ℚ))
      (fun s ↦ lam s * (C s l : ℚ))
      (fun s0 ↦ by dsimp [C]; rw [eR.apply_symm_apply])
  have hdim_char : IsSubtorusOfDim (n - 3) n (charSubtorus C) :=
    hU_char ▸ hU_dim
  obtain ⟨_, _, _, hdisjC, w_opt, ht_closed, _⟩ :=
    charSubtorus_zonotope_duality (by omega : 0 < n) hdim_char
  obtain ⟨ρ, hρ_def⟩ : ∃ ρ : ℝ, ρ = 2 * subtorusCenterDist (charSubtorus C) := ⟨_, rfl⟩
  rw [← hρ_def] at hdisjC ht_closed
  have hρ_eq_d : subtorusCenterDist U = ρ / 2 := by
    rw [hρ_def, ← hU_char]; ring
  have hρ_pos : 0 < ρ := by rw [hρ_def, ← hU_char]; linarith
  have hρ_lt_half : ρ < 1 / 2 := by rw [hρ_def, ← hU_char]; linarith
  have hρ_lt1 : ρ < 1 := by linarith
  have ht_cos : (fun s : Fin 3 ↦ ((zonotopeParity C s + 2 * w_opt s : ℤ) : ℝ)) ∈
      fullParityCoset C := ⟨w_opt, fun _ ↦ rfl⟩
  obtain ⟨C₁, t₁, a, b, hsurj₁, _, hdisj₁, ht₁_par, ht₁_cl, hC₁_nonneg,
    htwo_pos, hbez₁, _, ha0, hb0, hdet_ab, hk_pos, hk_lt_N, h2_dvd, hρ_rat_raw⟩ :=
    exists_active_facet_normal_form_3d hρ_pos hρ_lt1 hC_surj hnot_unit hdisjC
      ht_cos ht_closed
  obtain ⟨N, hN_def⟩ : ∃ N : ℤ, N = ∑ j : Fin n, C₁ 0 j := ⟨_, rfl⟩
  obtain ⟨k, hk_def⟩ : ∃ k : ℤ, k = t₁ 0 := ⟨_, rfl⟩
  have hρ_rat : ρ = (k : ℝ) / (N : ℝ) := by rw [hk_def, hN_def]; exact hρ_rat_raw
  rw [← hN_def] at hk_lt_N h2_dvd
  rw [← hk_def] at hk_pos hk_lt_N h2_dvd
  rcases h2_dvd with ⟨kp, hkp_eq⟩
  have hN_eq : N = k + 2 * kp := by omega
  have hN_pos : 0 < N := by omega
  have hNR : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN_pos
  have hk_lt_2kp : k < 2 * kp := by
    have hlt : (k : ℝ) / (N : ℝ) < 1 / 2 := by linarith [hρ_rat, hρ_lt_half]
    rw [div_lt_div_iff₀ hNR (by norm_num : (0 : ℝ) < 2)] at hlt
    have hltZ : k * 2 < 1 * N := by exact_mod_cast hlt
    omega
  have hkp1 : 1 ≤ kp := by omega
  have hd_rat : subtorusCenterDist U = (k : ℝ) / (2 * (N : ℝ)) := by
    rw [hρ_eq_d, hρ_rat]; field_simp [ne_of_gt hNR]
  rw [hd_rat]
  by_cases hk1 : k = 1
  · subst hk1
    simpa using one_div_two_mul_odd_mem_lonelyRunnerSpectrum_one_four hkp1 hN_eq
  · by_cases hk2 : k = 2
    · subst hk2
      simpa using two_div_two_mul_even_mem_lonelyRunnerSpectrum_one_four hkp1 hN_eq
    · have hk3 : 3 ≤ k := by omega
      clear hρ_def hρ_eq_d hρ_lt_half hρ_lt1 hd_rat
      subst hρ_rat
      obtain ⟨C₂, t₂, j₀, q_nt, h, ds, hrow0_eq, ht₂0_eq, hsurj₂, hdisj₂,
        ht₂_par, hj₀_mem, hcard_pos, hds1, hh0, hh_lt, hh_cop, hN_sum2,
        hpar_tile, hcl_tile, hmulti2, hopen2⟩ :=
        exists_primitive_hnf_two_tangential_tile_3d hρ_pos hsurj₁ hdisj₁
          hC₁_nonneg htwo_pos ht₁_par ht₁_cl hρ_rat_raw ha0 hb0 hdet_ab
      have hC₂_nonneg : ∀ j : Fin n, 0 ≤ C₂ 0 j := fun j ↦ by
        rw [hrow0_eq j]; exact hC₁_nonneg j
      have hbez₂ : ∃ z : Fin n → ℤ, (∑ j : Fin n, C₂ 0 j * z j) = 1 := by
        rcases hbez₁ with ⟨z, hz⟩
        refine ⟨z, ?_⟩
        simpa [hrow0_eq] using hz
      have ht₂0_k : t₂ 0 = k := ht₂0_eq.trans hk_def.symm
      have hN_all : N = ∑ j : Fin n, C₂ 0 j :=
        hN_def.trans (Finset.sum_congr rfl fun j _ ↦ (hrow0_eq j).symm)
      let I_pos := Finset.univ.filter (fun j : Fin n ↦ 1 ≤ C₂ 0 j)
      let Q : Fin 2 → ℤ := fun r ↦ ∑ j ∈ I_pos, q_nt j r
      have hN_Ipos : N = ∑ j ∈ I_pos, C₂ 0 j :=
        hN_all.trans hN_sum2.symm
      have htile_eq : tileMatrix3D (∑ j ∈ I_pos, C₂ 0 j) Q ![1, 0] ![h, ds] =
          tileMatrix3D N Q ![1, 0] ![h, ds] := by rw [← hN_Ipos]
      have hpar_tile' : fullParityCoset (tileMatrix3D N Q ![1, 0] ![h, ds]) =
          fullParityCoset C₂ := htile_eq ▸ hpar_tile
      have hcl_tile' : (fun s ↦ (t₂ s : ℝ)) ∈
          closedZonotope ((k : ℝ) / (N : ℝ)) (tileMatrix3D N Q ![1, 0] ![h, ds]) :=
        htile_eq ▸ hcl_tile
      have hopen2' : ∀ (A : ℤ) (q : Fin 2 → ℤ) (μ : Fin n → ℝ),
          (∀ j ∈ I_pos, 0 ≤ μ j ∧ μ j ≤ 1) →
          (A : ℝ) = (∑ j ∈ I_pos, μ j * (C₂ 0 j : ℝ)) →
          (∀ r : Fin 2, (q r : ℝ) = ∑ j ∈ I_pos, μ j * (q_nt j r : ℝ)) →
          openZonotope ((k : ℝ) / (N : ℝ)) (fourColCompression A N q Q ![1, 0] ![h, ds]) ⊆
            openZonotope ((k : ℝ) / (N : ℝ)) C₂ := by
        intro A q μ hμ hA hq
        have hfc : fourColCompression A N q Q ![1, 0] ![h, ds] =
            fourColCompression A (∑ j ∈ I_pos, C₂ 0 j) q Q ![1, 0] ![h, ds] := by
          rw [hN_Ipos]
        rw [hfc]
        exact hopen2 A q μ hμ hA hq
      exact hbridge hn5 hk3 hkp1 hk_lt_2kp hN_eq hC₂_nonneg hbez₂ ht₂0_k
        hsurj₂ hdisj₂ ht₂_par hj₀_mem hcard_pos hds1 hh0 hh_lt hh_cop
        hN_Ipos hN_all hpar_tile' hcl_tile' hmulti2 hopen2'

/-- **Master Full-Spectrum Reduction**: `HnfTileRealizationBridge` implies the unconditional
`[0, 1 / 2]` `CodimensionThreeSubtorusSpectrumConjecture` (`∀ n ≥ 4, S_{n - 3}(𝕋^n) = S_1(𝕋^4)`). -/
theorem codimensionThreeSubtorusSpectrumConjecture_of_hnfTileBridge
    (hbridge : HnfTileRealizationBridge) :
    CodimensionThreeSubtorusSpectrumConjecture := by
  have hsub : ∀ n : ℕ, 4 ≤ n → lonelyRunnerSpectrum (n - 3) n ⊆ lonelyRunnerSpectrum 1 4 := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro hn4
      by_cases hn5 : 5 ≤ n
      · rintro d ⟨U, hU, hprop, rfl⟩
        by_cases hfree : HasFreeCoordinate U
        · obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 1 := ⟨n - 1, by omega⟩
          have hm4 : 4 ≤ m := by omega
          have hk_eq : (m + 1) - 3 = (m - 3) + 1 := by omega
          rw [hk_eq] at hU
          rcases drop_free_coordinate_of_hasFreeCoordinate (by omega : 0 < m) hU hprop hfree with
            ⟨W, hW_dim, hW_prop, _, hW_d⟩
          exact ih m (by omega) hm4 ⟨W, hW_dim, hW_prop, hW_d.symm⟩
        · have hrel := subtorusCenterDist_eq_half_sub_maxLoneliness hU
          rcases hU with ⟨u_gen, hli_gen, hU_gen⟩
          have hU_dim : IsSubtorusOfDim (n - 3) n U := ⟨u_gen, hli_gen, hU_gen⟩
          obtain ⟨x_opt, _, hml_eq, hcd_eq, _, _⟩ :=
            exists_mem_attains_loneliness_and_centerDist u_gen
          have hd_nonneg : 0 ≤ subtorusCenterDist U := by
            rw [hU_gen, ← hcd_eq]
            linarith [le_pointCenterDist x_opt ⟨0, by omega⟩,
              distInt_nonneg (x_opt ⟨0, by omega⟩ - 1 / 2)]
          have hd_le_half : subtorusCenterDist U ≤ 1 / 2 := by
            have hml_nonneg : 0 ≤ subtorusMaxLoneliness U := by
              rw [hU_gen, ← hml_eq, le_pointLoneliness_iff (by omega : 0 < n)]
              intro i; exact distInt_nonneg _
            linarith
          by_cases hgt_q : 1 / 4 < subtorusCenterDist U
          · have hmem_top : subtorusCenterDist U ∈
                lonelyRunnerSpectrum (n - 3) n ∩ Set.Ioc (1 / 4) (1 / 2) :=
              ⟨⟨U, hU_dim, hprop, rfl⟩, ⟨hgt_q, hd_le_half⟩⟩
            rw [codim_three_spectrum_stabilizes_above_quarter_from_four n hn4] at hmem_top
            exact hmem_top.1
          · by_cases heq_q : subtorusCenterDist U = 1 / 4
            · rw [heq_q]; exact quarter_mem_lonelyRunnerSpectrum_one_four
            · by_cases heq_0 : subtorusCenterDist U = 0
              · rw [heq_0]; exact zero_mem_lonelyRunnerSpectrum_one_four
              · exact sub_quarter_no_free_coord_mem_one_four hbridge hn5 hU_dim hprop
                  (lt_of_le_of_ne hd_nonneg (Ne.symm heq_0))
                  (lt_of_le_of_ne (le_of_not_gt hgt_q) heq_q)
      · have hn_eq : n = 4 := by omega
        subst hn_eq
        exact Set.Subset.rfl
  intro n hn
  exact Set.Subset.antisymm (hsub n hn) (lonelyRunnerSpectrum_one_four_subset_codim_three n hn)

/-- Corollary reducing `FiveRunnerAccumulationPointConjecture` (`acc(S_1(𝕋^5)) = S_1(𝕋^4)`) to
`HnfTileRealizationBridge`. -/
theorem fiveRunnerAccumulationPointConjecture_of_hnfTileBridge
    (hbridge : HnfTileRealizationBridge) :
    FiveRunnerAccumulationPointConjecture :=
  fiveRunnerAccumulationPointConjecture_of_codimensionThree
    (codimensionThreeSubtorusSpectrumConjecture_of_hnfTileBridge hbridge)

end TruthMines.LonelyRunnerCodimensionThree
