import TruthMines.LittlewoodConjecture.OstrowskiFullDimensionAndSuffixMeasure

/-!
# Bidirectional Ostrowski–Delone Minimum-Spacing Equivalence and Buffered Multi-Block Sumset Factorization

This module establishes two deep structural theorems connecting the 1930 real Littlewood conjecture
directly to 1D Delone minimum-spacing collapse and multi-scale Minkowski sumsets on the unit circle
`ℝ / ℤ`:

1. **Bidirectional Ostrowski–Delone Minimum-Spacing Equivalence
   (`littlewoodPair_of_ostrowski_delone_collapse`,
   `littlewoodPair_iff_ostrowski_delone_collapse_of_isBadlyApproxReal`,
   `littlewoodPair_sqrt2_sqrt3_iff_ostrowski_delone_collapse`,
   `littlewoodStatement_iff_ostrowski_delone_collapse`)**:
   - Proves for **every** irrational `α ∈ ℝ \ ℚ` and **every** `β ∈ ℝ` (with zero `Bad(ℝ)`
     hypothesis) that if the Ostrowski suffix phase nets
     `S(u, U) = ostrowskiSuffixFinset (gaussPQ (fract α)) u U` admit pairs `q₁ ≠ q₂` with
     `‖(q₁ - q₂ : ℤ) β‖ < c / (S(u, U).card : ℝ)` at arbitrarily large base scales `u`, then
     `LittlewoodPair α β` holds unconditionally.
   - Proves the **complete bidirectional equivalence** for every `α ∈ Bad(ℝ)` and **every**
     `β ∈ ℝ` (requiring no `Bad(ℝ)` hypothesis on `β`, handling both well-approximable/rational `β`
     via modular pigeonhole on `S(u, U)` and `β ∈ Bad(ℝ)` via dual Ostrowski valuation growth),
     deducing global equivalences for `(√2, √3)` and for the full 1930 `LittlewoodStatement`.

2. **1-Digit Buffered Ostrowski Direct-Sum Factorization & Multi-Block Torus Sumset Embedding
   (`ostrowskiSuffix_buffered_add_mem`, `ostrowskiSuffix_buffered_sumset_inj_and_subset`,
   `ostrowskiSuffix_multiblock_sum_mem`)**:
   - Proves that inserting a **single zero Ostrowski digit** (`c_{k+1} = 0`) completely decouples
     Markov carry constraints between arbitrary lower and upper suffix blocks: for any
     `b : ℕ → ℕ` (`∀ n, 1 ≤ b n`) and scales `1 ≤ u ≤ k`, `k + 2 ≤ U`, every
     `r ∈ ostrowskiSuffixFinset b u k` and `q' ∈ ostrowskiSuffixFinset b (k + 2) U` satisfy
     `q' + r ∈ ostrowskiSuffixFinset b u U`, and the addition map `(q', r) ↦ q' + r` is strictly
     injective on `ostrowskiSuffixFinset b (k + 2) U ×ˢ ostrowskiSuffixFinset b u k`.
   - Iterates across arbitrarily many `1`-digit buffered scale blocks `(u_i, v_i)`
     (`1 ≤ u₀`, `u_i ≤ v_i`, `v_i + 2 ≤ u_{i+1}`) to embed an `R`-fold Minkowski sumset inside the
     single Ostrowski suffix net `ostrowskiSuffixFinset b u₀ v_{R-1}`, where each summand block
     independently covers positive measure `≥ η₀ / 2` at its own scale for any putative
     counterexample.
-/

set_option autoImplicit false

namespace TruthMines.LittlewoodConjecture

/-! ## Section 1: Bidirectional Ostrowski–Delone Minimum-Spacing Equivalence -/

private lemma fract_irrational_bounds'' {α : ℝ} (hirr : ∀ r : ℚ, (r : ℝ) ≠ α) :
    (∀ r : ℚ, (r : ℝ) ≠ Int.fract α) ∧ 0 < Int.fract α ∧ Int.fract α < 1 := by
  have hfirr : ∀ r : ℚ, (r : ℝ) ≠ Int.fract α := by
    intro r hr
    apply hirr (r + (⌊α⌋ : ℚ))
    push_cast; rw [hr]; exact Int.fract_add_floor α
  have hf_pos : 0 < Int.fract α :=
    lt_of_le_of_ne (Int.fract_nonneg α) (by simpa using hfirr 0)
  exact ⟨hfirr, hf_pos, Int.fract_lt_one α⟩

private lemma cfDen_ge_add_two'' {b : ℕ → ℕ} (hb : ∀ n, 1 ≤ b n) :
    ∀ n : ℕ, n + 2 ≤ cfDen b (n + 2)
  | 0 => by
      dsimp [cfDen]
      have : 1 ≤ b 1 * b 0 := Nat.mul_pos (hb 1) (hb 0)
      omega
  | n + 1 => by
      have ih := cfDen_ge_add_two'' hb n
      have hpos : 1 ≤ cfDen b (n + 1) := (cfDen_pos hb (n + 1)).1
      have hrec : cfDen b (n + 1 + 2) = b (n + 2) * cfDen b (n + 2) + cfDen b (n + 1) := rfl
      have hmul : n + 2 ≤ b (n + 2) * cfDen b (n + 2) :=
        le_trans ih (Nat.le_mul_of_pos_left _ (hb (n + 2)))
      rw [hrec]; omega

private lemma cfDen_le_succ'' {b : ℕ → ℕ} (hb : ∀ n, 1 ≤ b n) (k : ℕ) :
    cfDen b k ≤ cfDen b (k + 1) := by
  rcases k with _ | m
  · dsimp [cfDen]; exact hb 0
  · have hrec : cfDen b (m + 1 + 1) = b (m + 1) * cfDen b (m + 1) + cfDen b m := rfl
    have hpos : 1 ≤ cfDen b m := (cfDen_pos hb m).1
    have hmul : cfDen b (m + 1) ≤ b (m + 1) * cfDen b (m + 1) :=
      Nat.le_mul_of_pos_left _ (hb (m + 1))
    rw [hrec]; omega

private lemma cfDen_mono'' {b : ℕ → ℕ} (hb : ∀ n, 1 ≤ b n) :
    ∀ {a c : ℕ}, a ≤ c → cfDen b a ≤ cfDen b c := by
  intro a c
  induction c with
  | zero =>
      intro hle; have ha0 : a = 0 := by omega
      subst ha0; exact le_rfl
  | succ j ih =>
      intro hle
      by_cases haj : a = j + 1
      · subst haj; exact le_rfl
      · exact le_trans (ih (by omega)) (cfDen_le_succ'' hb j)

/-- **Unconditional Ostrowski–Delone Collapse Criterion on `(ℝ \ ℚ) × ℝ`**:
for **every** irrational `α ∈ ℝ \ ℚ` and **every** `β ∈ ℝ` (zero `Bad(ℝ)` hypothesis), if at
arbitrarily large base scales `u` and some `U ≥ u` two distinct suffix elements `q₁ ≠ q₂` in
`S(u, U) = ostrowskiSuffixFinset (gaussPQ (Int.fract α)) u U` have torus spacing
`‖(q₁ - q₂ : ℤ) β‖ < c / S(u, U).card`, then `LittlewoodPair α β` holds unconditionally. -/
theorem littlewoodPair_of_ostrowski_delone_collapse {α : ℝ}
    (hirr : ∀ r : ℚ, (r : ℝ) ≠ α) {β : ℝ}
    (hcol : ∀ c > (0 : ℝ), ∀ u₀ : ℕ, ∃ u ≥ u₀, ∃ U ≥ u,
      let S := ostrowskiSuffixFinset (gaussPQ (Int.fract α)) u U
      ∃ q₁ ∈ S, ∃ q₂ ∈ S, q₁ ≠ q₂ ∧
        nearestIntDist (((q₁ : ℤ) - (q₂ : ℤ) : ℝ) * β) < c / (S.card : ℝ)) :
    LittlewoodPair α β := by
  by_contra hnot
  unfold LittlewoodPair at hnot
  push Not at hnot
  rcases hnot with ⟨η₀, hη₀_pos, N₀, hco⟩
  obtain ⟨hfirr, hf0, hf1⟩ := fract_irrational_bounds'' hirr
  have hb : ∀ n, 1 ≤ gaussPQ (Int.fract α) n := gaussPQ_ge_one hfirr hf0 hf1
  obtain ⟨u, hu_ge, U, hU_ge, q₁, hq₁, q₂, hq₂, hne, hlt_c⟩ :=
    hcol (η₀ / 2) (half_pos hη₀_pos) (N₀ + 3)
  have hco' : ∀ q : ℕ, N₀ ≤ q → 1 ≤ q →
      η₀ ≤ (q : ℝ) * nearestIntDist ((q : ℝ) * α) * nearestIntDist ((q : ℝ) * β) :=
    fun q hqN hq1 => hco q hqN hq1
  have hsep := ostrowski_suffix_delone_separation hirr hη₀_pos hco' hu_ge hU_ge hq₁ hq₂ hne
  obtain ⟨hcard_lo, _⟩ := ostrowskiSuffixFinset_card_sandwich hb (by omega) hU_ge
  let S := ostrowskiSuffixFinset (gaussPQ (Int.fract α)) u U
  have hQu_pos : (0 : ℝ) < (gaussConvDen α u : ℝ) := by
    exact_mod_cast lt_of_lt_of_le zero_lt_one (cfDen_pos hb u).1
  have hQU_pos : (0 : ℝ) < (gaussConvDen α (U + 1) : ℝ) := by
    exact_mod_cast lt_of_lt_of_le zero_lt_one (cfDen_pos hb (U + 1)).1
  have hScard_pos : (0 : ℝ) < (S.card : ℝ) := by
    have h1 : 1 ≤ gaussConvDen α (U + 1) := (cfDen_pos hb (U + 1)).1
    have h2 : 1 ≤ S.card := by
      by_contra h0; push Not at h0
      have hs0 : S.card = 0 := by omega
      dsimp [S] at hs0
      rw [hs0, mul_zero] at hcard_lo
      dsimp [gaussConvDen] at h1
      omega
    exact_mod_cast lt_of_lt_of_le zero_lt_one h2
  have hcard_r : (gaussConvDen α (U + 1) : ℝ) ≤ (gaussConvDen α u : ℝ) * (S.card : ℝ) := by
    exact_mod_cast hcard_lo
  have hge_c : (η₀ / 2) / (S.card : ℝ) ≤
      η₀ * (gaussConvDen α u : ℝ) / (2 * (gaussConvDen α (U + 1) : ℝ)) := by
    rw [div_le_div_iff₀ hScard_pos (mul_pos two_pos hQU_pos)]
    calc (η₀ / 2) * (2 * (gaussConvDen α (U + 1) : ℝ))
        = η₀ * (gaussConvDen α (U + 1) : ℝ) := by ring
      _ ≤ η₀ * ((gaussConvDen α u : ℝ) * (S.card : ℝ)) :=
          mul_le_mul_of_nonneg_left hcard_r (le_of_lt hη₀_pos)
      _ = η₀ * (gaussConvDen α u : ℝ) * (S.card : ℝ) := by ring
  dsimp [S] at hge_c
  linarith

private lemma ostrowski_collapse_of_not_bad_right {α β : ℝ}
    (hbadα : IsBadlyApproxReal α) (hnbβ : ¬ IsBadlyApproxReal β) :
    ∀ c > (0 : ℝ), ∀ u₀ : ℕ, ∃ u ≥ u₀, ∃ U ≥ u,
      let S := ostrowskiSuffixFinset (gaussPQ (Int.fract α)) u U
      ∃ q₁ ∈ S, ∃ q₂ ∈ S, q₁ ≠ q₂ ∧
        nearestIntDist (((q₁ : ℤ) - (q₂ : ℤ) : ℝ) * β) < c / (S.card : ℝ) := by
  obtain ⟨hirr, M_α, _, hMα⟩ := (isBadlyApproxReal_iff_bounded_gaussPQ α).mp hbadα
  obtain ⟨hfirr, hf0, hf1⟩ := fract_irrational_bounds'' hirr
  let b := gaussPQ (Int.fract α)
  have hb : ∀ n, 1 ≤ b n := gaussPQ_ge_one hfirr hf0 hf1
  intro c hc_pos u₀
  let u : ℕ := max u₀ 1
  have hu_ge1 : 1 ≤ u := le_max_right _ _
  have hQu_pos : (0 : ℝ) < (gaussConvDen α u : ℝ) := by
    exact_mod_cast lt_of_lt_of_le zero_lt_one (cfDen_pos hb u).1
  let K_M : ℝ := 4 * ((M_α + 2 : ℕ) : ℝ) ^ 2 * (gaussConvDen α u : ℝ)
  have hKM_pos : 0 < K_M := by dsimp [K_M]; positivity
  have hex_r : ∃ r : ℕ, 1 ≤ r ∧ (r : ℝ) * nearestIntDist ((r : ℝ) * β) < c / K_M := by
    unfold IsBadlyApproxReal at hnbβ
    push Not at hnbβ
    exact hnbβ (c / K_M) (div_pos hc_pos hKM_pos)
  rcases hex_r with ⟨r, hr_ge1, hr_app⟩
  have hex_U : ∃ d : ℕ, r < (ostrowskiSuffixFinset b u (u + d)).card := by
    refine ⟨r * cfDen b u + 2, ?_⟩
    obtain ⟨hlo, _⟩ := ostrowskiSuffixFinset_card_sandwich hb hu_ge1
      (U := u + (r * cfDen b u + 2)) (by omega)
    have hden_ge : r * cfDen b u + 2 ≤ cfDen b (u + (r * cfDen b u + 2) + 1) := by
      have h2 := cfDen_ge_add_two'' hb (u + (r * cfDen b u + 2) - 1)
      rw [show u + (r * cfDen b u + 2) - 1 + 2 = u + (r * cfDen b u + 2) + 1 by omega] at h2
      omega
    have hQu_ge1 : 1 ≤ cfDen b u := (cfDen_pos hb u).1
    by_contra hle; push Not at hle
    have hmul_le : cfDen b u * (ostrowskiSuffixFinset b u (u + (r * cfDen b u + 2))).card ≤
        r * cfDen b u := by
      rw [Nat.mul_comm]; exact Nat.mul_le_mul_right _ hle
    omega
  classical
  let d₀ : ℕ := Nat.find hex_U
  let U : ℕ := u + d₀
  have hU_ge : u ≤ U := by dsimp [U]; omega
  let S := ostrowskiSuffixFinset b u U
  have hr_lt_card : r < S.card := Nat.find_spec hex_U
  have hU_cap :
      (gaussConvDen α (U + 1) : ℝ) ≤ ((M_α + 2 : ℕ) : ℝ) * (gaussConvDen α u : ℝ) * (r : ℝ) ∧
        (S.card : ℝ) ≤ 2 * ((M_α + 2 : ℕ) : ℝ) * (r : ℝ) := by
    rcases hd0_eq : d₀ with _ | d1
    · have hUu : U = u := by dsimp [U]; rw [hd0_eq, Nat.add_zero]
      have hQ_step : cfDen b (U + 1) ≤ (M_α + 1) * cfDen b u := by
        rw [hUu]; exact cfDen_le_mul_succ_of_le hb hMα u
      have hQ_r : (gaussConvDen α (U + 1) : ℝ) ≤
          ((M_α + 2 : ℕ) : ℝ) * (gaussConvDen α u : ℝ) * (r : ℝ) := by
        have h1 : (gaussConvDen α (U + 1) : ℝ) ≤ ((M_α + 1 : ℕ) : ℝ) * (gaussConvDen α u : ℝ) := by
          exact_mod_cast hQ_step
        have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr_ge1
        have hm12 : ((M_α + 1 : ℕ) : ℝ) ≤ ((M_α + 2 : ℕ) : ℝ) := by
          exact_mod_cast (show M_α + 1 ≤ M_α + 2 by omega)
        calc (gaussConvDen α (U + 1) : ℝ)
            ≤ ((M_α + 2 : ℕ) : ℝ) * (gaussConvDen α u : ℝ) * 1 := by
              rw [mul_one]
              exact le_trans h1 (mul_le_mul_of_nonneg_right hm12 (le_of_lt hQu_pos))
          _ ≤ ((M_α + 2 : ℕ) : ℝ) * (gaussConvDen α u : ℝ) * (r : ℝ) :=
              mul_le_mul_of_nonneg_left hr1 (by positivity)
      have hc_base : S.card ≤ M_α + 1 := by
        dsimp [S]; rw [hUu, ostrowskiSuffixFinset_card_base hb hu_ge1]
        exact Nat.add_le_add_right (hMα u) 1
      have hc_r : (S.card : ℝ) ≤ 2 * ((M_α + 2 : ℕ) : ℝ) * (r : ℝ) := by
        have h1 : (S.card : ℝ) ≤ ((M_α + 2 : ℕ) : ℝ) := by
          exact_mod_cast (show S.card ≤ M_α + 2 by omega)
        have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr_ge1
        calc (S.card : ℝ) ≤ ((M_α + 2 : ℕ) : ℝ) := h1
          _ ≤ 2 * ((M_α + 2 : ℕ) : ℝ) * 1 := by
              have : (0 : ℝ) < ((M_α + 2 : ℕ) : ℝ) := by positivity
              linarith
          _ ≤ 2 * ((M_α + 2 : ℕ) : ℝ) * (r : ℝ) :=
              mul_le_mul_of_nonneg_left hr1 (by positivity)
      exact ⟨hQ_r, hc_r⟩
    · have hmin_d1 : (ostrowskiSuffixFinset b u (u + d1)).card ≤ r := by
        by_contra hgt; push Not at hgt
        have hlt_d0 : d1 < d₀ := by omega
        exact Nat.find_min hex_U hlt_d0 hgt
      obtain ⟨hlo_prev, _⟩ := ostrowskiSuffixFinset_card_sandwich hb hu_ge1
        (U := u + d1) (by omega)
      have hQ_prev : cfDen b (u + d1 + 1) ≤ cfDen b u * r :=
        le_trans hlo_prev (Nat.mul_le_mul_left _ hmin_d1)
      have hU_eq : U = u + d1 + 1 := by dsimp [U]; omega
      have hQ_step : cfDen b (U + 1) ≤ (M_α + 1) * (cfDen b u * r) := by
        rw [hU_eq]
        exact le_trans (cfDen_le_mul_succ_of_le hb hMα (u + d1 + 1))
          (Nat.mul_le_mul_left _ hQ_prev)
      have hQ_r : (gaussConvDen α (U + 1) : ℝ) ≤
          ((M_α + 2 : ℕ) : ℝ) * (gaussConvDen α u : ℝ) * (r : ℝ) := by
        have h1 : (gaussConvDen α (U + 1) : ℝ) ≤
            ((M_α + 1 : ℕ) : ℝ) * ((gaussConvDen α u : ℝ) * (r : ℝ)) := by
          exact_mod_cast hQ_step
        have hm12 : ((M_α + 1 : ℕ) : ℝ) ≤ ((M_α + 2 : ℕ) : ℝ) := by
          exact_mod_cast (show M_α + 1 ≤ M_α + 2 by omega)
        calc (gaussConvDen α (U + 1) : ℝ)
            ≤ ((M_α + 2 : ℕ) : ℝ) * ((gaussConvDen α u : ℝ) * (r : ℝ)) :=
              le_trans h1 (mul_le_mul_of_nonneg_right hm12 (by positivity))
          _ = ((M_α + 2 : ℕ) : ℝ) * (gaussConvDen α u : ℝ) * (r : ℝ) := by ring
      obtain ⟨_, hhi_cur⟩ := ostrowskiSuffixFinset_card_sandwich hb hu_ge1 hU_ge
      have hhi_r : (gaussConvDen α u : ℝ) * (S.card : ℝ) ≤
          2 * (gaussConvDen α (U + 1) : ℝ) := by
        exact_mod_cast hhi_cur
      have hc_r : (S.card : ℝ) ≤ 2 * ((M_α + 2 : ℕ) : ℝ) * (r : ℝ) := by
        apply le_of_mul_le_mul_left _ hQu_pos
        calc (gaussConvDen α u : ℝ) * (S.card : ℝ)
            ≤ 2 * (gaussConvDen α (U + 1) : ℝ) := hhi_r
          _ ≤ 2 * (((M_α + 2 : ℕ) : ℝ) * (gaussConvDen α u : ℝ) * (r : ℝ)) :=
              mul_le_mul_of_nonneg_left hQ_r zero_le_two
          _ = (gaussConvDen α u : ℝ) * (2 * ((M_α + 2 : ℕ) : ℝ) * (r : ℝ)) := by ring
      exact ⟨hQ_r, hc_r⟩
  -- Modular pigeonhole on `q ↦ q % r` over `S` (`(Finset.range r).card = r < S.card`)
  have hnot_inj : ¬ Set.InjOn (fun q : ℕ => q % r) (S : Set ℕ) := by
    intro hinj
    have hsub : Finset.image (fun q : ℕ => q % r) S ⊆ Finset.range r := by
      intro y hy
      rcases Finset.mem_image.mp hy with ⟨q, _, rfl⟩
      rw [Finset.mem_range]
      exact Nat.mod_lt q (lt_of_lt_of_le zero_lt_one hr_ge1)
    have hle_r : S.card ≤ r := by
      rw [← Finset.card_image_of_injOn hinj]
      calc (Finset.image (fun q : ℕ => q % r) S).card
          ≤ (Finset.range r).card := Finset.card_le_card hsub
        _ = r := Finset.card_range r
    omega
  unfold Set.InjOn at hnot_inj
  push Not at hnot_inj
  rcases hnot_inj with ⟨q₁, hq₁, q₂, hq₂, hmod_eq, hne⟩
  refine ⟨u, le_max_left _ _, U, hU_ge, q₁, hq₁, q₂, hq₂, hne, ?_⟩
  let dq : ℕ := if q₂ ≤ q₁ then q₁ - q₂ else q₂ - q₁
  have hdq_mod : dq % r = 0 := by
    dsimp [dq]
    split_ifs with hle
    · have h1 : q₂ + (q₁ - q₂) = q₁ := Nat.add_sub_cancel' hle
      have hdm1 := Nat.div_add_mod q₁ r
      have hdm2 := Nat.div_add_mod q₂ r
      rw [hmod_eq] at hdm1
      have hmul_sub : r * (q₁ / r - q₂ / r) = q₁ - q₂ := by
        have hdiv_le : q₂ / r ≤ q₁ / r := Nat.div_le_div_right hle
        rw [Nat.mul_sub_left_distrib]
        omega
      rw [← hmul_sub, Nat.mul_mod_right]
    · have hle' : q₁ ≤ q₂ := by omega
      have hmul_sub : r * (q₂ / r - q₁ / r) = q₂ - q₁ := by
        rw [Nat.mul_sub_left_distrib]
        have hdm1 := Nat.div_add_mod q₁ r
        have hdm2 := Nat.div_add_mod q₂ r
        rw [hmod_eq] at hdm1
        omega
      rw [← hmul_sub, Nat.mul_mod_right]
  let k : ℕ := dq / r
  have hdq_eq : dq = k * r := by
    have h := Nat.div_add_mod dq r
    rw [hdq_mod, add_zero, Nat.mul_comm] at h
    exact h.symm
  have hdq_lt : (dq : ℝ) < (gaussConvDen α (U + 1) : ℝ) := by
    simp only [Finset.mem_coe, S, ostrowskiSuffixFinset, Finset.mem_filter, Finset.mem_range] at hq₁ hq₂
    have hnat : dq < cfDen b (U + 1) := by dsimp [dq]; split_ifs <;> omega
    exact_mod_cast hnat
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast lt_of_lt_of_le zero_lt_one hr_ge1
  have hk_le : (k : ℝ) ≤ ((M_α + 2 : ℕ) : ℝ) * (gaussConvDen α u : ℝ) := by
    apply le_of_mul_le_mul_right _ hr_pos
    have hkr : (k : ℝ) * (r : ℝ) = (dq : ℝ) := by exact_mod_cast hdq_eq.symm
    rw [hkr]
    exact le_trans (le_of_lt hdq_lt) hU_cap.1
  have hnd_eq : nearestIntDist (((q₁ : ℤ) - (q₂ : ℤ) : ℝ) * β) =
      nearestIntDist ((k : ℝ) * ((r : ℝ) * β)) := by
    have hkr : (dq : ℝ) * β = (k : ℝ) * ((r : ℝ) * β) := by
      have : (dq : ℝ) = (k : ℝ) * (r : ℝ) := by exact_mod_cast hdq_eq
      rw [this]; ring
    dsimp [dq] at hkr
    split_ifs at hkr with hle
    · have hs : (((q₁ : ℤ) - (q₂ : ℤ) : ℝ) * β) = ((q₁ - q₂ : ℕ) : ℝ) * β := by
        rw [Nat.cast_sub hle]; push_cast; ring
      rw [hs, hkr]
    · have hle' : q₁ ≤ q₂ := by omega
      have hs : (((q₁ : ℤ) - (q₂ : ℤ) : ℝ) * β) = -(((q₂ - q₁ : ℕ) : ℝ) * β) := by
        rw [Nat.cast_sub hle']; push_cast; ring
      rw [hs, nearestIntDist_neg, hkr]
  rw [hnd_eq]
  have hScard_pos : (0 : ℝ) < (S.card : ℝ) :=
    lt_trans hr_pos (by exact_mod_cast hr_lt_card)
  have hnd_k : nearestIntDist ((k : ℝ) * ((r : ℝ) * β)) ≤
      (k : ℝ) * nearestIntDist ((r : ℝ) * β) := nearestIntDist_nat_mul_le k ((r : ℝ) * β)
  have hrb_lt : nearestIntDist ((r : ℝ) * β) < (c / K_M) / (r : ℝ) :=
    (lt_div_iff₀ hr_pos).mpr (by linarith [hr_app])
  calc nearestIntDist ((k : ℝ) * ((r : ℝ) * β))
      ≤ (k : ℝ) * nearestIntDist ((r : ℝ) * β) := hnd_k
    _ ≤ (((M_α + 2 : ℕ) : ℝ) * (gaussConvDen α u : ℝ)) * nearestIntDist ((r : ℝ) * β) :=
        mul_le_mul_of_nonneg_right hk_le (nearestIntDist_nonneg _)
    _ < (((M_α + 2 : ℕ) : ℝ) * (gaussConvDen α u : ℝ)) * ((c / K_M) / (r : ℝ)) :=
        mul_lt_mul_of_pos_left hrb_lt (by positivity)
    _ = (c / 2) / (2 * ((M_α + 2 : ℕ) : ℝ) * (r : ℝ)) := by
        dsimp [K_M]
        have hm_ne : ((M_α + 2 : ℕ) : ℝ) ≠ 0 := by positivity
        field_simp [hm_ne, ne_of_gt hQu_pos, ne_of_gt hr_pos]
        ring
    _ ≤ (c / 2) / (S.card : ℝ) :=
        div_le_div_of_nonneg_left (by positivity) hScard_pos hU_cap.2
    _ < c / (S.card : ℝ) := div_lt_div_of_pos_right (by linarith) hScard_pos

private lemma ostrowski_collapse_of_bad_both {α β : ℝ}
    (hbadα : IsBadlyApproxReal α) (hbadβ : IsBadlyApproxReal β)
    (hLP : LittlewoodPair α β) :
    ∀ c > (0 : ℝ), ∀ u₀ : ℕ, ∃ u ≥ u₀, ∃ U ≥ u,
      let S := ostrowskiSuffixFinset (gaussPQ (Int.fract α)) u U
      ∃ q₁ ∈ S, ∃ q₂ ∈ S, q₁ ≠ q₂ ∧
        nearestIntDist (((q₁ : ℤ) - (q₂ : ℤ) : ℝ) * β) < c / (S.card : ℝ) := by
  obtain ⟨hirr, M_α, _, hMα⟩ := (isBadlyApproxReal_iff_bounded_gaussPQ α).mp hbadα
  obtain ⟨hfirr, hf0, hf1⟩ := fract_irrational_bounds'' hirr
  let b := gaussPQ (Int.fract α)
  have hb : ∀ n, 1 ≤ b n := gaussPQ_ge_one hfirr hf0 hf1
  rcases hbadβ with ⟨c_β, hcβ_pos, hβ_lb⟩
  intro c hc_pos u₀
  let u_base : ℕ := max u₀ 1
  have hQ_ub3_pos : (0 : ℝ) < (gaussConvDen α (u_base + 3) : ℝ) := by
    exact_mod_cast lt_of_lt_of_le zero_lt_one (cfDen_pos hb (u_base + 3)).1
  let R_M : ℝ := 2 * ((M_α + 1 : ℕ) : ℝ) ^ 4
  have hRM_pos : 0 < R_M := by dsimp [R_M]; positivity
  let ε : ℝ := min (c_β / (2 * (gaussConvDen α (u_base + 3) : ℝ))) (c / (2 * R_M))
  have hε_pos : 0 < ε :=
    lt_min (div_pos hcβ_pos (mul_pos two_pos hQ_ub3_pos))
      (div_pos hc_pos (mul_pos two_pos hRM_pos))
  obtain ⟨q, _, hq_ge1, hLP_q⟩ := hLP ε hε_pos 1
  let u : ℕ := ostrowskiVal α q
  have hβ_q : c_β ≤ (q : ℝ) * nearestIntDist ((q : ℝ) * β) := hβ_lb q hq_ge1
  have hα_lt : nearestIntDist ((q : ℝ) * α) < 1 / (gaussConvDen α (u_base + 3) : ℝ) := by
    have h1 : nearestIntDist ((q : ℝ) * α) * c_β ≤
        (q : ℝ) * nearestIntDist ((q : ℝ) * α) * nearestIntDist ((q : ℝ) * β) := by
      calc nearestIntDist ((q : ℝ) * α) * c_β
          ≤ nearestIntDist ((q : ℝ) * α) * ((q : ℝ) * nearestIntDist ((q : ℝ) * β)) :=
            mul_le_mul_of_nonneg_left hβ_q (nearestIntDist_nonneg _)
        _ = (q : ℝ) * nearestIntDist ((q : ℝ) * α) * nearestIntDist ((q : ℝ) * β) := by ring
    have h2 : nearestIntDist ((q : ℝ) * α) * c_β <
        c_β / (2 * (gaussConvDen α (u_base + 3) : ℝ)) :=
      lt_of_le_of_lt h1 (lt_of_lt_of_le hLP_q (min_le_left _ _))
    have h3 : nearestIntDist ((q : ℝ) * α) < 1 / (2 * (gaussConvDen α (u_base + 3) : ℝ)) := by
      have := (lt_div_iff₀ hcβ_pos).mpr h2
      calc nearestIntDist ((q : ℝ) * α)
          < (c_β / (2 * (gaussConvDen α (u_base + 3) : ℝ))) / c_β := this
        _ = 1 / (2 * (gaussConvDen α (u_base + 3) : ℝ)) := by
            field_simp [ne_of_gt hcβ_pos, ne_of_gt hQ_ub3_pos]
    exact lt_trans h3 (one_div_lt_one_div_of_lt hQ_ub3_pos (by linarith))
  have hα_lo := (ostrowski_nearestIntDist_sandwich hirr hq_ge1).1
  have hu_ge_base : u_base ≤ u := by
    by_contra hlt; push Not at hlt
    have hmono : (gaussConvDen α (u + 3) : ℝ) ≤ (gaussConvDen α (u_base + 3) : ℝ) := by
      exact_mod_cast cfDen_mono'' hb (by omega : u + 3 ≤ u_base + 3)
    have hQu3_pos : (0 : ℝ) < (gaussConvDen α (u + 3) : ℝ) := by
      exact_mod_cast lt_of_lt_of_le zero_lt_one (cfDen_pos hb (u + 3)).1
    have : 1 / (gaussConvDen α (u_base + 3) : ℝ) ≤ 1 / (gaussConvDen α (u + 3) : ℝ) :=
      one_div_le_one_div_of_le hQu3_pos hmono
    dsimp [u] at this; linarith
  have hu_ge1 : 1 ≤ u := le_trans (le_max_right _ _) hu_ge_base
  -- Choose smallest `U` with `q < cfDen b (U + 1)`
  have hex_U : ∃ U : ℕ, q < cfDen b (U + 1) :=
    ⟨q + 1, lt_of_lt_of_le (by omega) (cfDen_ge_add_two'' hb q)⟩
  classical
  let U : ℕ := Nat.find hex_U
  have hq_lt_U1 : q < cfDen b (U + 1) := Nat.find_spec hex_U
  obtain ⟨hu_dig_pos, hu_min, _⟩ := ostrowskiValSeq_spec hb hq_ge1
  have hU_ge_u : u ≤ U := by
    by_contra hlt; push Not at hlt
    have haux_gt : ∀ (K z : ℕ), K < u → ostrowskiDigitsAux b K z u = 0 := by
      intro K
      induction K with
      | zero =>
          intro _ _; dsimp [ostrowskiDigitsAux]; split_ifs <;> omega
      | succ i ihi =>
          intro z hi; dsimp [ostrowskiDigitsAux]; split_ifs with h1
          · omega
          · exact ihi (z % cfDen b (i + 1)) (by omega)
    have hdigU := congrFun (ostrowskiDigit_eq_aux hb (k := U) hq_lt_U1) u
    rw [haux_gt U q hlt] at hdigU
    dsimp [u, ostrowskiVal, b] at hdigU hu_dig_pos
    omega
  have hQU_le_q : cfDen b U ≤ q := by
    rcases hU0 : U with _ | U'
    · omega
    · by_contra hlt_q; push Not at hlt_q
      have hlt_idx : U' < U := by omega
      exact Nat.find_min hex_U hlt_idx hlt_q
  let S := ostrowskiSuffixFinset b u U
  have hq_mem : q ∈ S := by
    simp only [S, ostrowskiSuffixFinset, Finset.mem_filter, Finset.mem_range]
    exact ⟨hq_lt_U1, fun m hm => hu_min m hm⟩
  have h0_mem : 0 ∈ S := by
    simp only [S, ostrowskiSuffixFinset, Finset.mem_filter, Finset.mem_range]
    refine ⟨lt_of_lt_of_le zero_lt_one (cfDen_pos hb (U + 1)).1, fun m _ => ?_⟩
    have h01 : 0 < cfDen b 1 := lt_of_lt_of_le zero_lt_one (cfDen_pos hb 1).1
    rw [congrFun (ostrowskiDigit_eq_aux hb (k := 0) h01) m]
    dsimp [ostrowskiDigitsAux]; split_ifs <;> rfl
  refine ⟨u, le_trans (le_max_left _ _) hu_ge_base, U, hU_ge_u, q, hq_mem, 0, h0_mem,
    by omega, ?_⟩
  have hsub0 : (((q : ℤ) - ((0 : ℕ) : ℤ) : ℝ) * β) = (q : ℝ) * β := by push_cast; ring
  rw [hsub0]
  have hQU1_le : (gaussConvDen α (U + 1) : ℝ) ≤ ((M_α + 1 : ℕ) : ℝ) * (q : ℝ) := by
    have hnat : cfDen b (U + 1) ≤ (M_α + 1) * q :=
      le_trans (cfDen_le_mul_succ_of_le hb hMα U) (Nat.mul_le_mul_left _ hQU_le_q)
    exact_mod_cast hnat
  have hQu3_le : (gaussConvDen α (u + 3) : ℝ) ≤
      ((M_α + 1 : ℕ) : ℝ) ^ 3 * (gaussConvDen α u : ℝ) := by
    exact_mod_cast cfDen_add_le_pow_mul hb hMα u 3
  obtain ⟨hcard_lo, hcard_hi⟩ := ostrowskiSuffixFinset_card_sandwich hb hu_ge1 hU_ge_u
  have hQu_pos : (0 : ℝ) < (gaussConvDen α u : ℝ) := by
    exact_mod_cast lt_of_lt_of_le zero_lt_one (cfDen_pos hb u).1
  have hQU1_pos : (0 : ℝ) < (gaussConvDen α (U + 1) : ℝ) := by
    exact_mod_cast lt_of_lt_of_le zero_lt_one (cfDen_pos hb (U + 1)).1
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast lt_of_lt_of_le zero_lt_one hq_ge1
  have hScard_pos : (0 : ℝ) < (S.card : ℝ) := by
    have h1 : 1 ≤ cfDen b (U + 1) := (cfDen_pos hb (U + 1)).1
    have h2 : 1 ≤ S.card := by
      by_contra h0; push Not at h0
      have hs0 : S.card = 0 := by omega
      dsimp [S] at hs0; rw [hs0, mul_zero] at hcard_lo; omega
    exact_mod_cast lt_of_lt_of_le zero_lt_one h2
  have hcard_hi_r : (gaussConvDen α u : ℝ) * (S.card : ℝ) ≤
      2 * (gaussConvDen α (U + 1) : ℝ) := by
    exact_mod_cast hcard_hi
  have hqα_gt : (q : ℝ) / (gaussConvDen α (u + 3) : ℝ) <
      (q : ℝ) * nearestIntDist ((q : ℝ) * α) := by
    have := mul_lt_mul_of_pos_left hα_lo hq_pos
    rwa [mul_one_div] at this
  have hQu3_pos : (0 : ℝ) < (gaussConvDen α (u + 3) : ℝ) := by
    exact_mod_cast lt_of_lt_of_le zero_lt_one (cfDen_pos hb (u + 3)).1
  have hqb_lt : nearestIntDist ((q : ℝ) * β) <
      ε * (gaussConvDen α (u + 3) : ℝ) / (q : ℝ) := by
    have h1 : ((q : ℝ) / (gaussConvDen α (u + 3) : ℝ)) * nearestIntDist ((q : ℝ) * β) ≤
        (q : ℝ) * nearestIntDist ((q : ℝ) * α) * nearestIntDist ((q : ℝ) * β) :=
      mul_le_mul_of_nonneg_right (le_of_lt hqα_gt) (nearestIntDist_nonneg _)
    have h2 : ((q : ℝ) / (gaussConvDen α (u + 3) : ℝ)) * nearestIntDist ((q : ℝ) * β) < ε :=
      lt_of_le_of_lt h1 hLP_q
    rw [lt_div_iff₀ hq_pos]
    have h3 : (q : ℝ) * nearestIntDist ((q : ℝ) * β) <
        ε * (gaussConvDen α (u + 3) : ℝ) := by
      have := (div_lt_iff₀ hQu3_pos).mp (by
        rw [div_mul_eq_mul_div] at h2; exact h2)
      linarith
    linarith
  have hε_le : ε ≤ c / (2 * R_M) := min_le_right _ _
  have hScard_bd : (S.card : ℝ) * ((gaussConvDen α (u + 3) : ℝ) / (q : ℝ)) ≤ R_M := by
    apply le_of_mul_le_mul_left _ (mul_pos hQu_pos hq_pos)
    calc ((gaussConvDen α u : ℝ) * (q : ℝ)) *
            ((S.card : ℝ) * ((gaussConvDen α (u + 3) : ℝ) / (q : ℝ)))
        = ((gaussConvDen α u : ℝ) * (S.card : ℝ)) * (gaussConvDen α (u + 3) : ℝ) := by
          field_simp [ne_of_gt hq_pos]
      _ ≤ (2 * (gaussConvDen α (U + 1) : ℝ)) *
            (((M_α + 1 : ℕ) : ℝ) ^ 3 * (gaussConvDen α u : ℝ)) :=
          mul_le_mul hcard_hi_r hQu3_le (le_of_lt hQu3_pos) (by positivity)
      _ ≤ (2 * (((M_α + 1 : ℕ) : ℝ) * (q : ℝ))) *
            (((M_α + 1 : ℕ) : ℝ) ^ 3 * (gaussConvDen α u : ℝ)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hQU1_le zero_le_two)
            (by positivity)
      _ = ((gaussConvDen α u : ℝ) * (q : ℝ)) * R_M := by dsimp [R_M]; ring
  calc nearestIntDist ((q : ℝ) * β)
      < ε * ((gaussConvDen α (u + 3) : ℝ) / (q : ℝ)) := by
        rwa [mul_div_assoc] at hqb_lt
    _ ≤ (c / (2 * R_M)) * ((gaussConvDen α (u + 3) : ℝ) / (q : ℝ)) :=
        mul_le_mul_of_nonneg_right hε_le (le_of_lt (div_pos hQu3_pos hq_pos))
    _ ≤ (c / 2) / (S.card : ℝ) := by
        rw [le_div_iff₀ hScard_pos]
        calc (c / (2 * R_M)) * ((gaussConvDen α (u + 3) : ℝ) / (q : ℝ)) * (S.card : ℝ)
            = (c / (2 * R_M)) * ((S.card : ℝ) * ((gaussConvDen α (u + 3) : ℝ) / (q : ℝ))) := by
              ring
          _ ≤ (c / (2 * R_M)) * R_M :=
              mul_le_mul_of_nonneg_left hScard_bd (by positivity)
          _ = c / 2 := by field_simp [ne_of_gt hRM_pos]
    _ < c / (S.card : ℝ) := div_lt_div_of_pos_right (by linarith) hScard_pos

/-- **Complete Bidirectional Ostrowski–Delone Minimum-Spacing Equivalence for `α ∈ Bad(ℝ)`**:
for every `α ∈ Bad(ℝ)` and **every** `β ∈ ℝ` (requiring no `Bad(ℝ)` hypothesis on `β`),
`LittlewoodPair α β` holds **if and only if** the Ostrowski suffix phase nets `S(u, U)` collapse
below `c / S(u, U).card` at arbitrarily large base scales `u`. -/
theorem littlewoodPair_iff_ostrowski_delone_collapse_of_isBadlyApproxReal
    {α : ℝ} (hbadα : IsBadlyApproxReal α) (β : ℝ) :
    LittlewoodPair α β ↔
      ∀ c > (0 : ℝ), ∀ u₀ : ℕ, ∃ u ≥ u₀, ∃ U ≥ u,
        let S := ostrowskiSuffixFinset (gaussPQ (Int.fract α)) u U
        ∃ q₁ ∈ S, ∃ q₂ ∈ S, q₁ ≠ q₂ ∧
          nearestIntDist (((q₁ : ℤ) - (q₂ : ℤ) : ℝ) * β) < c / (S.card : ℝ) := by
  have hirr := ((isBadlyApproxReal_iff_bounded_gaussPQ α).mp hbadα).1
  constructor
  · intro hLP
    by_cases hbadβ : IsBadlyApproxReal β
    · exact ostrowski_collapse_of_bad_both hbadα hbadβ hLP
    · exact ostrowski_collapse_of_not_bad_right hbadα hbadβ
  · exact littlewoodPair_of_ostrowski_delone_collapse hirr

/-- **Specialization to `(√2, √3)`**: `LittlewoodPair √2 √3` is unconditionally equivalent to
Ostrowski–Delone minimum-spacing collapse of `{q √3 mod 1}` on the `(√2)`-Ostrowski suffix nets. -/
theorem littlewoodPair_sqrt2_sqrt3_iff_ostrowski_delone_collapse :
    LittlewoodPair (Real.sqrt 2) (Real.sqrt 3) ↔
      ∀ c > (0 : ℝ), ∀ u₀ : ℕ, ∃ u ≥ u₀, ∃ U ≥ u,
        let S := ostrowskiSuffixFinset (gaussPQ (Int.fract (Real.sqrt 2))) u U
        ∃ q₁ ∈ S, ∃ q₂ ∈ S, q₁ ≠ q₂ ∧
          nearestIntDist (((q₁ : ℤ) - (q₂ : ℤ) : ℝ) * Real.sqrt 3) < c / (S.card : ℝ) := by
  have hnot2 : ¬ IsSquare (2 : ℕ) := by
    rintro ⟨k, hk⟩
    rcases k with _ | _ | _ | k
    all_goals simp [Nat.add_mul, Nat.mul_add] at hk
    omega
  exact littlewoodPair_iff_ostrowski_delone_collapse_of_isBadlyApproxReal
    (by simpa using (isBadlyApproxReal_sqrt hnot2).2) (Real.sqrt 3)

/-- **Global Ostrowski–Delone Minimum-Spacing Equivalence for the 1930 Real Littlewood Conjecture**:
`LittlewoodStatement` holds across all `(α, β) ∈ ℝ²` if and only if Ostrowski–Delone minimum-spacing
collapse holds for every `α ∈ Bad(ℝ)` and `β ∈ ℝ`. -/
theorem littlewoodStatement_iff_ostrowski_delone_collapse :
    LittlewoodStatement ↔
      ∀ α β : ℝ, IsBadlyApproxReal α →
        ∀ c > (0 : ℝ), ∀ u₀ : ℕ, ∃ u ≥ u₀, ∃ U ≥ u,
          let S := ostrowskiSuffixFinset (gaussPQ (Int.fract α)) u U
          ∃ q₁ ∈ S, ∃ q₂ ∈ S, q₁ ≠ q₂ ∧
            nearestIntDist (((q₁ : ℤ) - (q₂ : ℤ) : ℝ) * β) < c / (S.card : ℝ) := by
  constructor
  · intro hLS α β hbadα
    exact (littlewoodPair_iff_ostrowski_delone_collapse_of_isBadlyApproxReal hbadα β).mp (hLS α β)
  · intro hcol α β
    by_cases hbadα : IsBadlyApproxReal α
    · exact (littlewoodPair_iff_ostrowski_delone_collapse_of_isBadlyApproxReal hbadα β).mpr
        (hcol α β hbadα)
    · exact littlewoodPair_of_not_isBadlyApproxReal_left hbadα β

/-! ## Section 2: 1-Digit Buffered Ostrowski Direct-Sum Factorization & Multi-Block Torus Sumset Embedding -/

private lemma ostrowskiDigitsAux_gt_zero'' (b : ℕ → ℕ) :
    ∀ (k q m : ℕ), k < m → ostrowskiDigitsAux b k q m = 0
  | 0, _, m, hlt => by
      dsimp [ostrowskiDigitsAux]
      split_ifs with h0
      · omega
      · rfl
  | k + 1, q, m, hlt => by
      dsimp [ostrowskiDigitsAux]
      split_ifs with h1
      · omega
      · exact ostrowskiDigitsAux_gt_zero'' b k (q % cfDen b (k + 1)) m (by omega)

private lemma ostrowskiDigit_zero_above {b : ℕ → ℕ} (hb : ∀ n, 1 ≤ b n)
    {k q m : ℕ} (hq : q < cfDen b (k + 1)) (hm : k < m) :
    ostrowskiDigit b q m = 0 := by
  rw [congrFun (ostrowskiDigit_eq_aux hb (k := k) hq) m]
  exact ostrowskiDigitsAux_gt_zero'' b k q m hm

private lemma ostrowskiDigit_zero_all'' {b : ℕ → ℕ} (hb : ∀ n, 1 ≤ b n) (m : ℕ) :
    ostrowskiDigit b 0 m = 0 := by
  have h01 : 0 < cfDen b 1 := lt_of_lt_of_le zero_lt_one (cfDen_pos hb 1).1
  rw [congrFun (ostrowskiDigit_eq_aux hb (k := 0) h01) m]
  dsimp [ostrowskiDigitsAux]; split_ifs <;> rfl

private lemma eq_zero_of_lt_cfDen_and_digits_zero'' {b : ℕ → ℕ} (hb : ∀ n, 1 ≤ b n)
    {u q : ℕ} (hq : q < cfDen b u) (hzero : ∀ m < u, ostrowskiDigit b q m = 0) :
    q = 0 := by
  by_cases hq0 : q = 0
  · exact hq0
  · exfalso
    obtain ⟨hu_pos, _, _⟩ := ostrowskiValSeq_spec hb (Nat.pos_of_ne_zero hq0)
    have hv_ge : u ≤ ostrowskiValSeq b q := by
      by_contra hlt; push Not at hlt
      have := hzero (ostrowskiValSeq b q) hlt
      omega
    rcases u with _ | k
    · have : cfDen b 0 = 1 := rfl
      omega
    · have h0 := ostrowskiDigit_zero_above hb (k := k) hq (m := ostrowskiValSeq b q) (by omega)
      omega

private lemma ostrowskiDigit_top_and_low {b : ℕ → ℕ} (hb : ∀ n, 1 ≤ b n)
    {K q : ℕ} (hq : q < cfDen b (K + 2)) :
    ostrowskiDigit b q (K + 1) = q / cfDen b (K + 1) ∧
      ∀ m < K + 1, ostrowskiDigit b q m = ostrowskiDigit b (q % cfDen b (K + 1)) m := by
  have hQ_pos : 0 < cfDen b (K + 1) := lt_of_lt_of_le zero_lt_one (cfDen_pos hb (K + 1)).1
  have hr_lt : q % cfDen b (K + 1) < cfDen b (K + 1) := Nat.mod_lt q hQ_pos
  refine ⟨?_, fun m hm => ?_⟩
  · rw [congrFun (ostrowskiDigit_eq_aux hb (k := K + 1) hq) (K + 1)]
    dsimp [ostrowskiDigitsAux]
    simp
  · rw [congrFun (ostrowskiDigit_eq_aux hb (k := K + 1) hq) m,
      congrFun (ostrowskiDigit_eq_aux hb (k := K) hr_lt) m]
    dsimp [ostrowskiDigitsAux]
    split_ifs with h1
    · omega
    · rfl

private lemma eq_of_ostrowskiDigit_eq {b : ℕ → ℕ} (hb : ∀ n, 1 ≤ b n)
    {q₁ q₂ : ℕ} (hdig : ∀ m, ostrowskiDigit b q₁ m = ostrowskiDigit b q₂ m) :
    q₁ = q₂ := by
  obtain ⟨hsup₁, hsum₁, _, _, _⟩ := ostrowskiDigit_spec hb q₁
  obtain ⟨hsup₂, hsum₂, _, _, _⟩ := ostrowskiDigit_spec hb q₂
  let N := max (q₁ + 2) (q₂ + 2)
  have hext₁ : ∑ m ∈ Finset.range N, ostrowskiDigit b q₁ m * cfDen b m = q₁ := by
    rw [show N = (q₁ + 2) + (N - (q₁ + 2)) by dsimp [N]; omega, Finset.sum_range_add]
    have h0 : ∑ x ∈ Finset.range (N - (q₁ + 2)),
        ostrowskiDigit b q₁ (q₁ + 2 + x) * cfDen b (q₁ + 2 + x) = 0 :=
      Finset.sum_eq_zero (fun x _ => by rw [hsup₁ _ (by omega), zero_mul])
    rw [h0, add_zero]; exact hsum₁
  have hext₂ : ∑ m ∈ Finset.range N, ostrowskiDigit b q₂ m * cfDen b m = q₂ := by
    rw [show N = (q₂ + 2) + (N - (q₂ + 2)) by dsimp [N]; omega, Finset.sum_range_add]
    have h0 : ∑ x ∈ Finset.range (N - (q₂ + 2)),
        ostrowskiDigit b q₂ (q₂ + 2 + x) * cfDen b (q₂ + 2 + x) = 0 :=
      Finset.sum_eq_zero (fun x _ => by rw [hsup₂ _ (by omega), zero_mul])
    rw [h0, add_zero]; exact hsum₂
  rw [← hext₁, ← hext₂]
  exact Finset.sum_congr rfl (fun m _ => by rw [hdig m])

/-- **1-Digit Buffered Ostrowski Digit-Additivity Theorem**:
for any `b : ℕ → ℕ` (`∀ n, 1 ≤ b n`), scales `1 ≤ u ≤ k` and `k + 2 ≤ U`, any upper-block element
`q' ∈ ostrowskiSuffixFinset b (k + 2) U`, and any lower-block element
`r ∈ ostrowskiSuffixFinset b u k`, their sum satisfies `q' + r < cfDen b (U + 1)` and adds digits
coordinatewise with zero Markov carry across all indices `m ∈ ℕ`:
`ostrowskiDigit b (q' + r) m = ostrowskiDigit b q' m + ostrowskiDigit b r m`. -/
theorem ostrowskiSuffix_buffered_digit_add {b : ℕ → ℕ} (hb : ∀ n, 1 ≤ b n)
    {u k U q' r : ℕ} (hu : 1 ≤ u) (huk : u ≤ k) (hkU : k + 2 ≤ U)
    (hq' : q' ∈ ostrowskiSuffixFinset b (k + 2) U)
    (hr : r ∈ ostrowskiSuffixFinset b u k) :
    q' + r < cfDen b (U + 1) ∧
      ∀ m : ℕ, ostrowskiDigit b (q' + r) m = ostrowskiDigit b q' m + ostrowskiDigit b r m := by
  have _ := hu
  have _ := huk
  simp only [ostrowskiSuffixFinset, Finset.mem_filter, Finset.mem_range] at hr
  rcases hr with ⟨hr_lt, _⟩
  suffices h : ∀ (d : ℕ) (x : ℕ),
      x ∈ ostrowskiSuffixFinset b (k + 2) (k + 2 + d) →
      x + r < cfDen b (k + 2 + d + 1) ∧
        ∀ m : ℕ, ostrowskiDigit b (x + r) m = ostrowskiDigit b x m + ostrowskiDigit b r m by
    have hd := h (U - (k + 2)) q' (by rwa [show k + 2 + (U - (k + 2)) = U by omega])
    rwa [show k + 2 + (U - (k + 2)) = U by omega] at hd
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
      intro x hx
      simp only [ostrowskiSuffixFinset, Finset.mem_filter, Finset.mem_range] at hx
      rcases hx with ⟨hx_lt, hx_z⟩
      rcases d with _ | d1
      · -- Base case `d = 0` (`U = k + 2`)
        simp only [Nat.add_zero] at hx_lt ⊢
        let Q := cfDen b (k + 2)
        have hQ_pos : 0 < Q := lt_of_lt_of_le zero_lt_one (cfDen_pos hb (k + 2)).1
        obtain ⟨hx_top, hx_low⟩ := ostrowskiDigit_top_and_low hb (K := k + 1) hx_lt
        have hrem0 : x % Q = 0 := by
          apply eq_zero_of_lt_cfDen_and_digits_zero'' hb (u := k + 2) (Nat.mod_lt x hQ_pos)
          intro m hm
          rw [← hx_low m hm]
          exact hx_z m hm
        have hx_eq : (x / Q) * Q = x := by
          have h := Nat.div_add_mod x Q
          rw [hrem0, add_zero, Nat.mul_comm] at h
          exact h
        have hrec_k3 : cfDen b (k + 3) = b (k + 2) * Q + cfDen b (k + 1) := rfl
        have hQk1_le : cfDen b (k + 1) ≤ Q := cfDen_le_succ'' hb (k + 1)
        have hd_le : x / Q ≤ b (k + 2) := by
          have hlt_mul : x < (b (k + 2) + 1) * Q := by
            calc x < cfDen b (k + 3) := hx_lt
              _ = b (k + 2) * Q + cfDen b (k + 1) := hrec_k3
              _ ≤ b (k + 2) * Q + Q := Nat.add_le_add_left hQk1_le _
              _ = (b (k + 2) + 1) * Q := by ring
          have := (Nat.div_lt_iff_lt_mul hQ_pos).mpr hlt_mul
          omega
        have hsum_lt : x + r < cfDen b (k + 3) := by
          rw [← hx_eq, hrec_k3]
          have : (x / Q) * Q ≤ b (k + 2) * Q := Nat.mul_le_mul_right Q hd_le
          omega
        refine ⟨hsum_lt, fun m => ?_⟩
        obtain ⟨hsum_top, hsum_low⟩ := ostrowskiDigit_top_and_low hb (K := k + 1) hsum_lt
        have hr_lt_Q : r < Q := lt_of_lt_of_le hr_lt hQk1_le
        have hxr0 : x + r = r + (x / Q) * Q := by linarith [hx_eq]
        have hsum_div : (x + r) / Q = x / Q := by
          rw [hxr0, Nat.add_mul_div_right _ _ hQ_pos,
            Nat.div_eq_of_lt hr_lt_Q, zero_add]
        have hsum_mod : (x + r) % Q = r := by
          rw [hxr0, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr_lt_Q]
        by_cases hm_lt : m < k + 2
        · rw [hsum_low m hm_lt, hsum_mod, hx_z m hm_lt, zero_add]
        · by_cases hm_eq : m = k + 2
          · subst hm_eq
            have hr_z : ostrowskiDigit b r (k + 2) = 0 :=
              ostrowskiDigit_zero_above hb (k := k) hr_lt (by omega)
            rw [hsum_top, hx_top, hsum_div, hr_z, add_zero]
          · have hm_gt : k + 2 < m := by omega
            rw [ostrowskiDigit_zero_above hb (k := k + 2) hsum_lt hm_gt,
              ostrowskiDigit_zero_above hb (k := k + 2) hx_lt hm_gt,
              ostrowskiDigit_zero_above hb (k := k) hr_lt (by omega)]
      · -- Step case `d = d1 + 1` (`W = k + 2 + d1`, `U = W + 1`)
        let W := k + 2 + d1
        have hx_lt_W2 : x < cfDen b (W + 2) := by
          dsimp [W]; simpa [Nat.add_assoc] using hx_lt
        let Q := cfDen b (W + 1)
        have hQ_pos : 0 < Q := lt_of_lt_of_le zero_lt_one (cfDen_pos hb (W + 1)).1
        obtain ⟨hx_top, hx_low⟩ := ostrowskiDigit_top_and_low hb (K := W) hx_lt_W2
        let x_rem := x % Q
        have hx_rem_lt : x_rem < Q := Nat.mod_lt x hQ_pos
        have hx_rem_z : ∀ m < k + 2, ostrowskiDigit b x_rem m = 0 := by
          intro m hm
          dsimp [x_rem, Q]
          rw [← hx_low m (by dsimp [W]; omega)]
          exact hx_z m hm
        have hx_rem_mem : x_rem ∈ ostrowskiSuffixFinset b (k + 2) W := by
          simp only [ostrowskiSuffixFinset, Finset.mem_filter, Finset.mem_range]
          exact ⟨hx_rem_lt, hx_rem_z⟩
        obtain ⟨hrem_add_lt, hrem_dig⟩ := ih d1 (by omega) x_rem hx_rem_mem
        have hrec_W2 : cfDen b (W + 2) = b (W + 1) * Q + cfDen b W := rfl
        have hQW_le : cfDen b W ≤ Q := cfDen_le_succ'' hb W
        have hx_dm : (x / Q) * Q + x_rem = x := by
          dsimp [x_rem]; have h := Nat.div_add_mod x Q; rwa [Nat.mul_comm] at h
        have hsum_lt_W2 : x + r < cfDen b (W + 2) := by
          by_cases hd_lt : x / Q < b (W + 1)
          · have hd1_le : x / Q + 1 ≤ b (W + 1) := by omega
            rw [← hx_dm, hrec_W2]
            calc (x / Q) * Q + x_rem + r
                = (x / Q) * Q + (x_rem + r) := by ring
              _ < (x / Q) * Q + Q := Nat.add_lt_add_left hrem_add_lt _
              _ = (x / Q + 1) * Q := by ring
              _ ≤ b (W + 1) * Q := Nat.mul_le_mul_right Q hd1_le
              _ ≤ b (W + 1) * Q + cfDen b W := Nat.le_add_right _ _
          · have hd_le : x / Q ≤ b (W + 1) := by
              have hlt_mul : x < (b (W + 1) + 1) * Q := by
                calc x < cfDen b (W + 2) := hx_lt_W2
                  _ = b (W + 1) * Q + cfDen b W := hrec_W2
                  _ ≤ b (W + 1) * Q + Q := Nat.add_le_add_left hQW_le _
                  _ = (b (W + 1) + 1) * Q := by ring
              have := (Nat.div_lt_iff_lt_mul hQ_pos).mpr hlt_mul
              omega
            have hd_eq : x / Q = b (W + 1) := by omega
            have hrem_lt_W : x_rem < cfDen b W := by
              rw [hrec_W2] at hx_lt_W2
              rw [hd_eq] at hx_dm
              omega
            rcases d1 with _ | d2
            · -- `W = k + 2`, so `x_rem < cfDen b (k + 2)` and digits `< k + 2` vanish → `x_rem = 0`
              have hx_rem0 : x_rem = 0 :=
                eq_zero_of_lt_cfDen_and_digits_zero'' hb (u := k + 2)
                  (by simpa [W] using hrem_lt_W) hx_rem_z
              have hr_lt_W : r < cfDen b W :=
                lt_of_lt_of_le hr_lt (by dsimp [W]; exact cfDen_le_succ'' hb (k + 1))
              rw [← hx_dm, hd_eq, hx_rem0, add_zero, hrec_W2]
              omega
            · -- `W = k + 2 + (d2 + 1) = (k + 2 + d2) + 1`, apply `ih d2`!
              have hx_rem_mem2 : x_rem ∈ ostrowskiSuffixFinset b (k + 2) (k + 2 + d2) := by
                simp only [ostrowskiSuffixFinset, Finset.mem_filter, Finset.mem_range]
                exact ⟨by simpa [W, Nat.add_assoc] using hrem_lt_W, hx_rem_z⟩
              obtain ⟨hrem2_lt, _⟩ := ih d2 (by omega) x_rem hx_rem_mem2
              have hrem2_W : x_rem + r < cfDen b W := by
                simpa [W, Nat.add_assoc] using hrem2_lt
              rw [← hx_dm, hd_eq, hrec_W2]
              omega
        have hsum_lt_goal : x + r < cfDen b (k + 2 + (d1 + 1) + 1) := by
          simpa [W, Nat.add_assoc] using hsum_lt_W2
        refine ⟨hsum_lt_goal, fun m => ?_⟩
        obtain ⟨hsum_top, hsum_low⟩ := ostrowskiDigit_top_and_low hb (K := W) hsum_lt_W2
        have hxr1 : x + r = (x_rem + r) + (x / Q) * Q := by linarith [hx_dm]
        have hsum_div : (x + r) / Q = x / Q := by
          rw [hxr1, Nat.add_mul_div_right _ _ hQ_pos,
            Nat.div_eq_of_lt hrem_add_lt, zero_add]
        have hsum_mod : (x + r) % Q = x_rem + r := by
          rw [hxr1, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hrem_add_lt]
        by_cases hm_lt : m < W + 1
        · rw [hsum_low m hm_lt, hsum_mod, hrem_dig m, ← hx_low m hm_lt]
        · by_cases hm_eq : m = W + 1
          · subst hm_eq
            have hr_z : ostrowskiDigit b r (W + 1) = 0 :=
              ostrowskiDigit_zero_above hb (k := k) hr_lt (by dsimp [W]; omega)
            rw [hsum_top, hx_top, hsum_div, hr_z, add_zero]
          · have hm_gt : W + 1 < m := by omega
            rw [ostrowskiDigit_zero_above hb (k := W + 1) hsum_lt_W2 hm_gt,
              ostrowskiDigit_zero_above hb (k := W + 1) hx_lt_W2 hm_gt,
              ostrowskiDigit_zero_above hb (k := k) hr_lt (by dsimp [W] at hm_gt; omega)]

/-- **1-Digit Buffered Ostrowski Sumset Inclusion & Direct-Sum Injectivity**:
for any `b : ℕ → ℕ` (`∀ n, 1 ≤ b n`) and scales `1 ≤ u ≤ k`, `k + 2 ≤ U`:
1. Every `q' ∈ ostrowskiSuffixFinset b (k + 2) U` and `r ∈ ostrowskiSuffixFinset b u k` satisfy
   `q' + r ∈ ostrowskiSuffixFinset b u U`.
2. Addition `(q', r) ↦ q' + r` is strictly injective on
   `ostrowskiSuffixFinset b (k + 2) U ×ˢ ostrowskiSuffixFinset b u k`.
3. `(ostrowskiSuffixFinset b (k + 2) U).card * (ostrowskiSuffixFinset b u k).card ≤
   (ostrowskiSuffixFinset b u U).card`. -/
theorem ostrowskiSuffix_buffered_sumset_inj_and_subset {b : ℕ → ℕ} (hb : ∀ n, 1 ≤ b n)
    {u k U : ℕ} (hu : 1 ≤ u) (huk : u ≤ k) (hkU : k + 2 ≤ U) :
    (∀ q' ∈ ostrowskiSuffixFinset b (k + 2) U, ∀ r ∈ ostrowskiSuffixFinset b u k,
      q' + r ∈ ostrowskiSuffixFinset b u U) ∧
    (∀ q'₁ ∈ ostrowskiSuffixFinset b (k + 2) U, ∀ r₁ ∈ ostrowskiSuffixFinset b u k,
      ∀ q'₂ ∈ ostrowskiSuffixFinset b (k + 2) U, ∀ r₂ ∈ ostrowskiSuffixFinset b u k,
      q'₁ + r₁ = q'₂ + r₂ → q'₁ = q'₂ ∧ r₁ = r₂) ∧
    (ostrowskiSuffixFinset b (k + 2) U).card * (ostrowskiSuffixFinset b u k).card ≤
      (ostrowskiSuffixFinset b u U).card := by
  have hmem : ∀ q' ∈ ostrowskiSuffixFinset b (k + 2) U, ∀ r ∈ ostrowskiSuffixFinset b u k,
      q' + r ∈ ostrowskiSuffixFinset b u U := by
    intro q' hq' r hr
    obtain ⟨hlt, hdig⟩ := ostrowskiSuffix_buffered_digit_add hb hu huk hkU hq' hr
    simp only [ostrowskiSuffixFinset, Finset.mem_filter, Finset.mem_range] at hq' hr ⊢
    refine ⟨hlt, fun m hm => ?_⟩
    rw [hdig m, hq'.2 m (by omega), hr.2 m hm]
  have hinj : ∀ q'₁ ∈ ostrowskiSuffixFinset b (k + 2) U, ∀ r₁ ∈ ostrowskiSuffixFinset b u k,
      ∀ q'₂ ∈ ostrowskiSuffixFinset b (k + 2) U, ∀ r₂ ∈ ostrowskiSuffixFinset b u k,
      q'₁ + r₁ = q'₂ + r₂ → q'₁ = q'₂ ∧ r₁ = r₂ := by
    intro q'₁ hq'₁ r₁ hr₁ q'₂ hq'₂ r₂ hr₂ hsum
    obtain ⟨_, hdig₁⟩ := ostrowskiSuffix_buffered_digit_add hb hu huk hkU hq'₁ hr₁
    obtain ⟨_, hdig₂⟩ := ostrowskiSuffix_buffered_digit_add hb hu huk hkU hq'₂ hr₂
    simp only [ostrowskiSuffixFinset, Finset.mem_filter, Finset.mem_range] at hq'₁ hr₁ hq'₂ hr₂
    have hr_eq : r₁ = r₂ := by
      apply eq_of_ostrowskiDigit_eq hb
      intro m
      by_cases hm : m < k + 2
      · have h1 := hdig₁ m
        have h2 := hdig₂ m
        rw [hsum, hq'₁.2 m hm, zero_add] at h1
        rw [hq'₂.2 m hm, zero_add] at h2
        omega
      · rw [ostrowskiDigit_zero_above hb (k := k) hr₁.1 (by omega),
          ostrowskiDigit_zero_above hb (k := k) hr₂.1 (by omega)]
    subst hr_eq
    exact ⟨Nat.add_right_cancel hsum, rfl⟩
  refine ⟨hmem, hinj, ?_⟩
  let P := ostrowskiSuffixFinset b (k + 2) U ×ˢ ostrowskiSuffixFinset b u k
  have hsub : Finset.image (fun p : ℕ × ℕ => p.1 + p.2) P ⊆ ostrowskiSuffixFinset b u U := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨⟨q', r⟩, hp, rfl⟩
    rcases Finset.mem_product.mp hp with ⟨hq', hr⟩
    exact hmem q' hq' r hr
  have hinj_on : Set.InjOn (fun p : ℕ × ℕ => p.1 + p.2) (P : Set (ℕ × ℕ)) := by
    rintro ⟨q'₁, r₁⟩ hp₁ ⟨q'₂, r₂⟩ hp₂ hsum
    simp only [P, Finset.mem_coe, Finset.mem_product] at hp₁ hp₂
    obtain ⟨hq_eq, hr_eq⟩ := hinj q'₁ hp₁.1 r₁ hp₁.2 q'₂ hp₂.1 r₂ hp₂.2 hsum
    exact Prod.ext hq_eq hr_eq
  calc (ostrowskiSuffixFinset b (k + 2) U).card * (ostrowskiSuffixFinset b u k).card
      = P.card := (Finset.card_product _ _).symm
    _ = (Finset.image (fun p : ℕ × ℕ => p.1 + p.2) P).card :=
        (Finset.card_image_of_injOn hinj_on).symm
    _ ≤ (ostrowskiSuffixFinset b u U).card := Finset.card_le_card hsub

private lemma ostrowskiSuffixFinset_anti_left (b : ℕ → ℕ) {u₁ u₂ U : ℕ} (hle : u₁ ≤ u₂) :
    ostrowskiSuffixFinset b u₂ U ⊆ ostrowskiSuffixFinset b u₁ U := by
  intro q hq
  simp only [ostrowskiSuffixFinset, Finset.mem_filter, Finset.mem_range] at hq ⊢
  exact ⟨hq.1, fun m hm => hq.2 m (lt_of_lt_of_le hm hle)⟩

/-- **Multi-Block 1-Digit Buffered Ostrowski Tower Direct-Sum Embedding & Coordinatewise Injectivity**:
for any `b : ℕ → ℕ` (`∀ n, 1 ≤ b n`), any block count `R : ℕ`, and any buffered scale tower
`(uSeq i, vSeq i)` (`1 ≤ uSeq 0`, `∀ i, uSeq i ≤ vSeq i`, `∀ i, vSeq i + 2 ≤ uSeq (i + 1)`):
1. Every block selector `qSeq` (`∀ i < R + 1, qSeq i ∈ ostrowskiSuffixFinset b (uSeq i) (vSeq i)`)
   has sum `∑ i ∈ Finset.range (R + 1), qSeq i ∈ ostrowskiSuffixFinset b (uSeq 0) (vSeq R)`.
2. Two block selectors have equal sum if and only if they agree on every block `i < R + 1`. -/
theorem ostrowskiSuffix_multiblock_sum_mem_and_injective {b : ℕ → ℕ} (hb : ∀ n, 1 ≤ b n)
    {uSeq vSeq : ℕ → ℕ} (hu0 : 1 ≤ uSeq 0)
    (huv : ∀ i, uSeq i ≤ vSeq i)
    (hbuf : ∀ i, vSeq i + 2 ≤ uSeq (i + 1)) :
    ∀ R : ℕ,
      (∀ qSeq : ℕ → ℕ,
        (∀ i < R + 1, qSeq i ∈ ostrowskiSuffixFinset b (uSeq i) (vSeq i)) →
        ∑ i ∈ Finset.range (R + 1), qSeq i ∈ ostrowskiSuffixFinset b (uSeq 0) (vSeq R)) ∧
      (∀ qSeq₁ qSeq₂ : ℕ → ℕ,
        (∀ i < R + 1, qSeq₁ i ∈ ostrowskiSuffixFinset b (uSeq i) (vSeq i)) →
        (∀ i < R + 1, qSeq₂ i ∈ ostrowskiSuffixFinset b (uSeq i) (vSeq i)) →
        ∑ i ∈ Finset.range (R + 1), qSeq₁ i = ∑ i ∈ Finset.range (R + 1), qSeq₂ i →
        ∀ i < R + 1, qSeq₁ i = qSeq₂ i) := by
  have hu0_le_v : ∀ j, uSeq 0 ≤ vSeq j := by
    intro j
    induction j with
    | zero => exact huv 0
    | succ s ih =>
        have h1 := hbuf s
        have h2 := huv (s + 1)
        omega
  intro R
  induction R with
  | zero =>
      refine ⟨?_, ?_⟩
      · intro qSeq hq
        simpa using hq 0 (by omega)
      · intro qSeq₁ qSeq₂ _ _ hsum i hi
        have hi0 : i = 0 := by omega
        subst hi0
        simpa using hsum
  | succ s ih =>
      obtain ⟨ih_mem, ih_inj⟩ := ih
      have hsub_top :
          ostrowskiSuffixFinset b (uSeq (s + 1)) (vSeq (s + 1)) ⊆
            ostrowskiSuffixFinset b (vSeq s + 2) (vSeq (s + 1)) :=
        ostrowskiSuffixFinset_anti_left b (hbuf s)
      have hkU : vSeq s + 2 ≤ vSeq (s + 1) := le_trans (hbuf s) (huv (s + 1))
      obtain ⟨hadd_mem, hadd_inj, _⟩ :=
        ostrowskiSuffix_buffered_sumset_inj_and_subset hb hu0 (hu0_le_v s) hkU
      refine ⟨?_, ?_⟩
      · intro qSeq hq
        rw [Finset.sum_range_succ (fun i => qSeq i) (s + 1),
          Nat.add_comm (∑ i ∈ Finset.range (s + 1), qSeq i)]
        exact hadd_mem (qSeq (s + 1)) (hsub_top (hq (s + 1) (by omega)))
          (∑ i ∈ Finset.range (s + 1), qSeq i)
          (ih_mem qSeq (fun i hi => hq i (by omega)))
      · intro qSeq₁ qSeq₂ hq₁ hq₂ hsum
        rw [Finset.sum_range_succ (fun i => qSeq₁ i) (s + 1),
          Finset.sum_range_succ (fun i => qSeq₂ i) (s + 1)] at hsum
        have hsum' :
            qSeq₁ (s + 1) + ∑ i ∈ Finset.range (s + 1), qSeq₁ i =
              qSeq₂ (s + 1) + ∑ i ∈ Finset.range (s + 1), qSeq₂ i := by
          linarith
        obtain ⟨htop_eq, hlow_eq⟩ :=
          hadd_inj
            (qSeq₁ (s + 1)) (hsub_top (hq₁ (s + 1) (by omega)))
            (∑ i ∈ Finset.range (s + 1), qSeq₁ i)
            (ih_mem qSeq₁ (fun i hi => hq₁ i (by omega)))
            (qSeq₂ (s + 1)) (hsub_top (hq₂ (s + 1) (by omega)))
            (∑ i ∈ Finset.range (s + 1), qSeq₂ i)
            (ih_mem qSeq₂ (fun i hi => hq₂ i (by omega)))
            hsum'
        intro i hi
        by_cases his : i = s + 1
        · subst his; exact htop_eq
        · exact ih_inj qSeq₁ qSeq₂
            (fun j hj => hq₁ j (by omega))
            (fun j hj => hq₂ j (by omega))
            hlow_eq i (by omega)

end TruthMines.LittlewoodConjecture
