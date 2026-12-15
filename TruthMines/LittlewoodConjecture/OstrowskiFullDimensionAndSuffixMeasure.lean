import TruthMines.LittlewoodConjecture.SplitPellPencilNormQuarticAndDualOstrowskiValuation

/-!
# Full Box-Dimension `= 1` Ostrowski Suffix Torus Packing, Uniform Positive Measure `≥ η₀ / 2`, and Dual Suffix Disjointness

This module upgrades our Phase 15 Fibonaccian Zeckendorf box-entropy bound and Phase 16 dual
Ostrowski trailing-zero valuation equivalence to a **zero-exponent-loss, full box-dimension `= 1`,
uniform positive Lebesgue-measure (`≥ η₀ / 2`) torus packing theorem** across all irrationals
`α ∈ ℝ \ ℚ` (requiring zero `Bad(ℝ)` hypothesis on `α` or `β`), paired with dual Ostrowski suffix
disjointness across `Bad(ℝ)²`:

1. **Exact Continuant Cardinality Sandwich & Minimum Gap of Full Ostrowski Suffix Sets
   (`ostrowskiSuffixFinset`, `ostrowskiSuffixFinset_card_base`,
   `ostrowskiSuffixFinset_card_rec`, `ostrowskiSuffixFinset_card_sandwich`,
   `ostrowskiSuffixFinset_min_gap`)**:
   - Defines for any partial-quotient sequence `b : ℕ → ℕ` (`∀ n, 1 ≤ b n`) and scales `1 ≤ u ≤ U`
     the full Ostrowski suffix set
     `ostrowskiSuffixFinset b u U = {q < Q_{U+1} : ∀ m < u, ostrowskiDigit b q m = 0}`.
   - Proves the exact evaluation `card(u, u) = b_u + 1`, the continuant recurrence
     `card(u, U + 1) = b_{U+1} · card(u, U) + card(u, U - 1)` (`U ≥ u + 1`), the universal
     constant-factor cardinality sandwich
     `Q_{U+1} ≤ Q_u · card(u, U) ≤ 2 · Q_{U+1}`,
     and the sharp pairwise minimum gap `Q_{u-1} ≤ q₁ - q₂` for all `q₂ < q₁` in
     `ostrowskiSuffixFinset b u U`.

2. **Scale-Free `2 / Q_u(α)` Difference Approximation, Uniform `Θ(1 / N)` Delone Torus Separation,
   and Positive Measure `≥ η₀ / 2` Box Occupation on `(ℝ \ ℚ) × ℝ`
   (`ostrowskiSuffix_diff_nearestIntDist_lt`, `ostrowski_suffix_delone_separation`,
   `ostrowski_suffix_positive_measure_box_occupation`,
   `sqrt2_sqrt3_ostrowski_positive_measure_occupation`)**:
   - Combines `ostrowski_nearestIntDist_sandwich` with subadditivity to prove
     `‖(q₁ - q₂) α‖ < 2 / Q_u(α)` for all distinct `q₁, q₂ ∈ ostrowskiSuffixFinset`—completely
     independent of `U` (eliminating the `1 / L` and `(φ / (M_α + 1))^L` losses of binary
     Zeckendorf words).
   - Deduces that for **every** irrational `α ∈ ℝ \ ℚ`, **every** `β ∈ ℝ`, and any uniform
     lower bound `∀ q ≥ N₀, q ≥ 1 → η₀ ≤ q ‖q α‖ ‖q β‖` (`η₀ > 0`), at **every** `u ≥ N₀ + 3` and
     `U ≥ u`, all `N = card(u, U) ≥ Q_{U+1}(α) / Q_u(α)` torus phases `{q β mod 1}` are pairwise
     separated by `‖(q₁ - q₂) β‖ > η₀ Q_u(α) / (2 Q_{U+1}(α))`, occupy `N` distinct intervals of
     width `δ = η₀ Q_u(α) / (2 Q_{U+1}(α))` in `[0, 1)`, and cover total interval length
     `≥ η₀ / 2` uniformly across all scales `U ≥ u` (forcing full box-counting dimension `= 1` and
     immediate single-scale packing bound `η₀ ≤ 2`).

3. **Dual Ostrowski Suffix Disjointness & Cross-Base Valuation Cap on `Bad(ℝ)²`
   (`dual_ostrowski_suffix_disjoint_on_interval`, `ostrowski_suffix_cross_valuation_cap`)**:
   - Proves that whenever `∀ q ≥ max N₀ 1, ε₀ Q_{v_α(q)}(α) Q_{v_β(q)}(β) ≤ q` (`ε₀ > 0`), for
     every `(u, w) ∈ ℕ²` and every horizon `X` with `(X : ℝ) < ε₀ Q_u(α) Q_w(β)`, the `α`-suffix
     set `{q ∈ [max N₀ 1, X] : u ≤ v_α(q)}` and `β`-suffix set `{q ∈ [max N₀ 1, X] : w ≤ v_β(q)}`
     are completely disjoint, and bounds `Q_{v_β(q)}(β) < Q_{U+1}(α) / (ε₀ Q_u(α))` across all
     nonzero `α`-suffix integers `q ∈ ostrowskiSuffixFinset (gaussPQ (Int.fract α)) u U`.
-/

set_option autoImplicit false

namespace TruthMines.LittlewoodConjecture

/-! ## Section 1: Exact Continuant Cardinality Sandwich & Minimum Gap of Full Ostrowski Suffix Sets -/

/-- Full Ostrowski suffix set at scales `(u, U)`: all integers `0 ≤ q < Q_{U+1}` whose canonical
Ostrowski digits vanish at every index `m < u`. -/
def ostrowskiSuffixFinset (b : ℕ → ℕ) (u U : ℕ) : Finset ℕ :=
  (Finset.range (cfDen b (U + 1))).filter (fun q => ∀ m < u, ostrowskiDigit b q m = 0)

private lemma cfDen_ge_add_two' {b : ℕ → ℕ} (hb : ∀ n, 1 ≤ b n) :
    ∀ n : ℕ, n + 2 ≤ cfDen b (n + 2)
  | 0 => by
      dsimp [cfDen]
      have : 1 ≤ b 1 * b 0 := Nat.mul_pos (hb 1) (hb 0)
      omega
  | n + 1 => by
      have ih := cfDen_ge_add_two' hb n
      have hpos : 1 ≤ cfDen b (n + 1) := (cfDen_pos hb (n + 1)).1
      have hrec : cfDen b (n + 1 + 2) = b (n + 2) * cfDen b (n + 2) + cfDen b (n + 1) := rfl
      have hmul : n + 2 ≤ b (n + 2) * cfDen b (n + 2) :=
        le_trans ih (Nat.le_mul_of_pos_left _ (hb (n + 2)))
      rw [hrec]; omega

private lemma cfDen_le_succ' {b : ℕ → ℕ} (hb : ∀ n, 1 ≤ b n) (k : ℕ) :
    cfDen b k ≤ cfDen b (k + 1) := by
  rcases k with _ | m
  · dsimp [cfDen]; exact hb 0
  · have hrec : cfDen b (m + 1 + 1) = b (m + 1) * cfDen b (m + 1) + cfDen b m := rfl
    have hpos : 1 ≤ cfDen b m := (cfDen_pos hb m).1
    have hmul : cfDen b (m + 1) ≤ b (m + 1) * cfDen b (m + 1) :=
      Nat.le_mul_of_pos_left _ (hb (m + 1))
    rw [hrec]; omega

private lemma cfDen_mono' {b : ℕ → ℕ} (hb : ∀ n, 1 ≤ b n) :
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
      · exact le_trans (ih (by omega)) (cfDen_le_succ' hb j)

private lemma ostrowskiDigitsAux_gt_zero (b : ℕ → ℕ) :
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
      · exact ostrowskiDigitsAux_gt_zero b k (q % cfDen b (k + 1)) m (by omega)

private lemma ostrowskiDigitsAux_eq_of_lt' {b : ℕ → ℕ} (hb : ∀ n, 1 ≤ b n) :
    ∀ {k k' q : ℕ}, q < cfDen b (k + 1) → k ≤ k' →
      ostrowskiDigitsAux b k' q = ostrowskiDigitsAux b k q := by
  intro k k'
  induction k' with
  | zero =>
      intro q _ hle; have hk0 : k = 0 := by omega
      subst hk0; rfl
  | succ j ih =>
      intro q hq hle
      by_cases hkj : k = j + 1
      · subst hkj; rfl
      · have hkj_le : k ≤ j := by omega
        have hq_j : q < cfDen b (j + 1) := lt_of_lt_of_le hq (cfDen_mono' hb (by omega))
        funext m
        dsimp [ostrowskiDigitsAux]
        split_ifs with hm
        · subst hm
          rw [Nat.div_eq_of_lt hq_j]
          exact (ostrowskiDigitsAux_gt_zero b k q (j + 1) (by omega)).symm
        · rw [Nat.mod_eq_of_lt hq_j]
          exact congrFun (ih hq hkj_le) m

/-- Rank-invariance of `ostrowskiDigit`: whenever `q < cfDen b (k + 1)` (for any `k : ℕ`, regardless
of whether `k ≤ q + 1` or `q + 1 < k`), `ostrowskiDigit b q = ostrowskiDigitsAux b k q`. -/
theorem ostrowskiDigit_eq_aux {b : ℕ → ℕ} (hb : ∀ n, 1 ≤ b n) {k q : ℕ}
    (hq : q < cfDen b (k + 1)) :
    ostrowskiDigit b q = ostrowskiDigitsAux b k q := by
  unfold ostrowskiDigit
  by_cases hle : k ≤ q + 1
  · exact ostrowskiDigitsAux_eq_of_lt' hb hq hle
  · have hq_lt : q < cfDen b (q + 2) :=
      lt_of_lt_of_le (by omega) (cfDen_ge_add_two' hb q)
    exact (ostrowskiDigitsAux_eq_of_lt' hb hq_lt (by omega)).symm

private lemma ostrowskiDigit_zero_all {b : ℕ → ℕ} (hb : ∀ n, 1 ≤ b n) (m : ℕ) :
    ostrowskiDigit b 0 m = 0 := by
  have h0 : 0 < cfDen b 1 := lt_of_lt_of_le zero_lt_one (cfDen_pos hb 1).1
  rw [congrFun (ostrowskiDigit_eq_aux hb (k := 0) h0) m]
  dsimp [ostrowskiDigitsAux]
  split_ifs <;> rfl

private lemma eq_zero_of_lt_cfDen_and_digits_zero {b : ℕ → ℕ} (hb : ∀ n, 1 ≤ b n) :
    ∀ {u q : ℕ}, q < cfDen b u → (∀ m < u, ostrowskiDigit b q m = 0) → q = 0 := by
  intro u q hq hzero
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
    · have hdig := congrFun (ostrowskiDigit_eq_aux hb (k := k) hq) (ostrowskiValSeq b q)
      have haux0 := ostrowskiDigitsAux_gt_zero b k q (ostrowskiValSeq b q) (by omega)
      omega

private lemma ostrowskiDigit_low_eq_mod {b : ℕ → ℕ} (hb : ∀ n, 1 ≤ b n)
    {K q m : ℕ} (hq : q < cfDen b (K + 2)) (hm : m < K + 1) :
    ostrowskiDigit b q m = ostrowskiDigit b (q % cfDen b (K + 1)) m := by
  have hQ_pos : 0 < cfDen b (K + 1) := lt_of_lt_of_le zero_lt_one (cfDen_pos hb (K + 1)).1
  have hr_lt : q % cfDen b (K + 1) < cfDen b (K + 1) := Nat.mod_lt q hQ_pos
  rw [congrFun (ostrowskiDigit_eq_aux hb (k := K + 1) hq) m,
    congrFun (ostrowskiDigit_eq_aux hb (k := K) hr_lt) m]
  dsimp [ostrowskiDigitsAux]
  split_ifs with h1
  · omega
  · rfl

/-- Exact base-scale cardinality of `ostrowskiSuffixFinset b u u`: for `1 ≤ u`,
`ostrowskiSuffixFinset b u u` consists of the `b u + 1` multiples `d · Q_u` (`0 ≤ d ≤ b u`). -/
theorem ostrowskiSuffixFinset_card_base {b : ℕ → ℕ} (hb : ∀ n, 1 ≤ b n)
    {u : ℕ} (hu : 1 ≤ u) :
    (ostrowskiSuffixFinset b u u).card = b u + 1 := by
  let Q := cfDen b u
  have hQ_pos : 0 < Q := lt_of_lt_of_le zero_lt_one (cfDen_pos hb u).1
  have hQ_prev_pos : 1 ≤ cfDen b (u - 1) := (cfDen_pos hb (u - 1)).1
  have hrec_u : cfDen b (u + 1) = b u * Q + cfDen b (u - 1) := by
    rcases u with _ | k
    · omega
    · simp [Q, cfDen]
  have heq_set :
      ostrowskiSuffixFinset b u u = (Finset.range (b u + 1)).image (fun d => d * Q) := by
    ext q
    simp only [ostrowskiSuffixFinset, Finset.mem_filter, Finset.mem_range, Finset.mem_image]
    constructor
    · rintro ⟨hq_lt, hzero⟩
      have hq_lt2 : q < cfDen b ((u - 1) + 2) := by
        rw [show u - 1 + 2 = u + 1 by omega]; exact hq_lt
      have hr0 : q % Q = 0 := by
        apply eq_zero_of_lt_cfDen_and_digits_zero hb (u := u) (Nat.mod_lt q hQ_pos)
        intro m hm
        have hmod := ostrowskiDigit_low_eq_mod hb (K := u - 1) hq_lt2
          (by omega : m < u - 1 + 1)
        rw [show u - 1 + 1 = u by omega] at hmod
        rw [← hmod]
        exact hzero m hm
      refine ⟨q / Q, ?_, ?_⟩
      · have hlt_mul : q < (b u + 1) * Q := by
          have : cfDen b (u - 1) ≤ Q := by
            have := cfDen_le_succ' hb (u - 1)
            rwa [show u - 1 + 1 = u by omega] at this
          rw [hrec_u] at hq_lt
          calc q < b u * Q + cfDen b (u - 1) := hq_lt
            _ ≤ b u * Q + Q := Nat.add_le_add_left this _
            _ = (b u + 1) * Q := by ring
        exact (Nat.div_lt_iff_lt_mul hQ_pos).mpr hlt_mul
      · have hdm := Nat.div_add_mod q Q
        rw [hr0, add_zero, Nat.mul_comm] at hdm
        exact hdm
    · rintro ⟨d, hd, rfl⟩
      have hd_le : d ≤ b u := by omega
      have hlt : d * Q < cfDen b (u + 1) := by
        rw [hrec_u]
        have : d * Q ≤ b u * Q := Nat.mul_le_mul_right Q hd_le
        omega
      refine ⟨hlt, fun m hm => ?_⟩
      have hlt2 : d * Q < cfDen b ((u - 1) + 2) := by
        rw [show u - 1 + 2 = u + 1 by omega]; exact hlt
      have hmod := ostrowskiDigit_low_eq_mod hb (K := u - 1) hlt2 (by omega : m < u - 1 + 1)
      rw [show u - 1 + 1 = u by omega] at hmod
      rw [hmod, Nat.mul_mod_left]
      exact ostrowskiDigit_zero_all hb m
  rw [heq_set, Finset.card_image_of_injective]
  · exact Finset.card_range (b u + 1)
  · intro d₁ d₂ hmul
    exact Nat.eq_of_mul_eq_mul_right hQ_pos hmul

private lemma ostrowskiSuffixFinset_step_decomp {b : ℕ → ℕ} (hb : ∀ n, 1 ≤ b n)
    {u U : ℕ} (hu : 1 ≤ u) (hU : u ≤ U) :
    (ostrowskiSuffixFinset b u (U + 1)).card =
      b (U + 1) * (ostrowskiSuffixFinset b u U).card +
        ((Finset.range (cfDen b U)).filter (fun r => ∀ m < u, ostrowskiDigit b r m = 0)).card := by
  let Q := cfDen b (U + 1)
  have hQ_pos : 0 < Q := lt_of_lt_of_le zero_lt_one (cfDen_pos hb (U + 1)).1
  have hrec : cfDen b (U + 2) = b (U + 1) * Q + cfDen b U := rfl
  let F_low := ostrowskiSuffixFinset b u U
  let F_rem := (Finset.range (cfDen b U)).filter (fun r => ∀ m < u, ostrowskiDigit b r m = 0)
  let S_main := (Finset.range (b (U + 1)) ×ˢ F_low).image (fun p : ℕ × ℕ => p.1 * Q + p.2)
  let S_top := F_rem.image (fun r : ℕ => b (U + 1) * Q + r)
  have hQU_le : cfDen b U ≤ Q := cfDen_le_succ' hb U
  have heq : ostrowskiSuffixFinset b u (U + 1) = S_main ∪ S_top := by
    ext q
    simp only [ostrowskiSuffixFinset, S_main, S_top, F_low, F_rem, Finset.mem_union,
      Finset.mem_image, Finset.mem_product, Finset.mem_filter, Finset.mem_range, Prod.exists]
    constructor
    · rintro ⟨hq_lt, hzero⟩
      have hr_zero : ∀ m < u, ostrowskiDigit b (q % Q) m = 0 := by
        intro m hm
        rw [← ostrowskiDigit_low_eq_mod hb (K := U) hq_lt (by omega)]
        exact hzero m hm
      have hdm : (q / Q) * Q + q % Q = q := by
        have h := Nat.div_add_mod q Q; rwa [Nat.mul_comm] at h
      by_cases hd_lt : q / Q < b (U + 1)
      · exact Or.inl ⟨q / Q, q % Q, ⟨hd_lt, Nat.mod_lt q hQ_pos, hr_zero⟩, hdm⟩
      · have hd_le : q / Q ≤ b (U + 1) := by
          have hlt_mul : q < (b (U + 1) + 1) * Q := by
            rw [hrec] at hq_lt
            calc q < b (U + 1) * Q + cfDen b U := hq_lt
              _ ≤ b (U + 1) * Q + Q := Nat.add_le_add_left hQU_le _
              _ = (b (U + 1) + 1) * Q := by ring
          have := (Nat.div_lt_iff_lt_mul hQ_pos).mpr hlt_mul
          omega
        have hd_eq : q / Q = b (U + 1) := by omega
        have hr_lt_U : q % Q < cfDen b U := by
          rw [hrec] at hq_lt
          rw [hd_eq] at hdm
          omega
        refine Or.inr ⟨q % Q, ⟨hr_lt_U, hr_zero⟩, ?_⟩
        rw [← hd_eq]; exact hdm
    · rintro (⟨d, r, ⟨hd_lt, hr_lt, hr_zero⟩, rfl⟩ | ⟨r, ⟨hr_lt_U, hr_zero⟩, rfl⟩)
      · have hlt : d * Q + r < cfDen b (U + 2) := by
          rw [hrec]
          have hd1 : d + 1 ≤ b (U + 1) := by omega
          calc d * Q + r < d * Q + Q := Nat.add_lt_add_left hr_lt _
            _ = (d + 1) * Q := by ring
            _ ≤ b (U + 1) * Q := Nat.mul_le_mul_right Q hd1
            _ ≤ b (U + 1) * Q + cfDen b U := Nat.le_add_right _ _
        refine ⟨hlt, fun m hm => ?_⟩
        rw [ostrowskiDigit_low_eq_mod hb (K := U) hlt (by omega)]
        have hmod : (d * Q + r) % Q = r := by
          rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr_lt]
        rw [hmod]
        exact hr_zero m hm
      · have hlt : b (U + 1) * Q + r < cfDen b (U + 2) := by
          rw [hrec]; omega
        refine ⟨hlt, fun m hm => ?_⟩
        rw [ostrowskiDigit_low_eq_mod hb (K := U) hlt (by omega)]
        have hmod : (b (U + 1) * Q + r) % Q = r := by
          rw [Nat.add_comm, Nat.add_mul_mod_self_right,
            Nat.mod_eq_of_lt (lt_of_lt_of_le hr_lt_U hQU_le)]
        rw [hmod]
        exact hr_zero m hm
  have hdisj : Disjoint S_main S_top := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp only [S_main, Finset.mem_image, Finset.mem_product, Finset.mem_range, F_low,
      ostrowskiSuffixFinset, Finset.mem_filter, Prod.exists] at hx1
    simp only [S_top, Finset.mem_image, F_rem, Finset.mem_filter, Finset.mem_range] at hx2
    rcases hx1 with ⟨d, r₁, ⟨hd_lt, hr₁_lt, _⟩, rfl⟩
    rcases hx2 with ⟨r₂, ⟨hr₂_lt, _⟩, heq_x⟩
    have hr₂_lt_Q : r₂ < Q := lt_of_lt_of_le hr₂_lt hQU_le
    have hdiv1 : (d * Q + r₁) / Q = d := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ hQ_pos, Nat.div_eq_of_lt hr₁_lt, zero_add]
    have hdiv2 : (b (U + 1) * Q + r₂) / Q = b (U + 1) := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ hQ_pos, Nat.div_eq_of_lt hr₂_lt_Q, zero_add]
    rw [heq_x, hdiv1] at hdiv2
    omega
  have hcard_main : S_main.card = b (U + 1) * F_low.card := by
    dsimp [S_main]
    rw [Finset.card_image_of_injOn]
    · rw [Finset.card_product, Finset.card_range]
    · rintro ⟨d₁, r₁⟩ hp₁ ⟨d₂, r₂⟩ hp₂ hsum
      simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_range, F_low,
        ostrowskiSuffixFinset, Finset.mem_filter] at hp₁ hp₂
      have hsum' : d₁ * Q + r₁ = d₂ * Q + r₂ := hsum
      have hd : d₁ = d₂ := by
        have h1 : (d₁ * Q + r₁) / Q = d₁ := by
          rw [Nat.add_comm, Nat.add_mul_div_right _ _ hQ_pos,
            Nat.div_eq_of_lt hp₁.2.1, zero_add]
        have h2 : (d₂ * Q + r₂) / Q = d₂ := by
          rw [Nat.add_comm, Nat.add_mul_div_right _ _ hQ_pos,
            Nat.div_eq_of_lt hp₂.2.1, zero_add]
        rw [← h1, hsum', h2]
      subst hd
      exact Prod.ext rfl (Nat.add_left_cancel hsum')
  have hcard_top : S_top.card = F_rem.card :=
    Finset.card_image_of_injective _ (fun r₁ r₂ h => Nat.add_left_cancel h)
  have _ := hu
  rw [heq, Finset.card_union_of_disjoint hdisj, hcard_main, hcard_top]

/-- Exact continuant recurrence for `ostrowskiSuffixFinset`:
`card(u, u + 1) = b (u + 1) * (b u + 1) + 1`, and for `u + 1 ≤ U`,
`card(u, U + 1) = b (U + 1) * card(u, U) + card(u, U - 1)`. -/
theorem ostrowskiSuffixFinset_card_rec {b : ℕ → ℕ} (hb : ∀ n, 1 ≤ b n)
    {u : ℕ} (hu : 1 ≤ u) :
    (ostrowskiSuffixFinset b u (u + 1)).card = b (u + 1) * (b u + 1) + 1 ∧
      ∀ {U : ℕ}, u + 1 ≤ U →
        (ostrowskiSuffixFinset b u (U + 1)).card =
          b (U + 1) * (ostrowskiSuffixFinset b u U).card +
            (ostrowskiSuffixFinset b u (U - 1)).card := by
  refine ⟨?_, ?_⟩
  · rw [ostrowskiSuffixFinset_step_decomp hb hu le_rfl, ostrowskiSuffixFinset_card_base hb hu]
    have hrem_zero :
        (Finset.range (cfDen b u)).filter (fun r => ∀ m < u, ostrowskiDigit b r m = 0) = {0} := by
      ext r
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
      constructor
      · rintro ⟨hr_lt, hzero⟩
        exact eq_zero_of_lt_cfDen_and_digits_zero hb hr_lt hzero
      · rintro rfl
        exact ⟨lt_of_lt_of_le zero_lt_one (cfDen_pos hb u).1,
          fun m _ => ostrowskiDigit_zero_all hb m⟩
    rw [hrem_zero, Finset.card_singleton]
  · intro U hU
    rw [ostrowskiSuffixFinset_step_decomp hb hu (by omega)]
    have hidx : U = (U - 1) + 1 := by omega
    congr 1
    dsimp [ostrowskiSuffixFinset]
    rw [← hidx]

/-- **Universal Continuant Cardinality Sandwich of `ostrowskiSuffixFinset`**:
for **every** partial-quotient sequence `b : ℕ → ℕ` (`∀ n, 1 ≤ b n`, zero `Bad(ℝ)` hypothesis) and
all scales `1 ≤ u ≤ U`,
`cfDen b (U + 1) ≤ cfDen b u · (ostrowskiSuffixFinset b u U).card ≤ 2 · cfDen b (U + 1)`. -/
theorem ostrowskiSuffixFinset_card_sandwich {b : ℕ → ℕ} (hb : ∀ n, 1 ≤ b n)
    {u U : ℕ} (hu : 1 ≤ u) (hU : u ≤ U) :
    cfDen b (U + 1) ≤ cfDen b u * (ostrowskiSuffixFinset b u U).card ∧
      cfDen b u * (ostrowskiSuffixFinset b u U).card ≤ 2 * cfDen b (U + 1) := by
  suffices h : ∀ d : ℕ,
      cfDen b (u + d + 1) ≤ cfDen b u * (ostrowskiSuffixFinset b u (u + d)).card ∧
        cfDen b u * (ostrowskiSuffixFinset b u (u + d)).card ≤ 2 * cfDen b (u + d + 1) by
    have hd := h (U - u)
    rwa [show u + (U - u) = U by omega] at hd
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
      rcases d with _ | d1
      · simp only [Nat.add_zero]
        rw [ostrowskiSuffixFinset_card_base hb hu]
        have hrec_u : cfDen b (u + 1) = b u * cfDen b u + cfDen b (u - 1) := by
          rcases u with _ | k
          · omega
          · simp [cfDen]
        have hprev_le : cfDen b (u - 1) ≤ cfDen b u := by
          have := cfDen_le_succ' hb (u - 1)
          rwa [show u - 1 + 1 = u by omega] at this
        have hbu1 : 1 ≤ b u := hb u
        have hprev_pos : 1 ≤ cfDen b (u - 1) := (cfDen_pos hb (u - 1)).1
        rw [hrec_u]
        have hmul1 : cfDen b u * (b u + 1) = b u * cfDen b u + cfDen b u := by ring
        have hmul2 : cfDen b u ≤ b u * cfDen b u := Nat.le_mul_of_pos_left _ hbu1
        omega
      · rcases d1 with _ | d2
        · simp only [show u + (0 + 1) = u + 1 by omega]
          rw [(ostrowskiSuffixFinset_card_rec hb hu).1]
          obtain ⟨hlo0, hhi0⟩ := ih 0 (by omega)
          simp only [Nat.add_zero] at hlo0 hhi0
          rw [ostrowskiSuffixFinset_card_base hb hu] at hlo0 hhi0
          have hrec2 : cfDen b (u + 1 + 1) = b (u + 1) * cfDen b (u + 1) + cfDen b u := rfl
          have hexp : cfDen b u * (b (u + 1) * (b u + 1) + 1) =
              b (u + 1) * (cfDen b u * (b u + 1)) + cfDen b u := by ring
          rw [hrec2, hexp]
          refine ⟨Nat.add_le_add_right (Nat.mul_le_mul_left _ hlo0) _, ?_⟩
          have h1 : b (u + 1) * (cfDen b u * (b u + 1)) ≤
              2 * (b (u + 1) * cfDen b (u + 1)) := by
            calc b (u + 1) * (cfDen b u * (b u + 1))
                ≤ b (u + 1) * (2 * cfDen b (u + 1)) := Nat.mul_le_mul_left _ hhi0
              _ = 2 * (b (u + 1) * cfDen b (u + 1)) := by ring
          omega
        · have hU_ge : u + 1 ≤ u + (d2 + 1) := by omega
          have hrec_c := (ostrowskiSuffixFinset_card_rec hb hu).2 hU_ge
          rw [show u + (d2 + 1 + 1) = (u + (d2 + 1)) + 1 by omega, hrec_c]
          rw [show u + (d2 + 1) - 1 = u + d2 by omega]
          obtain ⟨hlo1, hhi1⟩ := ih (d2 + 1) (by omega)
          obtain ⟨hlo0, hhi0⟩ := ih d2 (by omega)
          have hrec_q : cfDen b ((u + (d2 + 1)) + 1 + 1) =
              b ((u + (d2 + 1)) + 1) * cfDen b (u + (d2 + 1) + 1) + cfDen b (u + d2 + 1) := rfl
          have hexp :
              cfDen b u * (b ((u + (d2 + 1)) + 1) *
                  (ostrowskiSuffixFinset b u (u + (d2 + 1))).card +
                (ostrowskiSuffixFinset b u (u + d2)).card) =
              b ((u + (d2 + 1)) + 1) *
                  (cfDen b u * (ostrowskiSuffixFinset b u (u + (d2 + 1))).card) +
                cfDen b u * (ostrowskiSuffixFinset b u (u + d2)).card := by ring
          rw [hrec_q, hexp]
          refine ⟨Nat.add_le_add (Nat.mul_le_mul_left _ hlo1) hlo0, ?_⟩
          have h1 : b ((u + (d2 + 1)) + 1) *
              (cfDen b u * (ostrowskiSuffixFinset b u (u + (d2 + 1))).card) ≤
              2 * (b ((u + (d2 + 1)) + 1) * cfDen b (u + (d2 + 1) + 1)) := by
            calc b ((u + (d2 + 1)) + 1) *
                  (cfDen b u * (ostrowskiSuffixFinset b u (u + (d2 + 1))).card)
                ≤ b ((u + (d2 + 1)) + 1) * (2 * cfDen b (u + (d2 + 1) + 1)) :=
                  Nat.mul_le_mul_left _ hhi1
              _ = 2 * (b ((u + (d2 + 1)) + 1) * cfDen b (u + (d2 + 1) + 1)) := by ring
          omega

private lemma ostrowskiSuffix_max_le {b : ℕ → ℕ} (hb : ∀ n, 1 ≤ b n)
    {u : ℕ} (hu : 1 ≤ u) :
    ∀ {k q : ℕ}, u ≤ k → q < cfDen b k →
      (∀ m < u, ostrowskiDigit b q m = 0) →
      q + cfDen b (u - 1) ≤ cfDen b k := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
      intro q huk hq hzero
      by_cases hku : k = u
      · subst hku
        have hq0 : q = 0 := eq_zero_of_lt_cfDen_and_digits_zero hb hq hzero
        rw [hq0, zero_add]
        have := cfDen_le_succ' hb (k - 1)
        rwa [show k - 1 + 1 = k by omega] at this
      · have hk_gt : u < k := by omega
        let j := k - 1
        have hkj : k = j + 1 := by dsimp [j]; omega
        have huj : u ≤ j := by dsimp [j]; omega
        let Q := cfDen b j
        have hQ_pos : 0 < Q := lt_of_lt_of_le zero_lt_one (cfDen_pos hb j).1
        have hq_j1 : q < cfDen b (j + 1) := by rwa [← hkj]
        have hq_j2 : q < cfDen b ((j - 1) + 2) := by
          rw [show j - 1 + 2 = j + 1 by omega]; exact hq_j1
        have hr_zero : ∀ m < u, ostrowskiDigit b (q % Q) m = 0 := by
          intro m hm
          have hmod := ostrowskiDigit_low_eq_mod hb (K := j - 1) hq_j2
            (by omega : m < j - 1 + 1)
          rw [show j - 1 + 1 = j by omega] at hmod
          rw [← hmod]
          exact hzero m hm
        have hr_lt : q % Q < Q := Nat.mod_lt q hQ_pos
        have hr_ih : q % Q + cfDen b (u - 1) ≤ Q :=
          ih j (by omega) huj hr_lt hr_zero
        have hrec_j : cfDen b (j + 1) = b j * Q + cfDen b (j - 1) := by
          have hj1 : 1 ≤ j := by omega
          rcases j with _ | i
          · omega
          · simp [Q, cfDen]
        have hdm : (q / Q) * Q + q % Q = q := by
          have h := Nat.div_add_mod q Q; rwa [Nat.mul_comm] at h
        by_cases hd_lt : q / Q < b j
        · have hd1 : q / Q + 1 ≤ b j := by omega
          rw [hkj, hrec_j, ← hdm]
          calc (q / Q) * Q + q % Q + cfDen b (u - 1)
              = (q / Q) * Q + (q % Q + cfDen b (u - 1)) := by ring
            _ ≤ (q / Q) * Q + Q := Nat.add_le_add_left hr_ih _
            _ = (q / Q + 1) * Q := by ring
            _ ≤ b j * Q := Nat.mul_le_mul_right Q hd1
            _ ≤ b j * Q + cfDen b (j - 1) := Nat.le_add_right _ _
        · have hprev_le : cfDen b (j - 1) ≤ Q := by
            have := cfDen_le_succ' hb (j - 1)
            rwa [show j - 1 + 1 = j by omega] at this
          have hd_le : q / Q ≤ b j := by
            have hlt_mul : q < (b j + 1) * Q := by
              rw [hrec_j] at hq_j1
              calc q < b j * Q + cfDen b (j - 1) := hq_j1
                _ ≤ b j * Q + Q := Nat.add_le_add_left hprev_le _
                _ = (b j + 1) * Q := by ring
            have := (Nat.div_lt_iff_lt_mul hQ_pos).mpr hlt_mul
            omega
          have hd_eq : q / Q = b j := by omega
          have hr_lt_prev : q % Q < cfDen b (j - 1) := by
            rw [hrec_j] at hq_j1
            rw [hd_eq] at hdm
            omega
          by_cases hju1 : j = u
          · subst hju1
            have hr0 : q % Q = 0 :=
              eq_zero_of_lt_cfDen_and_digits_zero hb
                (lt_of_lt_of_le hr_lt_prev hprev_le) hr_zero
            rw [hkj, hrec_j, ← hdm, hd_eq, hr0, add_zero]
          · have hu_le_jm1 : u ≤ j - 1 := by omega
            have hr_prev_ih : q % Q + cfDen b (u - 1) ≤ cfDen b (j - 1) :=
              ih (j - 1) (by omega) hu_le_jm1 hr_lt_prev hr_zero
            rw [hkj, hrec_j, ← hdm, hd_eq]
            omega

/-- **Sharp Pairwise Minimum Gap of `ostrowskiSuffixFinset`**:
for any `1 ≤ u ≤ U` and any `q₁, q₂ ∈ ostrowskiSuffixFinset b u U` with `q₂ < q₁`,
`q₂ + cfDen b (u - 1) ≤ q₁` (and `q₁ - q₂ < cfDen b (U + 1)`). -/
theorem ostrowskiSuffixFinset_min_gap {b : ℕ → ℕ} (hb : ∀ n, 1 ≤ b n)
    {u U q₁ q₂ : ℕ} (hu : 1 ≤ u) (hU : u ≤ U)
    (hq₁ : q₁ ∈ ostrowskiSuffixFinset b u U)
    (hq₂ : q₂ ∈ ostrowskiSuffixFinset b u U)
    (hlt : q₂ < q₁) :
    q₂ + cfDen b (u - 1) ≤ q₁ ∧ q₁ - q₂ < cfDen b (U + 1) := by
  simp only [ostrowskiSuffixFinset, Finset.mem_filter, Finset.mem_range] at hq₁ hq₂
  refine ⟨?_, by omega⟩
  rcases hq₁ with ⟨hq₁_lt, hq₁_z⟩
  rcases hq₂ with ⟨hq₂_lt, hq₂_z⟩
  suffices h : ∀ (K a c : ℕ), u ≤ K → c < a → a < cfDen b (K + 1) →
      (∀ m < u, ostrowskiDigit b a m = 0) →
      (∀ m < u, ostrowskiDigit b c m = 0) →
      c + cfDen b (u - 1) ≤ a from
    h U q₁ q₂ hU hlt hq₁_lt hq₁_z hq₂_z
  intro K
  induction K with
  | zero =>
      intro _ _ hu0; omega
  | succ j ih =>
      intro a c huj hca ha_lt ha_z hc_z
      by_cases hju : j + 1 = u
      · subst hju
        let Q := cfDen b (j + 1)
        have hQ_pos : 0 < Q := lt_of_lt_of_le zero_lt_one (cfDen_pos hb (j + 1)).1
        have hc_lt : c < cfDen b (j + 2) := lt_trans hca ha_lt
        have ha_mod0 : a % Q = 0 := by
          apply eq_zero_of_lt_cfDen_and_digits_zero hb (u := j + 1) (Nat.mod_lt a hQ_pos)
          intro m hm
          rw [← ostrowskiDigit_low_eq_mod hb (K := j) ha_lt hm]
          exact ha_z m hm
        have hc_mod0 : c % Q = 0 := by
          apply eq_zero_of_lt_cfDen_and_digits_zero hb (u := j + 1) (Nat.mod_lt c hQ_pos)
          intro m hm
          rw [← ostrowskiDigit_low_eq_mod hb (K := j) hc_lt hm]
          exact hc_z m hm
        have ha_eq : (a / Q) * Q = a := by
          have h := Nat.div_add_mod a Q; rw [ha_mod0, add_zero, Nat.mul_comm] at h; exact h
        have hc_eq : (c / Q) * Q = c := by
          have h := Nat.div_add_mod c Q; rw [hc_mod0, add_zero, Nat.mul_comm] at h; exact h
        have hd_lt : c / Q + 1 ≤ a / Q := by
          by_contra hge; push Not at hge
          have : a ≤ c := by
            rw [← ha_eq, ← hc_eq]
            exact Nat.mul_le_mul_right Q (by omega)
          omega
        have hprev_le : cfDen b j ≤ Q := cfDen_le_succ' hb j
        rw [show j + 1 - 1 = j by omega]
        calc c + cfDen b j ≤ (c / Q) * Q + Q := by rw [hc_eq]; exact Nat.add_le_add_left hprev_le _
          _ = (c / Q + 1) * Q := by ring
          _ ≤ (a / Q) * Q := Nat.mul_le_mul_right Q hd_lt
          _ = a := ha_eq
      · have hu_le_j : u ≤ j := by omega
        let Q := cfDen b (j + 1)
        have hQ_pos : 0 < Q := lt_of_lt_of_le zero_lt_one (cfDen_pos hb (j + 1)).1
        have hc_lt : c < cfDen b (j + 2) := lt_trans hca ha_lt
        have ha_rem_z : ∀ m < u, ostrowskiDigit b (a % Q) m = 0 := by
          intro m hm
          rw [← ostrowskiDigit_low_eq_mod hb (K := j) ha_lt (by omega)]
          exact ha_z m hm
        have hc_rem_z : ∀ m < u, ostrowskiDigit b (c % Q) m = 0 := by
          intro m hm
          rw [← ostrowskiDigit_low_eq_mod hb (K := j) hc_lt (by omega)]
          exact hc_z m hm
        have ha_dm : (a / Q) * Q + a % Q = a := by
          have h := Nat.div_add_mod a Q; rwa [Nat.mul_comm] at h
        have hc_dm : (c / Q) * Q + c % Q = c := by
          have h := Nat.div_add_mod c Q; rwa [Nat.mul_comm] at h
        have hdc_le : c / Q ≤ a / Q := Nat.div_le_div_right (le_of_lt hca)
        by_cases hd_eq : c / Q = a / Q
        · have hr_lt : c % Q < a % Q := by
            rw [← ha_dm, ← hc_dm, hd_eq] at hca
            omega
          have hstep := ih (a % Q) (c % Q) hu_le_j hr_lt (Nat.mod_lt a hQ_pos) ha_rem_z hc_rem_z
          rw [← ha_dm, ← hc_dm, hd_eq]
          omega
        · have hd1 : c / Q + 1 ≤ a / Q := by omega
          have hc_max : c % Q + cfDen b (u - 1) ≤ Q :=
            ostrowskiSuffix_max_le hb hu (k := j + 1) (by omega)
              (Nat.mod_lt c hQ_pos) hc_rem_z
          rw [← ha_dm, ← hc_dm]
          calc (c / Q) * Q + c % Q + cfDen b (u - 1)
              = (c / Q) * Q + (c % Q + cfDen b (u - 1)) := by ring
            _ ≤ (c / Q) * Q + Q := Nat.add_le_add_left hc_max _
            _ = (c / Q + 1) * Q := by ring
            _ ≤ (a / Q) * Q := Nat.mul_le_mul_right Q hd1
            _ ≤ (a / Q) * Q + a % Q := Nat.le_add_right _ _

/-! ## Section 2: Scale-Free `2 / Q_u(α)` Difference Approximation, Uniform Delone Separation & Positive Measure `≥ η₀ / 2` -/

private lemma fract_irrational_bounds' {α : ℝ} (hirr : ∀ r : ℚ, (r : ℝ) ≠ α) :
    (∀ r : ℚ, (r : ℝ) ≠ Int.fract α) ∧ 0 < Int.fract α ∧ Int.fract α < 1 := by
  have hfirr : ∀ r : ℚ, (r : ℝ) ≠ Int.fract α := by
    intro r hr
    apply hirr (r + (⌊α⌋ : ℚ))
    push_cast; rw [hr]; exact Int.fract_add_floor α
  have hf_pos : 0 < Int.fract α :=
    lt_of_le_of_ne (Int.fract_nonneg α) (by simpa using hfirr 0)
  exact ⟨hfirr, hf_pos, Int.fract_lt_one α⟩

/-- **Scale-Free `2 / Q_u(α)` Suffix Difference Bound**:
for **every** irrational `α ∈ ℝ \ ℚ`, any `u, U : ℕ`, and any `q₁, q₂ ∈ ostrowskiSuffixFinset`
with `q₂ ≤ q₁`, `‖(q₁ - q₂) α‖ < 2 / Q_u(α)` (completely independent of the upper scale `U`). -/
theorem ostrowskiSuffix_diff_nearestIntDist_lt {α : ℝ} (hirr : ∀ r : ℚ, (r : ℝ) ≠ α)
    {u U q₁ q₂ : ℕ}
    (hq₁ : q₁ ∈ ostrowskiSuffixFinset (gaussPQ (Int.fract α)) u U)
    (hq₂ : q₂ ∈ ostrowskiSuffixFinset (gaussPQ (Int.fract α)) u U)
    (hle : q₂ ≤ q₁) :
    nearestIntDist (((q₁ - q₂ : ℕ) : ℝ) * α) < 2 / (gaussConvDen α u : ℝ) := by
  obtain ⟨hfirr, hf0, hf1⟩ := fract_irrational_bounds' hirr
  let b := gaussPQ (Int.fract α)
  have hb : ∀ n, 1 ≤ b n := gaussPQ_ge_one hfirr hf0 hf1
  have hQu_pos : (0 : ℝ) < (gaussConvDen α u : ℝ) := by
    exact_mod_cast lt_of_lt_of_le zero_lt_one (cfDen_pos hb u).1
  have hsingle : ∀ {q : ℕ}, q ∈ ostrowskiSuffixFinset b u U →
      nearestIntDist ((q : ℝ) * α) < 1 / (gaussConvDen α u : ℝ) := by
    intro q hq
    by_cases hq0 : q = 0
    · rw [hq0, Nat.cast_zero, zero_mul, nearestIntDist_zero]; exact div_pos one_pos hQu_pos
    · have hq1 : 1 ≤ q := Nat.pos_of_ne_zero hq0
      simp only [ostrowskiSuffixFinset, Finset.mem_filter] at hq
      obtain ⟨hv_pos, _, _⟩ := ostrowskiValSeq_spec hb hq1
      have hu_le_v : u ≤ ostrowskiVal α q := by
        by_contra hlt; push Not at hlt
        have := hq.2 (ostrowskiVal α q) hlt
        dsimp [ostrowskiVal, b] at this hv_pos
        omega
      have hQ_le : (gaussConvDen α u : ℝ) ≤ (gaussConvDen α (ostrowskiVal α q) : ℝ) := by
        exact_mod_cast cfDen_mono' hb hu_le_v
      have hsand := (ostrowski_nearestIntDist_sandwich hirr hq1).2
      exact lt_of_lt_of_le hsand (one_div_le_one_div_of_le hQu_pos hQ_le)
  have h1 := hsingle hq₁
  have h2 := hsingle hq₂
  have hsub_eq : ((q₁ - q₂ : ℕ) : ℝ) * α = (q₁ : ℝ) * α + (-((q₂ : ℝ) * α)) := by
    rw [Nat.cast_sub hle]; ring
  calc nearestIntDist (((q₁ - q₂ : ℕ) : ℝ) * α)
      = nearestIntDist ((q₁ : ℝ) * α + (-((q₂ : ℝ) * α))) := by rw [hsub_eq]
    _ ≤ nearestIntDist ((q₁ : ℝ) * α) + nearestIntDist (-((q₂ : ℝ) * α)) :=
        nearestIntDist_add_le _ _
    _ = nearestIntDist ((q₁ : ℝ) * α) + nearestIntDist ((q₂ : ℝ) * α) := by
        rw [nearestIntDist_neg]
    _ < 1 / (gaussConvDen α u : ℝ) + 1 / (gaussConvDen α u : ℝ) := add_lt_add h1 h2
    _ = 2 / (gaussConvDen α u : ℝ) := by ring

/-- **Uniform `Θ(1 / N)` Delone Torus Separation of Ostrowski Suffix Phases**:
for **every** irrational `α ∈ ℝ \ ℚ` (requiring zero `Bad(ℝ)` hypothesis) and **every** `β ∈ ℝ`,
if `∀ q ≥ N₀, q ≥ 1 → η₀ ≤ q ‖q α‖ ‖q β‖` with `η₀ > 0`, then at every `u ≥ N₀ + 3` and `U ≥ u`,
any two distinct suffix integers `q₁ ≠ q₂` in `ostrowskiSuffixFinset (gaussPQ (Int.fract α)) u U`
satisfy
`η₀ · Q_u(α) / (2 · Q_{U+1}(α)) < ‖(q₁ - q₂ : ℤ) β‖`. -/
theorem ostrowski_suffix_delone_separation {α β η₀ : ℝ}
    (hirr : ∀ r : ℚ, (r : ℝ) ≠ α) (hη₀ : 0 < η₀) {N₀ : ℕ}
    (hco : ∀ q : ℕ, N₀ ≤ q → 1 ≤ q →
      η₀ ≤ (q : ℝ) * nearestIntDist ((q : ℝ) * α) * nearestIntDist ((q : ℝ) * β))
    {u U q₁ q₂ : ℕ} (hu : N₀ + 3 ≤ u) (hU : u ≤ U)
    (hq₁ : q₁ ∈ ostrowskiSuffixFinset (gaussPQ (Int.fract α)) u U)
    (hq₂ : q₂ ∈ ostrowskiSuffixFinset (gaussPQ (Int.fract α)) u U)
    (hne : q₁ ≠ q₂) :
    η₀ * (gaussConvDen α u : ℝ) / (2 * (gaussConvDen α (U + 1) : ℝ)) <
      nearestIntDist (((q₁ : ℤ) - (q₂ : ℤ) : ℝ) * β) := by
  obtain ⟨hfirr, hf0, hf1⟩ := fract_irrational_bounds' hirr
  let b := gaussPQ (Int.fract α)
  have hb : ∀ n, 1 ≤ b n := gaussPQ_ge_one hfirr hf0 hf1
  have hwlog : ∀ {a c : ℕ},
      a ∈ ostrowskiSuffixFinset b u U → c ∈ ostrowskiSuffixFinset b u U → c < a →
      η₀ * (gaussConvDen α u : ℝ) / (2 * (gaussConvDen α (U + 1) : ℝ)) <
        nearestIntDist (((a - c : ℕ) : ℝ) * β) := by
    intro a c ha hc hlt
    obtain ⟨hgap_lo, hgap_hi⟩ := ostrowskiSuffixFinset_min_gap hb (by omega) hU ha hc hlt
    let dq : ℕ := a - c
    have hdq_ge_prev : cfDen b (u - 1) ≤ dq := by dsimp [dq]; omega
    have hprev_ge : N₀ + 2 ≤ cfDen b (u - 1) := by
      have h2 := cfDen_ge_add_two' hb (u - 3)
      rw [show u - 3 + 2 = u - 1 by omega] at h2
      omega
    have hdq_geN : N₀ ≤ dq := by omega
    have hdq_ge1 : 1 ≤ dq := by omega
    have hlo := hco dq hdq_geN hdq_ge1
    have hα_lt : nearestIntDist ((dq : ℝ) * α) < 2 / (gaussConvDen α u : ℝ) :=
      ostrowskiSuffix_diff_nearestIntDist_lt hirr ha hc (le_of_lt hlt)
    have hdq_lt : (dq : ℝ) < (gaussConvDen α (U + 1) : ℝ) := by
      exact_mod_cast hgap_hi
    have hQu_pos : (0 : ℝ) < (gaussConvDen α u : ℝ) := by
      exact_mod_cast lt_of_lt_of_le zero_lt_one (cfDen_pos hb u).1
    have hQU_pos : (0 : ℝ) < (gaussConvDen α (U + 1) : ℝ) := by
      exact_mod_cast lt_of_lt_of_le zero_lt_one (cfDen_pos hb (U + 1)).1
    have hβ_pos : 0 < nearestIntDist ((dq : ℝ) * β) := by
      by_contra hle0; push Not at hle0
      have h0 : nearestIntDist ((dq : ℝ) * β) = 0 :=
        le_antisymm hle0 (nearestIntDist_nonneg _)
      rw [h0, mul_zero] at hlo
      linarith
    have hdq_pos : (0 : ℝ) < (dq : ℝ) := by exact_mod_cast lt_of_lt_of_le zero_lt_one hdq_ge1
    have hprod_lt :
        (dq : ℝ) * nearestIntDist ((dq : ℝ) * α) <
          2 * (gaussConvDen α (U + 1) : ℝ) / (gaussConvDen α u : ℝ) := by
      calc (dq : ℝ) * nearestIntDist ((dq : ℝ) * α)
          < (dq : ℝ) * (2 / (gaussConvDen α u : ℝ)) :=
            mul_lt_mul_of_pos_left hα_lt hdq_pos
        _ < (gaussConvDen α (U + 1) : ℝ) * (2 / (gaussConvDen α u : ℝ)) :=
            mul_lt_mul_of_pos_right hdq_lt (div_pos two_pos hQu_pos)
        _ = 2 * (gaussConvDen α (U + 1) : ℝ) / (gaussConvDen α u : ℝ) := by ring
    have hmul_β :
        η₀ < (2 * (gaussConvDen α (U + 1) : ℝ) / (gaussConvDen α u : ℝ)) *
          nearestIntDist ((dq : ℝ) * β) :=
      lt_of_le_of_lt hlo (mul_lt_mul_of_pos_right hprod_lt hβ_pos)
    rw [div_lt_iff₀ (mul_pos two_pos hQU_pos)]
    have h1 : η₀ * (gaussConvDen α u : ℝ) <
        2 * (gaussConvDen α (U + 1) : ℝ) * nearestIntDist ((dq : ℝ) * β) := by
      have h2 := (div_mul_eq_mul_div (2 * (gaussConvDen α (U + 1) : ℝ))
        (gaussConvDen α u : ℝ) (nearestIntDist ((dq : ℝ) * β)))
      rw [h2, lt_div_iff₀ hQu_pos] at hmul_β
      linarith
    linarith
  rcases lt_trichotomy q₁ q₂ with hlt | heq | hgt
  · have h := hwlog hq₂ hq₁ hlt
    have hsub : (((q₁ : ℤ) - (q₂ : ℤ)) : ℝ) * β = -((((q₂ - q₁ : ℕ) : ℝ) * β)) := by
      rw [Nat.cast_sub (le_of_lt hlt)]; push_cast; ring
    rw [hsub, nearestIntDist_neg]
    exact h
  · exact False.elim (hne heq)
  · have h := hwlog hq₁ hq₂ hgt
    have hsub : (((q₁ : ℤ) - (q₂ : ℤ)) : ℝ) * β = ((q₁ - q₂ : ℕ) : ℝ) * β := by
      rw [Nat.cast_sub (le_of_lt hgt)]; push_cast; ring
    rw [hsub]
    exact h

private lemma floor_div_ne_of_gt_abs_sub {x₁ x₂ δ : ℝ}
    (hx₁ : 0 ≤ x₁) (hx₂ : 0 ≤ x₂) (hδ : 0 < δ) (hsep : δ < |x₁ - x₂|) :
    Nat.floor (x₁ / δ) ≠ Nat.floor (x₂ / δ) := by
  intro heq
  let k := Nat.floor (x₁ / δ)
  have h1_lo : (k : ℝ) ≤ x₁ / δ := Nat.floor_le (div_nonneg hx₁ (le_of_lt hδ))
  have h1_hi : x₁ / δ < (k : ℝ) + 1 := Nat.lt_floor_add_one (x₁ / δ)
  have h2_lo : (k : ℝ) ≤ x₂ / δ := by
    dsimp [k]; rw [heq]; exact Nat.floor_le (div_nonneg hx₂ (le_of_lt hδ))
  have h2_hi : x₂ / δ < (k : ℝ) + 1 := by
    dsimp [k]; rw [heq]; exact Nat.lt_floor_add_one (x₂ / δ)
  have habs_div : |x₁ / δ - x₂ / δ| < 1 := abs_lt.mpr ⟨by linarith, by linarith⟩
  have habs_eq : |x₁ - x₂| / δ < 1 := by
    have : x₁ / δ - x₂ / δ = (x₁ - x₂) / δ := by ring
    rw [this, abs_div, abs_of_pos hδ] at habs_div
    exact habs_div
  have : |x₁ - x₂| < δ := by rwa [div_lt_one hδ] at habs_eq
  linarith

/-- **Full Box-Dimension `= 1` & Uniform Positive Measure `≥ η₀ / 2` Ostrowski Torus Packing**:
for **every** irrational `α ∈ ℝ \ ℚ`, **every** `β ∈ ℝ`, and any uniform asymptotic bound
`∀ q ≥ N₀, q ≥ 1 → η₀ ≤ q ‖q α‖ ‖q β‖` (`η₀ > 0`), at **every** `u ≥ N₀ + 3` and `U ≥ u`,
partitioning `[0, 1)` into intervals of width `δ = η₀ Q_u(α) / (2 Q_{U+1}(α))` via
`bin q = ⌊fract(q β) / δ⌋₊` maps all suffix elements injectively into distinct bins covering total
interval measure `η₀ / 2 ≤ ((image bin S).card : ℝ) * δ ≤ 1 + δ` (and forces `η₀ ≤ 2`). -/
theorem ostrowski_suffix_positive_measure_box_occupation {α β η₀ : ℝ}
    (hirr : ∀ r : ℚ, (r : ℝ) ≠ α) (hη₀ : 0 < η₀) {N₀ : ℕ}
    (hco : ∀ q : ℕ, N₀ ≤ q → 1 ≤ q →
      η₀ ≤ (q : ℝ) * nearestIntDist ((q : ℝ) * α) * nearestIntDist ((q : ℝ) * β)) :
    η₀ ≤ 2 ∧
    ∀ {u U : ℕ}, N₀ + 3 ≤ u → u ≤ U →
      let S := ostrowskiSuffixFinset (gaussPQ (Int.fract α)) u U
      let δ : ℝ := η₀ * (gaussConvDen α u : ℝ) / (2 * (gaussConvDen α (U + 1) : ℝ))
      let bin : ℕ → ℕ := fun q => Nat.floor (Int.fract ((q : ℝ) * β) / δ)
      (Finset.image bin S).card = S.card ∧
        gaussConvDen α (U + 1) ≤ gaussConvDen α u * (Finset.image bin S).card ∧
        η₀ / 2 ≤ ((Finset.image bin S).card : ℝ) * δ ∧
        ((Finset.image bin S).card : ℝ) * δ ≤ 1 + δ := by
  obtain ⟨hfirr, hf0, hf1⟩ := fract_irrational_bounds' hirr
  let b := gaussPQ (Int.fract α)
  have hb : ∀ n, 1 ≤ b n := gaussPQ_ge_one hfirr hf0 hf1
  have hmain : ∀ {u U : ℕ}, N₀ + 3 ≤ u → u ≤ U →
      let S := ostrowskiSuffixFinset b u U
      let δ : ℝ := η₀ * (gaussConvDen α u : ℝ) / (2 * (gaussConvDen α (U + 1) : ℝ))
      let bin : ℕ → ℕ := fun q => Nat.floor (Int.fract ((q : ℝ) * β) / δ)
      (Finset.image bin S).card = S.card ∧
        gaussConvDen α (U + 1) ≤ gaussConvDen α u * (Finset.image bin S).card ∧
        η₀ / 2 ≤ ((Finset.image bin S).card : ℝ) * δ ∧
        ((Finset.image bin S).card : ℝ) * δ ≤ 1 + δ := by
    intro u U hu hU
    dsimp only
    let S := ostrowskiSuffixFinset b u U
    let δ : ℝ := η₀ * (gaussConvDen α u : ℝ) / (2 * (gaussConvDen α (U + 1) : ℝ))
    let bin : ℕ → ℕ := fun q => Nat.floor (Int.fract ((q : ℝ) * β) / δ)
    have hQu_pos : (0 : ℝ) < (gaussConvDen α u : ℝ) := by
      exact_mod_cast lt_of_lt_of_le zero_lt_one (cfDen_pos hb u).1
    have hQU_pos : (0 : ℝ) < (gaussConvDen α (U + 1) : ℝ) := by
      exact_mod_cast lt_of_lt_of_le zero_lt_one (cfDen_pos hb (U + 1)).1
    have hδ_pos : 0 < δ := div_pos (mul_pos hη₀ hQu_pos) (mul_pos two_pos hQU_pos)
    have hinj : Set.InjOn bin (S : Set ℕ) := by
      intro q₁ hq₁ q₂ hq₂ hbin_eq
      by_contra hne
      have hsep := ostrowski_suffix_delone_separation hirr hη₀ hco hu hU hq₁ hq₂ hne
      have hfract_ge :
          nearestIntDist (((q₁ : ℤ) - (q₂ : ℤ) : ℝ) * β) ≤
            |Int.fract ((q₁ : ℝ) * β) - Int.fract ((q₂ : ℝ) * β)| := by
        have hid : (((q₁ : ℤ) - (q₂ : ℤ) : ℝ) * β) -
            (((⌊(q₁ : ℝ) * β⌋ - ⌊(q₂ : ℝ) * β⌋ : ℤ)) : ℝ) =
            Int.fract ((q₁ : ℝ) * β) - Int.fract ((q₂ : ℝ) * β) := by
          have hf1_id := Int.fract_add_floor ((q₁ : ℝ) * β)
          have hf2_id := Int.fract_add_floor ((q₂ : ℝ) * β)
          push_cast; linarith
        have hnd := nearestIntDist_le_abs_sub_int (((q₁ : ℤ) - (q₂ : ℤ) : ℝ) * β)
          (⌊(q₁ : ℝ) * β⌋ - ⌊(q₂ : ℝ) * β⌋)
        rwa [hid] at hnd
      exact floor_div_ne_of_gt_abs_sub
        (Int.fract_nonneg _) (Int.fract_nonneg _) hδ_pos (lt_of_lt_of_le hsep hfract_ge) hbin_eq
    have hcard_eq : (Finset.image bin S).card = S.card :=
      Finset.card_image_of_injOn hinj
    obtain ⟨hcard_lo, _⟩ := ostrowskiSuffixFinset_card_sandwich hb (by omega) hU
    have hbox_lo : gaussConvDen α (U + 1) ≤ gaussConvDen α u * (Finset.image bin S).card := by
      rw [hcard_eq]; exact hcard_lo
    have hmeas_lo : η₀ / 2 ≤ ((Finset.image bin S).card : ℝ) * δ := by
      have hbox_r : (gaussConvDen α (U + 1) : ℝ) ≤
          (gaussConvDen α u : ℝ) * ((Finset.image bin S).card : ℝ) := by
        exact_mod_cast hbox_lo
      dsimp [δ]
      rw [← mul_div_assoc, le_div_iff₀ (mul_pos two_pos hQU_pos)]
      calc (η₀ / 2) * (2 * (gaussConvDen α (U + 1) : ℝ))
          = η₀ * (gaussConvDen α (U + 1) : ℝ) := by ring
        _ ≤ η₀ * ((gaussConvDen α u : ℝ) * ((Finset.image bin S).card : ℝ)) :=
            mul_le_mul_of_nonneg_left hbox_r (le_of_lt hη₀)
        _ = ((Finset.image bin S).card : ℝ) * (η₀ * (gaussConvDen α u : ℝ)) := by ring
    have hsub_range : Finset.image bin S ⊆ Finset.range (Nat.floor (1 / δ) + 1) := by
      intro y hy
      rcases Finset.mem_image.mp hy with ⟨q, _, rfl⟩
      rw [Finset.mem_range]
      have hdiv_lt : Int.fract ((q : ℝ) * β) / δ < 1 / δ :=
        div_lt_div_of_pos_right (Int.fract_lt_one _) hδ_pos
      have hfl_le : bin q ≤ Nat.floor (1 / δ) :=
        Nat.floor_le_floor (le_of_lt hdiv_lt)
      omega
    have hmeas_hi : ((Finset.image bin S).card : ℝ) * δ ≤ 1 + δ := by
      have hc_le : (Finset.image bin S).card ≤ Nat.floor (1 / δ) + 1 := by
        have := Finset.card_le_card hsub_range
        rwa [Finset.card_range] at this
      have hc_r : ((Finset.image bin S).card : ℝ) ≤ (Nat.floor (1 / δ) : ℝ) + 1 := by
        exact_mod_cast hc_le
      have hfl_r : (Nat.floor (1 / δ) : ℝ) ≤ 1 / δ :=
        Nat.floor_le (le_of_lt (div_pos one_pos hδ_pos))
      calc ((Finset.image bin S).card : ℝ) * δ
          ≤ (1 / δ + 1) * δ :=
            mul_le_mul_of_nonneg_right (le_trans hc_r (by linarith)) (le_of_lt hδ_pos)
        _ = 1 + δ := by field_simp [ne_of_gt hδ_pos]
    exact ⟨hcard_eq, hbox_lo, hmeas_lo, hmeas_hi⟩
  refine ⟨?_, hmain⟩
  by_contra hgt2; push Not at hgt2
  let u₀ : ℕ := N₀ + 3
  have hQu0_pos : (0 : ℝ) < (gaussConvDen α u₀ : ℝ) := by
    exact_mod_cast lt_of_lt_of_le zero_lt_one (cfDen_pos hb u₀).1
  obtain ⟨M_U, hMU⟩ := exists_nat_gt (η₀ * (gaussConvDen α u₀ : ℝ) / (η₀ - 2))
  let U₀ : ℕ := max u₀ (M_U + 2)
  obtain ⟨_, _, hlo, hhi⟩ := hmain (u := u₀) (U := U₀) le_rfl (le_max_left _ _)
  have hQU0_gt : η₀ * (gaussConvDen α u₀ : ℝ) / (η₀ - 2) < (gaussConvDen α (U₀ + 1) : ℝ) := by
    have hnat : M_U + 2 ≤ gaussConvDen α (U₀ + 1) := by
      have h1 : M_U + 2 ≤ U₀ + 1 := by dsimp [U₀]; omega
      have h2 := cfDen_ge_add_two' hb (U₀ - 1)
      rw [show U₀ - 1 + 2 = U₀ + 1 by omega] at h2
      change U₀ + 1 ≤ gaussConvDen α (U₀ + 1) at h2
      omega
    exact lt_of_lt_of_le hMU (by exact_mod_cast (show M_U ≤ gaussConvDen α (U₀ + 1) by omega))
  have hQU0_pos : (0 : ℝ) < (gaussConvDen α (U₀ + 1) : ℝ) := by
    exact_mod_cast lt_of_lt_of_le zero_lt_one (cfDen_pos hb (U₀ + 1)).1
  have hδ_lt : η₀ * (gaussConvDen α u₀ : ℝ) / (2 * (gaussConvDen α (U₀ + 1) : ℝ)) <
      (η₀ - 2) / 2 := by
    rw [div_lt_div_iff₀ (mul_pos two_pos hQU0_pos) two_pos]
    have h1 := (div_lt_iff₀ (by linarith : 0 < η₀ - 2)).mp hQU0_gt
    linarith
  linarith

/-- **Specialization to `(√2, √3)`**: any putative asymptotic lower bound `η₀ > 0` for `(√2, √3)`
satisfies `η₀ ≤ 2` and forces the `(√2)`-Ostrowski suffix phases `{q √3 mod 1}` at every
`u ≥ N₀ + 3` and `U ≥ u` to occupy `card(u, U) ≥ Q_{U+1}(√2) / Q_u(√2)` distinct intervals of
width `δ = η₀ Q_u(√2) / (2 Q_{U+1}(√2))` covering total measure `≥ η₀ / 2` in `[0, 1)`. -/
theorem sqrt2_sqrt3_ostrowski_positive_measure_occupation {η₀ : ℝ} (hη₀ : 0 < η₀) {N₀ : ℕ}
    (hco : ∀ q : ℕ, N₀ ≤ q → 1 ≤ q →
      η₀ ≤ (q : ℝ) * nearestIntDist ((q : ℝ) * Real.sqrt 2) *
        nearestIntDist ((q : ℝ) * Real.sqrt 3)) :
    η₀ ≤ 2 ∧
    ∀ {u U : ℕ}, N₀ + 3 ≤ u → u ≤ U →
      let S := ostrowskiSuffixFinset (gaussPQ (Int.fract (Real.sqrt 2))) u U
      let δ : ℝ :=
        η₀ * (gaussConvDen (Real.sqrt 2) u : ℝ) / (2 * (gaussConvDen (Real.sqrt 2) (U + 1) : ℝ))
      let bin : ℕ → ℕ := fun q => Nat.floor (Int.fract ((q : ℝ) * Real.sqrt 3) / δ)
      (Finset.image bin S).card = S.card ∧
        gaussConvDen (Real.sqrt 2) (U + 1) ≤
          gaussConvDen (Real.sqrt 2) u * (Finset.image bin S).card ∧
        η₀ / 2 ≤ ((Finset.image bin S).card : ℝ) * δ ∧
        ((Finset.image bin S).card : ℝ) * δ ≤ 1 + δ := by
  have hnot2 : ¬ IsSquare (2 : ℕ) := by
    rintro ⟨k, hk⟩
    rcases k with _ | _ | _ | k
    all_goals simp [Nat.add_mul, Nat.mul_add] at hk
    omega
  have hbad2 : IsBadlyApproxReal (Real.sqrt 2) := by
    simpa using (isBadlyApproxReal_sqrt hnot2).2
  have hirr2 : ∀ r : ℚ, (r : ℝ) ≠ Real.sqrt 2 :=
    ((isBadlyApproxReal_iff_bounded_gaussPQ (Real.sqrt 2)).mp hbad2).1
  exact ostrowski_suffix_positive_measure_box_occupation hirr2 hη₀ hco

/-! ## Section 3: Dual Ostrowski Suffix Disjointness & Cross-Base Valuation Cap -/

/-- **Dual Ostrowski Suffix Disjointness on `[max N₀ 1, X]`**:
for any pair of irrationals `α, β ∈ ℝ \ ℚ`, if `∀ q ≥ max N₀ 1, ε₀ Q_{v_α(q)}(α) Q_{v_β(q)}(β) ≤ q`
(`ε₀ > 0`), then for every scale pair `(u, w) ∈ ℕ²` and every horizon `X : ℕ` with
`(X : ℝ) < ε₀ Q_u(α) Q_w(β)`, the `α`-suffix subset `{q ∈ [max N₀ 1, X] : u ≤ v_α(q)}` and
`β`-suffix subset `{q ∈ [max N₀ 1, X] : w ≤ v_β(q)}` are completely disjoint. -/
theorem dual_ostrowski_suffix_disjoint_on_interval {α β ε₀ : ℝ}
    (hα : ∀ r : ℚ, (r : ℝ) ≠ α) (hβ : ∀ r : ℚ, (r : ℝ) ≠ β)
    (hε₀ : 0 < ε₀) {N₀ : ℕ}
    (hval_lb : ∀ q : ℕ, max N₀ 1 ≤ q →
      ε₀ * (gaussConvDen α (ostrowskiVal α q) : ℝ) *
        (gaussConvDen β (ostrowskiVal β q) : ℝ) ≤ (q : ℝ))
    {u w X : ℕ}
    (hX : (X : ℝ) < ε₀ * (gaussConvDen α u : ℝ) * (gaussConvDen β w : ℝ)) :
    Disjoint
      ((Finset.Ico (max N₀ 1) (X + 1)).filter (fun q => u ≤ ostrowskiVal α q))
      ((Finset.Ico (max N₀ 1) (X + 1)).filter (fun q => w ≤ ostrowskiVal β q)) := by
  obtain ⟨hfα, hfα0, hfα1⟩ := fract_irrational_bounds' hα
  obtain ⟨hfβ, hfβ0, hfβ1⟩ := fract_irrational_bounds' hβ
  have hbα := gaussPQ_ge_one hfα hfα0 hfα1
  have hbβ := gaussPQ_ge_one hfβ hfβ0 hfβ1
  rw [Finset.disjoint_left]
  intro q hqα hqβ
  simp only [Finset.mem_filter, Finset.mem_Ico] at hqα hqβ
  have hq_ge : max N₀ 1 ≤ q := hqα.1.1
  have hq_le_X : (q : ℝ) ≤ (X : ℝ) := by exact_mod_cast (show q ≤ X by omega)
  have hQα_mono : (gaussConvDen α u : ℝ) ≤ (gaussConvDen α (ostrowskiVal α q) : ℝ) := by
    exact_mod_cast cfDen_mono' hbα hqα.2
  have hQβ_mono : (gaussConvDen β w : ℝ) ≤ (gaussConvDen β (ostrowskiVal β q) : ℝ) := by
    exact_mod_cast cfDen_mono' hbβ hqβ.2
  have hprod_le :
      ε₀ * (gaussConvDen α u : ℝ) * (gaussConvDen β w : ℝ) ≤
        ε₀ * (gaussConvDen α (ostrowskiVal α q) : ℝ) *
          (gaussConvDen β (ostrowskiVal β q) : ℝ) := by
    calc ε₀ * (gaussConvDen α u : ℝ) * (gaussConvDen β w : ℝ)
        = ε₀ * ((gaussConvDen α u : ℝ) * (gaussConvDen β w : ℝ)) := by ring
      _ ≤ ε₀ * ((gaussConvDen α (ostrowskiVal α q) : ℝ) *
            (gaussConvDen β (ostrowskiVal β q) : ℝ)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul hQα_mono hQβ_mono (Nat.cast_nonneg _) (Nat.cast_nonneg _))
            (le_of_lt hε₀)
      _ = ε₀ * (gaussConvDen α (ostrowskiVal α q) : ℝ) *
            (gaussConvDen β (ostrowskiVal β q) : ℝ) := by ring
  linarith [hval_lb q hq_ge]

/-- **Cross-Base Ostrowski Valuation Cap on Suffix Sets**:
under `∀ q ≥ max N₀ 1, ε₀ Q_{v_α(q)}(α) Q_{v_β(q)}(β) ≤ q` (`ε₀ > 0`), for every `u ≥ N₀ + 2`,
`U ≥ u`, and every nonzero `q ∈ ostrowskiSuffixFinset (gaussPQ (Int.fract α)) u U`,
`ε₀ * Q_{v_β(q)}(β) < Q_{U+1}(α) / Q_u(α)`. -/
theorem ostrowski_suffix_cross_valuation_cap {α β ε₀ : ℝ}
    (hα : ∀ r : ℚ, (r : ℝ) ≠ α) (hε₀ : 0 < ε₀) {N₀ : ℕ}
    (hval_lb : ∀ q : ℕ, max N₀ 1 ≤ q →
      ε₀ * (gaussConvDen α (ostrowskiVal α q) : ℝ) *
        (gaussConvDen β (ostrowskiVal β q) : ℝ) ≤ (q : ℝ))
    {u U q : ℕ} (hu : N₀ + 2 ≤ u) (hU : u ≤ U)
    (hq : q ∈ ostrowskiSuffixFinset (gaussPQ (Int.fract α)) u U) (hq_ne0 : q ≠ 0) :
    ε₀ * (gaussConvDen β (ostrowskiVal β q) : ℝ) <
      (gaussConvDen α (U + 1) : ℝ) / (gaussConvDen α u : ℝ) := by
  obtain ⟨hfα, hfα0, hfα1⟩ := fract_irrational_bounds' hα
  let b := gaussPQ (Int.fract α)
  have hbα := gaussPQ_ge_one hfα hfα0 hfα1
  have h0_mem : 0 ∈ ostrowskiSuffixFinset b u U := by
    simp only [ostrowskiSuffixFinset, Finset.mem_filter, Finset.mem_range]
    exact ⟨lt_of_lt_of_le zero_lt_one (cfDen_pos hbα (U + 1)).1,
      fun m _ => ostrowskiDigit_zero_all hbα m⟩
  have hq_pos : 0 < q := Nat.pos_of_ne_zero hq_ne0
  obtain ⟨hgap, _⟩ := ostrowskiSuffixFinset_min_gap hbα (by omega) hU hq h0_mem hq_pos
  rw [zero_add] at hgap
  have hprev_ge : N₀ + 1 ≤ cfDen b (u - 1) := by
    rcases u with _ | _ | _ | k
    · omega
    · omega
    · have : N₀ = 0 := by omega
      subst this; exact (cfDen_pos hbα 1).1
    · have h3 : k + 2 ≤ cfDen b (k + 1 + 1 + 1 - 1) := cfDen_ge_add_two' hbα k
      omega
  have hgap' : cfDen b (u - 1) ≤ q := hgap
  have hq_ge : max N₀ 1 ≤ q := max_le (by omega) (by omega)
  simp only [ostrowskiSuffixFinset, Finset.mem_filter, Finset.mem_range] at hq
  obtain ⟨hv_pos, _, _⟩ := ostrowskiValSeq_spec hbα (Nat.succ_le_of_lt hq_pos)
  have hu_le_v : u ≤ ostrowskiVal α q := by
    by_contra hlt; push Not at hlt
    have := hq.2 (ostrowskiVal α q) hlt
    dsimp [ostrowskiVal, b] at this hv_pos
    omega
  have hQα_mono : (gaussConvDen α u : ℝ) ≤ (gaussConvDen α (ostrowskiVal α q) : ℝ) := by
    exact_mod_cast cfDen_mono' hbα hu_le_v
  have hQu_pos : (0 : ℝ) < (gaussConvDen α u : ℝ) := by
    exact_mod_cast lt_of_lt_of_le zero_lt_one (cfDen_pos hbα u).1
  have hlb := hval_lb q hq_ge
  have hq_lt : (q : ℝ) < (gaussConvDen α (U + 1) : ℝ) := by exact_mod_cast hq.1
  rw [lt_div_iff₀ hQu_pos]
  calc ε₀ * (gaussConvDen β (ostrowskiVal β q) : ℝ) * (gaussConvDen α u : ℝ)
      = (gaussConvDen α u : ℝ) * (ε₀ * (gaussConvDen β (ostrowskiVal β q) : ℝ)) := by ring
    _ ≤ (gaussConvDen α (ostrowskiVal α q) : ℝ) *
          (ε₀ * (gaussConvDen β (ostrowskiVal β q) : ℝ)) :=
        mul_le_mul_of_nonneg_right hQα_mono (by positivity)
    _ = ε₀ * (gaussConvDen α (ostrowskiVal α q) : ℝ) *
          (gaussConvDen β (ostrowskiVal β q) : ℝ) := by ring
    _ ≤ (q : ℝ) := hlb
    _ < (gaussConvDen α (U + 1) : ℝ) := hq_lt

end TruthMines.LittlewoodConjecture
