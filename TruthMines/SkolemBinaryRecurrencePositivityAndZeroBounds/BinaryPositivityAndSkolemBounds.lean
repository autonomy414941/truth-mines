import Mathlib.Tactic.FinCases
import TruthMines.SkolemBinaryRecurrencePositivityAndZeroBounds.BinaryDominanceAndOscillation

/-!
# Unconditional Polynomial-Horizon Positivity and Real/Cyclotomic Skolem Zero Bounds at Order `≤ 2`

Building on the negative-discriminant ratio-descent oscillation theorem, zero-discriminant
repeated-root formula, and positive-discriminant Binet dominance trichotomy from
`BinaryDominanceAndOscillation.lean`, this module establishes unconditional low-order resolutions
and exact frontier reductions for Levent Alpöge's `SkolemProblem.lean`:

1. **Unconditional Order-`≤ 2` Polynomial-Horizon Positivity (`positivityThreshold_linear_order_le_two`,
   `positivityFinite_linear_order_le_two`)**:
   Every integer linear recurrence of order `k ≤ 2` with coefficient and initial height `≤ H` (even
   without requiring separability or `a_0 ≠ 0`) stabilizes in non-negativity by the degree-6
   polynomial threshold `binaryPolyHorizon H = 8 * (H + 1) ^ 6 + 5`, and is non-negative on all of
   `ℕ` if and only if it is non-negative on `0 ≤ m ≤ binaryPolyHorizon H`.
2. **Unconditional Settlement of `positivity_explicit` at Order `k ≤ 2` and Degree-3 Frontier
   Collapse (`positivityThreshold_signsExplicit_order_le_two`,
   `positivityFinite_signsExplicit_order_le_two`, `positivity_explicit_iff_order_ge_three`,
   `listRecurrence_nonneg_iff_bounded_order_le_two`)**:
   Since `binaryPolyHorizon H ≤ signsExplicit k H`, Alpöge's `positivity_explicit` holds
   unconditionally for all `k ≤ 2`, collapsing full `positivity_explicit` equivalently to `3 ≤ k`
   and giving a polynomial-horizon decision equivalence for `listRecurrence a init` whenever
   `init.length = a.length` and `a.length ≤ 2`.
3. **Unconditional Order-`N ≤ 1` and Real-Discriminant / Cyclotomic Order-`N = 2` Skolem Zero Bound
   and Periodicity (`skolemBound_and_periodic_order_le_one`,
   `skolemBound_and_periodic_order_two_real_or_cyclotomic`)**:
   Settles `SkolemBound skolemExplicit` and `SkolemZerosPeriodic skolemPeriod skolemExplicit`
   unconditionally for all `N ≤ 1`, and for all `N = 2` recurrences whose characteristic
   discriminant `(c 0)^2 + 4 * (c 1)` is non-negative (all real-root and repeated-root regimes) or
   belongs to the four imaginary quadratic cyclotomic families
   `(c 0)^2 ∈ {0, -(c 1), -2 * (c 1), -3 * (c 1)}`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3

namespace TruthMines.SkolemBinaryRecurrencePositivityAndZeroBounds

/-! ## Section 1: Symbolic Domination of `binaryPolyHorizon` by `signsExplicit` and `skolemExplicit` -/

private lemma le_two_pow_self : ∀ n : ℕ, n ≤ 2 ^ n
  | 0 => by decide
  | n + 1 => by
    have ih := le_two_pow_self n
    have hpos : 1 ≤ 2 ^ n := Nat.succ_le_of_lt (pow_pos (by decide : 0 < 2) n)
    rw [pow_succ]
    omega

private lemma iterate_two_pow_ge : ∀ (t x : ℕ), x ≤ (fun z : ℕ => 2 ^ z)^[t] x
  | 0, x => le_rfl
  | t + 1, x => by
    rw [Function.iterate_succ_apply']
    exact (iterate_two_pow_ge t x).trans (le_two_pow_self _)

private lemma six_mul_add_twenty_le_two_pow : ∀ H : ℕ, 6 * H + 20 ≤ 2 ^ (H + 5)
  | 0 => by decide
  | H + 1 => by
    have ih := six_mul_add_twenty_le_two_pow H
    have hexp : H + 1 + 5 = (H + 5) + 1 := by omega
    rw [hexp, pow_succ]
    omega

/-- `binaryPolyHorizon H = 8 * (H + 1)^6 + 5` is dominated by Alpöge's 7-fold exponential bound
`signsExplicit k H` for all `k, H : ℕ`. -/
theorem binaryPolyHorizon_le_signsExplicit (k H : ℕ) :
    binaryPolyHorizon H ≤ signsExplicit k H := by
  have hpoly : binaryPolyHorizon H ≤ 2 ^ (6 * H + 20) := by
    dsimp [binaryPolyHorizon]
    have h1 : H + 1 ≤ 2 ^ (H + 1) := le_two_pow_self (H + 1)
    have h6 : (H + 1) ^ 6 ≤ (2 ^ (H + 1)) ^ 6 := Nat.pow_le_pow_left h1 6
    have hpow6 : (2 ^ (H + 1)) ^ 6 = 2 ^ (6 * H + 6) := by
      rw [← pow_mul]
      have : (H + 1) * 6 = 6 * H + 6 := by omega
      rw [this]
    rw [hpow6] at h6
    have hpos : 1 ≤ 2 ^ (6 * H + 6) := Nat.succ_le_of_lt (pow_pos (by decide : 0 < 2) _)
    calc 8 * (H + 1) ^ 6 + 5
        ≤ 8 * 2 ^ (6 * H + 6) + 8 * 2 ^ (6 * H + 6) :=
          Nat.add_le_add (Nat.mul_le_mul_left 8 h6) (by omega)
      _ = 2 ^ (6 * H + 6) * 2 ^ 4 := by ring
      _ = 2 ^ (6 * H + 10) := by rw [← pow_add]
      _ ≤ 2 ^ (6 * H + 20) := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega)
  let y : ℕ := k.factorial + H + 490
  have hy : H + 5 ≤ y := by dsimp [y]; omega
  have hstep1 : 6 * H + 20 ≤ 2 ^ y :=
    (six_mul_add_twenty_le_two_pow H).trans (Nat.pow_le_pow_right (by decide : 1 ≤ 2) hy)
  have hstep2 : binaryPolyHorizon H ≤ 2 ^ (2 ^ y) :=
    hpoly.trans (Nat.pow_le_pow_right (by decide : 1 ≤ 2) hstep1)
  have hiter : signsExplicit k H = (fun z : ℕ => 2 ^ z)^[5] (2 ^ (2 ^ y)) := rfl
  rw [hiter]
  exact hstep2.trans (iterate_two_pow_ge 5 (2 ^ (2 ^ y)))

/-- `12` divides `skolemPeriod 2 = 64!` (proved symbolically via `12 ≤ 64` without evaluating `64!`). -/
theorem twelve_dvd_skolemPeriod_two : 12 ∣ skolemPeriod 2 :=
  Nat.dvd_factorial (by decide : 0 < 12) (by decide : 12 ≤ torsionBound (Nat.factorial 2))

/-- `skolemPeriod N` is strictly positive for every `N : ℕ`. -/
theorem skolemPeriod_pos (N : ℕ) : 0 < skolemPeriod N :=
  Nat.factorial_pos _

/-- `1 ≤ skolemExplicit N M` for all `N, M : ℕ`. -/
theorem one_le_skolemExplicit (N M : ℕ) : 1 ≤ skolemExplicit N M := by
  dsimp [skolemExplicit]
  have hP : 1 ≤ ((2 * N.factorial) ^ (N.factorial + 1)).factorial := Nat.factorial_pos _
  omega

/-- `binaryPolyHorizon M + 12 ≤ skolemExplicit 2 M` for every `M : ℕ` (proved symbolically without
evaluating `64!` or `tower 4`). -/
theorem binaryPolyHorizon_add_twelve_le_skolemExplicit_two (M : ℕ) :
    binaryPolyHorizon M + 12 ≤ skolemExplicit 2 M := by
  have haux : ∀ (P W : ℕ), 6 ≤ P →
      binaryPolyHorizon M + 12 ≤
        let F := Nat.factorial 2
        let R := 2 ^ 2 * (M + 1) ^ P * (2 * P) ^ 2 * (F * (2 ^ 2 * (M + 1) ^ 2) ^ 2)
        let T := (2 + 1) * ((F + 1) * W) *
            (1 + P * (M + 1) + 2 * R + (2 + 1) * ((F + 1) * (2 * F ^ 3)) * (M + 2)) + R + 1
        (2 + 1) * (P * (T + 1)) + 2 + P := by
    intro P W hP6
    dsimp only
    have hF : Nat.factorial 2 = 2 := by decide
    have hpowP : (M + 1) ^ 6 ≤ (M + 1) ^ P := Nat.pow_le_pow_right (Nat.succ_pos M) hP6
    have h2P : 144 ≤ (2 * P) ^ 2 := by
      have h12 : 12 ≤ 2 * P := by omega
      calc 144 = 12 * 12 := by decide
        _ ≤ (2 * P) * (2 * P) := Nat.mul_le_mul h12 h12
        _ = (2 * P) ^ 2 := (sq _).symm
    have htail : 1 ≤ Nat.factorial 2 * (2 ^ 2 * (M + 1) ^ 2) ^ 2 := by
      rw [hF]
      exact Nat.mul_pos (by decide) (pow_pos (Nat.mul_pos (by decide) (pow_pos (Nat.succ_pos M) 2)) 2)
    have hR_ge : 576 * (M + 1) ^ 6 ≤
        2 ^ 2 * (M + 1) ^ P * (2 * P) ^ 2 * (Nat.factorial 2 * (2 ^ 2 * (M + 1) ^ 2) ^ 2) := by
      calc 576 * (M + 1) ^ 6
          = (4 * (M + 1) ^ 6 * 144) * 1 := by ring
        _ ≤ (2 ^ 2 * (M + 1) ^ P * (2 * P) ^ 2) *
              (Nat.factorial 2 * (2 ^ 2 * (M + 1) ^ 2) ^ 2) :=
            Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 4 hpowP) h2P) htail
    have hM6_pos : 1 ≤ (M + 1) ^ 6 := pow_pos (Nat.succ_pos M) 6
    have hhor : binaryPolyHorizon M + 12 ≤ 576 * (M + 1) ^ 6 := by
      dsimp [binaryPolyHorizon]
      omega
    have hR_le_T :
        2 ^ 2 * (M + 1) ^ P * (2 * P) ^ 2 * (Nat.factorial 2 * (2 ^ 2 * (M + 1) ^ 2) ^ 2) ≤
        (2 + 1) * ((Nat.factorial 2 + 1) * W) *
          (1 + P * (M + 1) +
            2 * (2 ^ 2 * (M + 1) ^ P * (2 * P) ^ 2 * (Nat.factorial 2 * (2 ^ 2 * (M + 1) ^ 2) ^ 2)) +
            (2 + 1) * ((Nat.factorial 2 + 1) * (2 * Nat.factorial 2 ^ 3)) * (M + 2)) +
          2 ^ 2 * (M + 1) ^ P * (2 * P) ^ 2 * (Nat.factorial 2 * (2 ^ 2 * (M + 1) ^ 2) ^ 2) + 1 := by
      omega
    refine (hhor.trans hR_ge).trans (hR_le_T.trans ?_)
    have hP1 : 1 ≤ P := by omega
    set T0 := (2 + 1) * ((Nat.factorial 2 + 1) * W) *
        (1 + P * (M + 1) +
          2 * (2 ^ 2 * (M + 1) ^ P * (2 * P) ^ 2 * (Nat.factorial 2 * (2 ^ 2 * (M + 1) ^ 2) ^ 2)) +
          (2 + 1) * ((Nat.factorial 2 + 1) * (2 * Nat.factorial 2 ^ 3)) * (M + 2)) +
        2 ^ 2 * (M + 1) ^ P * (2 * P) ^ 2 * (Nat.factorial 2 * (2 ^ 2 * (M + 1) ^ 2) ^ 2) + 1
    calc T0 ≤ T0 + 1 := Nat.le_succ T0
      _ = 1 * (T0 + 1) := (one_mul _).symm
      _ ≤ P * (T0 + 1) := Nat.mul_le_mul_right (T0 + 1) hP1
      _ ≤ (2 + 1) * (P * (T0 + 1)) + 2 + P := by omega
  have hP6 : 6 ≤ ((2 * Nat.factorial 2) ^ (Nat.factorial 2 + 1)).factorial :=
    (by decide : 6 ≤ (2 * Nat.factorial 2) ^ (Nat.factorial 2 + 1)).trans (Nat.self_le_factorial _)
  exact haux _ (2 ^ 2 ^ tower 4 (2 + 2 + Nat.factorial 2 + 440)) hP6

/-! ## Section 2: Master Order-2 Positivity Engine and Unconditional `k ≤ 2` Positivity -/

private lemma orderTwo_a0_zero_formula {a1 : ℤ} {u : ℕ → ℤ}
    (hrec : OrderTwoRec 0 a1 u) :
    ∀ d : ℕ, u (d + 1) = a1 ^ d * u 1
  | 0 => by simp
  | d + 1 => by
    have ih := orderTwo_a0_zero_formula hrec d
    have h := hrec d
    simp only [zero_mul, add_zero] at h
    rw [h, ih]
    ring

private lemma orderTwo_a1_zero_even_odd {a0 : ℤ} {u : ℕ → ℤ}
    (hrec : OrderTwoRec a0 0 u) :
    ∀ j : ℕ, u (2 * j) = a0 ^ j * u 0 ∧ u (2 * j + 1) = a0 ^ j * u 1
  | 0 => by simp
  | j + 1 => by
    obtain ⟨ih0, ih1⟩ := orderTwo_a1_zero_even_odd hrec j
    have h0 := hrec (2 * j)
    have h1 := hrec (2 * j + 1)
    simp only [zero_mul, zero_add] at h0 h1
    have idx0 : 2 * (j + 1) = 2 * j + 2 := by omega
    have idx1 : 2 * j + 2 + 1 = (2 * j + 1) + 2 := by omega
    rw [idx0, idx1, h0, h1, ih0, ih1]
    constructor <;> ring

private lemma all_pos_of_adj_prod_pos {u : ℕ → ℤ}
    (hadj : ∀ m : ℕ, 0 < u m * u (m + 1)) {M1 : ℕ} (hM1 : 0 ≤ u M1) :
    ∀ m : ℕ, 0 < u m := by
  have hM1_pos : 0 < u M1 := by
    have hp := hadj M1
    rcases eq_or_lt_of_le hM1 with h0 | hgt
    · rw [← h0, zero_mul] at hp
      exact False.elim (lt_irrefl 0 hp)
    · exact hgt
  have hfwd : ∀ d : ℕ, 0 < u (M1 + d) := by
    intro d
    induction d with
    | zero => simpa using hM1_pos
    | succ d ih =>
      have hp := hadj (M1 + d)
      by_contra hnp
      have : u (M1 + d) * u (M1 + d + 1) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos ih.le (not_lt.mp hnp)
      omega
  have hbwd : ∀ d : ℕ, d ≤ M1 → 0 < u (M1 - d) := by
    intro d
    induction d with
    | zero => intro _; simpa using hM1_pos
    | succ d ih =>
      intro hd
      have hnext : 0 < u (M1 - d) := ih (by omega)
      have idx : (M1 - (d + 1)) + 1 = M1 - d := by omega
      have hp := hadj (M1 - (d + 1))
      rw [idx] at hp
      by_contra hnp
      have : u (M1 - (d + 1)) * u (M1 - d) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (not_lt.mp hnp) hnext.le
      omega
  intro m
  by_cases hm : M1 ≤ m
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm
    exact hfwd d
  · have hle : M1 - m ≤ M1 := Nat.sub_le M1 m
    have hsub : M1 - (M1 - m) = m := by omega
    have h := hbwd (M1 - m) hle
    rwa [hsub] at h

/-- Master witness-to-tail lemma for order-2 recurrences: a negative-discriminant check window of
length `4 H^2 + 3` plus a single even index `M1 ≥ 8 (H + 1)^6 + 2` with `0 ≤ u M1` and
`0 ≤ u (M1 + 1)` forces `0 ≤ u m` for every `m ≥ 8 (H + 1)^6 + 1`. -/
private lemma orderTwo_nonneg_tail_of_witnesses {a0 a1 : ℤ} {u : ℕ → ℤ} {H : ℕ}
    (hrec : OrderTwoRec a0 a1 u)
    (ha0_b : |a0| ≤ (H : ℤ)) (ha1_b : |a1| ≤ (H : ℤ))
    (hu0_b : |u 0| ≤ (H : ℤ)) (hu1_b : |u 1| ≤ (H : ℤ))
    (hwin_neg : ∃ m_neg : ℕ, ∀ j ≤ 4 * H ^ 2 + 3, 0 ≤ u (m_neg + j))
    (hpair : ∃ q : ℕ, 8 * (H + 1) ^ 6 + 2 ≤ 2 * q ∧ 0 ≤ u (2 * q) ∧ 0 ≤ u (2 * q + 1)) :
    ∀ m : ℕ, 8 * (H + 1) ^ 6 + 1 ≤ m → 0 ≤ u m := by
  obtain ⟨q, hq_ge, hq0, hq1⟩ := hpair
  by_cases ha0 : a0 = 0
  · subst ha0
    have hform := orderTwo_a0_zero_formula hrec
    have he1 : 2 * q = (2 * q - 1) + 1 := by omega
    have ho1 : 2 * q + 1 = (2 * q) + 1 := rfl
    have hv0 : 0 ≤ a1 ^ (2 * q - 1) * u 1 := by rw [← hform (2 * q - 1), ← he1]; exact hq0
    have hv1 : 0 ≤ a1 ^ (2 * q) * u 1 := by rw [← hform (2 * q)]; exact hq1
    intro m hm
    have hm1 : m = (m - 1) + 1 := by omega
    rw [hm1, hform (m - 1)]
    rcases lt_trichotomy a1 0 with ha1_neg | rfl | ha1_pos
    · have hpow_pos : 0 < a1 ^ (2 * q) := by
        have : a1 ^ (2 * q) = (a1 ^ q) ^ 2 := by ring
        rw [this]
        exact sq_pos_of_ne_zero (pow_ne_zero q (by omega))
      have hu1_nn : 0 ≤ u 1 := nonneg_of_mul_nonneg_right hv1 hpow_pos
      have hpow_neg : a1 ^ (2 * q - 1) < 0 := by
        have hidx : 2 * q - 1 = 2 * (q - 1) + 1 := by omega
        rw [hidx, pow_succ]
        have hev : 0 < a1 ^ (2 * (q - 1)) := by
          have : a1 ^ (2 * (q - 1)) = (a1 ^ (q - 1)) ^ 2 := by ring
          rw [this]
          exact sq_pos_of_ne_zero (pow_ne_zero _ (by omega))
        exact mul_neg_of_pos_of_neg hev ha1_neg
      have hu1_np : u 1 ≤ 0 := by
        by_contra hpos
        have : a1 ^ (2 * q - 1) * u 1 < 0 := mul_neg_of_neg_of_pos hpow_neg (not_le.mp hpos)
        omega
      have hu1_0 : u 1 = 0 := by omega
      rw [hu1_0, mul_zero]
    · have hH6 : 1 ≤ (H + 1) ^ 6 := pow_pos (Nat.succ_pos H) 6
      have hm2 : m - 1 = (m - 2) + 1 := by omega
      rw [hm2, pow_succ, mul_zero, zero_mul]
    · have hpow_pos : 0 < a1 ^ (2 * q) := pow_pos ha1_pos (2 * q)
      have hu1_nn : 0 ≤ u 1 := nonneg_of_mul_nonneg_right hv1 hpow_pos
      exact mul_nonneg (pow_nonneg ha1_pos.le _) hu1_nn
  · rcases lt_trichotomy (a1 ^ 2 + 4 * a0) 0 with hdisc_neg | hdisc_zero | hdisc_pos
    · obtain ⟨m_neg, hm_neg⟩ := hwin_neg
      have hall := orderTwo_eq_zero_of_neg_disc_window hrec hdisc_neg ha1_b hm_neg
      intro m _
      rw [hall m]
    · obtain ⟨r, hr_ne, ha1_eq, _, hform⟩ := orderTwo_zero_disc_formula hrec hdisc_zero ha0
      have hr_b : |r| ≤ (H : ℤ) := by
        have : 2 * |r| ≤ (H : ℤ) := by
          have h2 : |(2 : ℤ) * r| = 2 * |r| := by rw [abs_mul]; norm_num
          rw [← h2, ← ha1_eq]
          exact ha1_b
        have hr_nn : 0 ≤ |r| := abs_nonneg r
        omega
      have hru0_b : |r * u 0| ≤ (H : ℤ) ^ 2 := by
        rw [abs_mul]
        calc |r| * |u 0| ≤ (H : ℤ) * (H : ℤ) :=
              mul_le_mul hr_b hu0_b (abs_nonneg _) (Nat.cast_nonneg H)
          _ = (H : ℤ) ^ 2 := (sq _).symm
      have h2q_gt : (H : ℤ) ^ 2 + 2 ≤ (2 * q : ℤ) := by
        have hnat : H ^ 2 + 2 ≤ 8 * (H + 1) ^ 6 + 2 := by
          have h1 : H ^ 2 ≤ (H + 1) ^ 2 := Nat.pow_le_pow_left (Nat.le_succ H) 2
          have h2 : (H + 1) ^ 2 ≤ (H + 1) ^ 6 :=
            Nat.pow_le_pow_right (Nat.succ_pos H) (by decide)
          omega
        exact_mod_cast (hnat.trans hq_ge)
      let d : ℤ := u 1 - r * u 0
      rcases lt_or_gt_of_ne hr_ne with hr_neg | hr_pos
      · -- r < 0: 0 ≤ u (2q) and 0 ≤ u (2q + 1) force d = 0 and r * u 0 = 0
        have hev_pos : 0 < r ^ (2 * q) := by
          have : r ^ (2 * q) = (r ^ q) ^ 2 := by ring
          rw [this]
          exact sq_pos_of_ne_zero (pow_ne_zero q hr_ne)
        have hodd_neg : r ^ (2 * q + 1) < 0 := by
          rw [pow_succ]
          exact mul_neg_of_pos_of_neg hev_pos hr_neg
        have hru_ev : r * u (2 * q) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hr_neg.le hq0
        have hru_odd : r * u (2 * q + 1) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hr_neg.le hq1
        rw [hform (2 * q)] at hru_ev
        rw [hform (2 * q + 1)] at hru_odd
        change r ^ (2 * q) * (r * u 0 + ((2 * q : ℕ) : ℤ) * d) ≤ 0 at hru_ev
        change r ^ (2 * q + 1) * (r * u 0 + ((2 * q + 1 : ℕ) : ℤ) * d) ≤ 0 at hru_odd
        have hlin_ev : r * u 0 + (2 * (q : ℤ)) * d ≤ 0 := by
          push_cast at hru_ev
          by_contra hgt
          have : 0 < r ^ (2 * q) * (r * u 0 + (2 * (q : ℤ)) * d) :=
            mul_pos hev_pos (not_le.mp hgt)
          linarith
        have hlin_odd : 0 ≤ r * u 0 + (2 * (q : ℤ) + 1) * d := by
          push_cast at hru_odd
          by_contra hlt
          have : 0 < r ^ (2 * q + 1) * (r * u 0 + (2 * (q : ℤ) + 1) * d) :=
            mul_pos_of_neg_of_neg hodd_neg (not_le.mp hlt)
          linarith
        have hru0_lb : -((H : ℤ) ^ 2) ≤ r * u 0 := (neg_abs_le _).trans' (neg_le_neg hru0_b)
        have hru0_ub : r * u 0 ≤ (H : ℤ) ^ 2 := (le_abs_self _).trans hru0_b
        have hd0 : d = 0 := by
          rcases lt_trichotomy d 0 with hd_neg | hd_eq | hd_pos
          · have hmul : (2 * (q : ℤ) + 1) * d ≤ -(2 * (q : ℤ) + 1) := by
              have h1 : d ≤ -1 := by omega
              have h2 : (0 : ℤ) ≤ 2 * (q : ℤ) + 1 := by positivity
              have hm := mul_le_mul_of_nonneg_left h1 h2
              linarith
            linarith
          · exact hd_eq
          · have hmul : 2 * (q : ℤ) ≤ (2 * (q : ℤ)) * d := by
              have h1 : (1 : ℤ) ≤ d := by omega
              have h2 : (0 : ℤ) ≤ 2 * (q : ℤ) := by positivity
              have hm := mul_le_mul_of_nonneg_left h1 h2
              linarith
            linarith
        have hru0_0 : r * u 0 = 0 := by
          rw [hd0, mul_zero, add_zero] at hlin_ev hlin_odd
          omega
        intro m _
        have hm_eq := hform m
        change r * u m = r ^ m * (r * u 0 + (m : ℤ) * d) at hm_eq
        rw [hd0, hru0_0, mul_zero, add_zero, mul_zero] at hm_eq
        have hum0 : u m = 0 := (mul_eq_zero.mp hm_eq).resolve_left hr_ne
        omega
      · -- r > 0: r * u m has the sign of r * u 0 + m * d
        have hev_pos : 0 < r ^ (2 * q) := pow_pos hr_pos (2 * q)
        have hru_ev : 0 ≤ r * u (2 * q) := mul_nonneg hr_pos.le hq0
        rw [hform (2 * q)] at hru_ev
        have hlin_ev : 0 ≤ r * u 0 + (2 * (q : ℤ)) * d := by
          have hraw : 0 ≤ r * u 0 + ((2 * q : ℕ) : ℤ) * d :=
            nonneg_of_mul_nonneg_right hru_ev hev_pos
          push_cast at hraw
          exact hraw
        have hru0_lb : -((H : ℤ) ^ 2) ≤ r * u 0 := (neg_abs_le _).trans' (neg_le_neg hru0_b)
        have hru0_ub : r * u 0 ≤ (H : ℤ) ^ 2 := (le_abs_self _).trans hru0_b
        have hd_nn : 0 ≤ d := by
          by_contra hd_neg
          have h1 : d ≤ -1 := by omega
          have h2 : (0 : ℤ) ≤ 2 * (q : ℤ) := by positivity
          have hm := mul_le_mul_of_nonneg_left h1 h2
          linarith
        intro m hm
        have hm_ge_H2 : (H : ℤ) ^ 2 ≤ (m : ℤ) := by
          have hnat : H ^ 2 ≤ 8 * (H + 1) ^ 6 + 1 := by
            have h1 : H ^ 2 ≤ (H + 1) ^ 2 := Nat.pow_le_pow_left (Nat.le_succ H) 2
            have h2 : (H + 1) ^ 2 ≤ (H + 1) ^ 6 :=
              Nat.pow_le_pow_right (Nat.succ_pos H) (by decide)
            omega
          exact_mod_cast (hnat.trans hm)
        have hlin_m : 0 ≤ r * u 0 + (m : ℤ) * d := by
          rcases eq_or_lt_of_le hd_nn with hd0 | hd_pos
          · rw [← hd0] at hlin_ev ⊢
            simpa using hlin_ev
          · have h1 : (1 : ℤ) ≤ d := by omega
            have hm_d : (m : ℤ) ≤ (m : ℤ) * d := by
              have hmul := mul_le_mul_of_nonneg_left h1 (Int.natCast_nonneg m)
              simpa using hmul
            linarith
        have hrum : 0 ≤ r * u m := by
          have hm_eq := hform m
          change r * u m = r ^ m * (r * u 0 + (m : ℤ) * d) at hm_eq
          rw [hm_eq]
          exact mul_nonneg (pow_nonneg hr_pos.le m) hlin_m
        exact nonneg_of_mul_nonneg_right hrum hr_pos
    · -- Positive discriminant 1 ≤ a1^2 + 4 * a0
      have hdisc1 : 1 ≤ a1 ^ 2 + 4 * a0 := by omega
      rcases lt_trichotomy a1 0 with ha1_neg | rfl | ha1_pos
      · -- a1 < 0: sign-flip v m := (-1)^m * u m has -a1 ≥ 1
        let v : ℕ → ℤ := fun m => (-1 : ℤ) ^ m * u m
        have hv_rec : OrderTwoRec a0 (-a1) v := by
          intro m
          dsimp [v]
          rw [hrec m, pow_add, pow_succ]
          ring
        have hdisc_v : 1 ≤ (-a1) ^ 2 + 4 * a0 := by rw [neg_sq]; exact hdisc1
        have hv0_b : |v 0| ≤ (H : ℤ) := by dsimp [v]; simpa using hu0_b
        have hv1_b : |v 1| ≤ (H : ℤ) := by dsimp [v]; simpa using hu1_b
        have hv_2q : 0 ≤ v (2 * q) := by
          dsimp [v]
          have : (-1 : ℤ) ^ (2 * q) = 1 := by
            rw [pow_mul]; norm_num
          rw [this, one_mul]; exact hq0
        have hv_2q1 : v (2 * q + 1) ≤ 0 := by
          dsimp [v]
          have : (-1 : ℤ) ^ (2 * q + 1) = -1 := by
            rw [pow_succ, pow_mul]; norm_num
          rw [this]; linarith
        have htri := orderTwo_pos_disc_trichotomy hv_rec hdisc_v (by omega) ha0 ha0_b
          (by rwa [abs_neg]) hv0_b hv1_b
        rcases htri with hpos | hneg | (hzero | hall_pos | hall_neg | halt)
        · exfalso
          have := hpos (2 * q + 1) (by omega)
          omega
        · exfalso
          have := hneg (2 * q) (by omega)
          omega
        · intro m _
          have hz := hzero m
          dsimp [v] at hz
          have hpm : (-1 : ℤ) ^ m ≠ 0 := pow_ne_zero m (by decide)
          have hum0 : u m = 0 := (mul_eq_zero.mp hz).resolve_left hpm
          omega
        · exfalso
          have := hall_pos (2 * q + 1)
          omega
        · exfalso
          have := hall_neg (2 * q)
          omega
        · have hu_adj : ∀ m : ℕ, 0 < u m * u (m + 1) := by
            intro m
            have hv_alt := halt m
            dsimp [v] at hv_alt
            have hid : ((-1 : ℤ) ^ m * u m) * ((-1 : ℤ) ^ (m + 1) * u (m + 1)) =
                -(u m * u (m + 1)) := by
              rw [pow_succ]
              have hpm2 : ((-1 : ℤ) ^ m) ^ 2 = 1 := by
                rw [← pow_mul, mul_comm m 2, pow_mul]; norm_num
              calc ((-1 : ℤ) ^ m * u m) * (((-1 : ℤ) ^ m * -1) * u (m + 1))
                  = -(((-1 : ℤ) ^ m) ^ 2 * (u m * u (m + 1))) := by ring
                _ = -(u m * u (m + 1)) := by rw [hpm2, one_mul]
            rw [hid] at hv_alt
            omega
          intro m _
          exact (all_pos_of_adj_prod_pos hu_adj hq0 m).le
      · -- a1 = 0: 1 ≤ 4 * a0 implies 0 < a0, u(2j) = a0^j * u 0, u(2j + 1) = a0^j * u 1
        have ha0_pos : 0 < a0 := by omega
        have heo := orderTwo_a1_zero_even_odd hrec
        have hu0_nn : 0 ≤ u 0 := by
          have h := (heo q).1
          rw [h] at hq0
          exact nonneg_of_mul_nonneg_right hq0 (pow_pos ha0_pos q)
        have hu1_nn : 0 ≤ u 1 := by
          have h := (heo q).2
          rw [h] at hq1
          exact nonneg_of_mul_nonneg_right hq1 (pow_pos ha0_pos q)
        intro m _
        rcases Nat.even_or_odd' m with ⟨j, rfl | rfl⟩
        · rw [(heo j).1]
          exact mul_nonneg (pow_nonneg ha0_pos.le j) hu0_nn
        · rw [(heo j).2]
          exact mul_nonneg (pow_nonneg ha0_pos.le j) hu1_nn
      · -- a1 ≥ 1
        have htri := orderTwo_pos_disc_trichotomy hrec hdisc1 (by omega) ha0
          ha0_b ha1_b hu0_b hu1_b
        rcases htri with hpos | hneg | (hzero | hall_pos | hall_neg | halt)
        · intro m hm
          exact (hpos m hm).le
        · exfalso
          have := hneg (2 * q) (by omega)
          omega
        · intro m _
          rw [hzero m]
        · intro m _
          exact (hall_pos m).le
        · exfalso
          have := hall_neg (2 * q)
          omega
        · exfalso
          have h1 := halt (2 * q)
          have h2 : 0 ≤ u (2 * q) * u (2 * q + 1) := mul_nonneg hq0 hq1
          omega

private lemma orderOne_formula {a0 : ℤ} {u : ℕ → ℤ}
    (hrec : ∀ m : ℕ, u (m + 1) = a0 * u m) :
    ∀ m : ℕ, u m = a0 ^ m * u 0
  | 0 => by simp
  | m + 1 => by
    rw [hrec m, orderOne_formula hrec m]
    ring

/-- **Unconditional Polynomial-Horizon Positivity Stabilization for All Linear Recurrences of
Order `k ≤ 2`** (without requiring separability or `a_0 ≠ 0`). -/
theorem positivityThreshold_linear_order_le_two
    {k H : ℕ} (hk : k ≤ 2) (a : Fin k → ℤ) (u : ℕ → ℤ)
    (hrec : IsLinearRecurrence a u)
    (ha : ∀ i : Fin k, |a i| ≤ (H : ℤ))
    (hu : ∀ i : ℕ, i < k → |u i| ≤ (H : ℤ))
    (hev : ∀ᶠ m in Filter.atTop, 0 ≤ u m) :
    ∀ m : ℕ, binaryPolyHorizon H ≤ m → 0 ≤ u m := by
  obtain ⟨N0, hN0⟩ := Filter.eventually_atTop.mp hev
  rcases k with _ | k1
  · intro m _
    have h := hrec m
    simp at h
    omega
  · rcases k1 with _ | k2
    · -- k = 1
      have h1 : ∀ m : ℕ, u (m + 1) = a 0 * u m := by
        intro m
        have h := hrec m
        rw [Fin.sum_univ_one] at h
        simpa using h
      have hform := orderOne_formula h1
      let q : ℕ := N0 + 1
      have hq0 : 0 ≤ a 0 ^ (2 * q) * u 0 := by rw [← hform (2 * q)]; exact hN0 (2 * q) (by omega)
      have hq1 : 0 ≤ a 0 ^ (2 * q + 1) * u 0 := by
        rw [← hform (2 * q + 1)]; exact hN0 (2 * q + 1) (by omega)
      intro m hm
      rw [hform m]
      rcases lt_trichotomy (a 0) 0 with hneg | heq0 | hpos
      · have hev_p : 0 < a 0 ^ (2 * q) := by
          have : a 0 ^ (2 * q) = (a 0 ^ q) ^ 2 := by ring
          rw [this]; exact sq_pos_of_ne_zero (pow_ne_zero q (by omega))
        have hodd_n : a 0 ^ (2 * q + 1) < 0 := by
          rw [pow_succ]; exact mul_neg_of_pos_of_neg hev_p hneg
        have hu0_nn : 0 ≤ u 0 := nonneg_of_mul_nonneg_right hq0 hev_p
        have hu0_np : u 0 ≤ 0 := by
          by_contra hp
          have : a 0 ^ (2 * q + 1) * u 0 < 0 := mul_neg_of_neg_of_pos hodd_n (not_le.mp hp)
          omega
        have hu0_0 : u 0 = 0 := by omega
        rw [hu0_0, mul_zero]
      · rw [heq0]
        have hm1 : m = (m - 1) + 1 := by dsimp [binaryPolyHorizon] at hm; omega
        rw [hm1, pow_succ, mul_zero, zero_mul]
      · have hu0_nn : 0 ≤ u 0 := nonneg_of_mul_nonneg_right hq0 (pow_pos hpos (2 * q))
        exact mul_nonneg (pow_nonneg hpos.le m) hu0_nn
    · -- k = 2
      have hk2_zero : k2 = 0 := by omega
      subst hk2_zero
      have hrec2 := orderTwoRec_of_isLinearRecurrence hrec
      let q : ℕ := N0 + 4 * (H + 1) ^ 6 + 1
      have htail := orderTwo_nonneg_tail_of_witnesses hrec2
        (ha 0) (ha 1) (hu 0 (by decide)) (hu 1 (by decide))
        ⟨N0, fun j _ => hN0 (N0 + j) (by omega)⟩
        ⟨q, by dsimp [q]; omega, hN0 (2 * q) (by dsimp [q]; omega),
          hN0 (2 * q + 1) (by dsimp [q]; omega)⟩
      intro m hm
      exact htail m (by dsimp [binaryPolyHorizon] at hm; omega)

/-- **Unconditional Polynomial-Horizon Finite-Prefix Positivity Test for All Linear Recurrences of
Order `k ≤ 2`** (without requiring separability or `a_0 ≠ 0`). -/
theorem positivityFinite_linear_order_le_two
    {k H : ℕ} (hk : k ≤ 2) (a : Fin k → ℤ) (u : ℕ → ℤ)
    (hrec : IsLinearRecurrence a u)
    (ha : ∀ i : Fin k, |a i| ≤ (H : ℤ))
    (hu : ∀ i : ℕ, i < k → |u i| ≤ (H : ℤ))
    (hpref : ∀ m ≤ binaryPolyHorizon H, 0 ≤ u m) :
    ∀ m : ℕ, 0 ≤ u m := by
  rcases k with _ | k1
  · intro m
    have h := hrec m
    simp at h
    omega
  · rcases k1 with _ | k2
    · -- k = 1
      have h1 : ∀ m : ℕ, u (m + 1) = a 0 * u m := by
        intro m
        have h := hrec m
        rw [Fin.sum_univ_one] at h
        simpa using h
      have hform := orderOne_formula h1
      have h0 : 0 ≤ u 0 := hpref 0 (Nat.zero_le _)
      have h_u1 : 0 ≤ a 0 * u 0 := by
        have := hpref 1 (by dsimp [binaryPolyHorizon]; omega)
        rw [hform 1, pow_one] at this
        exact this
      intro m
      rcases m with _ | m
      · exact h0
      · rw [hform (m + 1)]
        rcases lt_trichotomy (a 0) 0 with hneg | heq0 | hpos
        · have hu0_np : u 0 ≤ 0 := by
            by_contra hp
            have : a 0 * u 0 < 0 := mul_neg_of_neg_of_pos hneg (not_le.mp hp)
            omega
          have hu0_0 : u 0 = 0 := by omega
          rw [hu0_0, mul_zero]
        · rw [heq0, pow_succ, mul_zero, zero_mul]
        · exact mul_nonneg (pow_nonneg hpos.le (m + 1)) h0
    · -- k = 2
      have hk2_zero : k2 = 0 := by omega
      subst hk2_zero
      have hrec2 := orderTwoRec_of_isLinearRecurrence hrec
      have h4H2 : 4 * H ^ 2 + 3 ≤ binaryPolyHorizon H := by
        dsimp [binaryPolyHorizon]
        have h1 : H ^ 2 ≤ (H + 1) ^ 2 := Nat.pow_le_pow_left (Nat.le_succ H) 2
        have h2 : (H + 1) ^ 2 ≤ (H + 1) ^ 6 :=
          Nat.pow_le_pow_right (Nat.succ_pos H) (by decide)
        omega
      let q : ℕ := 4 * (H + 1) ^ 6 + 1
      have htail := orderTwo_nonneg_tail_of_witnesses hrec2
        (ha 0) (ha 1) (hu 0 (by decide)) (hu 1 (by decide))
        ⟨0, fun j hj => by simpa using hpref j (hj.trans h4H2)⟩
        ⟨q, by dsimp [q]; omega,
          hpref (2 * q) (by dsimp [q, binaryPolyHorizon]; omega),
          hpref (2 * q + 1) (by dsimp [q, binaryPolyHorizon]; omega)⟩
      intro m
      by_cases hm : m ≤ binaryPolyHorizon H
      · exact hpref m hm
      · exact htail m (by dsimp [binaryPolyHorizon] at hm; omega)

/-- **Unconditional Settlement of `PositivityThresholdWith signsExplicit` at Order `k ≤ 2`**. -/
theorem positivityThreshold_signsExplicit_order_le_two
    {k H : ℕ} (hk : k ≤ 2) (a : Fin k → ℤ) (u : ℕ → ℤ)
    (hsimple : IsSimpleRecurrence k H a u)
    (hev : ∀ᶠ m in Filter.atTop, 0 ≤ u m) :
    ∀ m : ℕ, signsExplicit k H ≤ m → 0 ≤ u m := by
  intro m hm
  exact positivityThreshold_linear_order_le_two hk a u
    hsimple.1 hsimple.2.2.2.1 hsimple.2.2.2.2 hev m
    ((binaryPolyHorizon_le_signsExplicit k H).trans hm)

/-- **Unconditional Settlement of `PositivityFiniteWith signsExplicit` at Order `k ≤ 2`**. -/
theorem positivityFinite_signsExplicit_order_le_two
    {k H : ℕ} (hk : k ≤ 2) (a : Fin k → ℤ) (u : ℕ → ℤ)
    (hsimple : IsSimpleRecurrence k H a u)
    (hpref : ∀ m ≤ signsExplicit k H, 0 ≤ u m) :
    ∀ m : ℕ, 0 ≤ u m :=
  positivityFinite_linear_order_le_two hk a u
    hsimple.1 hsimple.2.2.2.1 hsimple.2.2.2.2
    (fun m hm => hpref m (hm.trans (binaryPolyHorizon_le_signsExplicit k H)))

/-- **Exact Degree-3 Frontier Collapse of `positivity_explicit` (`SkolemProblem.lean`)**:
Alpöge's open `positivity_explicit` conjecture reduces equivalently to simple recurrences of order
`3 ≤ k`. -/
theorem positivity_explicit_iff_order_ge_three :
    positivity_explicit ↔
      (∀ (k H : ℕ) (a : Fin k → ℤ) (u : ℕ → ℤ), 3 ≤ k → IsSimpleRecurrence k H a u →
        (∀ᶠ m in Filter.atTop, 0 ≤ u m) → ∀ m, signsExplicit k H ≤ m → 0 ≤ u m) ∧
      (∀ (k H : ℕ) (a : Fin k → ℤ) (u : ℕ → ℤ), 3 ≤ k → IsSimpleRecurrence k H a u →
        (∀ m ≤ signsExplicit k H, 0 ≤ u m) → ∀ m, 0 ≤ u m) := by
  constructor
  · intro ⟨hth, hfin⟩
    exact ⟨fun k H a u _ => hth k H a u, fun k H a u _ => hfin k H a u⟩
  · intro ⟨hth3, hfin3⟩
    constructor
    · intro k H a u hs hev m hm
      by_cases hk : k ≤ 2
      · exact positivityThreshold_signsExplicit_order_le_two hk a u hs hev m hm
      · exact hth3 k H a u (by omega) hs hev m hm
    · intro k H a u hs hpref m
      by_cases hk : k ≤ 2
      · exact positivityFinite_signsExplicit_order_le_two hk a u hs hpref m
      · exact hfin3 k H a u (by omega) hs hpref m

/-! ## Section 3: Polynomial-Horizon Decision Equivalence for Order-`≤ 2` `listRecurrence` -/

/-- Explicit height upper bound for a list-encoded recurrence `(a, init)`. -/
def listRecHeight (a init : List ℤ) : ℕ :=
  (a.map Int.natAbs).sum + (init.map Int.natAbs).sum

private lemma listRecurrence_nil_all_zero :
    ∀ m : ℕ, listRecurrence [] [] m = 0
  | 0 => rfl
  | m + 1 => by
    have hstep : ∀ n : ℕ, (recurrenceStep [])^[n + 1] ([] : List ℤ) = [0] := by
      intro n
      induction n with
      | zero => rfl
      | succ n ih =>
        rw [Function.iterate_succ_apply', ih]
        rfl
    unfold listRecurrence
    rw [hstep m]
    rfl

private lemma listRecurrence_singleton_iterate (a0 u0 : ℤ) :
    ∀ m : ℕ, (recurrenceStep [a0])^[m] [u0] = [a0 ^ m * u0]
  | 0 => by simp
  | m + 1 => by
    rw [Function.iterate_succ_apply', listRecurrence_singleton_iterate a0 u0 m]
    simp [recurrenceStep, pow_succ]
    ring

private lemma listRecurrence_pair_state (a0 a1 u0 u1 : ℤ) :
    ∀ m : ℕ, (recurrenceStep [a0, a1])^[m] [u0, u1] =
      [listRecurrence [a0, a1] [u0, u1] m, listRecurrence [a0, a1] [u0, u1] (m + 1)]
  | 0 => rfl
  | m + 1 => by
    have ih := listRecurrence_pair_state a0 a1 u0 u1 m
    have hnext : listRecurrence [a0, a1] [u0, u1] (m + 2) =
        a0 * listRecurrence [a0, a1] [u0, u1] m +
          a1 * listRecurrence [a0, a1] [u0, u1] (m + 1) := by
      show ((recurrenceStep [a0, a1])^[(m + 1) + 1] [u0, u1]).headD 0 = _
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
      simp [recurrenceStep]
    rw [Function.iterate_succ_apply', ih]
    simp [recurrenceStep, hnext]

/-- **Polynomial-Horizon Decision Characterization of `listRecurrence` Positivity at Order `≤ 2`**:
For every `a init : List ℤ` with `init.length = a.length` and `a.length ≤ 2`,
`∀ m : ℕ, 0 ≤ listRecurrence a init m` is equivalent to the bounded finite check
`∀ m ≤ binaryPolyHorizon (listRecHeight a init), 0 ≤ listRecurrence a init m`. -/
theorem listRecurrence_nonneg_iff_bounded_order_le_two
    (a init : List ℤ) (hlen : init.length = a.length) (hle2 : a.length ≤ 2) :
    (∀ m : ℕ, 0 ≤ listRecurrence a init m) ↔
      (∀ m ≤ binaryPolyHorizon (listRecHeight a init), 0 ≤ listRecurrence a init m) := by
  constructor
  · exact fun h m _ => h m
  · intro hpref
    rcases a with _ | ⟨a0, a_tl⟩
    · rcases init with _ | _
      · intro m; rw [listRecurrence_nil_all_zero m]
      · simp at hlen
    · rcases a_tl with _ | ⟨a1, a_tl2⟩
      · rcases init with _ | ⟨u0, init_tl⟩
        · simp at hlen
        · rcases init_tl with _ | _
          · let u : ℕ → ℤ := listRecurrence [a0] [u0]
            have hu_eq : ∀ m : ℕ, u m = a0 ^ m * u0 := by
              intro m
              dsimp [u, listRecurrence]
              rw [listRecurrence_singleton_iterate a0 u0 m]
              rfl
            have hrec1 : IsLinearRecurrence ![a0] u := by
              intro m
              rw [Fin.sum_univ_one]
              simp only [Matrix.cons_val_zero, Fin.val_zero, add_zero, hu_eq]
              ring
            have hH_a : ∀ i : Fin 1, |(![a0] : Fin 1 → ℤ) i| ≤ (listRecHeight [a0] [u0] : ℤ) := by
              intro i
              have hi : i = 0 := Subsingleton.elim i 0
              subst hi
              dsimp [listRecHeight]
              simp only [List.map, List.sum_cons, List.sum_nil, add_zero]
              push_cast
              linarith [abs_nonneg u0]
            have hH_u : ∀ i : ℕ, i < 1 → |u i| ≤ (listRecHeight [a0] [u0] : ℤ) := by
              intro i hi
              have hi0 : i = 0 := by omega
              subst hi0
              have hu0 : u 0 = u0 := rfl
              rw [hu0]
              dsimp [listRecHeight]
              simp only [List.map, List.sum_cons, List.sum_nil, add_zero]
              push_cast
              linarith [abs_nonneg a0]
            exact positivityFinite_linear_order_le_two (by decide) ![a0] u hrec1 hH_a hH_u hpref
          · simp at hlen
      · rcases a_tl2 with _ | _
        · rcases init with _ | ⟨u0, init_tl⟩
          · simp at hlen
          · rcases init_tl with _ | ⟨u1, init_tl2⟩
            · simp at hlen
            · rcases init_tl2 with _ | _
              · let u : ℕ → ℤ := listRecurrence [a0, a1] [u0, u1]
                have hrec2 : IsLinearRecurrence ![a0, a1] u := by
                  intro m
                  rw [Fin.sum_univ_two]
                  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Fin.val_zero,
                    Fin.val_one, add_zero]
                  have hst := listRecurrence_pair_state a0 a1 u0 u1 m
                  show ((recurrenceStep [a0, a1])^[(m + 1) + 1] [u0, u1]).headD 0 = _
                  rw [Function.iterate_succ_apply', Function.iterate_succ_apply', hst]
                  simp [recurrenceStep, u, listRecurrence]
                let H : ℕ := listRecHeight [a0, a1] [u0, u1]
                have hH_eq : (H : ℤ) = |a0| + |a1| + |u0| + |u1| := by
                  dsimp [H, listRecHeight]
                  simp only [List.map, List.sum_cons, List.sum_nil, add_zero]
                  push_cast
                  ring
                have hH_a : ∀ i : Fin 2, |(![a0, a1] : Fin 2 → ℤ) i| ≤ (H : ℤ) := by
                  intro i
                  rw [hH_eq]
                  fin_cases i
                  · simp; linarith [abs_nonneg a1, abs_nonneg u0, abs_nonneg u1]
                  · simp; linarith [abs_nonneg a0, abs_nonneg u0, abs_nonneg u1]
                have hH_u : ∀ i : ℕ, i < 2 → |u i| ≤ (H : ℤ) := by
                  intro i hi
                  rw [hH_eq]
                  rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
                  · have : u 0 = u0 := rfl
                    rw [this]; linarith [abs_nonneg a0, abs_nonneg a1, abs_nonneg u1]
                  · have : u 1 = u1 := rfl
                    rw [this]; linarith [abs_nonneg a0, abs_nonneg a1, abs_nonneg u0]
                exact positivityFinite_linear_order_le_two (by decide) ![a0, a1] u hrec2 hH_a hH_u hpref
              · simp at hlen
        · simp at hle2

/-! ## Section 4: Unconditional Low-Order & Real/Cyclotomic Binary Skolem Zero Bounds -/

private lemma recSeq_one_formula (c u0 : Fin 1 → ℤ) :
    ∀ k : ℕ, recSeq 1 c u0 k = (c 0) ^ k * u0 0 := by
  have hiter : ∀ k : ℕ, (recStep 1 c)^[k] u0 0 = (c 0) ^ k * u0 0 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      simp only [recStep, Fin.val_zero, Nat.not_lt.mpr (le_refl 1), dite_false,
        Fin.sum_univ_one]
      have hrev : Fin.rev (0 : Fin 1) = 0 := rfl
      rw [hrev, ih]
      ring
  intro k
  simpa [recSeq] using hiter k

/-- **Unconditional Order-`N ≤ 1` Resolution of `SkolemBound` and `SkolemZerosPeriodic`**:
Alpöge's explicit `skolemBound_explicit` and `skolemZerosPeriodic_explicit` hold unconditionally
for all orders `N ≤ 1` and all coefficient/initial heights `M : ℕ`. -/
theorem skolemBound_and_periodic_order_le_one
    {N : ℕ} (hN : N ≤ 1) (M : ℕ) (c u0 : Fin N → ℤ) :
    ((∃ k : ℕ, recSeq N c u0 k = 0) → ∃ k ≤ skolemExplicit N M, recSeq N c u0 k = 0) ∧
    (0 < skolemPeriod N ∧
      ZerosPeriodicFrom (recSeq N c u0) (skolemPeriod N) (skolemExplicit N M)) := by
  rcases N with _ | N1
  · refine ⟨fun _ => ⟨0, Nat.zero_le _, by simp [recSeq]⟩,
      skolemPeriod_pos 0, fun _ _ _ _ _ => by simp [recSeq]⟩
  · have hN1 : N1 = 0 := by omega
    subst hN1
    have hform := recSeq_one_formula c u0
    have hB1 : 1 ≤ skolemExplicit 1 M := one_le_skolemExplicit 1 M
    refine ⟨?_, skolemPeriod_pos 1, ?_⟩
    · rintro ⟨k, hk⟩
      rw [hform k] at hk
      rcases mul_eq_zero.mp hk with hc0 | hu0
      · have hc00 : c 0 = 0 := eq_zero_of_pow_eq_zero hc0
        exact ⟨1, hB1, by rw [hform 1, hc00, pow_one, zero_mul]⟩
      · exact ⟨0, Nat.zero_le _, by rw [hform 0, hu0, mul_zero]⟩
    · intro k k' hk hk' _
      have hk1 : 1 ≤ k := by omega
      have hk1' : 1 ≤ k' := by omega
      rw [hform k, hform k']
      by_cases hu0 : u0 0 = 0
      · simp [hu0]
      · by_cases hc0 : c 0 = 0
        · have hpk : (c 0) ^ k = 0 := by
            rw [hc0]; exact zero_pow (by omega)
          have hpk' : (c 0) ^ k' = 0 := by
            rw [hc0]; exact zero_pow (by omega)
          simp [hpk, hpk']
        · have hne_k : (c 0) ^ k * u0 0 ≠ 0 := mul_ne_zero (pow_ne_zero k hc0) hu0
          have hne_k' : (c 0) ^ k' * u0 0 ≠ 0 := mul_ne_zero (pow_ne_zero k' hc0) hu0
          simp [hne_k, hne_k']

private lemma zerosPeriodic_of_step_iff {u : ℕ → ℤ} {p L B : ℕ}
    (hdvd : p ∣ L) (hstep : ∀ k : ℕ, u (k + p) = 0 ↔ u k = 0) :
    ZerosPeriodicFrom u L B := by
  have hmod_iff : ∀ k : ℕ, u k = 0 ↔ u (k % p) = 0 := by
    intro k
    have hiter : ∀ q r : ℕ, u (r + p * q) = 0 ↔ u r = 0 := by
      intro q
      induction q with
      | zero => intro r; simp
      | succ q ih =>
        intro r
        have : r + p * (q + 1) = (r + p * q) + p := by ring
        rw [this, hstep, ih r]
    have hdiv : k = k % p + p * (k / p) := (Nat.mod_add_div k p).symm
    conv_lhs => rw [hdiv]
    exact hiter (k / p) (k % p)
  intro k k' _ _ hmodL
  obtain ⟨m, rfl⟩ := hdvd
  have hmodp : k % p = k' % p := by
    have h1 : (k % (p * m)) % p = k % p := Nat.mod_mul_right_mod k p m
    have h2 : (k' % (p * m)) % p = k' % p := Nat.mod_mul_right_mod k' p m
    rw [← h1, hmodL, h2]
  rw [hmod_iff k, hmod_iff k', hmodp]

private lemma exists_zero_lt_of_step_iff {u : ℕ → ℤ} {p : ℕ}
    (hp : 0 < p) (hstep : ∀ k : ℕ, u (k + p) = 0 ↔ u k = 0)
    (hex : ∃ k : ℕ, u k = 0) :
    ∃ r < p, u r = 0 := by
  obtain ⟨k, hk⟩ := hex
  have hiter : ∀ q r : ℕ, u (r + p * q) = 0 ↔ u r = 0 := by
    intro q
    induction q with
    | zero => intro r; simp
    | succ q ih =>
      intro r
      have : r + p * (q + 1) = (r + p * q) + p := by ring
      rw [this, hstep, ih r]
  have hdiv : k = k % p + p * (k / p) := (Nat.mod_add_div k p).symm
  rw [hdiv, hiter (k / p) (k % p)] at hk
  exact ⟨k % p, Nat.mod_lt k hp, hk⟩

/-- **Unconditional Real-Discriminant and Cyclotomic Order-2 Skolem Zero Bound & Periodicity**:
For every order-2 integer linear recurrence `recSeq 2 c u0` with `|c i| ≤ M` and `|u0 i| ≤ M`
whose discriminant `(c 0)^2 + 4 * (c 1)` is non-negative (`≥ 0`, covering all real-root and
repeated-root binary recurrences) OR lies in one of the four imaginary quadratic cyclotomic families
`(c 0)^2 ∈ {0, -(c 1), -2 * (c 1), -3 * (c 1)}`:
1. If `∃ k, recSeq 2 c u0 k = 0`, then `∃ k ≤ binaryPolyHorizon M, recSeq 2 c u0 k = 0`
   (and hence `∃ k ≤ skolemExplicit 2 M, recSeq 2 c u0 k = 0`);
2. `ZerosPeriodicFrom (recSeq 2 c u0) 12 (binaryPolyHorizon M)` AND
   `ZerosPeriodicFrom (recSeq 2 c u0) (skolemPeriod 2) (skolemExplicit 2 M)` both hold. -/
theorem skolemBound_and_periodic_order_two_real_or_cyclotomic
    (M : ℕ) (c u0 : Fin 2 → ℤ)
    (hc : ∀ i : Fin 2, |c i| ≤ (M : ℤ))
    (hu0 : ∀ i : Fin 2, |u0 i| ≤ (M : ℤ))
    (hspec : 0 ≤ (c 0) ^ 2 + 4 * (c 1) ∨
      c 0 = 0 ∨ (c 0) ^ 2 + c 1 = 0 ∨ (c 0) ^ 2 + 2 * (c 1) = 0 ∨ (c 0) ^ 2 + 3 * (c 1) = 0) :
    ((∃ k : ℕ, recSeq 2 c u0 k = 0) →
      ∃ k ≤ binaryPolyHorizon M, recSeq 2 c u0 k = 0) ∧
    ((∃ k : ℕ, recSeq 2 c u0 k = 0) →
      ∃ k ≤ skolemExplicit 2 M, recSeq 2 c u0 k = 0) ∧
    ZerosPeriodicFrom (recSeq 2 c u0) 12 (binaryPolyHorizon M) ∧
    (0 < skolemPeriod 2 ∧
      ZerosPeriodicFrom (recSeq 2 c u0) (skolemPeriod 2) (skolemExplicit 2 M)) := by
  let u : ℕ → ℤ := recSeq 2 c u0
  let a0 : ℤ := c 1
  let a1 : ℤ := c 0
  have hrec : OrderTwoRec a0 a1 u := orderTwoRec_recSeq_two c u0
  have ha0_b : |a0| ≤ (M : ℤ) := hc 1
  have ha1_b : |a1| ≤ (M : ℤ) := hc 0
  have hu0_0_b : |u 0| ≤ (M : ℤ) := hu0 0
  have hu0_1_b : |u 1| ≤ (M : ℤ) := hu0 1
  have hB_le : binaryPolyHorizon M ≤ skolemExplicit 2 M :=
    (Nat.le_add_right _ 12).trans (binaryPolyHorizon_add_twelve_le_skolemExplicit_two M)
  have hcore :
      ((∃ k : ℕ, u k = 0) → ∃ k ≤ binaryPolyHorizon M, u k = 0) ∧
      (∀ L B : ℕ, 12 ∣ L → binaryPolyHorizon M ≤ B → ZerosPeriodicFrom u L B) := by
    by_cases ha0_0 : a0 = 0
    · -- Degenerate a0 = 0: u(d + 1) = a1^d * u 1
      have hform : ∀ d : ℕ, u (d + 1) = a1 ^ d * u 1 := by
        have hr0 : OrderTwoRec 0 a1 u := by rwa [← ha0_0]
        exact orderTwo_a0_zero_formula hr0
      refine ⟨?_, ?_⟩
      · rintro ⟨k, hk⟩
        rcases k with _ | d
        · exact ⟨0, Nat.zero_le _, hk⟩
        · rw [hform d] at hk
          rcases mul_eq_zero.mp hk with ha1d | hu1_0
          · have ha1_0 : a1 = 0 := eq_zero_of_pow_eq_zero ha1d
            exact ⟨2, by dsimp [binaryPolyHorizon]; omega,
              by rw [hform 1, ha1_0, pow_one, zero_mul]⟩
          · exact ⟨1, by dsimp [binaryPolyHorizon]; omega,
              by rw [hform 0, hu1_0, mul_zero]⟩
      · intro L B _ hB k k' hk hk' _
        have hk2 : 2 ≤ k := by dsimp [binaryPolyHorizon] at hB; omega
        have hk2' : 2 ≤ k' := by dsimp [binaryPolyHorizon] at hB; omega
        have hkeq : k = (k - 1) + 1 := by omega
        have hk'eq : k' = (k' - 1) + 1 := by omega
        rw [hkeq, hk'eq, hform (k - 1), hform (k' - 1)]
        by_cases hu1_0 : u 1 = 0
        · simp [hu1_0]
        · by_cases ha1_0 : a1 = 0
          · have h1 : a1 ^ (k - 1) = 0 := by rw [ha1_0]; exact zero_pow (by omega)
            have h2 : a1 ^ (k' - 1) = 0 := by rw [ha1_0]; exact zero_pow (by omega)
            simp [h1, h2]
          · have hne1 : a1 ^ (k - 1) * u 1 ≠ 0 := mul_ne_zero (pow_ne_zero _ ha1_0) hu1_0
            have hne2 : a1 ^ (k' - 1) * u 1 ≠ 0 := mul_ne_zero (pow_ne_zero _ ha1_0) hu1_0
            simp [hne1, hne2]
    · -- a0 ≠ 0: split into the four cyclotomic periods (2, 3, 4, 6) vs Δ ≥ 0 with a1 ≠ 0
      by_cases ha1_0 : a1 = 0
      · have hstep2 : ∀ k : ℕ, u (k + 2) = 0 ↔ u k = 0 := by
          intro k
          have h := hrec k
          rw [ha1_0, zero_mul, zero_add] at h
          rw [h]
          exact ⟨fun h0 => (mul_eq_zero.mp h0).resolve_left ha0_0, fun h0 => by rw [h0, mul_zero]⟩
        refine ⟨fun hex => ?_, fun L B hdvd _ =>
          zerosPeriodic_of_step_iff (dvd_trans (by decide : 2 ∣ 12) hdvd) hstep2⟩
        obtain ⟨r, hr, hur⟩ := exists_zero_lt_of_step_iff (by decide) hstep2 hex
        exact ⟨r, by dsimp [binaryPolyHorizon]; omega, hur⟩
      · rcases hspec with hdisc_nn | hcyc
        · -- Non-negative discriminant Δ = a1^2 + 4 * a0 ≥ 0 with a0 ≠ 0, a1 ≠ 0
          change 0 ≤ a1 ^ 2 + 4 * a0 at hdisc_nn
          rcases eq_or_lt_of_le hdisc_nn with hdisc_eq0 | hdisc_pos
          · -- Δ = 0
            obtain ⟨r, hr_ne, ha1_eq, _, hform⟩ :=
              orderTwo_zero_disc_formula hrec hdisc_eq0.symm ha0_0
            have hr_b : |r| ≤ (M : ℤ) := by
              have : 2 * |r| ≤ (M : ℤ) := by
                have h2 : |(2 : ℤ) * r| = 2 * |r| := by rw [abs_mul]; norm_num
                rw [← h2, ← ha1_eq]; exact ha1_b
              have : 0 ≤ |r| := abs_nonneg r
              omega
            have hru0_b : |r * u 0| ≤ (M : ℤ) ^ 2 := by
              rw [abs_mul]
              calc |r| * |u 0| ≤ (M : ℤ) * (M : ℤ) :=
                    mul_le_mul hr_b hu0_0_b (abs_nonneg _) (Nat.cast_nonneg M)
                _ = (M : ℤ) ^ 2 := (sq _).symm
            let d : ℤ := u 1 - r * u 0
            by_cases hd0 : d = 0
            · have hall_iff : ∀ k : ℕ, u k = 0 ↔ u 0 = 0 := by
                intro k
                have hf := hform k
                change r * u k = r ^ k * (r * u 0 + (k : ℤ) * d) at hf
                rw [hd0, mul_zero, add_zero] at hf
                constructor
                · intro huk
                  rw [huk, mul_zero] at hf
                  rcases mul_eq_zero.mp hf.symm with h1 | h2
                  · exact False.elim (pow_ne_zero k hr_ne h1)
                  · exact (mul_eq_zero.mp h2).resolve_left hr_ne
                · intro hu0_z
                  rw [hu0_z, mul_zero, mul_zero] at hf
                  exact (mul_eq_zero.mp hf).resolve_left hr_ne
              refine ⟨fun ⟨k, hk⟩ => ⟨0, Nat.zero_le _, (hall_iff k).mp hk⟩,
                fun L B _ _ k k' _ _ _ => by rw [hall_iff k, hall_iff k']⟩
            · have hno_zero_tail : ∀ k : ℕ, M ^ 2 + 1 ≤ k → u k ≠ 0 := by
                intro k hk huk
                have hf := hform k
                change r * u k = r ^ k * (r * u 0 + (k : ℤ) * d) at hf
                rw [huk, mul_zero] at hf
                have hlin0 : r * u 0 + (k : ℤ) * d = 0 :=
                  (mul_eq_zero.mp hf.symm).resolve_left (pow_ne_zero k hr_ne)
                have hkd_abs : |(k : ℤ) * d| = |r * u 0| := by
                  have : (k : ℤ) * d = -(r * u 0) := by omega
                  rw [this, abs_neg]
                have hd1 : (1 : ℤ) ≤ |d| := by
                  rcases le_or_gt 0 d with h | h
                  · rw [abs_of_nonneg h]; omega
                  · rw [abs_of_neg h]; omega
                have hk_z : (M : ℤ) ^ 2 + 1 ≤ (k : ℤ) := by exact_mod_cast hk
                have hkd_lb : (M : ℤ) ^ 2 + 1 ≤ |(k : ℤ) * d| := by
                  rw [abs_mul, abs_of_nonneg (Int.natCast_nonneg k)]
                  calc (M : ℤ) ^ 2 + 1 ≤ (k : ℤ) * 1 := by linarith
                    _ ≤ (k : ℤ) * |d| := mul_le_mul_of_nonneg_left hd1 (Int.natCast_nonneg k)
                linarith
              have hM2_le : M ^ 2 + 1 ≤ binaryPolyHorizon M := by
                dsimp [binaryPolyHorizon]
                have h1 : M ^ 2 ≤ (M + 1) ^ 2 := Nat.pow_le_pow_left (Nat.le_succ M) 2
                have h2 : (M + 1) ^ 2 ≤ (M + 1) ^ 6 :=
                  Nat.pow_le_pow_right (Nat.succ_pos M) (by decide)
                omega
              refine ⟨fun ⟨k, hk⟩ => ?_, fun L B _ hB k k' hk hk' _ => ?_⟩
              · by_cases hle : k ≤ binaryPolyHorizon M
                · exact ⟨k, hle, hk⟩
                · exact False.elim (hno_zero_tail k (by omega) hk)
              · have h1 : u k ≠ 0 := hno_zero_tail k (by omega)
                have h2 : u k' ≠ 0 := hno_zero_tail k' (by omega)
                simp [h1, h2]
          · -- Δ ≥ 1: use sign-flip v k := (if a1 ≥ 1 then 1 else (-1)^k) * u k
            let v : ℕ → ℤ := fun k => if 1 ≤ a1 then u k else (-1 : ℤ) ^ k * u k
            let a1_pos : ℤ := if 1 ≤ a1 then a1 else -a1
            have ha1_pos_ge1 : 1 ≤ a1_pos := by
              dsimp [a1_pos]
              split_ifs with h
              · exact h
              · omega
            have ha1_pos_b : |a1_pos| ≤ (M : ℤ) := by
              dsimp [a1_pos]
              split_ifs
              · exact ha1_b
              · rwa [abs_neg]
            have hv_rec : OrderTwoRec a0 a1_pos v := by
              intro m
              dsimp [v, a1_pos]
              split_ifs
              · exact hrec m
              · rw [hrec m, pow_add, pow_succ]
                ring
            have hdisc_v : 1 ≤ a1_pos ^ 2 + 4 * a0 := by
              dsimp [a1_pos]
              split_ifs
              · omega
              · rw [neg_sq]; omega
            have hv0_b : |v 0| ≤ (M : ℤ) := by dsimp [v]; split_ifs <;> simpa using hu0_0_b
            have hv1_b : |v 1| ≤ (M : ℤ) := by dsimp [v]; split_ifs <;> simpa using hu0_1_b
            have hv_zero_iff : ∀ k : ℕ, v k = 0 ↔ u k = 0 := by
              intro k
              dsimp [v]
              split_ifs
              · exact Iff.rfl
              · exact ⟨fun h => (mul_eq_zero.mp h).resolve_left (pow_ne_zero k (by decide)),
                  fun h => by rw [h, mul_zero]⟩
            have htri := orderTwo_pos_disc_trichotomy hv_rec hdisc_v ha1_pos_ge1 ha0_0
              ha0_b ha1_pos_b hv0_b hv1_b
            have hdich : (∀ k : ℕ, u k = 0) ∨ (∀ k : ℕ, 8 * (M + 1) ^ 6 + 1 ≤ k → u k ≠ 0) := by
              rcases htri with hpos | hneg | (hzero | hall_pos | hall_neg | halt)
              · right; intro k hk hz
                exact (hpos k hk).ne' ((hv_zero_iff k).mpr hz)
              · right; intro k hk hz
                exact (hneg k hk).ne ((hv_zero_iff k).mpr hz)
              · left; intro k; exact (hv_zero_iff k).mp (hzero k)
              · right; intro k _ hz
                exact (hall_pos k).ne' ((hv_zero_iff k).mpr hz)
              · right; intro k _ hz
                exact (hall_neg k).ne ((hv_zero_iff k).mpr hz)
              · right; intro k _ hz
                have hvz : v k = 0 := (hv_zero_iff k).mpr hz
                have hp := halt k
                rw [hvz, zero_mul] at hp
                exact lt_irrefl 0 hp
            rcases hdich with hall0 | htail_nz
            · exact ⟨fun _ => ⟨0, Nat.zero_le _, hall0 0⟩,
                fun L B _ _ k k' _ _ _ => by simp [hall0 k, hall0 k']⟩
            · refine ⟨fun ⟨k, hk⟩ => ?_, fun L B _ hB k k' hk hk' _ => ?_⟩
              · by_cases hle : k ≤ binaryPolyHorizon M
                · exact ⟨k, hle, hk⟩
                · exact False.elim (htail_nz k (by dsimp [binaryPolyHorizon] at hle; omega) hk)
              · have h1 : u k ≠ 0 := htail_nz k (by dsimp [binaryPolyHorizon] at hB; omega)
                have h2 : u k' ≠ 0 := htail_nz k' (by dsimp [binaryPolyHorizon] at hB; omega)
                simp [h1, h2]
        · -- Cyclotomic cases: a1 = 0 (handled), a1^2 + a0 = 0 (period 3),
          -- a1^2 + 2*a0 = 0 (period 4), a1^2 + 3*a0 = 0 (period 6)
          rcases hcyc with hc0_0 | hcyc3 | hcyc4 | hcyc6
          · exact False.elim (ha1_0 hc0_0)
          · -- a1^2 + a0 = 0: u(k + 3) = a1 * a0 * u k (period 3)
            have hstep3 : ∀ k : ℕ, u (k + 3) = 0 ↔ u k = 0 := by
              intro k
              have h1 := hrec (k + 1)
              have h0 := hrec k
              have idx : (k + 1) + 2 = k + 3 := by omega
              have idx1 : (k + 1) + 1 = k + 2 := by omega
              rw [idx, idx1, h0] at h1
              have hid : a1 * (a1 * u (k + 1) + a0 * u k) + a0 * u (k + 1) =
                  (a1 ^ 2 + a0) * u (k + 1) + (a1 * a0) * u k := by ring
              have hcyc3' : a1 ^ 2 + a0 = 0 := hcyc3
              rw [hid, hcyc3', zero_mul, zero_add] at h1
              rw [h1]
              have hnz : a1 * a0 ≠ 0 := mul_ne_zero ha1_0 ha0_0
              exact ⟨fun h => (mul_eq_zero.mp h).resolve_left hnz,
                fun h => by rw [h, mul_zero]⟩
            refine ⟨fun hex => ?_, fun L B hdvd _ =>
              zerosPeriodic_of_step_iff (dvd_trans (by decide : 3 ∣ 12) hdvd) hstep3⟩
            obtain ⟨r, hr, hur⟩ := exists_zero_lt_of_step_iff (by decide) hstep3 hex
            exact ⟨r, by dsimp [binaryPolyHorizon]; omega, hur⟩
          · -- a1^2 + 2 * a0 = 0: u(k + 4) = -a0^2 * u k (period 4)
            have hstep4 : ∀ k : ℕ, u (k + 4) = 0 ↔ u k = 0 := by
              intro k
              have h2 := hrec (k + 2)
              have h1 := hrec (k + 1)
              have h0 := hrec k
              have idx4 : (k + 2) + 2 = k + 4 := by omega
              have idx3 : (k + 2) + 1 = k + 3 := by omega
              have idx3' : (k + 1) + 2 = k + 3 := by omega
              have idx2' : (k + 1) + 1 = k + 2 := by omega
              rw [idx3', idx2'] at h1
              rw [idx4, idx3, h1, h0] at h2
              have hid : a1 * (a1 * (a1 * u (k + 1) + a0 * u k) + a0 * u (k + 1)) +
                    a0 * (a1 * u (k + 1) + a0 * u k) =
                  (a1 ^ 2 + 2 * a0) * (a1 * u (k + 1) + a0 * u k) - a0 ^ 2 * u k := by ring
              have hcyc4' : a1 ^ 2 + 2 * a0 = 0 := hcyc4
              rw [hid, hcyc4', zero_mul, zero_sub] at h2
              have h2' : u (k + 4) = (-(a0 ^ 2)) * u k := by linarith
              rw [h2']
              have hnz : -(a0 ^ 2) ≠ 0 := neg_ne_zero.mpr (pow_ne_zero 2 ha0_0)
              exact ⟨fun h => (mul_eq_zero.mp h).resolve_left hnz,
                fun h => by rw [h, mul_zero]⟩
            refine ⟨fun hex => ?_, fun L B hdvd _ =>
              zerosPeriodic_of_step_iff (dvd_trans (by decide : 4 ∣ 12) hdvd) hstep4⟩
            obtain ⟨r, hr, hur⟩ := exists_zero_lt_of_step_iff (by decide) hstep4 hex
            exact ⟨r, by dsimp [binaryPolyHorizon]; omega, hur⟩
          · -- a1^2 + 3 * a0 = 0: u(k + 6) = a0^3 * u k (period 6)
            have h3_step : ∀ m : ℕ, u (m + 3) = -2 * a0 * u (m + 1) + a0 * a1 * u m := by
              intro m
              have h1 := hrec (m + 1)
              have h0 := hrec m
              have idx3 : (m + 1) + 2 = m + 3 := by omega
              have idx2 : (m + 1) + 1 = m + 2 := by omega
              rw [idx3, idx2, h0] at h1
              have hcyc6' : a1 ^ 2 = -3 * a0 := by change a1 ^ 2 + 3 * a0 = 0 at hcyc6; linarith
              calc u (m + 3)
                  = a1 ^ 2 * u (m + 1) + a0 * u (m + 1) + a0 * a1 * u m := by rw [h1]; ring
                _ = -2 * a0 * u (m + 1) + a0 * a1 * u m := by rw [hcyc6']; ring
            have hstep6 : ∀ k : ℕ, u (k + 6) = 0 ↔ u k = 0 := by
              intro k
              have hs_top := h3_step (k + 3)
              have hs_mid := h3_step (k + 1)
              have hs_low := h3_step k
              have idx6 : (k + 3) + 3 = k + 6 := by omega
              have idx4 : (k + 3) + 1 = k + 4 := by omega
              have idx4' : (k + 1) + 3 = k + 4 := by omega
              have idx2' : (k + 1) + 1 = k + 2 := by omega
              rw [idx4', idx2'] at hs_mid
              rw [idx6, idx4, hs_mid, hs_low, hrec k] at hs_top
              have hcyc6' : a1 ^ 2 = -3 * a0 := by change a1 ^ 2 + 3 * a0 = 0 at hcyc6; linarith
              have hid :
                  -2 * a0 * (-2 * a0 * (a1 * u (k + 1) + a0 * u k) + a0 * a1 * u (k + 1)) +
                    a0 * a1 * (-2 * a0 * u (k + 1) + a0 * a1 * u k) =
                  (4 * a0 ^ 3 + a0 ^ 2 * a1 ^ 2) * u k := by ring
              rw [hid, hcyc6'] at hs_top
              have hs_clean : u (k + 6) = a0 ^ 3 * u k := by linarith
              rw [hs_clean]
              have hnz : a0 ^ 3 ≠ 0 := pow_ne_zero 3 ha0_0
              exact ⟨fun h => (mul_eq_zero.mp h).resolve_left hnz,
                fun h => by rw [h, mul_zero]⟩
            refine ⟨fun hex => ?_, fun L B hdvd _ =>
              zerosPeriodic_of_step_iff (dvd_trans (by decide : 6 ∣ 12) hdvd) hstep6⟩
            obtain ⟨r, hr, hur⟩ := exists_zero_lt_of_step_iff (by decide) hstep6 hex
            exact ⟨r, by dsimp [binaryPolyHorizon]; omega, hur⟩
  refine ⟨hcore.1, ?_, hcore.2 12 (binaryPolyHorizon M) dvd_rfl le_rfl,
    skolemPeriod_pos 2, hcore.2 (skolemPeriod 2) (skolemExplicit 2 M)
      twelve_dvd_skolemPeriod_two hB_le⟩
  intro hex
  obtain ⟨k, hk_le, hk0⟩ := hcore.1 hex
  exact ⟨k, hk_le.trans hB_le, hk0⟩

end TruthMines.SkolemBinaryRecurrencePositivityAndZeroBounds
