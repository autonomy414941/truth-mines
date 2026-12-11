import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Computability.Partrec
import Mathlib.Computability.Primrec.List
import Mathlib.Computability.RE
import Mathlib.FieldTheory.Separable
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Binary Linear Recurrence Oscillation, Binet Dominance, and `SkolemProblem` Foundations

This module formalizes the verbatim definitions of Levent Alpöge's `SkolemProblem.lean`
(December 7, 2026 release) and proves the three algebraic/analytic engines governing all order-`≤ 2`
integer linear recurrences `u (m + 2) = a1 * u (m + 1) + a0 * u m`:

1. **Negative-discriminant rational ratio-descent oscillation (`orderTwo_eq_zero_of_neg_disc_window`)**:
   Whenever `a1 ^ 2 + 4 * a0 < 0` and `|a1| ≤ H`, the rational ratio `r_t = u_{k+1} / u_k` drops by
   more than `1 / (4 * a1)` at each positive step (`r_t - r_{t+1} = ((2 r_t - a1)^2 + (4(-a0) - a1^2)) / (4 r_t)`),
   forcing any solution satisfying `0 ≤ u (m0 + j)` for all `j ≤ 4 * H ^ 2 + 3` to vanish identically
   (`∀ n : ℕ, u n = 0`).
2. **Zero-discriminant repeated-root decomposition (`orderTwo_zero_disc_formula`)**:
   Whenever `a1 ^ 2 + 4 * a0 = 0` and `a0 ≠ 0`, `a1 = 2 * r` and `a0 = - r ^ 2` with `r ≠ 0`, and
   `r * u m = r ^ m * (r * u 0 + m * (u 1 - r * u 0))` for all `m : ℕ`.
3. **Positive-discriminant Binet dominance (`orderTwo_pos_disc_trichotomy`)**:
   Whenever `1 ≤ a1 ^ 2 + 4 * a0`, `1 ≤ a1`, `a0 ≠ 0`, and `|a0|, |a1|, |u 0|, |u 1| ≤ H`, either
   `u` is a pure single geometric mode (`2 * s * u m = - C_- * β ^ m` for all `m : ℕ`), or for all
   `m ≥ 8 * (H + 1) ^ 6 + 1`, `u m` has strict constant nonzero sign (`0 < u m` for all such `m`, or
   `u m < 0` for all such `m`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3

namespace TruthMines.SkolemBinaryRecurrencePositivityAndZeroBounds

open Polynomial

/-! ## Section 1: Verbatim Definitions from `SkolemProblem.lean` -/

/-- Base-2 exponential tower (verbatim from `SkolemProblem.lean`). -/
def tower : ℕ → ℕ → ℕ
  | 0, x => x
  | h + 1, x => 2 ^ tower h x

/-- Companion-vector shift step of an order-`N` integer linear recurrence
(verbatim from `SkolemProblem.lean`). -/
def recStep (N : ℕ) (c : Fin N → ℤ) (s : Fin N → ℤ) : Fin N → ℤ :=
  fun j => if h : j.val + 1 < N then s ⟨j.val + 1, h⟩ else ∑ i : Fin N, c i * s (Fin.rev i)

/-- The `k`-th term of an order-`N` integer linear recurrence with coefficients `c` and initial
window `u0` (verbatim from `SkolemProblem.lean`). -/
def recSeq (N : ℕ) (c u0 : Fin N → ℤ) (k : ℕ) : ℤ :=
  if h : 0 < N then (recStep N c)^[k] u0 ⟨0, h⟩ else 0

/-- Uniform zero-existence search bound `B N M` for integer linear recurrences
(verbatim from `SkolemProblem.lean`). -/
def SkolemBound (B : ℕ → ℕ → ℕ) : Prop :=
  ∀ (N M : ℕ) (c u0 : Fin N → ℤ), (∀ i, |c i| ≤ M) → (∀ i, |u0 i| ≤ M) →
    (∃ k, recSeq N c u0 k = 0) → ∃ k ≤ B N M, recSeq N c u0 k = 0

/-- List-encoded recurrence evaluation (verbatim from `SkolemProblem.lean`). -/
def recSeqList (c u0 : List ℤ) (k : ℕ) : ℤ :=
  recSeq c.length (fun i => c.get i) (fun i => u0.getD i 0) k

/-- Decidability of the Skolem problem (verbatim from `SkolemProblem.lean`). -/
def SkolemDecidable : Prop :=
  ComputablePred fun p : List ℤ × List ℤ => ∃ k, recSeqList p.1 p.2 k = 0

/-- Computability of the Skolem–Mahler–Lech zero set (verbatim from `SkolemProblem.lean`). -/
def SkolemZeroSet : Prop :=
  ∃ Z : List ℤ × List ℤ → List ℕ × List (ℕ × ℕ), Computable Z ∧
    ∀ (p : List ℤ × List ℤ) (k : ℕ),
      recSeqList p.1 p.2 k = 0 ↔
        k ∈ (Z p).1 ∨
          ∃ progression ∈ (Z p).2,
            progression.1 ≤ k ∧ k % progression.2 = progression.1 % progression.2

/-- Homogeneous order-`k` linear recurrence predicate (verbatim from `SkolemProblem.lean`). -/
def IsLinearRecurrence {k : ℕ} (a : Fin k → ℤ) (u : ℕ → ℤ) : Prop :=
  ∀ m, u (m + k) = ∑ i : Fin k, a i * u (m + i)

/-- Characteristic polynomial `X^k - ∑_{i < k} a_i X^i` over `ℚ`
(verbatim from `SkolemProblem.lean`). -/
noncomputable def recurrenceCharPoly {k : ℕ} (a : Fin k → ℤ) : Polynomial ℚ :=
  Polynomial.X ^ k - ∑ i : Fin k, Polynomial.C (a i : ℚ) * Polynomial.X ^ (i : ℕ)

/-- Non-degenerate simple linear recurrence with coefficient and initial height `H`
(verbatim from `SkolemProblem.lean`). -/
def IsSimpleRecurrence (k H : ℕ) (a : Fin k → ℤ) (u : ℕ → ℤ) : Prop :=
  IsLinearRecurrence a u ∧ (recurrenceCharPoly a).Separable ∧ (recurrenceCharPoly a).coeff 0 ≠ 0 ∧
    (∀ i, |a i| ≤ H) ∧ ∀ i < k, |u i| ≤ H

/-- Root-of-unity degree torsion bound `(2 d)^(d + 1)` (verbatim from `SkolemProblem.lean`). -/
def torsionBound (d : ℕ) : ℕ := (2 * d) ^ (d + 1)

/-- Eventual periodicity of the zero set of `f : ℕ → ℤ` with period `L` beyond `B`
(verbatim from `SkolemProblem.lean`). -/
def ZerosPeriodicFrom (f : ℕ → ℤ) (L B : ℕ) : Prop :=
  ∀ k k', B < k → B < k' → k % L = k' % L → (f k = 0 ↔ f k' = 0)

/-- Universal Skolem–Mahler–Lech period `(torsionBound N!)!`
(verbatim from `SkolemProblem.lean`). -/
def skolemPeriod (N : ℕ) : ℕ := (torsionBound N.factorial).factorial

/-- Uniform Skolem–Mahler–Lech eventual zero periodicity with period `P N` and threshold `B N M`
(verbatim from `SkolemProblem.lean`). -/
def SkolemZerosPeriodic (P : ℕ → ℕ) (B : ℕ → ℕ → ℕ) : Prop :=
  ∀ (N M : ℕ) (c u0 : Fin N → ℤ), (∀ i, |c i| ≤ M) → (∀ i, |u0 i| ≤ M) →
    0 < P N ∧ ZerosPeriodicFrom (recSeq N c u0) (P N) (B N M)

/-- Alpöge's explicit Skolem threshold `skolemExplicit N M`
(verbatim from `SkolemProblem.lean`). -/
def skolemExplicit (N M : ℕ) : ℕ :=
  let F := N.factorial
  let P := ((2 * F) ^ (F + 1)).factorial
  let R := N ^ 2 * (M + 1) ^ P * (2 * P) ^ N * (F * (N ^ N * (M + 1) ^ N) ^ N)
  let T := (N + 1) * ((F + 1) * 2 ^ 2 ^ tower 4 (N + N + F + 440)) *
      (1 + P * (M + 1) + N * R + (N + 1) * ((F + 1) * (2 * F ^ 3)) * (M + 2)) + R + 1
  (N + 1) * (P * (T + 1)) + N + P

/-- Explicit Skolem zero bound conjecture (verbatim from `SkolemProblem.lean`). -/
def skolemBound_explicit : Prop := SkolemBound skolemExplicit

/-- Computability of `skolemExplicit` (verbatim from `SkolemProblem.lean`). -/
def computable_skolemExplicit : Prop := Computable₂ skolemExplicit

/-- Explicit Skolem–Mahler–Lech periodicity conjecture (verbatim from `SkolemProblem.lean`). -/
def skolemZerosPeriodic_explicit : Prop := SkolemZerosPeriodic skolemPeriod skolemExplicit

/-- Uniform eventual-positivity stabilization threshold `N k H`
(verbatim from `SkolemProblem.lean`). -/
def PositivityThresholdWith (N : ℕ → ℕ → ℕ) : Prop :=
  ∀ (k H : ℕ) (a : Fin k → ℤ) (u : ℕ → ℤ), IsSimpleRecurrence k H a u →
    (∀ᶠ m in Filter.atTop, 0 ≤ u m) → ∀ m, N k H ≤ m → 0 ≤ u m

/-- Uniform finite-prefix positivity horizon `N k H`
(verbatim from `SkolemProblem.lean`). -/
def PositivityFiniteWith (N : ℕ → ℕ → ℕ) : Prop :=
  ∀ (k H : ℕ) (a : Fin k → ℤ) (u : ℕ → ℤ), IsSimpleRecurrence k H a u →
    (∀ m ≤ N k H, 0 ≤ u m) → ∀ m, 0 ≤ u m

/-- List-encoded recurrence step (verbatim from `SkolemProblem.lean`). -/
def recurrenceStep (a w : List ℤ) : List ℤ := w.tail ++ [(List.zipWith (· * ·) a w).sum]

/-- List-encoded recurrence sequence (verbatim from `SkolemProblem.lean`). -/
def listRecurrence (a init : List ℤ) (m : ℕ) : ℤ := ((recurrenceStep a)^[m] init).headD 0

/-- List-encoded simple recurrence predicate (verbatim from `SkolemProblem.lean`). -/
def IsSimpleList (a init : List ℤ) : Prop :=
  init.length = a.length ∧ (recurrenceCharPoly fun i : Fin a.length => a.get i).Separable ∧
    (recurrenceCharPoly fun i : Fin a.length => a.get i).coeff 0 ≠ 0

/-- Decidability of positivity for simple linear recurrences
(verbatim from `SkolemProblem.lean`). -/
def positivityDecision : Prop :=
  ∃ f : List ℤ × List ℤ → Bool, Computable f ∧ ∀ a init : List ℤ, IsSimpleList a init →
    (f (a, init) = true ↔ ∀ m, 0 ≤ listRecurrence a init m)

/-- Alpöge's 7-fold exponential positivity bound `signsExplicit k H`
(verbatim from `SkolemProblem.lean`). -/
def signsExplicit (k H : ℕ) : ℕ := (fun x : ℕ => 2 ^ x)^[7] (k.factorial + H + 490)

/-- Alpöge's explicit positivity conjecture (verbatim from `SkolemProblem.lean`). -/
def positivity_explicit : Prop :=
  PositivityThresholdWith signsExplicit ∧ PositivityFiniteWith signsExplicit

/-! ## Section 2: Uniform Order-2 Interface and Two-Zero Propagation -/

/-- Polynomial horizon `8 (H + 1)^6 + 5` governing order-`≤ 2` positivity and real-root zeros. -/
def binaryPolyHorizon (H : ℕ) : ℕ := 8 * (H + 1) ^ 6 + 5

/-- Uniform order-2 homogeneous recurrence `u (m + 2) = a1 * u (m + 1) + a0 * u m`. -/
def OrderTwoRec (a0 a1 : ℤ) (u : ℕ → ℤ) : Prop :=
  ∀ m : ℕ, u (m + 2) = a1 * u (m + 1) + a0 * u m

lemma orderTwoRec_of_isLinearRecurrence {a : Fin 2 → ℤ} {u : ℕ → ℤ}
    (h : IsLinearRecurrence a u) : OrderTwoRec (a 0) (a 1) u := by
  intro m
  have hm := h m
  rw [Fin.sum_univ_two] at hm
  simp only [Fin.val_zero, add_zero, Fin.val_one] at hm
  linarith

lemma recSeq_two_init_zero (c u0 : Fin 2 → ℤ) : recSeq 2 c u0 0 = u0 0 := rfl

lemma recSeq_two_init_one (c u0 : Fin 2 → ℤ) : recSeq 2 c u0 1 = u0 1 := rfl

lemma orderTwoRec_recSeq_two (c u0 : Fin 2 → ℤ) :
    OrderTwoRec (c 1) (c 0) (recSeq 2 c u0) := by
  intro m
  have h0_lt : 0 < 2 := by decide
  have hstep1 : ∀ k : ℕ,
      (recStep 2 c)^[k + 1] u0 ⟨0, h0_lt⟩ = (recStep 2 c)^[k] u0 ⟨1, by decide⟩ := by
    intro k
    rw [Function.iterate_succ_apply']
    simp [recStep]
  have hstep2 : ∀ k : ℕ,
      (recStep 2 c)^[k + 1] u0 ⟨1, by decide⟩ =
        c 0 * (recStep 2 c)^[k] u0 ⟨1, by decide⟩ +
          c 1 * (recStep 2 c)^[k] u0 ⟨0, h0_lt⟩ := by
    intro k
    rw [Function.iterate_succ_apply']
    simp [recStep, Fin.sum_univ_two, Fin.rev]
  simp only [recSeq, h0_lt, dite_true]
  change (recStep 2 c)^[(m + 1) + 1] u0 ⟨0, h0_lt⟩ =
    c 0 * (recStep 2 c)^[m + 1] u0 ⟨0, h0_lt⟩ + c 1 * (recStep 2 c)^[m] u0 ⟨0, h0_lt⟩
  rw [hstep1 (m + 1), hstep2 m, hstep1 m]

/-- If `a0 ≠ 0` and two consecutive values `u m0 = 0` and `u (m0 + 1) = 0` vanish, then `u`
vanishes everywhere on `ℕ`. -/
lemma orderTwo_eq_zero_of_consecutive_zeros {a0 a1 : ℤ} {u : ℕ → ℤ}
    (hrec : OrderTwoRec a0 a1 u) (ha0 : a0 ≠ 0) {m0 : ℕ}
    (hz0 : u m0 = 0) (hz1 : u (m0 + 1) = 0) :
    ∀ n : ℕ, u n = 0 := by
  have hfwd : ∀ d : ℕ, u (m0 + d) = 0 ∧ u (m0 + d + 1) = 0 := by
    intro d
    induction d with
    | zero => simpa using ⟨hz0, hz1⟩
    | succ d ih =>
      refine ⟨ih.2, ?_⟩
      have h2 : m0 + (d + 1) + 1 = (m0 + d) + 2 := by omega
      rw [h2, hrec (m0 + d), ih.1, ih.2]
      ring
  have hbwd : ∀ d : ℕ, d ≤ m0 → u (m0 - d) = 0 ∧ u (m0 - d + 1) = 0 := by
    intro d
    induction d with
    | zero =>
      intro _
      simpa using ⟨hz0, hz1⟩
    | succ d ih =>
      intro hd
      obtain ⟨h1, h2⟩ := ih (by omega)
      have idx1 : m0 - (d + 1) + 1 = m0 - d := by omega
      have idx2 : (m0 - (d + 1)) + 2 = m0 - d + 1 := by omega
      have heq := hrec (m0 - (d + 1))
      rw [idx2, idx1, h1, h2] at heq
      simp only [mul_zero, zero_add] at heq
      have hprev : u (m0 - (d + 1)) = 0 := (mul_eq_zero.mp heq.symm).resolve_left ha0
      rw [idx1]
      exact ⟨hprev, h1⟩
  intro n
  by_cases hn : m0 ≤ n
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hn
    exact (hfwd d).1
  · have hle : m0 - n ≤ m0 := Nat.sub_le m0 n
    have hsub : m0 - (m0 - n) = n := by omega
    have h := (hbwd (m0 - n) hle).1
    rwa [hsub] at h

/-! ## Section 3: Negative-Discriminant Rational Ratio-Descent Oscillation (`Δ < 0`) -/

/-- **Negative-Discriminant Oscillation Theorem**: if `a1 ^ 2 + 4 * a0 < 0` and `|a1| ≤ H`,
any solution `u` to `OrderTwoRec a0 a1 u` that is non-negative on `[m0, m0 + 4 * H ^ 2 + 3]`
must vanish identically on all of `ℕ`. -/
theorem orderTwo_eq_zero_of_neg_disc_window {a0 a1 : ℤ} {u : ℕ → ℤ} {H m0 : ℕ}
    (hrec : OrderTwoRec a0 a1 u) (hdisc : a1 ^ 2 + 4 * a0 < 0)
    (ha1_bound : |a1| ≤ (H : ℤ))
    (hwin : ∀ j ≤ 4 * H ^ 2 + 3, 0 ≤ u (m0 + j)) :
    ∀ n : ℕ, u n = 0 := by
  let b : ℤ := -a0
  have hb_pos : 1 ≤ b := by
    have hsq : 0 ≤ a1 ^ 2 := sq_nonneg a1
    dsimp [b]
    omega
  have ha0_ne : a0 ≠ 0 := by dsimp [b] at hb_pos; omega
  have hdisc_b : 1 ≤ 4 * b - a1 ^ 2 := by dsimp [b]; omega
  by_contra hnot_all
  push Not at hnot_all
  obtain ⟨n_nz, hn_nz⟩ := hnot_all
  have hno_consec : ∀ k : ℕ, ¬ (u k = 0 ∧ u (k + 1) = 0) := by
    intro k ⟨h0, h1⟩
    exact hn_nz (orderTwo_eq_zero_of_consecutive_zeros hrec ha0_ne h0 h1 n_nz)
  have hpos_mid : ∀ j : ℕ, 1 ≤ j → j ≤ 4 * H ^ 2 + 2 → 1 ≤ u (m0 + j) := by
    intro j hj1 hj2
    have hnn : 0 ≤ u (m0 + j) := hwin j (by omega)
    by_contra hle0
    have hzero : u (m0 + j) = 0 := by omega
    have hprev_nn : 0 ≤ u (m0 + (j - 1)) := hwin (j - 1) (by omega)
    have hnext_nn : 0 ≤ u (m0 + (j + 1)) := hwin (j + 1) (by omega)
    have hidx1 : (m0 + (j - 1)) + 1 = m0 + j := by omega
    have hidx2 : (m0 + (j - 1)) + 2 = m0 + (j + 1) := by omega
    have heq := hrec (m0 + (j - 1))
    rw [hidx2, hidx1, hzero, mul_zero, zero_add] at heq
    have hbm : -b * u (m0 + (j - 1)) ≥ 0 := by
      have : a0 * u (m0 + (j - 1)) = -(b * u (m0 + (j - 1))) := by dsimp [b]; ring
      linarith
    have hbu_nn : 0 ≤ b * u (m0 + (j - 1)) := mul_nonneg (by omega) hprev_nn
    have hbu_zero : b * u (m0 + (j - 1)) = 0 := by linarith
    have hprev_zero : u (m0 + (j - 1)) = 0 := (mul_eq_zero.mp hbu_zero).resolve_left (by omega)
    exact hno_consec (m0 + (j - 1)) ⟨hprev_zero, by rwa [hidx1]⟩
  by_cases ha1_le0 : a1 ≤ 0
  · have hu1 : 1 ≤ u (m0 + 1) := hpos_mid 1 (by omega) (by omega)
    have hu2 : 1 ≤ u (m0 + 2) := hpos_mid 2 (by omega) (by omega)
    have hu3 : 0 ≤ u (m0 + 3) := hwin 3 (by omega)
    have heq := hrec (m0 + 1)
    have hidx1 : (m0 + 1) + 2 = m0 + 3 := by omega
    have hidx2 : (m0 + 1) + 1 = m0 + 2 := by omega
    rw [hidx1, hidx2] at heq
    have h1 : a1 * u (m0 + 2) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg ha1_le0 (by omega)
    have h2 : a0 * u (m0 + 1) ≤ -1 := by
      have hbu : 1 * 1 ≤ b * u (m0 + 1) := mul_le_mul hb_pos hu1 (by omega) (by omega)
      have : a0 * u (m0 + 1) = -(b * u (m0 + 1)) := by dsimp [b]; ring
      omega
    omega
  · have ha1_pos : 1 ≤ a1 := by omega
    have ha1_le_H : a1.toNat ≤ H := by
      have hle : a1 ≤ (H : ℤ) := (le_abs_self a1).trans ha1_bound
      omega
    have ha1_toNat : (a1.toNat : ℤ) = a1 := Int.toNat_of_nonneg (by omega)
    let K : ℕ := 4 * a1.toNat ^ 2
    have hK_le : K ≤ 4 * H ^ 2 := by
      dsimp [K]
      exact Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left ha1_le_H 2)
    let r : ℕ → ℚ := fun t => (u (m0 + 3 + t) : ℚ) / (u (m0 + 2 + t) : ℚ)
    have ha1_q_pos : (0 : ℚ) < (a1 : ℚ) := by exact_mod_cast (by omega : (0 : ℤ) < a1)
    have hdescent : ∀ t ≤ K, r t < (a1 : ℚ) - (t : ℚ) / (4 * (a1 : ℚ)) := by
      intro t
      induction t with
      | zero =>
        intro _
        dsimp [r]
        simp only [zero_div, sub_zero]
        have hu1 : 1 ≤ u (m0 + 1) := hpos_mid 1 (by omega) (by omega)
        have hu2 : 1 ≤ u (m0 + 2) := hpos_mid 2 (by omega) (by omega)
        have hu2_q : (0 : ℚ) < (u (m0 + 2) : ℚ) := by exact_mod_cast (by omega : (0 : ℤ) < u (m0 + 2))
        rw [div_lt_iff₀ hu2_q]
        have heq := hrec (m0 + 1)
        have hidx1 : (m0 + 1) + 2 = m0 + 3 := by omega
        have hidx2 : (m0 + 1) + 1 = m0 + 2 := by omega
        rw [hidx1, hidx2] at heq
        have hbu : 1 ≤ b * u (m0 + 1) := by
          calc (1 : ℤ) = 1 * 1 := by ring
            _ ≤ b * u (m0 + 1) := mul_le_mul hb_pos hu1 (by omega) (by omega)
        have hlt_z : u (m0 + 3) < a1 * u (m0 + 2) := by
          have : a0 * u (m0 + 1) = -(b * u (m0 + 1)) := by dsimp [b]; ring
          omega
        exact_mod_cast hlt_z
      | succ t ih =>
        intro ht1
        have iht := ih (by omega)
        have hrt_lt_a1 : r t < (a1 : ℚ) := by
          have hnn : (0 : ℚ) ≤ (t : ℚ) / (4 * (a1 : ℚ)) := by positivity
          linarith
        have hu_den : 1 ≤ u (m0 + 2 + t) := by
          have hidx : m0 + 2 + t = m0 + (2 + t) := by omega
          rw [hidx]
          exact hpos_mid (2 + t) (by omega) (by omega)
        have hu_num : 1 ≤ u (m0 + 3 + t) := by
          have hidx : m0 + 3 + t = m0 + (3 + t) := by omega
          rw [hidx]
          exact hpos_mid (3 + t) (by omega) (by omega)
        have hrt_pos : (0 : ℚ) < r t := by
          dsimp [r]
          have h1 : (0 : ℚ) < (u (m0 + 3 + t) : ℚ) := by exact_mod_cast (by omega : (0 : ℤ) < u (m0 + 3 + t))
          have h2 : (0 : ℚ) < (u (m0 + 2 + t) : ℚ) := by exact_mod_cast (by omega : (0 : ℤ) < u (m0 + 2 + t))
          exact div_pos h1 h2
        have hr_step : r (t + 1) = (a1 : ℚ) - (b : ℚ) / (r t) := by
          dsimp [r]
          have hidx4 : m0 + 3 + (t + 1) = (m0 + 2 + t) + 2 := by omega
          have hidx3 : m0 + 2 + (t + 1) = (m0 + 2 + t) + 1 := by omega
          have hidx3' : (m0 + 2 + t) + 1 = m0 + 3 + t := by omega
          rw [hidx4, hidx3, hrec (m0 + 2 + t), hidx3']
          have hnum_ne : (u (m0 + 3 + t) : ℚ) ≠ 0 := by
            exact_mod_cast (by omega : u (m0 + 3 + t) ≠ 0)
          have hden_ne : (u (m0 + 2 + t) : ℚ) ≠ 0 := by
            exact_mod_cast (by omega : u (m0 + 2 + t) ≠ 0)
          have hb_eq : (a0 : ℚ) = -(b : ℚ) := by dsimp [b]; ring
          push_cast
          rw [hb_eq]
          field_simp [hnum_ne, hden_ne]
          ring
        have hdrop : 1 / (4 * (a1 : ℚ)) < r t - r (t + 1) := by
          have hident : r t - r (t + 1) =
              ((2 * r t - (a1 : ℚ)) ^ 2 + (4 * (b : ℚ) - (a1 : ℚ) ^ 2)) / (4 * r t) := by
            rw [hr_step]
            field_simp [hrt_pos.ne']
            ring
          rw [hident, lt_div_iff₀ (by positivity : (0 : ℚ) < 4 * r t)]
          have h1 : (1 : ℚ) ≤ 4 * (b : ℚ) - (a1 : ℚ) ^ 2 := by exact_mod_cast hdisc_b
          have h2 : (0 : ℚ) ≤ (2 * r t - (a1 : ℚ)) ^ 2 := sq_nonneg _
          have h3 : (1 / (4 * (a1 : ℚ))) * (4 * r t) < 1 := by
            rw [one_div_mul_eq_div, div_lt_one (by positivity)]
            linarith
          linarith
        have hcast : ((t + 1 : ℕ) : ℚ) / (4 * (a1 : ℚ)) =
            (t : ℚ) / (4 * (a1 : ℚ)) + 1 / (4 * (a1 : ℚ)) := by
          push_cast
          ring
        rw [hcast]
        linarith
    have hrK_lt : r K < 0 := by
      have h := hdescent K le_rfl
      have hK_q : (K : ℚ) = 4 * (a1 : ℚ) ^ 2 := by
        dsimp [K]
        push_cast
        have hq : ((a1.toNat : ℤ) : ℚ) = (a1 : ℚ) := by rw [ha1_toNat]
        have hq' : (a1.toNat : ℚ) = (a1 : ℚ) := by exact_mod_cast ha1_toNat
        rw [hq']
      rw [hK_q] at h
      have hdiv : 4 * (a1 : ℚ) ^ 2 / (4 * (a1 : ℚ)) = (a1 : ℚ) := by
        field_simp [ha1_q_pos.ne']
      linarith
    have hrK_nn : (0 : ℚ) ≤ r K := by
      dsimp [r]
      have hnum_nn : 0 ≤ u (m0 + 3 + K) := by
        have hidx : m0 + 3 + K = m0 + (3 + K) := by omega
        rw [hidx]
        exact hwin (3 + K) (by omega)
      have hden_pos : 1 ≤ u (m0 + 2 + K) := by
        have hidx : m0 + 2 + K = m0 + (2 + K) := by omega
        rw [hidx]
        exact hpos_mid (2 + K) (by omega) (by omega)
      have h1 : (0 : ℚ) ≤ (u (m0 + 3 + K) : ℚ) := by exact_mod_cast hnum_nn
      have h2 : (0 : ℚ) ≤ (u (m0 + 2 + K) : ℚ) := by exact_mod_cast (by omega : (0 : ℤ) ≤ u (m0 + 2 + K))
      exact div_nonneg h1 h2
    linarith

/-! ## Section 4: Zero-Discriminant Repeated-Root Formula (`Δ = 0`) -/

/-- **Zero-Discriminant Repeated-Root Closed Form**: if `a1 ^ 2 + 4 * a0 = 0` and `a0 ≠ 0`,
there exists a nonzero integer `r` (`a1 = 2 * r`, `a0 = - r ^ 2`) such that
`r * u m = r ^ m * (r * u 0 + m * (u 1 - r * u 0))` for all `m : ℕ`. -/
theorem orderTwo_zero_disc_formula {a0 a1 : ℤ} {u : ℕ → ℤ}
    (hrec : OrderTwoRec a0 a1 u) (hdisc : a1 ^ 2 + 4 * a0 = 0) (ha0 : a0 ≠ 0) :
    ∃ r : ℤ, r ≠ 0 ∧ a1 = 2 * r ∧ a0 = -(r ^ 2) ∧
      ∀ m : ℕ, r * u m = r ^ m * (r * u 0 + (m : ℤ) * (u 1 - r * u 0)) := by
  have heven : 2 ∣ a1 := by
    refine ⟨a1 / 2, ?_⟩
    by_contra hne
    have hodd : a1 = 2 * (a1 / 2) + 1 := by omega
    have hmod : (2 * (a1 / 2) + 1) ^ 2 + 4 * a0 =
        4 * ((a1 / 2) ^ 2 + (a1 / 2) + a0) + 1 := by ring
    rw [hodd] at hdisc
    omega
  obtain ⟨r, hr_eq⟩ := heven
  have ha0_eq : a0 = -(r ^ 2) := by
    rw [hr_eq] at hdisc
    linarith
  have hr_ne : r ≠ 0 := by
    intro hr0
    apply ha0
    rw [ha0_eq, hr0]
    ring
  refine ⟨r, hr_ne, hr_eq, ha0_eq, ?_⟩
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    rcases m with _ | _ | m
    · simp
    · simp
    · have h0 := ih m (by omega)
      have h1 := ih (m + 1) (by omega)
      have hstep := hrec m
      rw [hr_eq, ha0_eq] at hstep
      calc r * u (m + 2)
          = 2 * r * (r * u (m + 1)) - r ^ 2 * (r * u m) := by rw [hstep]; ring
        _ = 2 * r * (r ^ (m + 1) * (r * u 0 + ((m + 1 : ℕ) : ℤ) * (u 1 - r * u 0))) -
              r ^ 2 * (r ^ m * (r * u 0 + (m : ℤ) * (u 1 - r * u 0))) := by rw [h1, h0]
        _ = r ^ (m + 2) * (r * u 0 + ((m + 2 : ℕ) : ℤ) * (u 1 - r * u 0)) := by
              push_cast
              ring

/-! ## Section 5: Positive-Discriminant Binet Dominance (`Δ > 0`) -/

private lemma bernoulli_real {x : ℝ} (hx : 0 ≤ x) :
    ∀ m : ℕ, 1 + (m : ℝ) * x ≤ (1 + x) ^ m
  | 0 => by simp
  | m + 1 => by
    have ih := bernoulli_real hx m
    have hmul : (1 + (m : ℝ) * x) * (1 + x) ≤ (1 + x) ^ m * (1 + x) :=
      mul_le_mul_of_nonneg_right ih (by linarith)
    have hexp : 1 + ((m + 1 : ℕ) : ℝ) * x ≤ (1 + (m : ℝ) * x) * (1 + x) := by
      push_cast
      have hmx2 : 0 ≤ (m : ℝ) * x ^ 2 := mul_nonneg (Nat.cast_nonneg m) (sq_nonneg x)
      linarith
    rw [pow_succ]
    exact hexp.trans hmul

/-- **Positive-Discriminant Binet Dominance Trichotomy**:
Suppose `OrderTwoRec a0 a1 u` has `1 ≤ a1 ^ 2 + 4 * a0`, `1 ≤ a1`, `a0 ≠ 0`, and
`|a0|, |a1|, |u 0|, |u 1| ≤ H`. Then one of three mutually exclusive cases holds:
1. `0 < u m` strictly for every `m ≥ 8 * (H + 1) ^ 6 + 1`,
2. `u m < 0` strictly for every `m ≥ 8 * (H + 1) ^ 6 + 1`, or
3. `u` is a pure single geometric mode `2 * s * u m = - C_- * β ^ m` for all `m : ℕ` with `β ≠ 0`,
   where either `u` vanishes identically (`∀ m, u m = 0`), or `u` is everywhere strictly nonzero and
   either keeps constant strict sign on all `m : ℕ` (when `0 < β`) or alternates strict sign at every
   step `u m * u (m + 1) < 0` (when `β < 0`). -/
theorem orderTwo_pos_disc_trichotomy {a0 a1 : ℤ} {u : ℕ → ℤ} {H : ℕ}
    (hrec : OrderTwoRec a0 a1 u)
    (hdisc : 1 ≤ a1 ^ 2 + 4 * a0) (ha1_pos : 1 ≤ a1) (ha0_ne : a0 ≠ 0)
    (ha0_b : |a0| ≤ (H : ℤ)) (ha1_b : |a1| ≤ (H : ℤ))
    (hu0_b : |u 0| ≤ (H : ℤ)) (hu1_b : |u 1| ≤ (H : ℤ)) :
    (∀ m : ℕ, 8 * (H + 1) ^ 6 + 1 ≤ m → 0 < u m) ∨
    (∀ m : ℕ, 8 * (H + 1) ^ 6 + 1 ≤ m → u m < 0) ∨
    ((∀ m : ℕ, u m = 0) ∨
     (∀ m : ℕ, 0 < u m) ∨
     (∀ m : ℕ, u m < 0) ∨
     (∀ m : ℕ, u m * u (m + 1) < 0)) := by
  let Δ : ℤ := a1 ^ 2 + 4 * a0
  let s : ℝ := Real.sqrt (Δ : ℝ)
  have hΔ_ge1 : (1 : ℝ) ≤ (Δ : ℝ) := by dsimp [Δ]; exact_mod_cast hdisc
  have hs_ge1 : 1 ≤ s := by
    dsimp [s]
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt hΔ_ge1
  have hs_pos : 0 < s := by linarith
  have hs_sq : s ^ 2 = (a1 : ℝ) ^ 2 + 4 * (a0 : ℝ) := by
    dsimp [s, Δ]
    have hnn : (0 : ℝ) ≤ ((a1 ^ 2 + 4 * a0 : ℤ) : ℝ) := by linarith
    rw [Real.sq_sqrt hnn]
    push_cast
    ring
  have ha1_le_H : (a1 : ℝ) ≤ (H : ℝ) := by
    have : a1 ≤ (H : ℤ) := (le_abs_self a1).trans ha1_b
    exact_mod_cast this
  have ha0_le_H : (a0 : ℝ) ≤ (H : ℝ) := by
    have : a0 ≤ (H : ℤ) := (le_abs_self a0).trans ha0_b
    exact_mod_cast this
  have hs_le : s ≤ (H : ℝ) + 2 := by
    dsimp [s]
    rw [Real.sqrt_le_left (by positivity)]
    dsimp [Δ]
    push_cast
    have ha1_abs_r : |(a1 : ℝ)| ≤ (H : ℝ) := by exact_mod_cast ha1_b
    have ha1_sq : (a1 : ℝ) ^ 2 ≤ (H : ℝ) ^ 2 := by
      have hH_abs : |(H : ℝ)| = (H : ℝ) := abs_of_nonneg (Nat.cast_nonneg H)
      exact sq_le_sq.mpr (by rwa [hH_abs])
    linarith [Nat.cast_nonneg (α := ℝ) H]
  let α : ℝ := ((a1 : ℝ) + s) / 2
  let β : ℝ := ((a1 : ℝ) - s) / 2
  have ha1_r_ge1 : (1 : ℝ) ≤ (a1 : ℝ) := by exact_mod_cast ha1_pos
  have hα_ge1 : 1 ≤ α := by dsimp [α]; linarith
  have hα_pos : 0 < α := by linarith
  have hα_le : α ≤ (H : ℝ) + 1 := by dsimp [α]; linarith
  have hαβ : α * β = -(a0 : ℝ) := by
    dsimp [α, β]
    calc (((a1 : ℝ) + s) / 2) * (((a1 : ℝ) - s) / 2)
        = ((a1 : ℝ) ^ 2 - s ^ 2) / 4 := by ring
      _ = -(a0 : ℝ) := by rw [hs_sq]; ring
  have hβ_ne : β ≠ 0 := by
    intro hβ0
    rw [hβ0, mul_zero] at hαβ
    have ha0_r : (a0 : ℝ) ≠ 0 := by exact_mod_cast ha0_ne
    exact ha0_r (neg_eq_zero.mp hαβ.symm)
  have hβ_abs_pos : 0 < |β| := abs_pos.mpr hβ_ne
  have hα_sq_sub : α ^ 2 - β ^ 2 = (a1 : ℝ) * s := by dsimp [α, β]; ring
  have hsq_diff_ge1 : 1 ≤ α ^ 2 - |β| ^ 2 := by
    rw [sq_abs, hα_sq_sub]
    calc (1 : ℝ) = 1 * 1 := by ring
      _ ≤ (a1 : ℝ) * s := mul_le_mul ha1_r_ge1 hs_ge1 (by norm_num) (by linarith)
  have hβ_lt_α : |β| < α := by
    have hprod : 0 < (α - |β|) * (α + |β|) := by
      have : (α - |β|) * (α + |β|) = α ^ 2 - |β| ^ 2 := by ring
      linarith
    have hsum_pos : 0 < α + |β| := by positivity
    have hdiff_pos : 0 < α - |β| := pos_of_mul_pos_left hprod hsum_pos.le
    linarith
  have hβ_le : |β| ≤ (H : ℝ) + 1 := hβ_lt_α.le.trans hα_le
  have hα_root : (a1 : ℝ) * α + (a0 : ℝ) = α ^ 2 := by
    dsimp [α]
    calc (a1 : ℝ) * (((a1 : ℝ) + s) / 2) + (a0 : ℝ)
        = (2 * (a1 : ℝ) ^ 2 + 2 * (a1 : ℝ) * s + 4 * (a0 : ℝ)) / 4 := by ring
      _ = (((a1 : ℝ) + s) / 2) ^ 2 := by
          have : 4 * (a0 : ℝ) = s ^ 2 - (a1 : ℝ) ^ 2 := by linarith [hs_sq]
          rw [this]; ring
  have hβ_root : (a1 : ℝ) * β + (a0 : ℝ) = β ^ 2 := by
    dsimp [β]
    calc (a1 : ℝ) * (((a1 : ℝ) - s) / 2) + (a0 : ℝ)
        = (2 * (a1 : ℝ) ^ 2 - 2 * (a1 : ℝ) * s + 4 * (a0 : ℝ)) / 4 := by ring
      _ = (((a1 : ℝ) - s) / 2) ^ 2 := by
          have : 4 * (a0 : ℝ) = s ^ 2 - (a1 : ℝ) ^ 2 := by linarith [hs_sq]
          rw [this]; ring
  let Cp : ℝ := (2 * (u 1 : ℝ) - (a1 : ℝ) * (u 0 : ℝ)) + (u 0 : ℝ) * s
  let Cm : ℝ := (2 * (u 1 : ℝ) - (a1 : ℝ) * (u 0 : ℝ)) - (u 0 : ℝ) * s
  have hbinet : ∀ m : ℕ, 2 * s * (u m : ℝ) = Cp * α ^ m - Cm * β ^ m := by
    intro m
    induction m using Nat.strong_induction_on with
    | h m ih =>
      rcases m with _ | _ | m
      · dsimp [Cp, Cm]; simp; ring
      · dsimp [Cp, Cm, α, β]; simp; ring
      · have h0 := ih m (by omega)
        have h1 := ih (m + 1) (by omega)
        have hstep : (u (m + 2) : ℝ) = (a1 : ℝ) * (u (m + 1) : ℝ) + (a0 : ℝ) * (u m : ℝ) := by
          exact_mod_cast hrec m
        calc 2 * s * (u (m + 2) : ℝ)
            = (a1 : ℝ) * (2 * s * (u (m + 1) : ℝ)) + (a0 : ℝ) * (2 * s * (u m : ℝ)) := by
                rw [hstep]; ring
          _ = (a1 : ℝ) * (Cp * α ^ (m + 1) - Cm * β ^ (m + 1)) +
                (a0 : ℝ) * (Cp * α ^ m - Cm * β ^ m) := by rw [h1, h0]
          _ = Cp * α ^ m * ((a1 : ℝ) * α + (a0 : ℝ)) -
                Cm * β ^ m * ((a1 : ℝ) * β + (a0 : ℝ)) := by ring
          _ = Cp * α ^ (m + 2) - Cm * β ^ (m + 2) := by rw [hα_root, hβ_root]; ring
  by_cases hCp0 : Cp = 0
  · right; right
    by_cases hCm0 : Cm = 0
    · left
      intro m
      have hb := hbinet m
      rw [hCp0, hCm0, zero_mul, zero_mul, sub_self] at hb
      have hum_r : (u m : ℝ) = 0 := (mul_eq_zero.mp hb).resolve_left (by positivity)
      exact_mod_cast hum_r
    · right
      by_cases hβ_pos : 0 < β
      · by_cases hCm_neg : Cm < 0
        · left
          intro m
          have hb := hbinet m
          rw [hCp0, zero_mul, zero_sub] at hb
          have hneg : Cm * β ^ m < 0 := mul_neg_of_neg_of_pos hCm_neg (pow_pos hβ_pos m)
          have hrhs : 0 < -(Cm * β ^ m) := by linarith
          have hlhs : 0 < (u m : ℝ) := by
            by_contra hnp
            have : 2 * s * (u m : ℝ) ≤ 0 :=
              mul_nonpos_of_nonneg_of_nonpos (by positivity) (not_lt.mp hnp)
            linarith
          exact_mod_cast hlhs
        · right; left
          have hCm_pos : 0 < Cm := lt_of_le_of_ne (not_lt.mp hCm_neg) (Ne.symm hCm0)
          intro m
          have hb := hbinet m
          rw [hCp0, zero_mul, zero_sub] at hb
          have hpos : 0 < Cm * β ^ m := mul_pos hCm_pos (pow_pos hβ_pos m)
          have hrhs : -(Cm * β ^ m) < 0 := by linarith
          have hlhs : (u m : ℝ) < 0 := by
            by_contra hnn
            have : 0 ≤ 2 * s * (u m : ℝ) := mul_nonneg (by positivity) (not_lt.mp hnn)
            linarith
          exact_mod_cast hlhs
      · right; right
        have hβ_neg : β < 0 := lt_of_le_of_ne (not_lt.mp hβ_pos) hβ_ne
        intro m
        have hb0 := hbinet m
        have hb1 := hbinet (m + 1)
        rw [hCp0, zero_mul, zero_sub] at hb0 hb1
        have hprod : (2 * s * (u m : ℝ)) * (2 * s * (u (m + 1) : ℝ)) < 0 := by
          rw [hb0, hb1, pow_succ]
          have hCm2 : 0 < Cm ^ 2 := sq_pos_of_ne_zero hCm0
          have hβ2m : 0 < (β ^ m) ^ 2 := sq_pos_of_ne_zero (pow_ne_zero m hβ_ne)
          have hid : -(Cm * β ^ m) * -(Cm * (β ^ m * β)) = (Cm ^ 2 * (β ^ m) ^ 2) * β := by ring
          rw [hid]
          exact mul_neg_of_pos_of_neg (mul_pos hCm2 hβ2m) hβ_neg
        have h4s2 : 0 < (2 * s) ^ 2 := by positivity
        have hid2 : (2 * s * (u m : ℝ)) * (2 * s * (u (m + 1) : ℝ)) =
            (2 * s) ^ 2 * ((u m : ℝ) * (u (m + 1) : ℝ)) := by ring
        rw [hid2] at hprod
        have hum_neg : (u m : ℝ) * (u (m + 1) : ℝ) < 0 := by
          by_contra hnn
          have : 0 ≤ (2 * s) ^ 2 * ((u m : ℝ) * (u (m + 1) : ℝ)) :=
            mul_nonneg h4s2.le (not_lt.mp hnn)
          linarith
        exact_mod_cast hum_neg
  · -- Dominant mode Cp ≠ 0: prove |Cm * β^m| < |Cp| * α^m for all m ≥ 8*(H + 1)^6 + 1
    have hdom : ∀ m : ℕ, 8 * (H + 1) ^ 6 + 1 ≤ m → |Cm * β ^ m| < |Cp| * α ^ m := by
      intro m hm
      rw [abs_mul, abs_pow]
      by_cases hCm0 : Cm = 0
      · rw [hCm0, abs_zero, zero_mul]
        exact mul_pos (abs_pos.mpr hCp0) (pow_pos hα_pos m)
      · -- Integer norm lower bound 1 ≤ |Cp| * |Cm|
        let Nu : ℤ := 4 * (u 1 ^ 2 - a1 * u 0 * u 1 - a0 * u 0 ^ 2)
        have hnorm : Cp * Cm = (Nu : ℝ) := by
          dsimp [Cp, Cm, Nu]
          push_cast
          calc ((2 * (u 1 : ℝ) - (a1 : ℝ) * (u 0 : ℝ)) + (u 0 : ℝ) * s) *
                ((2 * (u 1 : ℝ) - (a1 : ℝ) * (u 0 : ℝ)) - (u 0 : ℝ) * s)
              = (2 * (u 1 : ℝ) - (a1 : ℝ) * (u 0 : ℝ)) ^ 2 - (u 0 : ℝ) ^ 2 * s ^ 2 := by ring
            _ = 4 * ((u 1 : ℝ) ^ 2 - (a1 : ℝ) * (u 0 : ℝ) * (u 1 : ℝ) - (a0 : ℝ) * (u 0 : ℝ) ^ 2) := by
                rw [hs_sq]; ring
        have hNu_ne : Nu ≠ 0 := by
          intro h0
          rw [h0, Int.cast_zero] at hnorm
          exact (mul_eq_zero.mp hnorm).elim hCp0 hCm0
        have hnorm_ge1 : (1 : ℝ) ≤ |Cp| * |Cm| := by
          rw [← abs_mul, hnorm, ← Int.cast_abs]
          have hNu_abs : (1 : ℤ) ≤ |Nu| := by
            rcases le_or_gt 0 Nu with h0 | h0
            · rw [abs_of_nonneg h0]; omega
            · rw [abs_of_neg h0]; omega
          exact_mod_cast hNu_abs
        have hCm_ub : |Cm| ≤ 2 * ((H : ℝ) + 1) ^ 2 := by
          have hu0_r : |(u 0 : ℝ)| ≤ (H : ℝ) := by exact_mod_cast hu0_b
          have hu1_r : |(u 1 : ℝ)| ≤ (H : ℝ) := by exact_mod_cast hu1_b
          have ha1_r : |(a1 : ℝ)| ≤ (H : ℝ) := by exact_mod_cast ha1_b
          have h1 : |2 * (u 1 : ℝ) - (a1 : ℝ) * (u 0 : ℝ) - (u 0 : ℝ) * s| ≤
              |2 * (u 1 : ℝ) - (a1 : ℝ) * (u 0 : ℝ)| + |(u 0 : ℝ) * s| := abs_sub _ _
          have h2 : |2 * (u 1 : ℝ) - (a1 : ℝ) * (u 0 : ℝ)| ≤
              |2 * (u 1 : ℝ)| + |(a1 : ℝ) * (u 0 : ℝ)| := abs_sub _ _
          rw [abs_mul, abs_of_nonneg hs_pos.le] at h1
          rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at h2
          have h3 : |(a1 : ℝ)| * |(u 0 : ℝ)| ≤ (H : ℝ) * (H : ℝ) :=
            mul_le_mul ha1_r hu0_r (abs_nonneg _) (Nat.cast_nonneg H)
          have h4 : |(u 0 : ℝ)| * s ≤ (H : ℝ) * ((H : ℝ) + 2) :=
            mul_le_mul hu0_r hs_le hs_pos.le (Nat.cast_nonneg H)
          dsimp [Cm]
          linarith [Nat.cast_nonneg (α := ℝ) H]
        have hCm_sq : |Cm| ^ 2 ≤ 4 * ((H : ℝ) + 1) ^ 4 := by
          calc |Cm| ^ 2 ≤ (2 * ((H : ℝ) + 1) ^ 2) ^ 2 :=
                pow_le_pow_left₀ (abs_nonneg Cm) hCm_ub 2
            _ = 4 * ((H : ℝ) + 1) ^ 4 := by ring
        -- Gap bound: |β| * (1 + 1 / (2 * (H + 1)^2)) ≤ α
        let D2 : ℝ := 2 * ((H : ℝ) + 1) ^ 2
        have hD2_pos : 0 < D2 := by dsimp [D2]; positivity
        have hα_gap : |β| * (1 + 1 / D2) ≤ α := by
          have hsum_ub : α + |β| ≤ 2 * ((H : ℝ) + 1) := by linarith
          have hdiff_lb : 1 ≤ (α - |β|) * (2 * ((H : ℝ) + 1)) := by
            have hid : (α - |β|) * (α + |β|) = α ^ 2 - |β| ^ 2 := by ring
            have h1 : 1 ≤ (α - |β|) * (α + |β|) := by linarith
            refine h1.trans ?_
            exact mul_le_mul_of_nonneg_left hsum_ub (by linarith)
          have hmul_H : |β| ≤ (α - |β|) * D2 := by
            calc |β| ≤ (H : ℝ) + 1 := hβ_le
              _ = 1 * ((H : ℝ) + 1) := (one_mul _).symm
              _ ≤ ((α - |β|) * (2 * ((H : ℝ) + 1))) * ((H : ℝ) + 1) :=
                  mul_le_mul_of_nonneg_right hdiff_lb (by positivity)
              _ = (α - |β|) * D2 := by dsimp [D2]; ring
          have hmul_α : |β| * (1 + 1 / D2) * D2 ≤ α * D2 := by
            have hl : |β| * (1 + 1 / D2) * D2 = |β| * D2 + |β| := by
              field_simp [hD2_pos.ne']
            rw [hl]
            linarith
          exact le_of_mul_le_mul_right hmul_α hD2_pos
        have hpow_gap : |β| ^ m * (1 + (m : ℝ) * (1 / D2)) ≤ α ^ m := by
          calc |β| ^ m * (1 + (m : ℝ) * (1 / D2))
              ≤ |β| ^ m * (1 + 1 / D2) ^ m :=
                mul_le_mul_of_nonneg_left (bernoulli_real (by positivity) m) (by positivity)
            _ = (|β| * (1 + 1 / D2)) ^ m := (mul_pow _ _ _).symm
            _ ≤ α ^ m := pow_le_pow_left₀ (by positivity) hα_gap m
        have hm_r : 8 * ((H : ℝ) + 1) ^ 6 + 1 ≤ (m : ℝ) := by
          have : ((8 * (H + 1) ^ 6 + 1 : ℕ) : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hm
          push_cast at this
          exact this
        have hbern_gt : 4 * ((H : ℝ) + 1) ^ 4 < 1 + (m : ℝ) * (1 / D2) := by
          rw [lt_iff_lt_of_le_iff_le (Iff.refl _)]
          have hmul_D2 : 4 * ((H : ℝ) + 1) ^ 4 * D2 < (1 + (m : ℝ) * (1 / D2)) * D2 := by
            have hr : (1 + (m : ℝ) * (1 / D2)) * D2 = D2 + (m : ℝ) := by
              field_simp [hD2_pos.ne']
            have hl : 4 * ((H : ℝ) + 1) ^ 4 * D2 = 8 * ((H : ℝ) + 1) ^ 6 := by
              dsimp [D2]; ring
            rw [hr, hl]
            linarith
          exact lt_of_mul_lt_mul_right hmul_D2 hD2_pos.le
        have hprod_lt : (|Cm| * |β| ^ m) * |Cm| < (|Cp| * α ^ m) * |Cm| := by
          calc (|Cm| * |β| ^ m) * |Cm|
              = |Cm| ^ 2 * |β| ^ m := by ring
            _ ≤ (4 * ((H : ℝ) + 1) ^ 4) * |β| ^ m :=
                mul_le_mul_of_nonneg_right hCm_sq (by positivity)
            _ < (1 + (m : ℝ) * (1 / D2)) * |β| ^ m :=
                mul_lt_mul_of_pos_right hbern_gt (pow_pos hβ_abs_pos m)
            _ = 1 * (|β| ^ m * (1 + (m : ℝ) * (1 / D2))) := by ring
            _ ≤ (|Cp| * |Cm|) * α ^ m :=
                mul_le_mul hnorm_ge1 hpow_gap (by positivity) (by positivity)
            _ = (|Cp| * α ^ m) * |Cm| := by ring
        exact lt_of_mul_lt_mul_right hprod_lt (abs_nonneg Cm)
    by_cases hCp_pos : 0 < Cp
    · left
      intro m hm
      have hd := hdom m hm
      rw [abs_of_pos hCp_pos] at hd
      have hle : Cm * β ^ m ≤ |Cm * β ^ m| := le_abs_self _
      have h2s : 0 < 2 * s * (u m : ℝ) := by
        rw [hbinet m]
        linarith
      have hum_pos : (0 : ℝ) < (u m : ℝ) := by
        by_contra hnp
        have : 2 * s * (u m : ℝ) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (by positivity) (not_lt.mp hnp)
        linarith
      exact_mod_cast hum_pos
    · right; left
      have hCp_neg : Cp < 0 := lt_of_le_of_ne (not_lt.mp hCp_pos) hCp0
      intro m hm
      have hd := hdom m hm
      rw [abs_of_neg hCp_neg] at hd
      have hle : -(Cm * β ^ m) ≤ |Cm * β ^ m| := neg_le_abs _
      have h2s : 2 * s * (u m : ℝ) < 0 := by
        rw [hbinet m]
        linarith
      have hum_neg : (u m : ℝ) < 0 := by
        by_contra hnn
        have : 0 ≤ 2 * s * (u m : ℝ) :=
          mul_nonneg (by positivity) (not_lt.mp hnn)
        linarith
      exact_mod_cast hum_neg

end TruthMines.SkolemBinaryRecurrencePositivityAndZeroBounds
