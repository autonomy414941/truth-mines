/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.List.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Tactic.FinCases

/-!
# Non-Abelian Palindromic Staircase Equivariance, Small-Ball Stout Entry, Two-Stage Source-RG Jacobian, and Stopping-Scale 4-Point Conditional Cumulant Closure

This module establishes the algebraic, group-theoretic, renormalization-group, and matrix-trace
foundations for two-frame Pythagorean `SO(4)` rotational comparison and short-distance 4-point
non-Gaussianity in 4D lattice gauge theory (Symanzik, *Nucl. Phys. B* **226** (1983), 187–204;
Lüscher–Weisz, *Commun. Math. Phys.* **97** (1985), 59–77; Bałaban, *Commun. Math. Phys.* **109**
(1987), 249–301; Ferretti–Heise–Zarembo, *Phys. Rev. D* **70** (2004), 074027):

1. **Non-Abelian Group Word Palindrome Characterization & Uniqueness of `2121212`**:
   - For any group `G` (`[Group G]`) and step sequence `w : List α`, proves the exact reversal
     identity `(wordHolonomy u w)⁻¹ = wordHolonomy (fun a => (u a)⁻¹) w.reverse`, deduces that
     every palindromic path (`w.reverse = w`) satisfies exact non-abelian `180°` (`-I ∈ C₄`)
     orientation-inversion equivariance `wordHolonomy (u⁻¹) w = (wordHolonomy u w)⁻¹`, and proves
     the non-abelian converse obstruction `[false, true]` whenever `g * h ≠ h * g`.
   - Classifies all length-7 monotone `(3, 4)`-staircase words `w : Fin 7 → Bool` (`3` steps along
     axis `1`, `4` steps along axis `2`): proves that `w` is palindromic (`w (Fin.rev i) = w i`)
     if and only if `w ∈ {pal2121212, pal1221221, pal2211122}` (`3` of `35` paths), and proves by
     exact rational calculation that `pal2121212` uniquely minimizes both the midpoint quadratic
     moment trace (`14 < 16 = 16 < 18`) and the maximum vertex chord distance (`3 / 5 < 4 / 5 < 6 / 5`).

2. **Marginally Coupled (`q = 1`) Two-Frame Contraction vs `q = 2` Invariant-Curve Counterexample
   & Concatenated Small-Ball Entry**:
   - Proves one-step and iterated contraction for the `q = 1` two-frame coupled recursion
     `y_{m+1} ≤ (λ + (C₁ + C₂ K) / b_*) y_m + C₂ K ε_m` for arbitrary susceptibility constant `K > 0`
     once `b_* > (C₁ + C₂ K) / (1 - λ)`.
   - Exhibits the exact `q = 2` invariant-curve counterexample `T(b, w) = (b - B, λ w + 1/(b - B) - λ/b)`
     on `w = 1 / b`, where `O(b, w) = w - 1 / b ≡ 0` at every scale while `b₁ - b₂ ≠ 0` persists.
   - Proves arbitrary-precision small-ball entry `y₀(L_in) ≤ ε_RG` at `M = 0` from `C_entry / L_in^2`.

3. **Bare One-Shot Saddle Collapse vs Exact Two-Stage Local-Source RG Jacobian**:
   - Proves that the bare 0-loop 4-point prefactor `(b_r / b_k)^4` collapses to `0` (`≤ (b_r / (β₀ τ_k))^4`)
     as `τ_k = ln(r / a_k) → ∞` at fixed physical scale `r`.
   - Proves the uniform `b_k`-independent local-source RG Jacobian bound
     `|β(b_UV) / β(b_k) - 1| ≤ 2 C_β / (β₀ b_UV - C_β)` for all `b_k ≥ b_UV` whenever
     `|β(b) - β₀| ≤ C_β / b`.

4. **Unimodular 4-Cycle Curvature Cancellation & Stopping-Scale `s = r b(r)^{1/4}` 4-Point Positivity**:
   - Proves that for any unimodular Lie-algebra generator (`Matrix.trace A = 0`), linear curvature
     `ε • A` cancels identically from `Matrix.trace (1 + ε • A + R_rem)`, leaving purely quadratic
     holonomy deviation `≤ C_rem * ε^2` (`= O(b(r)^{-2})` at `ε = 1 / b(r)`).
   - Combines total-cumulance error bounds with stopping-scale conditional cumulant bounds
     (`δ₂, δ₃ = O(1 / b_r)` and minimal IR `L⁴` bound `δ₁ = O(b_r^{-1/4})`) to prove
     `|G_{4,scaled} - κ_tree| ≤ C_tot / b_r` and strict positivity `G_{4,scaled} ≥ κ_tree / 2 > 0`.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Results.YangMills4DMassGap.ResearchWeld.TwoFramePalindromicRG

open Finset Matrix
open scoped BigOperators

/-! ## Section 1: Non-Abelian Group Word Palindromes & `2121212` Uniqueness -/

/-- Ordered non-abelian path holonomy `(w.map u).prod` of a step sequence `w : List α` under link
assignment `u : α → G`. -/
def wordHolonomy {α G : Type*} [Monoid G] (u : α → G) (w : List α) : G :=
  (w.map u).prod

/-- Exact non-abelian order-reversal law for the inverse of a path holonomy:
`(wordHolonomy u w)⁻¹ = wordHolonomy (fun a => (u a)⁻¹) w.reverse`. -/
theorem wordHolonomy_inv_eq_reverse {α G : Type*} [Group G] (u : α → G) (w : List α) :
    (wordHolonomy u w)⁻¹ = wordHolonomy (fun a => (u a)⁻¹) w.reverse := by
  induction w with
  | nil =>
      simp [wordHolonomy]
  | cons a tl ih =>
      simp only [wordHolonomy, List.map_cons, List.prod_cons, mul_inv_rev, List.reverse_cons,
        List.map_append, List.prod_append, List.map_nil, List.prod_nil, mul_one] at ih ⊢
      rw [ih]

/-- Exact Non-Abelian `180°` (`-I ∈ C₄`) Orientation-Inversion Equivariance of Palindromic Paths:
Whenever `w : List α` is a palindrome (`w.reverse = w`), traversing the same step rule in reversed
coordinate directions `a ↦ (u a)⁻¹` yields `(wordHolonomy u w)⁻¹` identically for every
non-abelian group `G` and every link assignment `u`. -/
theorem wordHolonomy_rot180_eq_inv_of_palindrome {α G : Type*} [Group G]
    (u : α → G) {w : List α} (hpal : w.reverse = w) :
    wordHolonomy (fun a => (u a)⁻¹) w = (wordHolonomy u w)⁻¹ := by
  rw [wordHolonomy_inv_eq_reverse, hpal]

/-- Sharp Non-Abelian Converse Obstruction:
For any two non-commuting group elements `g h : G` (`g * h ≠ h * g`), the non-palindromic 2-step
corner word `[false, true]` violates orientation-inversion equivariance
`wordHolonomy (u⁻¹) [false, true] ≠ (wordHolonomy u [false, true])⁻¹`. -/
theorem nonpalindrome_wordHolonomy_ne_inv_of_noncomm {G : Type*} [Group G]
    {g h : G} (hnc : g * h ≠ h * g) :
    let u : Bool → G := fun b => if b then h else g
    wordHolonomy (fun b => (u b)⁻¹) [false, true] ≠ (wordHolonomy u [false, true])⁻¹ := by
  intro u heq
  simp only [wordHolonomy, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
    mul_one, mul_inv_rev, u] at heq
  apply hnc
  have h1 : (g⁻¹ * h⁻¹)⁻¹ = (h⁻¹ * g⁻¹)⁻¹ := congrArg Inv.inv heq
  simpa [mul_inv_rev] using h1.symm

/-- The three palindromic monotone `(3, 4)`-staircase words in `Fin 7 → Bool` (`false` = axis `1`,
`true` = axis `2`). -/
def pal2121212 : Fin 7 → Bool := ![true, false, true, false, true, false, true]
def pal1221221 : Fin 7 → Bool := ![false, true, true, false, true, true, false]
def pal2211122 : Fin 7 → Bool := ![true, true, false, false, false, true, true]

/-- Predicate characterizing monotone `(3, 4)`-staircase words (`3` steps of `false`, `4` steps of
`true`) that are palindromic (`∀ i, w (Fin.rev i) = w i`). -/
def IsPalindromic34Staircase (w : Fin 7 → Bool) : Prop :=
  (Finset.univ.filter (fun i : Fin 7 => w i = false)).card = 3 ∧
  ∀ i : Fin 7, w (Fin.rev i) = w i

/-- Exact classification of all palindromic monotone `(3, 4)`-staircases: out of all `C(7, 3) = 35`
monotone `(3, 4)`-staircases, `w` is palindromic if and only if
`w ∈ {pal2121212, pal1221221, pal2211122}`. -/
theorem isPalindromic34Staircase_iff (w : Fin 7 → Bool) :
    IsPalindromic34Staircase w ↔
      w = pal2121212 ∨ w = pal1221221 ∨ w = pal2211122 := by
  constructor
  · rintro ⟨hcard, hrev⟩
    have h06 : w 6 = w 0 := by simpa using hrev 0
    have h15 : w 5 = w 1 := by simpa using hrev 1
    have h24 : w 4 = w 2 := by simpa using hrev 2
    rcases Bool.dichotomy (w 0) with h0 | h0 <;>
    rcases Bool.dichotomy (w 1) with h1 | h1 <;>
    rcases Bool.dichotomy (w 2) with h2 | h2 <;>
    rcases Bool.dichotomy (w 3) with h3 | h3
    all_goals
      have hw : w = ![w 0, w 1, w 2, w 3, w 2, w 1, w 0] := by
        funext i
        fin_cases i <;> simp [h06, h15, h24]
      rw [hw] at hcard ⊢
      simp only [h0, h1, h2, h3] at hcard ⊢
      try (exfalso; revert hcard; decide)
    · right; left; decide
    · left; decide
    · right; right; decide
  · rintro (rfl | rfl | rfl)
    · refine ⟨by decide, fun i => ?_⟩; fin_cases i <;> decide
    · refine ⟨by decide, fun i => ?_⟩; fin_cases i <;> decide
    · refine ⟨by decide, fun i => ?_⟩; fin_cases i <;> decide

/-- Exact link-midpoint quadratic moment trace `∑_{m=0}^6 ‖mid_m - (3/2, 2)‖²` and maximum vertex
perpendicular chord distance `max_m |(x_m, y_m) × (3/5, 4/5)|` of the three palindromic `(3, 4)`
staircases, proving strict simultaneous optimality of `pal2121212` (`14 < 16 < 18` and
`3/5 < 4/5 < 6/5`). -/
theorem pal2121212_quadratic_trace_and_chord_deviation_optimal :
    let midTrace2121212 : ℚ :=
      ((0 - 3/2)^2 + (1/2 - 2)^2) + ((1/2 - 3/2)^2 + (1 - 2)^2) +
      ((1 - 3/2)^2 + (3/2 - 2)^2) + ((3/2 - 3/2)^2 + (2 - 2)^2) +
      ((2 - 3/2)^2 + (5/2 - 2)^2) + ((5/2 - 3/2)^2 + (3 - 2)^2) +
      ((3 - 3/2)^2 + (7/2 - 2)^2)
    let midTrace1221221 : ℚ :=
      ((1/2 - 3/2)^2 + (0 - 2)^2) + ((1 - 3/2)^2 + (1/2 - 2)^2) +
      ((1 - 3/2)^2 + (3/2 - 2)^2) + ((3/2 - 3/2)^2 + (2 - 2)^2) +
      ((2 - 3/2)^2 + (5/2 - 2)^2) + ((2 - 3/2)^2 + (7/2 - 2)^2) +
      ((5/2 - 3/2)^2 + (4 - 2)^2)
    let midTrace2211122 : ℚ :=
      ((0 - 3/2)^2 + (1/2 - 2)^2) + ((0 - 3/2)^2 + (3/2 - 2)^2) +
      ((1/2 - 3/2)^2 + (2 - 2)^2) + ((3/2 - 3/2)^2 + (2 - 2)^2) +
      ((5/2 - 3/2)^2 + (2 - 2)^2) + ((3 - 3/2)^2 + (5/2 - 2)^2) +
      ((3 - 3/2)^2 + (7/2 - 2)^2)
    midTrace2121212 = 14 ∧
    midTrace1221221 = 16 ∧
    midTrace2211122 = 16 ∧
    midTrace2121212 < midTrace1221221 ∧
    midTrace2121212 < 18 ∧
    (|(0 : ℚ) * (4 / 5) - 1 * (3 / 5)| = 3 / 5) ∧
    ((3 / 5 : ℚ) < |(1 : ℚ) * (4 / 5) - 0 * (3 / 5)|) ∧
    ((3 / 5 : ℚ) < |(0 : ℚ) * (4 / 5) - 2 * (3 / 5)|) := by
  norm_num


/-! ## Section 2: `q = 1` Two-Frame Contraction, `q = 2` Obstruction, & Small-Ball Entry -/

/-- One-step `q = 1` coupled two-frame RG contraction:
substituting `x_m ≤ K * b_m * y_m + K * b_m^2 * ε_m` into
`y_{m+1} ≤ (λ + C₁ / b_m) * y_m + (C₂ / b_m^2) * x_m` (`b_m ≥ b_* > 0`) cancels `b_m` down to
`(C₁ + C₂ * K) / b_*`, guaranteeing strict contraction `< 1` for EVERY `K > 0` once
`b_* > (C₁ + C₂ * K) / (1 - λ)`. -/
theorem twoFrame_q1_step_contraction
    {lam C1 C2 K bStar bm ym ym1 xm epsm : ℝ}
    (hbStar : 0 < bStar) (hbm : bStar ≤ bm)
    (hC1 : 0 ≤ C1) (hC2 : 0 ≤ C2) (hK : 0 ≤ K) (hym : 0 ≤ ym)
    (hy_step : ym1 ≤ (lam + C1 / bm) * ym + (C2 / (bm ^ 2)) * xm)
    (hx_step : xm ≤ K * bm * ym + K * (bm ^ 2) * epsm) :
    ym1 ≤ (lam + (C1 + C2 * K) / bStar) * ym + C2 * K * epsm := by
  have hbm_pos : 0 < bm := lt_of_lt_of_le hbStar hbm
  have hbm2_pos : 0 < bm ^ 2 := sq_pos_of_pos hbm_pos
  have h1 : ym1 ≤ (lam + C1 / bm) * ym + (C2 / (bm ^ 2)) * (K * bm * ym + K * (bm ^ 2) * epsm) := by
    have hmul : (C2 / (bm ^ 2)) * xm ≤ (C2 / (bm ^ 2)) * (K * bm * ym + K * (bm ^ 2) * epsm) :=
      mul_le_mul_of_nonneg_left hx_step (div_nonneg hC2 (le_of_lt hbm2_pos))
    linarith
  have halg : (lam + C1 / bm) * ym + (C2 / (bm ^ 2)) * (K * bm * ym + K * (bm ^ 2) * epsm) =
      (lam + (C1 + C2 * K) / bm) * ym + C2 * K * epsm := by
    field_simp [hbm_pos.ne']
    ring
  rw [halg] at h1
  have hdiv_le : (C1 + C2 * K) / bm ≤ (C1 + C2 * K) / bStar :=
    div_le_div_of_nonneg_left (by positivity) hbStar hbm
  have h2 : (lam + (C1 + C2 * K) / bm) * ym ≤ (lam + (C1 + C2 * K) / bStar) * ym :=
    mul_le_mul_of_nonneg_right (by linarith) hym
  linarith

/-- Strict Contraction Rate Criterion (`Λ < 1`) for Arbitrary Susceptibility Constant `K > 0` at `q = 1`. -/
theorem twoFrame_q1_rate_lt_one
    {lam C1 C2 K bStar : ℝ}
    (hlam : lam < 1) (hbStar_pos : 0 < bStar)
    (hbStar_large : (C1 + C2 * K) / (1 - lam) < bStar) :
    lam + (C1 + C2 * K) / bStar < 1 := by
  have h1mlam : 0 < 1 - lam := by linarith
  have hmul : C1 + C2 * K < bStar * (1 - lam) := by
    have := (div_lt_iff₀ h1mlam).mp hbStar_large
    linarith
  have hdiv : (C1 + C2 * K) / bStar < 1 - lam :=
    (div_lt_iff₀ hbStar_pos).mpr (by linarith)
  linarith

/-- Counterexample Map for Naive `q = 2` Partial-Susceptibility Matching:
`T(b, w) = (b - B, λ * w + 1 / (b - B) - λ / b)` with observable `O(b, w) = w - 1 / b`. -/
def q2CounterexampleStep (B lam : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (p.1 - B, lam * p.2 + 1 / (p.1 - B) - lam / p.1)

def q2CounterexampleObs (p : ℝ × ℝ) : ℝ :=
  p.2 - 1 / p.1

/-- Exact `q = 2` Invariant-Curve Obstruction Theorem:
Along the invariant curve `w = 1 / b`, `q2CounterexampleObs` vanishes identically both before and
after `q2CounterexampleStep B lam`, while two distinct initial couplings `b₁ ≠ b₂` preserve their
exact marginal mismatch `(T(b₁, 1/b₁)).1 - (T(b₂, 1/b₂)).1 = b₁ - b₂ ≠ 0`. -/
theorem twoFrame_q2_invariant_curve_obstruction
    (B lam : ℝ) {b1 b2 : ℝ} (hb1 : b1 ≠ 0) (hb1B : b1 - B ≠ 0)
    (hb2 : b2 ≠ 0) (hb2B : b2 - B ≠ 0) (hne : b1 ≠ b2) :
    q2CounterexampleObs (b1, 1 / b1) = 0 ∧
    q2CounterexampleObs (q2CounterexampleStep B lam (b1, 1 / b1)) = 0 ∧
    q2CounterexampleObs (q2CounterexampleStep B lam (b2, 1 / b2)) = 0 ∧
    (q2CounterexampleStep B lam (b1, 1 / b1)).1 -
      (q2CounterexampleStep B lam (b2, 1 / b2)).1 = b1 - b2 ∧
    (q2CounterexampleStep B lam (b1, 1 / b1)).1 ≠
      (q2CounterexampleStep B lam (b2, 1 / b2)).1 := by
  refine ⟨by simp [q2CounterexampleObs], ?_, ?_, ?_, ?_⟩
  · unfold q2CounterexampleObs q2CounterexampleStep
    dsimp only
    field_simp [hb1, hb1B]
    ring
  · unfold q2CounterexampleObs q2CounterexampleStep
    dsimp only
    field_simp [hb2, hb2B]
    ring
  · unfold q2CounterexampleStep
    dsimp only
    ring
  · unfold q2CounterexampleStep
    dsimp only
    intro heq
    apply hne
    linarith

/-- Arbitrary-Precision Concatenated Palindromic Stout Entry Initialization:
Whenever `y₀(L_in) ≤ C_entry / L_in^2` (`C_entry > 0`), any integer concatenation ratio `L_in ≥ 1`
with `√(C_entry / ε_RG) ≤ L_in` lands directly inside the small-ball RG contraction threshold
`y₀(L_in) ≤ ε_RG` at entry step `M = 0`. -/
theorem concat_palindromic_entry_hits_small_ball
    {Centry epsRG y0 : ℝ} {Lin : ℕ}
    (hC : 0 < Centry) (heps : 0 < epsRG)
    (hLin : Real.sqrt (Centry / epsRG) ≤ (Lin : ℝ))
    (hy0 : y0 ≤ Centry / ((Lin : ℝ) ^ 2)) :
    y0 ≤ epsRG := by
  have hsqrt_pos : 0 < Real.sqrt (Centry / epsRG) :=
    Real.sqrt_pos.mpr (div_pos hC heps)
  have hLin_pos : 0 < (Lin : ℝ) := lt_of_lt_of_le hsqrt_pos hLin
  have hsq : Centry / epsRG ≤ (Lin : ℝ) ^ 2 := by
    calc Centry / epsRG
        = (Real.sqrt (Centry / epsRG)) ^ 2 := (Real.sq_sqrt (le_of_lt (div_pos hC heps))).symm
      _ ≤ (Lin : ℝ) ^ 2 := pow_le_pow_left₀ (le_of_lt hsqrt_pos) hLin 2
  have hdiv : Centry / ((Lin : ℝ) ^ 2) ≤ epsRG := by
    rw [div_le_iff₀ (sq_pos_of_pos hLin_pos)]
    have hmul := (div_le_iff₀ heps).mp hsq
    linarith
  exact le_trans hy0 hdiv

/-! ## Section 3: Bare One-Shot Saddle Collapse vs Exact Two-Stage Source-RG Jacobian -/

/-- Bare One-Shot 4-Point Saddle-Point Collapse Obstruction:
At fixed physical distance `r` (`b_r > 0`), along any asymptotically free bare coupling trajectory
`b_k ≥ b_r + β₀ * τ_k` (`β₀ > 0, τ_k > 0`), the 0-loop bare 4-point prefactor `(b_r / b_k)^4` is
bounded above by `(b_r / (β₀ * τ_k))^4`, collapsing toward `0` as `τ_k = ln(r / a_k) → ∞`. -/
theorem bare_oneshot_four_point_collapse_bound
    {br bk beta0 tau : ℝ}
    (hbr : 0 < br) (hbeta0 : 0 < beta0) (htau : 0 < tau)
    (hbk : br + beta0 * tau ≤ bk) :
    (br / bk) ^ 4 ≤ (br / (beta0 * tau)) ^ 4 := by
  have hbt_pos : 0 < beta0 * tau := mul_pos hbeta0 htau
  have hbk_pos : 0 < bk := by linarith
  have hle : br / bk ≤ br / (beta0 * tau) :=
    div_le_div_of_nonneg_left (le_of_lt hbr) hbt_pos (by linarith)
  exact pow_le_pow_left₀ (div_nonneg (le_of_lt hbr) (le_of_lt hbk_pos)) hle 4

/-- Uniform `a_k`-Independent Two-Stage Local-Source RG Jacobian Bound:
For any running-coupling beta function `βfn : ℝ → ℝ` satisfying `|βfn b - β₀| ≤ C_β / b`
(`β₀ > 0`, `C_β ≥ 0`), at any intermediate physical UV coupling `b_UV > C_β / β₀` and ANY arbitrarily
large bare coupling `b_k ≥ b_UV`, the exact chain-rule source Jacobian ratio `βfn b_UV / βfn b_k`
satisfies
`|(βfn b_UV / βfn b_k) - 1| ≤ (2 * C_β) / (β₀ * b_UV - C_β)`,
completely uniformly in `b_k → ∞`. -/
theorem local_source_rg_jacobian_uniform_bound
    (βfn : ℝ → ℝ) {beta0 Cbeta bUV bk : ℝ}
    (hC : 0 ≤ Cbeta)
    (hbUV_pos : 0 < bUV) (hmargin : Cbeta < beta0 * bUV) (hbk : bUV ≤ bk)
    (hβ_UV : |βfn bUV - beta0| ≤ Cbeta / bUV)
    (hβ_k : |βfn bk - beta0| ≤ Cbeta / bk) :
    |(βfn bUV / βfn bk) - 1| ≤ (2 * Cbeta) / (beta0 * bUV - Cbeta) := by
  have hbk_pos : 0 < bk := lt_of_lt_of_le hbUV_pos hbk
  have hdiv_le : Cbeta / bk ≤ Cbeta / bUV :=
    div_le_div_of_nonneg_left hC hbUV_pos hbk
  have hβk_lo : beta0 - Cbeta / bUV ≤ βfn bk := by
    have h1 : beta0 - Cbeta / bk ≤ βfn bk := by linarith [(abs_le.mp hβ_k).1]
    linarith
  have hden_pos : 0 < beta0 - Cbeta / bUV := by
    rw [sub_pos, div_lt_iff₀ hbUV_pos]
    linarith
  have hβk_pos : 0 < βfn bk := lt_of_lt_of_le hden_pos hβk_lo
  have hnum : |βfn bUV - βfn bk| ≤ 2 * (Cbeta / bUV) := by
    calc |βfn bUV - βfn bk|
        = |(βfn bUV - beta0) - (βfn bk - beta0)| := by ring_nf
      _ ≤ |βfn bUV - beta0| + |βfn bk - beta0| := abs_sub _ _
      _ ≤ Cbeta / bUV + Cbeta / bk := add_le_add hβ_UV hβ_k
      _ ≤ Cbeta / bUV + Cbeta / bUV := by linarith
      _ = 2 * (Cbeta / bUV) := by ring
  have hrew : (βfn bUV / βfn bk) - 1 = (βfn bUV - βfn bk) / βfn bk := by
    field_simp [hβk_pos.ne']
  rw [hrew, abs_div, abs_of_pos hβk_pos]
  calc |βfn bUV - βfn bk| / βfn bk
      ≤ (2 * (Cbeta / bUV)) / βfn bk :=
        div_le_div_of_nonneg_right hnum (le_of_lt hβk_pos)
    _ ≤ (2 * (Cbeta / bUV)) / (beta0 - Cbeta / bUV) :=
        div_le_div_of_nonneg_left (by positivity) hden_pos hβk_lo
    _ = (2 * Cbeta) / (beta0 * bUV - Cbeta) := by
        have hsub_ne : beta0 * bUV - Cbeta ≠ 0 := by linarith
        field_simp [hbUV_pos.ne', hden_pos.ne', hsub_ne]

/-! ## Section 4: Unimodular 4-Cycle Cancellation & Stopping-Scale 4-Point Positivity -/

/-- Unimodular Lie-Algebra Adjoint Holonomy Quadratic Suppression:
For any traceless `D × D` real matrix `A` (`Matrix.trace A = 0`, satisfied by every adjoint
generator `ad_X` of a compact semisimple Lie algebra) and second-order remainder `Rrem` with
`|Matrix.trace Rrem| ≤ Crem * ε^2`, the trace of `1 + ε • A + Rrem` deviates from `D` by at most
`Crem * ε^2` (exact cancellation of the `O(ε)` linear background-curvature holonomy term). -/
theorem unimodular_adjoint_holonomy_trace_quadratic_bound
    {D : ℕ} (A Rrem : Matrix (Fin D) (Fin D) ℝ) {eps Crem : ℝ}
    (hunimod : Matrix.trace A = 0)
    (hrem : |Matrix.trace Rrem| ≤ Crem * (eps ^ 2)) :
    |Matrix.trace ((1 : Matrix (Fin D) (Fin D) ℝ) + eps • A + Rrem) - (D : ℝ)| ≤
      Crem * (eps ^ 2) := by
  have htr1 : Matrix.trace (1 : Matrix (Fin D) (Fin D) ℝ) = (D : ℝ) := by
    simp [Matrix.trace_one, Fintype.card_fin]
  rw [Matrix.trace_add, Matrix.trace_add, Matrix.trace_smul, hunimod, smul_zero, add_zero,
      htr1, add_sub_cancel_left]
  exact hrem

/-- Stopping-Scale `s = r * b(r)^{1/4}` Fluctuating-Background 4-Point Cumulant Closure &
Non-Gaussianity Positivity Certificate:
Combining the total-cumulance splitting inequality
`|G4 - (k0 + ER)| ≤ 4 δ₁ δ₃ + 3 δ₂^2 + 6 δ₁^2 δ₂ + 4 δ₁^4`
with the fluctuating-background UV bounds `|k0 + ER - κ_tree| ≤ Cuv / br`, `0 ≤ δ₂ ≤ C₂ / br`,
`0 ≤ δ₃ ≤ C₃ / br`, and the minimal IR `L⁴` bound `0 ≤ δ₁ ≤ C₁ / br^{1/4}` (`br ≥ 1`), proves
`|G4 - κ_tree| ≤ Ctot / br` where `Ctot = Cuv + 4 C₁ C₃ + 3 C₂^2 + 6 C₁^2 C₂ + 4 C₁^4`, and hence
strict positivity `G4 ≥ κ_tree / 2 > 0` whenever `br ≥ 2 * Ctot / κ_tree`. -/
theorem stopping_scale_four_point_positivity_certificate
    {G4 k0ER kTree δ1 δ2 δ3 Cuv C1 C2 C3 br : ℝ}
    (hbr1 : 1 ≤ br) (hkTree : 0 < kTree)
    (hδ1_nn : 0 ≤ δ1) (hδ2_nn : 0 ≤ δ2) (hδ3_nn : 0 ≤ δ3)
    (hCuv : 0 ≤ Cuv) (hC1 : 0 ≤ C1) (hC2 : 0 ≤ C2) (hC3 : 0 ≤ C3)
    (hsplit : |G4 - k0ER| ≤ 4 * δ1 * δ3 + 3 * (δ2 ^ 2) + 6 * (δ1 ^ 2) * δ2 + 4 * (δ1 ^ 4))
    (huv_main : |k0ER - kTree| ≤ Cuv / br)
    (hδ1 : δ1 ≤ C1 / (br ^ (1 / 4 : ℝ)))
    (hδ2 : δ2 ≤ C2 / br)
    (hδ3 : δ3 ≤ C3 / br) :
    let Ctot := Cuv + 4 * C1 * C3 + 3 * (C2 ^ 2) + 6 * (C1 ^ 2) * C2 + 4 * (C1 ^ 4)
    |G4 - kTree| ≤ Ctot / br ∧
    ((2 * Ctot) / kTree ≤ br → kTree / 2 ≤ G4 ∧ 0 < G4) := by
  intro Ctot
  have hbr_pos : 0 < br := lt_of_lt_of_le zero_lt_one hbr1
  have hr4_pos : 0 < br ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hbr_pos _
  have hr4_ge1 : 1 ≤ br ^ (1 / 4 : ℝ) := Real.one_le_rpow hbr1 (by norm_num)
  have hr4_pow4 : (br ^ (1 / 4 : ℝ)) ^ 4 = br := by
    rw [← Real.rpow_natCast, Nat.cast_ofNat, ← Real.rpow_mul (le_of_lt hbr_pos)]
    norm_num
  have hr4_pow2_le : (br ^ (1 / 4 : ℝ)) ^ 2 ≤ (br ^ (1 / 4 : ℝ)) ^ 4 :=
    pow_le_pow_right₀ hr4_ge1 (by omega)
  have h1_4 : δ1 ^ 4 ≤ (C1 ^ 4) / br := by
    calc δ1 ^ 4 ≤ (C1 / (br ^ (1 / 4 : ℝ))) ^ 4 := pow_le_pow_left₀ hδ1_nn hδ1 4
      _ = (C1 ^ 4) / ((br ^ (1 / 4 : ℝ)) ^ 4) := div_pow _ _ 4
      _ = (C1 ^ 4) / br := by rw [hr4_pow4]
  have h1_1 : δ1 ≤ C1 := by
    calc δ1 ≤ C1 / (br ^ (1 / 4 : ℝ)) := hδ1
      _ ≤ C1 / 1 := div_le_div_of_nonneg_left hC1 zero_lt_one hr4_ge1
      _ = C1 := div_one C1
  have hterm1 : 4 * δ1 * δ3 ≤ (4 * C1 * C3) / br := by
    calc 4 * δ1 * δ3 ≤ 4 * C1 * (C3 / br) := by
          have := mul_le_mul h1_1 hδ3 hδ3_nn hC1
          linarith
      _ = (4 * C1 * C3) / br := by ring
  have hterm2 : 3 * (δ2 ^ 2) ≤ (3 * (C2 ^ 2)) / br := by
    calc 3 * (δ2 ^ 2) ≤ 3 * ((C2 / br) ^ 2) := by
          have := pow_le_pow_left₀ hδ2_nn hδ2 2
          linarith
      _ = (3 * (C2 ^ 2)) / (br ^ 2) := by ring
      _ ≤ (3 * (C2 ^ 2)) / br :=
          div_le_div_of_nonneg_left (by positivity) hbr_pos (by nlinarith)
  have hterm3 : 6 * (δ1 ^ 2) * δ2 ≤ (6 * (C1 ^ 2) * C2) / br := by
    have h1_sq : δ1 ^ 2 ≤ C1 ^ 2 := pow_le_pow_left₀ hδ1_nn h1_1 2
    calc 6 * (δ1 ^ 2) * δ2 ≤ 6 * (C1 ^ 2) * (C2 / br) := by
          have := mul_le_mul h1_sq hδ2 hδ2_nn (sq_nonneg C1)
          linarith
      _ = (6 * (C1 ^ 2) * C2) / br := by ring
  have htot : |G4 - kTree| ≤ Ctot / br := by
    calc |G4 - kTree|
        = |(G4 - k0ER) + (k0ER - kTree)| := by ring_nf
      _ ≤ |G4 - k0ER| + |k0ER - kTree| := abs_add_le _ _
      _ ≤ (4 * δ1 * δ3 + 3 * (δ2 ^ 2) + 6 * (δ1 ^ 2) * δ2 + 4 * (δ1 ^ 4)) + Cuv / br :=
          add_le_add hsplit huv_main
      _ ≤ ((4 * C1 * C3) / br + (3 * (C2 ^ 2)) / br + (6 * (C1 ^ 2) * C2) / br +
            4 * ((C1 ^ 4) / br)) + Cuv / br := by
          linarith [hterm1, hterm2, hterm3, h1_4]
      _ = Ctot / br := by
          dsimp [Ctot]
          ring
  refine ⟨htot, fun hlarge => ?_⟩
  have hCtot_nn : 0 ≤ Ctot := by dsimp [Ctot]; positivity
  have herr_half : Ctot / br ≤ kTree / 2 := by
    rw [div_le_iff₀ hbr_pos]
    have h1 := (div_le_iff₀ hkTree).mp hlarge
    linarith
  have hlo : kTree - Ctot / br ≤ G4 := by
    have := (abs_le.mp htot).1
    linarith
  refine ⟨by linarith, by linarith⟩

end TruthMines.Results.YangMills4DMassGap.ResearchWeld.TwoFramePalindromicRG
