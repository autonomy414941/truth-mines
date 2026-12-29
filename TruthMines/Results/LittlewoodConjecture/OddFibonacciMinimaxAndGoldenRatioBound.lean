module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Nat.Fib.Basic
public import TruthMines.Results.LittlewoodConjecture.SternBrocotAndExactTwoFifthsSupremum

/-!
# Conditional `2 / (3 + √5)` Uniform Littlewood Upper Bound Under Divergent Convergent Ratios

Moshchevitin (`arXiv:2605.26188v1`, Theorem 1) constructed pairs `(x, y) ∈ ℝ²` satisfying
`L(x, y) ≥ 2 / (3 + √5) = (3 - √5) / 2 ≈ 0.381966`, using rational approximations with odd/even
Fibonacci denominators. While the linearized Cauchy–Schwarz ray-elimination method saturates at
the global finite-scale `Q ≥ 2` supremum `2 / 5 = 0.4`, the exact Stern–Brocot upper bound along
multiples `q = F_{2j - 1} q₁` avoids Cauchy–Schwarz altogether whenever the Stern–Brocot bracket
ratio `q₁ / (q₁ + q₂)` is small.

This module establishes the supporting odd-Fibonacci minimax and small-bracket lemmas and uses
them to prove a conditional golden-ratio upper bound:

1. **Supporting Odd-Fibonacci Simultaneous Minimax Lemma (`∀ r ≥ 1`)**:
   For every `r ≥ 1`,
   `sup_{u ∈ ℝ} min_{1 ≤ j ≤ r} F_{2j - 1} · ‖F_{2j - 1} u‖ = F_{2r - 1} / F_{2r + 1}`,
   attained at `u = F_{2r - 1} / F_{2r + 1}`, with exact geometric decay
   `F_{2r - 1} / F_{2r + 1} - 2 / (3 + √5) = (√5 - 2) · ((3 - √5) / 2)^{r - 1} / F_{2r + 1}`.
2. **Finite-Scale Small-Bracket Fibonacci Bound**:
   For every `Q ≥ 2`, `(x, y) ∈ ℝ²`, and `r ≥ 1`, if the scale-`⌊Q⌋` Stern–Brocot bracket
   `(q₁, q₂)` of `x` satisfies `F_{2r - 1} · q₁ ≤ ⌊Q⌋`, then
   `F_Q(x, y) ≤ (Q / q₂) · (F_{2r - 1} / F_{2r + 1}) ≤ (Q / (⌊Q⌋ + 1 - q₁)) · (F_{2r - 1} / F_{2r + 1})`.
3. **Conditional `2 / (3 + √5)` Upper Bound Under Divergent Convergent Ratios**:
   Whenever either `x` or `y` admits rational approximations `p_n / q_n` (`1 ≤ q_0`, `q_n < q_{n+1}`)
   with `|q_n x - p_n| < 1 / q_{n+1}` and `q_{n+1} / q_n → ∞` (which includes every irrational
   whose continued-fraction partial quotients satisfy `a_n → ∞`),
   `L(x, y) ≤ 2 / (3 + √5) = (3 - √5) / 2`, whose constant coincides numerically with
   Moshchevitin's global lower bound on `ℝ²` (attainment within `HasDivergentConvergentRatios`
   itself is not claimed here).
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.LittlewoodConjecture

theorem goldenLittlewoodConstant_eq :
    goldenLittlewoodConstant = (3 - Real.sqrt 5) / 2 := by
  unfold goldenLittlewoodConstant
  have hsq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hden : (3 : ℝ) + Real.sqrt 5 ≠ 0 := by
    have h0 : 0 ≤ Real.sqrt 5 := Real.sqrt_nonneg 5
    linarith
  rw [div_eq_div_iff hden (by norm_num)]
  nlinarith [hsq]

theorem goldenLittlewoodConstant_quad :
    goldenLittlewoodConstant ^ 2 - 3 * goldenLittlewoodConstant + 1 = 0 := by
  rw [goldenLittlewoodConstant_eq]
  have hsq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  nlinarith [hsq]

theorem goldenLittlewoodConstant_bounds :
    1 / 3 < goldenLittlewoodConstant ∧ goldenLittlewoodConstant < 2 / 5 := by
  rw [goldenLittlewoodConstant_eq]
  have hlow : (11 / 5 : ℝ) < Real.sqrt 5 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 11 / 5)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hhigh : Real.sqrt 5 < (7 / 3 : ℝ) := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 7 / 3)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  constructor <;> linarith

/-- Simultaneous odd-Fibonacci minimax functional:
`oddFibMinimax r u = min_{1 ≤ j ≤ r} F_{2j - 1} · ‖F_{2j - 1} u‖` (`0` when `r = 0`). -/
noncomputable def oddFibMinimax (r : ℕ) (u : ℝ) : ℝ :=
  if hr : 1 ≤ r then
    (Finset.Icc 1 r).inf' (Finset.nonempty_Icc.mpr hr)
      (fun j => (Nat.fib (2 * j - 1) : ℝ) * nearestIntDist ((Nat.fib (2 * j - 1) : ℝ) * u))
  else 0

theorem oddFibMinimax_le_of_mem {r j : ℕ} (hj1 : 1 ≤ j) (hjr : j ≤ r) (u : ℝ) :
    oddFibMinimax r u ≤
      (Nat.fib (2 * j - 1) : ℝ) * nearestIntDist ((Nat.fib (2 * j - 1) : ℝ) * u) := by
  have hr : 1 ≤ r := hj1.trans hjr
  simp only [oddFibMinimax, hr, ↓reduceDIte]
  exact Finset.inf'_le _ (Finset.mem_Icc.mpr ⟨hj1, hjr⟩)

theorem oddFibMinimax_nearestIntDist (r : ℕ) (u : ℝ) :
    oddFibMinimax r (nearestIntDist u) = oddFibMinimax r u := by
  have hmul : ∀ m : ℕ, nearestIntDist ((m : ℝ) * nearestIntDist u) =
      nearestIntDist ((m : ℝ) * u) := by
    intro m
    unfold nearestIntDist
    by_cases h : 0 ≤ u - (round u : ℝ)
    · rw [abs_of_nonneg h]
      have hid : (m : ℝ) * (u - (round u : ℝ)) = (m : ℝ) * u - ((m * round u : ℤ) : ℝ) := by
        push_cast; ring
      change nearestIntDist ((m : ℝ) * (u - (round u : ℝ))) = nearestIntDist ((m : ℝ) * u)
      rw [hid, nearestIntDist_sub_int]
    · rw [abs_of_neg (not_le.mp h)]
      have hid : (m : ℝ) * -(u - (round u : ℝ)) = -((m : ℝ) * u - ((m * round u : ℤ) : ℝ)) := by
        push_cast; ring
      change nearestIntDist ((m : ℝ) * -(u - (round u : ℝ))) = nearestIntDist ((m : ℝ) * u)
      rw [hid, nearestIntDist_neg, nearestIntDist_sub_int]
  unfold oddFibMinimax
  split_ifs with hr
  · refine Finset.inf'_congr (Finset.nonempty_Icc.mpr hr) rfl ?_
    intro j _
    rw [hmul]
  · rfl

private theorem fib_odd_pos (k : ℕ) : 1 ≤ Nat.fib (2 * k + 1) := by
  induction k with
  | zero => simp
  | succ m ih =>
      have h1 : Nat.fib (2 * (m + 1) + 1) =
          Nat.fib (2 * m + 1) + Nat.fib (2 * m + 2) := by
        simpa [show 2 * (m + 1) + 1 = (2 * m + 1) + 2 by omega] using
          Nat.fib_add_two (n := 2 * m + 1)
      omega

private theorem fib_odd_rec (m : ℕ) :
    Nat.fib (2 * m + 5) + Nat.fib (2 * m + 1) = 3 * Nat.fib (2 * m + 3) := by
  have h1 : Nat.fib (2 * m + 3) = Nat.fib (2 * m + 1) + Nat.fib (2 * m + 2) := by
    simpa [show 2 * m + 3 = (2 * m + 1) + 2 by omega] using Nat.fib_add_two (n := 2 * m + 1)
  have h2 : Nat.fib (2 * m + 4) = Nat.fib (2 * m + 2) + Nat.fib (2 * m + 3) := by
    simpa [show 2 * m + 4 = (2 * m + 2) + 2 by omega] using Nat.fib_add_two (n := 2 * m + 2)
  have h3 : Nat.fib (2 * m + 5) = Nat.fib (2 * m + 3) + Nat.fib (2 * m + 4) := by
    simpa [show 2 * m + 5 = (2 * m + 3) + 2 by omega] using Nat.fib_add_two (n := 2 * m + 3)
  omega

private theorem fib_odd_cassini (m : ℕ) :
    Nat.fib (2 * m + 3) ^ 2 + 1 = Nat.fib (2 * m + 1) * Nat.fib (2 * m + 5) := by
  induction m with
  | zero => decide
  | succ k ih =>
      have hrec1 := fib_odd_rec k
      have hrec2 := fib_odd_rec (k + 1)
      have hrec1z : (Nat.fib (2 * k + 5) : ℤ) + Nat.fib (2 * k + 1) =
          3 * Nat.fib (2 * k + 3) := by exact_mod_cast hrec1
      have hrec2z : (Nat.fib (2 * (k + 1) + 5) : ℤ) + Nat.fib (2 * (k + 1) + 1) =
          3 * Nat.fib (2 * (k + 1) + 3) := by exact_mod_cast hrec2
      have ihz : (Nat.fib (2 * k + 3) : ℤ) ^ 2 + 1 =
          (Nat.fib (2 * k + 1) : ℤ) * Nat.fib (2 * k + 5) := by exact_mod_cast ih
      have h1 : 2 * (k + 1) + 1 = 2 * k + 3 := by omega
      have h2 : 2 * (k + 1) + 3 = 2 * k + 5 := by omega
      rw [h1, h2] at hrec2z ⊢
      have hz : (Nat.fib (2 * k + 5) : ℤ) ^ 2 + 1 =
          (Nat.fib (2 * k + 3) : ℤ) * Nat.fib (2 * (k + 1) + 5) := by
        nlinarith [hrec1z, hrec2z, ihz]
      exact_mod_cast hz

private theorem fib_odd_five_le_two_next (m : ℕ) :
    5 * Nat.fib (2 * m + 3) ≤ 2 * Nat.fib (2 * m + 5) := by
  have h0 : Nat.fib (2 * m + 2) = Nat.fib (2 * m) + Nat.fib (2 * m + 1) :=
    Nat.fib_add_two (n := 2 * m)
  have h1 : Nat.fib (2 * m + 3) = Nat.fib (2 * m + 1) + Nat.fib (2 * m + 2) := by
    simpa [show 2 * m + 3 = (2 * m + 1) + 2 by omega] using Nat.fib_add_two (n := 2 * m + 1)
  have h2 : Nat.fib (2 * m + 4) = Nat.fib (2 * m + 2) + Nat.fib (2 * m + 3) := by
    simpa [show 2 * m + 4 = (2 * m + 2) + 2 by omega] using Nat.fib_add_two (n := 2 * m + 2)
  have h3 : Nat.fib (2 * m + 5) = Nat.fib (2 * m + 3) + Nat.fib (2 * m + 4) := by
    simpa [show 2 * m + 5 = (2 * m + 3) + 2 by omega] using Nat.fib_add_two (n := 2 * m + 3)
  omega

private theorem fib_odd_three_next_lt_eight (s : ℕ) :
    3 * Nat.fib (2 * s + 3) < 8 * Nat.fib (2 * s + 1) := by
  rcases s with _ | _ | m
  · decide
  · decide
  · have hm1 : Nat.fib (2 * m + 3) = Nat.fib (2 * m + 1) + Nat.fib (2 * m + 2) := by
      simpa [show 2 * m + 3 = (2 * m + 1) + 2 by omega] using Nat.fib_add_two (n := 2 * m + 1)
    have h0 : Nat.fib (2 * m + 4) = Nat.fib (2 * m + 2) + Nat.fib (2 * m + 3) := by
      simpa [show 2 * m + 4 = (2 * m + 2) + 2 by omega] using Nat.fib_add_two (n := 2 * m + 2)
    have h1 : Nat.fib (2 * m + 5) = Nat.fib (2 * m + 3) + Nat.fib (2 * m + 4) := by
      simpa [show 2 * m + 5 = (2 * m + 3) + 2 by omega] using Nat.fib_add_two (n := 2 * m + 3)
    have h2 : Nat.fib (2 * m + 6) = Nat.fib (2 * m + 4) + Nat.fib (2 * m + 5) := by
      simpa [show 2 * m + 6 = (2 * m + 4) + 2 by omega] using Nat.fib_add_two (n := 2 * m + 4)
    have h3 : Nat.fib (2 * m + 7) = Nat.fib (2 * m + 5) + Nat.fib (2 * m + 6) := by
      simpa [show 2 * m + 7 = (2 * m + 5) + 2 by omega] using Nat.fib_add_two (n := 2 * m + 5)
    have hpos : 1 ≤ Nat.fib (2 * m + 1) := fib_odd_pos m
    have hid1 : 2 * (m + 2) + 1 = 2 * m + 5 := by omega
    have hid2 : 2 * (m + 2) + 3 = 2 * m + 7 := by omega
    rw [hid1, hid2]
    omega

private theorem oddFib_telescoping_cover {c u : ℝ} (hc : 3 / 8 < c) (hu_half : u ≤ 1 / 2) :
    ∀ k : ℕ, 2 ≤ k →
      (Nat.fib (2 * k - 3) : ℝ) / (Nat.fib (2 * k - 1) : ℝ) -
          c / ((Nat.fib (2 * k - 1) : ℝ) ^ 2) ≤ u →
      ∃ j : ℕ, 2 ≤ j ∧ j ≤ k ∧
        (Nat.fib (2 * j - 1) : ℝ) * nearestIntDist ((Nat.fib (2 * j - 1) : ℝ) * u) ≤ c := by
  intro k hk
  have ⟨t, ht⟩ : ∃ t : ℕ, k = t + 2 := ⟨k - 2, by omega⟩
  subst ht
  induction t with
  | zero =>
      intro hlo
      refine ⟨2, le_rfl, le_rfl, ?_⟩
      have hf1 : Nat.fib (2 * (0 + 2) - 3) = 1 := by decide
      have hf3 : Nat.fib (2 * (0 + 2) - 1) = 2 := by decide
      rw [hf1, hf3] at hlo
      have hf3' : Nat.fib (2 * 2 - 1) = 2 := by decide
      rw [hf3']
      push_cast at hlo ⊢
      have hd := nearestIntDist_le_abs_sub_int (2 * u) 1
      rw [Int.cast_one] at hd
      have habs : |2 * u - 1| ≤ c / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
      linarith
  | succ m ih =>
      intro hlo
      by_cases hprev :
          (Nat.fib (2 * (m + 2) - 3) : ℝ) / (Nat.fib (2 * (m + 2) - 1) : ℝ) -
            c / ((Nat.fib (2 * (m + 2) - 1) : ℝ) ^ 2) ≤ u
      · rcases ih (by omega) hprev with ⟨j, hj2, hjk, hjc⟩
        exact ⟨j, hj2, by omega, hjc⟩
      · refine ⟨(m + 1) + 2, by omega, le_rfl, ?_⟩
        have hlt_prev : u <
            (Nat.fib (2 * (m + 2) - 3) : ℝ) / (Nat.fib (2 * (m + 2) - 1) : ℝ) -
              c / ((Nat.fib (2 * (m + 2) - 1) : ℝ) ^ 2) := not_le.mp hprev
        -- Rewrite indices cleanly as `2*m + 1`, `2*m + 3`, `2*m + 5`
        have hi0 : 2 * (m + 2) - 3 = 2 * m + 1 := by omega
        have hi1 : 2 * (m + 2) - 1 = 2 * m + 3 := by omega
        have hi2 : 2 * ((m + 1) + 2) - 3 = 2 * m + 3 := by omega
        have hi3 : 2 * ((m + 1) + 2) - 1 = 2 * m + 5 := by omega
        rw [hi0, hi1] at hlt_prev
        rw [hi2, hi3] at hlo
        rw [hi3]
        set a : ℝ := (Nat.fib (2 * m + 1) : ℝ)
        set b : ℝ := (Nat.fib (2 * m + 3) : ℝ)
        set d : ℝ := (Nat.fib (2 * m + 5) : ℝ)
        have hb_pos : 0 < b := by
          have : (1 : ℝ) ≤ b := by dsimp [b]; exact_mod_cast fib_odd_pos (m + 1)
          linarith
        have hd_pos : 0 < d := by
          have : (1 : ℝ) ≤ d := by dsimp [d]; exact_mod_cast fib_odd_pos (m + 2)
          linarith
        have hcass : b ^ 2 + 1 = a * d := by
          dsimp [a, b, d]; exact_mod_cast fib_odd_cassini m
        have hratio : 5 * b ≤ 2 * d := by
          dsimp [b, d]; exact_mod_cast fib_odd_five_le_two_next m
        -- Overlap inequality: `a / b - c / b^2 ≤ b / d + c / d^2`
        have hoverlap : a / b - c / b ^ 2 ≤ b / d + c / d ^ 2 := by
          have hquad : 8 * b * d ≤ 3 * (b ^ 2 + d ^ 2) := by
            have hdiff : 4 * (3 * (b ^ 2 + d ^ 2) - 8 * b * d) =
                7 * b ^ 2 + 14 * b * (2 * d - 5 * b) + 3 * (2 * d - 5 * b) ^ 2 := by ring
            nlinarith [hdiff, hratio, hb_pos]
          have hcbd : b * d < c * (b ^ 2 + d ^ 2) := by nlinarith [hc, hquad, hb_pos, hd_pos]
          have hgap : a / b - b / d = 1 / (b * d) := by
            rw [div_sub_div _ _ (ne_of_gt hb_pos) (ne_of_gt hd_pos), div_eq_div_iff
              (mul_ne_zero (ne_of_gt hb_pos) (ne_of_gt hd_pos))
              (mul_ne_zero (ne_of_gt hb_pos) (ne_of_gt hd_pos))]
            nlinarith [hcass]
          have hsum_sq : c / b ^ 2 + c / d ^ 2 = c * (b ^ 2 + d ^ 2) / (b ^ 2 * d ^ 2) := by
            field_simp; ring
          have hdiv_lt : 1 / (b * d) ≤ c * (b ^ 2 + d ^ 2) / (b ^ 2 * d ^ 2) := by
            rw [div_le_div_iff₀ (by positivity) (by positivity)]
            calc
              1 * (b ^ 2 * d ^ 2) = (b * d) * (b * d) := by ring
              _ ≤ (c * (b ^ 2 + d ^ 2)) * (b * d) :=
                    mul_le_mul_of_nonneg_right (le_of_lt hcbd) (by positivity)
          linarith
        have hhi : u ≤ b / d + c / d ^ 2 := le_of_lt (hlt_prev.trans_le hoverlap)
        have hdist := nearestIntDist_le_abs_sub_int (d * u) (Nat.fib (2 * m + 3))
        have hcast_b : ((Nat.fib (2 * m + 3) : ℤ) : ℝ) = b := by
          dsimp [b]; exact Int.cast_natCast _
        rw [hcast_b] at hdist
        have hmul_lo : d ^ 2 * (b / d - c / d ^ 2) ≤ d ^ 2 * u :=
          mul_le_mul_of_nonneg_left hlo (by positivity)
        have hmul_hi : d ^ 2 * u ≤ d ^ 2 * (b / d + c / d ^ 2) :=
          mul_le_mul_of_nonneg_left hhi (by positivity)
        have hsimp_lo : d ^ 2 * (b / d - c / d ^ 2) = d * b - c := by
          field_simp
        have hsimp_hi : d ^ 2 * (b / d + c / d ^ 2) = d * b + c := by
          field_simp
        rw [hsimp_lo] at hmul_lo
        rw [hsimp_hi] at hmul_hi
        have habs : d * |d * u - b| ≤ c := by
          have h1 : |d ^ 2 * u - d * b| ≤ c := abs_le.mpr ⟨by linarith, by linarith⟩
          have hfac : |d ^ 2 * u - d * b| = d * |d * u - b| := by
            rw [show d ^ 2 * u - d * b = d * (d * u - b) by ring, abs_mul,
              abs_of_pos hd_pos]
          linarith
        exact (mul_le_mul_of_nonneg_left hdist (le_of_lt hd_pos)).trans habs

/-- **Odd-Fibonacci Simultaneous Minimax Upper Bound (`∀ r ≥ 1`)**:
For every `r ≥ 1` and every `u ∈ ℝ`,
`min_{1 ≤ j ≤ r} F_{2j - 1} · ‖F_{2j - 1} u‖ ≤ F_{2r - 1} / F_{2r + 1}`. -/
theorem oddFibMinimax_le {r : ℕ} (hr : 1 ≤ r) (u : ℝ) :
    oddFibMinimax r u ≤ (Nat.fib (2 * r - 1) : ℝ) / (Nat.fib (2 * r + 1) : ℝ) := by
  rw [← oddFibMinimax_nearestIntDist r u]
  set u0 : ℝ := nearestIntDist u
  have hu0_nonneg : 0 ≤ u0 := nearestIntDist_nonneg u
  have hu0_half : u0 ≤ 1 / 2 := nearestIntDist_le_half u
  set c : ℝ := (Nat.fib (2 * r - 1) : ℝ) / (Nat.fib (2 * r + 1) : ℝ)
  rcases eq_or_lt_of_le hr with rfl | hr2
  · have h1 := oddFibMinimax_le_of_mem (r := 1) (j := 1) le_rfl le_rfl u0
    have hf1 : Nat.fib (2 * 1 - 1) = 1 := by decide
    have hf3 : Nat.fib 3 = 2 := by decide
    dsimp [c]
    rw [hf1] at h1
    rw [hf3]
    push_cast at h1 ⊢
    rw [one_mul, one_mul] at h1
    have hd : nearestIntDist u0 ≤ 1 / 2 := nearestIntDist_le_half _
    linarith
  · by_cases huc : u0 ≤ c
    · have h1 := oddFibMinimax_le_of_mem (r := r) (j := 1) le_rfl hr u0
      have hf1 : Nat.fib (2 * 1 - 1) = 1 := by decide
      rw [hf1] at h1
      push_cast at h1
      rw [one_mul, one_mul] at h1
      have hd := nearestIntDist_le_abs_sub_int u0 0
      rw [Int.cast_zero, sub_zero, abs_of_nonneg hu0_nonneg] at hd
      linarith
    · have hc_gt : 3 / 8 < c := by
        have ⟨s, hs⟩ : ∃ s : ℕ, r = s + 1 := ⟨r - 1, by omega⟩
        subst hs
        have hlt_nat := fib_odd_three_next_lt_eight s
        have hi1 : 2 * (s + 1) - 1 = 2 * s + 1 := by omega
        have hi2 : 2 * (s + 1) + 1 = 2 * s + 3 := by omega
        dsimp [c]
        rw [hi1, hi2]
        have hpos : (0 : ℝ) < (Nat.fib (2 * s + 3) : ℝ) := by
          have : (1 : ℝ) ≤ Nat.fib (2 * s + 3) := by exact_mod_cast fib_odd_pos (s + 1)
          linarith
        rw [div_lt_div_iff₀ (by norm_num) hpos]
        have hlt_real : (3 : ℝ) * (Nat.fib (2 * s + 3) : ℝ) < 8 * (Nat.fib (2 * s + 1) : ℝ) := by
          exact_mod_cast hlt_nat
        linarith
      -- Left endpoint of `I_r(c)` equals `c` by Cassini's identity
      have hleft_eq :
          (Nat.fib (2 * r - 3) : ℝ) / (Nat.fib (2 * r - 1) : ℝ) -
            c / ((Nat.fib (2 * r - 1) : ℝ) ^ 2) = c := by
        have ⟨m, hm⟩ : ∃ m : ℕ, r = m + 2 := ⟨r - 2, by omega⟩
        subst hm
        have hi1 : 2 * (m + 2) - 3 = 2 * m + 1 := by omega
        have hi2 : 2 * (m + 2) - 1 = 2 * m + 3 := by omega
        have hi3 : 2 * (m + 2) + 1 = 2 * m + 5 := by omega
        dsimp [c]
        rw [hi1, hi2, hi3]
        set a : ℝ := (Nat.fib (2 * m + 1) : ℝ)
        set b : ℝ := (Nat.fib (2 * m + 3) : ℝ)
        set d : ℝ := (Nat.fib (2 * m + 5) : ℝ)
        have hb_ne : b ≠ 0 := by
          have : (1 : ℝ) ≤ b := by dsimp [b]; exact_mod_cast fib_odd_pos (m + 1)
          linarith
        have hd_ne : d ≠ 0 := by
          have : (1 : ℝ) ≤ d := by dsimp [d]; exact_mod_cast fib_odd_pos (m + 2)
          linarith
        have hcass : b ^ 2 + 1 = a * d := by
          dsimp [a, b, d]; exact_mod_cast fib_odd_cassini m
        field_simp
        nlinarith [hcass]
      have hlo : (Nat.fib (2 * r - 3) : ℝ) / (Nat.fib (2 * r - 1) : ℝ) -
          c / ((Nat.fib (2 * r - 1) : ℝ) ^ 2) ≤ u0 := by linarith
      rcases oddFib_telescoping_cover hc_gt hu0_half r (by omega) hlo with ⟨j, hj2, hjr, hjc⟩
      exact (oddFibMinimax_le_of_mem (by omega) hjr u0).trans hjc

private theorem fib_even_rec (d : ℕ) :
    Nat.fib (2 * d + 6) + Nat.fib (2 * d + 2) = 3 * Nat.fib (2 * d + 4) := by
  have h1 : Nat.fib (2 * d + 4) = Nat.fib (2 * d + 2) + Nat.fib (2 * d + 3) := by
    simpa [show 2 * d + 4 = (2 * d + 2) + 2 by omega] using Nat.fib_add_two (n := 2 * d + 2)
  have h2 : Nat.fib (2 * d + 5) = Nat.fib (2 * d + 3) + Nat.fib (2 * d + 4) := by
    simpa [show 2 * d + 5 = (2 * d + 3) + 2 by omega] using Nat.fib_add_two (n := 2 * d + 3)
  have h3 : Nat.fib (2 * d + 6) = Nat.fib (2 * d + 4) + Nat.fib (2 * d + 5) := by
    simpa [show 2 * d + 6 = (2 * d + 4) + 2 by omega] using Nat.fib_add_two (n := 2 * d + 4)
  omega

private theorem fib_odd_ocagne (i d : ℕ) :
    (Nat.fib (2 * i + 1) : ℤ) * (Nat.fib (2 * (i + d + 1) + 3) : ℤ) -
      (Nat.fib (2 * i + 3) : ℤ) * (Nat.fib (2 * (i + d + 1) + 1) : ℤ) =
    (Nat.fib (2 * d + 2) : ℤ) := by
  induction d using Nat.strong_induction_on with
  | h d ih =>
      rcases d with _ | _ | k
      · -- d = 0: Cassini `F_{2i + 1} F_{2i + 5} - F_{2i + 3}^2 = 1 = F_2`
        have hcass : (Nat.fib (2 * i + 3) : ℤ) ^ 2 + 1 =
            (Nat.fib (2 * i + 1) : ℤ) * (Nat.fib (2 * i + 5) : ℤ) := by
          exact_mod_cast fib_odd_cassini i
        have hi1 : 2 * (i + 0 + 1) + 3 = 2 * i + 5 := by omega
        have hi2 : 2 * (i + 0 + 1) + 1 = 2 * i + 3 := by omega
        have hf2 : (Nat.fib (2 * 0 + 2) : ℤ) = 1 := by decide
        rw [hi1, hi2, hf2]
        linarith
      · -- d = 1: `F_{2i + 1} F_{2i + 7} - F_{2i + 3} F_{2i + 5} = 3 = F_4`
        have hcass : (Nat.fib (2 * i + 3) : ℤ) ^ 2 + 1 =
            (Nat.fib (2 * i + 1) : ℤ) * (Nat.fib (2 * i + 5) : ℤ) := by
          exact_mod_cast fib_odd_cassini i
        have hrec0 : (Nat.fib (2 * i + 5) : ℤ) + Nat.fib (2 * i + 1) =
            3 * Nat.fib (2 * i + 3) := by exact_mod_cast fib_odd_rec i
        have hrec1 : (Nat.fib (2 * (i + 1) + 5) : ℤ) + Nat.fib (2 * (i + 1) + 1) =
            3 * Nat.fib (2 * (i + 1) + 3) := by exact_mod_cast fib_odd_rec (i + 1)
        have hi1 : 2 * (i + 1 + 1) + 3 = 2 * (i + 1) + 5 := by omega
        have hi2 : 2 * (i + 1 + 1) + 1 = 2 * i + 5 := by omega
        have hi3 : 2 * (i + 1) + 1 = 2 * i + 3 := by omega
        have hi4 : 2 * (i + 1) + 3 = 2 * i + 5 := by omega
        have hf4 : (Nat.fib (2 * 1 + 2) : ℤ) = 3 := by decide
        rw [hi1, hi2, hf4]
        rw [hi3, hi4] at hrec1
        nlinarith [hcass, hrec0, hrec1]
      · -- d = k + 2: three-term recurrence from `k` and `k + 1`
        have ih0 := ih k (by omega)
        have ih1 := ih (k + 1) (by omega)
        have hrec_top1 : (Nat.fib (2 * (i + k + 2) + 5) : ℤ) +
            Nat.fib (2 * (i + k + 2) + 1) =
            3 * Nat.fib (2 * (i + k + 2) + 3) := by exact_mod_cast fib_odd_rec (i + k + 2)
        have hrec_top2 : (Nat.fib (2 * (i + k + 1) + 5) : ℤ) +
            Nat.fib (2 * (i + k + 1) + 1) =
            3 * Nat.fib (2 * (i + k + 1) + 3) := by exact_mod_cast fib_odd_rec (i + k + 1)
        have hrec_ev : (Nat.fib (2 * k + 6) : ℤ) + Nat.fib (2 * k + 2) =
            3 * Nat.fib (2 * k + 4) := by exact_mod_cast fib_even_rec k
        have ha1 : 2 * (i + (k + 2) + 1) + 3 = 2 * (i + k + 2) + 5 := by omega
        have ha2 : 2 * (i + (k + 2) + 1) + 1 = 2 * (i + k + 2) + 3 := by omega
        have hb1 : 2 * (i + (k + 1) + 1) + 3 = 2 * (i + k + 2) + 3 := by omega
        have hb2 : 2 * (i + (k + 1) + 1) + 1 = 2 * (i + k + 2) + 1 := by omega
        have hc1 : 2 * (i + k + 1) + 3 = 2 * (i + k + 2) + 1 := by omega
        have hb3 : 2 * (i + k + 1) + 5 = 2 * (i + k + 2) + 3 := by omega
        have he1 : 2 * (k + 2) + 2 = 2 * k + 6 := by omega
        have he2 : 2 * (k + 1) + 2 = 2 * k + 4 := by omega
        rw [ha1, ha2, he1]
        rw [hb1, hb2, he2] at ih1
        rw [hc1] at ih0
        rw [hb3] at hrec_top2
        linear_combination 3 * ih1 - ih0 +
          (Nat.fib (2 * i + 1) : ℤ) * hrec_top1 -
          (Nat.fib (2 * i + 3) : ℤ) * hrec_top2 - hrec_ev

private theorem fib_even_two_mul_le (i d : ℕ) :
    2 * Nat.fib (2 * d + 2) ≤ Nat.fib (2 * (i + d + 1) + 3) := by
  have hmono : Nat.fib (2 * d + 5) ≤ Nat.fib (2 * (i + d + 1) + 3) :=
    Nat.fib_mono (by omega)
  have hpos : 1 ≤ Nat.fib (2 * d + 1) := fib_odd_pos d
  have h0 : Nat.fib (2 * d + 3) = Nat.fib (2 * d + 1) + Nat.fib (2 * d + 2) := by
    simpa [show 2 * d + 3 = (2 * d + 1) + 2 by omega] using Nat.fib_add_two (n := 2 * d + 1)
  have h1 : Nat.fib (2 * d + 4) = Nat.fib (2 * d + 2) + Nat.fib (2 * d + 3) := by
    simpa [show 2 * d + 4 = (2 * d + 2) + 2 by omega] using Nat.fib_add_two (n := 2 * d + 2)
  have h2 : Nat.fib (2 * d + 5) = Nat.fib (2 * d + 3) + Nat.fib (2 * d + 4) := by
    simpa [show 2 * d + 5 = (2 * d + 3) + 2 by omega] using Nat.fib_add_two (n := 2 * d + 3)
  omega

private theorem fib_odd_prod_ge (i d : ℕ) :
    Nat.fib (2 * (i + d + 1) + 1) ≤ Nat.fib (2 * i + 3) * Nat.fib (2 * d + 2) := by
  have hadd := Nat.fib_add (2 * i + 2) (2 * d)
  have hid : (2 * i + 2) + 2 * d + 1 = 2 * (i + d + 1) + 1 := by omega
  rw [hid] at hadd
  have hmono : Nat.fib (2 * i + 2) ≤ Nat.fib (2 * i + 3) := Nat.fib_mono (by omega)
  have hstep : Nat.fib (2 * d + 2) = Nat.fib (2 * d) + Nat.fib (2 * d + 1) :=
    Nat.fib_add_two (n := 2 * d)
  calc
    Nat.fib (2 * (i + d + 1) + 1)
        = Nat.fib (2 * i + 2) * Nat.fib (2 * d) +
            Nat.fib (2 * i + 3) * Nat.fib (2 * d + 1) := hadd
    _ ≤ Nat.fib (2 * i + 3) * Nat.fib (2 * d) +
          Nat.fib (2 * i + 3) * Nat.fib (2 * d + 1) :=
          Nat.add_le_add_right (Nat.mul_le_mul_right _ hmono) _
    _ = Nat.fib (2 * i + 3) * Nat.fib (2 * d + 2) := by
          rw [hstep, Nat.mul_add]

/-- **Exact Attainment of the Odd-Fibonacci Minimax Law (`∀ r ≥ 1`)**:
At `u^* = F_{2r - 1} / F_{2r + 1}`,
`min_{1 ≤ j ≤ r} F_{2j - 1} · ‖F_{2j - 1} u^*‖ = F_{2r - 1} / F_{2r + 1}`. -/
theorem oddFibMinimax_attained {r : ℕ} (hr : 1 ≤ r) :
    oddFibMinimax r ((Nat.fib (2 * r - 1) : ℝ) / (Nat.fib (2 * r + 1) : ℝ)) =
      (Nat.fib (2 * r - 1) : ℝ) / (Nat.fib (2 * r + 1) : ℝ) := by
  set u : ℝ := (Nat.fib (2 * r - 1) : ℝ) / (Nat.fib (2 * r + 1) : ℝ)
  apply le_antisymm (oddFibMinimax_le hr u)
  simp only [oddFibMinimax, hr, ↓reduceDIte, Finset.le_inf'_iff, Finset.mem_Icc]
  intro j ⟨hj1, hjr⟩
  have ⟨s, hs⟩ : ∃ s : ℕ, r = s + 1 := ⟨r - 1, by omega⟩
  subst hs
  have hr_num : 2 * (s + 1) - 1 = 2 * s + 1 := by omega
  have hr_den : 2 * (s + 1) + 1 = 2 * s + 3 := by omega
  have hden_pos : (0 : ℝ) < (Nat.fib (2 * s + 3) : ℝ) := by
    have : (1 : ℝ) ≤ Nat.fib (2 * s + 3) := by exact_mod_cast fib_odd_pos (s + 1)
    linarith
  rcases eq_or_lt_of_le hj1 with rfl | hj2
  · -- j = 1: `u = F_{2s + 1} / F_{2s + 3} ≤ 1 / 2`
    have hf1 : Nat.fib (2 * 1 - 1) = 1 := by decide
    rw [hf1]
    push_cast
    rw [one_mul, one_mul]
    have hu_nonneg : 0 ≤ u := by
      dsimp [u]; positivity
    have hu_half : u ≤ 1 / 2 := by
      dsimp [u]
      rw [hr_num, hr_den, div_le_div_iff₀ hden_pos (by norm_num)]
      have hfib : 2 * Nat.fib (2 * s + 1) ≤ Nat.fib (2 * s + 3) := by
        have h1 : Nat.fib (2 * s + 2) = Nat.fib (2 * s) + Nat.fib (2 * s + 1) :=
          Nat.fib_add_two (n := 2 * s)
        have h2 : Nat.fib (2 * s + 3) = Nat.fib (2 * s + 1) + Nat.fib (2 * s + 2) := by
          simpa [show 2 * s + 3 = (2 * s + 1) + 2 by omega] using
            Nat.fib_add_two (n := 2 * s + 1)
        omega
      have hfib_r : (2 : ℝ) * (Nat.fib (2 * s + 1) : ℝ) ≤ (Nat.fib (2 * s + 3) : ℝ) := by
        exact_mod_cast hfib
      linarith
    have heq := nearestIntDist_eq_abs_sub_int_of_le_half (x := u) (m := 0)
      (by rw [Int.cast_zero, sub_zero, abs_of_nonneg hu_nonneg]; exact hu_half)
    rw [heq, Int.cast_zero, sub_zero, abs_of_nonneg hu_nonneg]
  · -- 2 ≤ j ≤ s + 1: write `j = i + 2`, `s = i + d + 1`
    have ⟨i, hi⟩ : ∃ i : ℕ, j = i + 2 := ⟨j - 2, by omega⟩
    subst hi
    have ⟨d, hd⟩ : ∃ d : ℕ, s = i + d + 1 := ⟨s - i - 1, by omega⟩
    subst hd
    have hj_idx : 2 * (i + 2) - 1 = 2 * i + 3 := by omega
    have hprev_idx : 2 * (i + 2) - 3 = 2 * i + 1 := by omega
    rw [hj_idx]
    have hoc : ((Nat.fib (2 * i + 1) : ℝ) * (Nat.fib (2 * (i + d + 1) + 3) : ℝ) -
        (Nat.fib (2 * i + 3) : ℝ) * (Nat.fib (2 * (i + d + 1) + 1) : ℝ)) =
        (Nat.fib (2 * d + 2) : ℝ) := by
      exact_mod_cast fib_odd_ocagne i d
    have hdiff : (Nat.fib (2 * i + 3) : ℝ) * u - ((Nat.fib (2 * i + 1) : ℤ) : ℝ) =
        -((Nat.fib (2 * d + 2) : ℝ) / (Nat.fib (2 * (i + d + 1) + 3) : ℝ)) := by
      dsimp [u]
      rw [hr_num, hr_den, Int.cast_natCast]
      have hne : (Nat.fib (2 * (i + d + 1) + 3) : ℝ) ≠ 0 := ne_of_gt hden_pos
      field_simp
      linarith [hoc]
    have habs_le_half :
        |(Nat.fib (2 * i + 3) : ℝ) * u - ((Nat.fib (2 * i + 1) : ℤ) : ℝ)| ≤ 1 / 2 := by
      rw [hdiff, abs_neg, abs_of_nonneg (by positivity),
        div_le_div_iff₀ hden_pos (by norm_num)]
      have h2le : (2 : ℝ) * (Nat.fib (2 * d + 2) : ℝ) ≤
          (Nat.fib (2 * (i + d + 1) + 3) : ℝ) := by
        exact_mod_cast fib_even_two_mul_le i d
      linarith
    have heq := nearestIntDist_eq_abs_sub_int_of_le_half habs_le_half
    rw [heq, hdiff, abs_neg, abs_of_nonneg (by positivity)]
    change u ≤ (Nat.fib (2 * i + 3) : ℝ) *
      ((Nat.fib (2 * d + 2) : ℝ) / (Nat.fib (2 * (i + d + 1) + 3) : ℝ))
    dsimp [u]
    rw [hr_num, hr_den, mul_div_assoc', div_le_div_iff_of_pos_right hden_pos]
    exact_mod_cast fib_odd_prod_ge i d

/-- Exact algebraic error identity for the odd-Fibonacci ratios:
`F_{2r - 1} - (2 / (3 + √5)) · F_{2r + 1} = (√5 - 2) · (2 / (3 + √5))^{r - 1}` for all `r ≥ 1`. -/
theorem oddFib_sub_golden_mul_eq {r : ℕ} (hr : 1 ≤ r) :
    (Nat.fib (2 * r - 1) : ℝ) - goldenLittlewoodConstant * (Nat.fib (2 * r + 1) : ℝ) =
      (Real.sqrt 5 - 2) * goldenLittlewoodConstant ^ (r - 1) := by
  have ⟨s, hs⟩ : ∃ s : ℕ, r = s + 1 := ⟨r - 1, by omega⟩
  subst hs
  clear hr
  have hsub : (s + 1) - 1 = s := by omega
  rw [hsub]
  clear hsub
  induction s with
  | zero =>
      have hf1 : Nat.fib (2 * 1 - 1) = 1 := by decide
      have hf3 : Nat.fib (2 * 1 + 1) = 2 := by decide
      rw [hf1, hf3, pow_zero, mul_one, goldenLittlewoodConstant_eq]
      push_cast
      ring
  | succ m ih =>
      have hrec : (Nat.fib (2 * m + 5) : ℝ) + (Nat.fib (2 * m + 1) : ℝ) =
          3 * (Nat.fib (2 * m + 3) : ℝ) := by exact_mod_cast fib_odd_rec m
      have hquad := goldenLittlewoodConstant_quad
      have hi1 : 2 * (m + 1) - 1 = 2 * m + 1 := by omega
      have hi2 : 2 * (m + 1) + 1 = 2 * m + 3 := by omega
      have hi3 : 2 * (m + 1 + 1) - 1 = 2 * m + 3 := by omega
      have hi4 : 2 * (m + 1 + 1) + 1 = 2 * m + 5 := by omega
      rw [hi1, hi2] at ih
      rw [hi3, hi4, pow_succ]
      linear_combination goldenLittlewoodConstant * ih -
        goldenLittlewoodConstant * hrec +
        (Nat.fib (2 * m + 3) : ℝ) * hquad

theorem oddFib_ratio_bounds {r : ℕ} (hr : 1 ≤ r) :
    goldenLittlewoodConstant < (Nat.fib (2 * r - 1) : ℝ) / (Nat.fib (2 * r + 1) : ℝ) ∧
      (Nat.fib (2 * r - 1) : ℝ) / (Nat.fib (2 * r + 1) : ℝ) - goldenLittlewoodConstant ≤
        (2 / 5 : ℝ) ^ r := by
  have ⟨s, hs⟩ : ∃ s : ℕ, r = s + 1 := ⟨r - 1, by omega⟩
  subst hs
  have hden_ge2 : (2 : ℝ) ≤ (Nat.fib (2 * (s + 1) + 1) : ℝ) := by
    have h2 : 2 ≤ Nat.fib (2 * s + 3) := by
      have hm := Nat.fib_mono (show 3 ≤ 2 * s + 3 by omega)
      have hf3 : Nat.fib 3 = 2 := by decide
      omega
    have hi : 2 * (s + 1) + 1 = 2 * s + 3 := by omega
    rw [hi]; exact_mod_cast h2
  have hden_pos : (0 : ℝ) < (Nat.fib (2 * (s + 1) + 1) : ℝ) := by linarith
  have hid := oddFib_sub_golden_mul_eq (r := s + 1) (by omega)
  have hsub : (s + 1) - 1 = s := by omega
  rw [hsub] at hid
  have hsqrt_gt : (2 : ℝ) < Real.sqrt 5 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hsqrt_lt : Real.sqrt 5 < 12 / 5 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 12 / 5)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hg := goldenLittlewoodConstant_bounds
  have hg_pos : 0 < goldenLittlewoodConstant := by linarith
  have hpow_pos : 0 < goldenLittlewoodConstant ^ s := pow_pos hg_pos s
  have hpow_le : goldenLittlewoodConstant ^ s ≤ (2 / 5 : ℝ) ^ s :=
    pow_le_pow_left₀ (le_of_lt hg_pos) (le_of_lt hg.2) s
  have hdiv_eq :
      (Nat.fib (2 * (s + 1) - 1) : ℝ) / (Nat.fib (2 * (s + 1) + 1) : ℝ) -
        goldenLittlewoodConstant =
      ((Real.sqrt 5 - 2) * goldenLittlewoodConstant ^ s) /
        (Nat.fib (2 * (s + 1) + 1) : ℝ) := by
    rw [div_sub' (ne_of_gt hden_pos), mul_comm _ goldenLittlewoodConstant, hid]
  refine ⟨?_, ?_⟩
  · have hpos_rhs :
        0 < ((Real.sqrt 5 - 2) * goldenLittlewoodConstant ^ s) /
          (Nat.fib (2 * (s + 1) + 1) : ℝ) :=
      div_pos (mul_pos (by linarith) hpow_pos) hden_pos
    linarith
  · rw [hdiv_eq, div_le_iff₀ hden_pos, pow_succ]
    have h1 : (Real.sqrt 5 - 2) * goldenLittlewoodConstant ^ s ≤
        (2 / 5) * (2 / 5 : ℝ) ^ s :=
      mul_le_mul (by linarith) hpow_le (le_of_lt hpow_pos) (by norm_num)
    have h2 : (2 / 5) * (2 / 5 : ℝ) ^ s = (2 / 5 : ℝ) ^ s * (2 / 5) := by ring
    have hnonneg_pow : 0 ≤ (2 / 5 : ℝ) ^ s * (2 / 5) := by positivity
    nlinarith [h1, h2, hden_ge2, hnonneg_pow]

/-- **Finite-Scale Small-Bracket Fibonacci Upper Bound**:
If `(q₁, q₂)` is an ordered Stern–Brocot bracket of `x` at scale `N ≥ 2` and
`F_{2r - 1} · q₁ ≤ N` (`r ≥ 1`), then for every `y ∈ ℝ`,
`q₂ · min_{1 ≤ q ≤ N} ‖q x‖ · ‖q y‖ ≤ F_{2r - 1} / F_{2r + 1}` and
`((N + 1) - q₁) · min_{1 ≤ q ≤ N} ‖q x‖ · ‖q y‖ ≤ F_{2r - 1} / F_{2r + 1}`. -/
theorem OrderedSternBrocotBracket.small_bracket_oddFib_bound {N : ℕ} {x : ℝ}
    (B : OrderedSternBrocotBracket N x) (y : ℝ) {r : ℕ} (hr : 1 ≤ r)
    (hsmall : Nat.fib (2 * r - 1) * B.q1 ≤ N) :
    (B.q2 : ℝ) * uniformLittlewoodMinNat N x y ≤
        (Nat.fib (2 * r - 1) : ℝ) / (Nat.fib (2 * r + 1) : ℝ) ∧
      (((N : ℝ) + 1) - (B.q1 : ℝ)) * uniformLittlewoodMinNat N x y ≤
        (Nat.fib (2 * r - 1) : ℝ) / (Nat.fib (2 * r + 1) : ℝ) := by
  have hq2α1 : (B.q2 : ℝ) * B.α1 ≤ 1 := by
    have hq1_nonneg : (0 : ℝ) ≤ B.q1 := Nat.cast_nonneg B.q1
    nlinarith [B.hα_ident, B.hα2_nonneg, hq1_nonneg]
  have hle_min : (B.q2 : ℝ) * uniformLittlewoodMinNat N x y ≤
      oddFibMinimax r (-(B.q1 : ℝ) * y) := by
    simp only [oddFibMinimax, hr, ↓reduceDIte, Finset.le_inf'_iff, Finset.mem_Icc]
    intro j ⟨hj1, hjr⟩
    set m : ℕ := Nat.fib (2 * j - 1)
    have hm_pos : 1 ≤ m := by
      have ⟨t, ht⟩ : ∃ t : ℕ, j = t + 1 := ⟨j - 1, by omega⟩
      subst ht
      dsimp [m]
      have hi : 2 * (t + 1) - 1 = 2 * t + 1 := by omega
      rw [hi]
      exact fib_odd_pos t
    have hm_le : m ≤ Nat.fib (2 * r - 1) := Nat.fib_mono (by omega)
    have hmq1_pos : 1 ≤ m * B.q1 := Nat.mul_pos hm_pos B.hq1_pos
    have hmq1_le : m * B.q1 ≤ N := (Nat.mul_le_mul_right B.q1 hm_le).trans hsmall
    have habs_eq :
        Int.natAbs (((0 : ℕ) : ℤ) * (B.q2 : ℤ) - (m : ℤ) * (B.q1 : ℤ)) = m * B.q1 := by
      rw [Nat.cast_zero, zero_mul, zero_sub, Int.natAbs_neg, ← Nat.cast_mul, Int.natAbs_natCast]
    have hlat := B.min_le_lattice y 0 m
      (by rw [habs_eq]; exact hmq1_pos)
      (by rw [habs_eq]; exact hmq1_le)
    push_cast at hlat
    rw [zero_mul, zero_add, zero_mul, zero_add] at hlat
    have hq2_nonneg : (0 : ℝ) ≤ B.q2 := Nat.cast_nonneg B.q2
    have hmul := mul_le_mul_of_nonneg_left hlat hq2_nonneg
    have hYm0 : 0 ≤ nearestIntDist ((m : ℝ) * (-(B.q1 : ℝ) * y)) := nearestIntDist_nonneg _
    have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    calc
      (B.q2 : ℝ) * uniformLittlewoodMinNat N x y
          ≤ (B.q2 : ℝ) * (((m : ℝ) * B.α1) *
              nearestIntDist ((m : ℝ) * (-(B.q1 : ℝ) * y))) := hmul
      _ = (m : ℝ) * ((B.q2 : ℝ) * B.α1) *
            nearestIntDist ((m : ℝ) * (-(B.q1 : ℝ) * y)) := by ring
      _ ≤ (m : ℝ) * 1 * nearestIntDist ((m : ℝ) * (-(B.q1 : ℝ) * y)) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hq2α1 hm0) hYm0
      _ = (m : ℝ) * nearestIntDist ((m : ℝ) * (-(B.q1 : ℝ) * y)) := by ring
  have h1 := hle_min.trans (oddFibMinimax_le hr (-(B.q1 : ℝ) * y))
  refine ⟨h1, ?_⟩
  have hsum : (N : ℝ) + 1 ≤ (B.q1 : ℝ) + (B.q2 : ℝ) := by
    have hs : ((N + 1 : ℕ) : ℝ) ≤ ((B.q1 + B.q2 : ℕ) : ℝ) := by exact_mod_cast B.hsum_gt
    push_cast at hs; linarith
  have hV0 := uniformLittlewoodMinNat_nonneg N x y
  nlinarith [h1, hsum, hV0]

/-- Farey-bracket denominator localization: whenever `1 ≤ q_n ≤ N < q_{n+1}` (`N ≥ 2`) and
`|q_n x - p_n| < 1 / q_{n+1}`, the smaller Stern–Brocot bracket denominator `q₁` of `x` at scale
`N` satisfies `q₁ ≤ q_n`. -/
theorem orderedSternBrocotBracket_q1_le_of_approx {N qn qnext : ℕ} (hN : 2 ≤ N)
    (hqn1 : 1 ≤ qn) (hqnN : qn ≤ N) (hNlt : N < qnext)
    {x : ℝ} {pn : ℤ} (happrox : |(qn : ℝ) * x - (pn : ℝ)| < 1 / (qnext : ℝ)) :
    (orderedSternBrocotBracket N hN x).q1 ≤ qn := by
  unfold orderedSternBrocotBracket
  set R := rawSternBrocotBracket N (by omega) x
  rw [orderedSternBrocotBracketOfRaw_q1_eq_min hN R]
  set uM : ℤ := pn * (R.qMinus : ℤ) - R.pMinus * (qn : ℤ)
  set uP : ℤ := R.pPlus * (qn : ℤ) - pn * (R.qPlus : ℤ)
  have hcomb : (R.qPlus : ℤ) * uM + (R.qMinus : ℤ) * uP = (qn : ℤ) := by
    dsimp [uM, uP]
    linear_combination (qn : ℤ) * R.hunimod
  have hqnext_pos : (0 : ℝ) < (qnext : ℝ) := by
    have : (1 : ℝ) ≤ qnext := by exact_mod_cast (show 1 ≤ qnext by omega)
    linarith
  have hN_div_lt : (N : ℝ) * (1 / (qnext : ℝ)) < 1 := by
    rw [mul_one_div, div_lt_one hqnext_pos]
    exact_mod_cast hNlt
  have huM_nonneg : 0 ≤ uM := by
    by_contra hneg
    have h1z : 1 ≤ -uM := by omega
    have h1r : (1 : ℝ) ≤ (R.pMinus : ℝ) * (qn : ℝ) - (pn : ℝ) * (R.qMinus : ℝ) := by
      have hc : (1 : ℝ) ≤ ((-uM : ℤ) : ℝ) := by exact_mod_cast h1z
      dsimp [uM] at hc
      push_cast at hc
      linarith
    have hqn0 : (0 : ℝ) ≤ qn := Nat.cast_nonneg qn
    have hqM_pos : (0 : ℝ) < R.qMinus := by
      have : (1 : ℝ) ≤ R.qMinus := by exact_mod_cast R.hqMinus_pos
      linarith
    have hqMN : (R.qMinus : ℝ) ≤ N := by exact_mod_cast R.hqMinus_le
    have hstep1 : (R.pMinus : ℝ) * (qn : ℝ) - (pn : ℝ) * (R.qMinus : ℝ) ≤
        (R.qMinus : ℝ) * ((qn : ℝ) * x - (pn : ℝ)) := by
      nlinarith [R.hleft, hqn0]
    have hstep2 : (R.qMinus : ℝ) * ((qn : ℝ) * x - (pn : ℝ)) ≤
        (R.qMinus : ℝ) * |(qn : ℝ) * x - (pn : ℝ)| :=
      mul_le_mul_of_nonneg_left (le_abs_self _) (le_of_lt hqM_pos)
    have hstep3 : (R.qMinus : ℝ) * |(qn : ℝ) * x - (pn : ℝ)| <
        (R.qMinus : ℝ) * (1 / (qnext : ℝ)) :=
      mul_lt_mul_of_pos_left happrox hqM_pos
    have hstep4 : (R.qMinus : ℝ) * (1 / (qnext : ℝ)) ≤ (N : ℝ) * (1 / (qnext : ℝ)) :=
      mul_le_mul_of_nonneg_right hqMN (by positivity)
    linarith
  have huP_nonneg : 0 ≤ uP := by
    by_contra hneg
    have h1z : 1 ≤ -uP := by omega
    have h1r : (1 : ℝ) ≤ (pn : ℝ) * (R.qPlus : ℝ) - (R.pPlus : ℝ) * (qn : ℝ) := by
      have hc : (1 : ℝ) ≤ ((-uP : ℤ) : ℝ) := by exact_mod_cast h1z
      dsimp [uP] at hc
      push_cast at hc
      linarith
    have hqn0 : (0 : ℝ) ≤ qn := Nat.cast_nonneg qn
    have hqP_pos : (0 : ℝ) < R.qPlus := by
      have : (1 : ℝ) ≤ R.qPlus := by exact_mod_cast R.hqPlus_pos
      linarith
    have hqPN : (R.qPlus : ℝ) ≤ N := by exact_mod_cast R.hqPlus_le
    have hstep1 : (pn : ℝ) * (R.qPlus : ℝ) - (R.pPlus : ℝ) * (qn : ℝ) ≤
        (R.qPlus : ℝ) * ((pn : ℝ) - (qn : ℝ) * x) := by
      nlinarith [R.hright, hqn0]
    have hstep2 : (R.qPlus : ℝ) * ((pn : ℝ) - (qn : ℝ) * x) ≤
        (R.qPlus : ℝ) * |(qn : ℝ) * x - (pn : ℝ)| := by
      rw [abs_sub_comm]
      exact mul_le_mul_of_nonneg_left (le_abs_self _) (le_of_lt hqP_pos)
    have hstep3 : (R.qPlus : ℝ) * |(qn : ℝ) * x - (pn : ℝ)| <
        (R.qPlus : ℝ) * (1 / (qnext : ℝ)) :=
      mul_lt_mul_of_pos_left happrox hqP_pos
    have hstep4 : (R.qPlus : ℝ) * (1 / (qnext : ℝ)) ≤ (N : ℝ) * (1 / (qnext : ℝ)) :=
      mul_le_mul_of_nonneg_right hqPN (by positivity)
    linarith
  have hzero : uM = 0 ∨ uP = 0 := by
    by_cases hM0 : uM = 0
    · exact Or.inl hM0
    · by_cases hP0 : uP = 0
      · exact Or.inr hP0
      · exfalso
        have huM1 : 1 ≤ uM := by omega
        have huP1 : 1 ≤ uP := by omega
        have hsum_gt := R.hsum_gt
        have hqP0 : (0 : ℤ) ≤ R.qPlus := Nat.cast_nonneg R.qPlus
        have hqM0 : (0 : ℤ) ≤ R.qMinus := Nat.cast_nonneg R.qMinus
        have hge : (R.qPlus : ℤ) + (R.qMinus : ℤ) ≤ (qn : ℤ) := by
          nlinarith [hcomb, huM1, huP1, hqP0, hqM0]
        omega
  rcases hzero with h0 | h0
  · rw [h0, mul_zero, zero_add] at hcomb
    have huP1 : 1 ≤ uP := by
      by_contra hlt
      have huP0 : uP = 0 := by omega
      rw [huP0, mul_zero] at hcomb
      omega
    have hle_z : (R.qMinus : ℤ) ≤ (qn : ℤ) := by
      have hqM0 : (0 : ℤ) ≤ R.qMinus := Nat.cast_nonneg R.qMinus
      nlinarith [hcomb, huP1, hqM0]
    have hle_n : R.qMinus ≤ qn := by exact_mod_cast hle_z
    exact (Nat.min_le_left _ _).trans hle_n
  · rw [h0, mul_zero, add_zero] at hcomb
    have huM1 : 1 ≤ uM := by
      by_contra hlt
      have huM0 : uM = 0 := by omega
      rw [huM0, mul_zero] at hcomb
      omega
    have hle_z : (R.qPlus : ℤ) ≤ (qn : ℤ) := by
      have hqP0 : (0 : ℤ) ≤ R.qPlus := Nat.cast_nonneg R.qPlus
      nlinarith [hcomb, huM1, hqP0]
    have hle_n : R.qPlus ≤ qn := by exact_mod_cast hle_z
    exact (Nat.min_le_right _ _).trans hle_n

private theorem exists_bracket_index_of_strictMono {q : ℕ → ℕ} (hq : StrictMono q)
    {n₀ N : ℕ} (hlo : q n₀ ≤ N) :
    ∃ n : ℕ, n₀ ≤ n ∧ q n ≤ N ∧ N < q (n + 1) := by
   classical
  have hex : ∃ m : ℕ, N < q m := ⟨N + 1, lt_of_lt_of_le (Nat.lt_succ_self N) (hq.id_le _)⟩
  let m := Nat.find hex
  have hm_gt : N < q m := Nat.find_spec hex
  have hm_ne_zero : m ≠ 0 := by
    intro h0
    rw [h0] at hm_gt
    have hq0_le : q 0 ≤ q n₀ := (hq.le_iff_le).mpr (Nat.zero_le n₀)
    omega
  refine ⟨m - 1, ?_, ?_, ?_⟩
  · by_contra hlt
    have hm_le : m ≤ n₀ := by omega
    have hqm_le : q m ≤ q n₀ := (hq.le_iff_le).mpr hm_le
    omega
  · have hnot : ¬(N < q (m - 1)) := Nat.find_min hex (by omega)
    omega
  · have hsucc : m - 1 + 1 = m := by omega
    rw [hsucc]
    exact hm_gt

/-- **Conditional Golden-Ratio Upper Bound Under Divergent Convergent Ratios**:
If `x ∈ ℝ` satisfies `HasDivergentConvergentRatios x`, then for every `y ∈ ℝ`,
`L(x, y) ≤ 2 / (3 + √5) = (3 - √5) / 2`. -/
theorem uniformLittlewoodConstant_le_golden_of_divergent_left {x : ℝ}
    (hx : HasDivergentConvergentRatios x) (y : ℝ) :
    uniformLittlewoodConstant x y ≤ goldenLittlewoodConstant := by
  rcases hx with ⟨p, q, hq0_pos, hq_mono, happrox, hdiv⟩
  apply le_of_forall_pos_le_add
  intro ε hε
  apply uniformLittlewoodConstant_le_of_eventually_le
  -- Choose Fibonacci level `r ≥ 1` with `(2/5)^r ≤ ε / 2`
  have hpow_ge_all : ∀ n : ℕ, ((n : ℝ) + 1) ≤ (5 / 2 : ℝ) ^ (n + 1) := by
    intro n
    induction n with
    | zero => norm_num
    | succ m ih =>
        rw [pow_succ]
        push_cast at ih ⊢
        have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
        linarith
  have ⟨r, hr1, hr_pow⟩ : ∃ r : ℕ, 1 ≤ r ∧ (2 / 5 : ℝ) ^ r ≤ ε / 2 := by
    have ⟨k, hk⟩ := exists_nat_gt (1 / (ε / 2))
    refine ⟨k + 1, by omega, ?_⟩
    have hpow_ge := hpow_ge_all k
    have hinv_le : (2 / 5 : ℝ) ^ (k + 1) ≤ 1 / ((k : ℝ) + 1) := by
      have hpos1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      calc
        (2 / 5 : ℝ) ^ (k + 1) = (1 / (5 / 2 : ℝ)) ^ (k + 1) := by norm_num
        _ = 1 / (5 / 2 : ℝ) ^ (k + 1) := one_div_pow _ _
        _ ≤ 1 / ((k : ℝ) + 1) := one_div_le_one_div_of_le hpos1 hpow_ge
    have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hε2_pos : 0 < ε / 2 := by linarith
    have hlt_eps : 1 / ((k : ℝ) + 1) ≤ ε / 2 := by
      have h1 : 1 / (ε / 2) < (k : ℝ) + 1 := by linarith
      exact (div_le_iff₀ hk_pos).mpr ((div_lt_iff₀ hε2_pos).mp h1 |>.le |> fun h => by linarith)
    exact hinv_le.trans hlt_eps
  have hfib_err := (oddFib_ratio_bounds hr1).2
  set c_r : ℝ := (Nat.fib (2 * r - 1) : ℝ) / (Nat.fib (2 * r + 1) : ℝ)
  have hcr_le : c_r ≤ goldenLittlewoodConstant + ε / 2 := by linarith
  have hcr_lt1 : c_r ≤ 1 / 2 := by
    have h1 := oddFibMinimax_attained (r := r) hr1
    have h2 := oddFibMinimax_le_of_mem (r := r) (j := 1) le_rfl hr1 c_r
    have hf1 : Nat.fib (2 * 1 - 1) = 1 := by decide
    rw [hf1] at h2
    push_cast at h2
    rw [one_mul, one_mul] at h2
    change oddFibMinimax r c_r = c_r at h1
    linarith [h1, h2, nearestIntDist_le_half c_r]
  -- Choose `K ≥ max (F_{2r - 1} + 2) (2 / ε + 2)`
  let K : ℝ := max ((Nat.fib (2 * r - 1) : ℝ) + 2) (2 / ε + 2)
  have hK_ge_fib : (Nat.fib (2 * r - 1) : ℝ) + 2 ≤ K := le_max_left _ _
  have hK_ge_eps : 2 / ε + 2 ≤ K := le_max_right _ _
  have hK_gt1 : 1 < K := by
    have : (0 : ℝ) ≤ Nat.fib (2 * r - 1) := Nat.cast_nonneg _
    linarith
  have hdiv_K : ∃ n₁ : ℕ, ∀ n : ℕ, n₁ ≤ n → K ^ 2 * (q n : ℝ) ≤ (q (n + 1) : ℝ) :=
    hdiv (K ^ 2)
  rcases hdiv_K with ⟨n₁, hn₁⟩
  let n₀ : ℕ := max n₁ 2
  have hqn₀_ge2 : 2 ≤ q n₀ :=
    (le_max_right n₁ 2).trans (hq_mono.id_le n₀)
  filter_upwards [Filter.eventually_ge_atTop (q n₀ : ℝ)] with Q hQ
  have hQ0 : 0 ≤ Q := by
    have : (0 : ℝ) ≤ q n₀ := Nat.cast_nonneg _
    linarith
  have hN_ge_qn₀ : q n₀ ≤ ⌊Q⌋₊ := (Nat.le_floor_iff hQ0).mpr hQ
  set N : ℕ := ⌊Q⌋₊
  have hN2 : 2 ≤ N := hqn₀_ge2.trans hN_ge_qn₀
  rcases exists_bracket_index_of_strictMono hq_mono hN_ge_qn₀ with ⟨n, hn₀_le, hqn_le, hN_lt⟩
  have hn₁_le : n₁ ≤ n := (le_max_left n₁ 2).trans hn₀_le
  have hratio_K2 : K ^ 2 * (q n : ℝ) ≤ (q (n + 1) : ℝ) := hn₁ n hn₁_le
  have hqn_pos : 1 ≤ q n := hq0_pos.trans ((hq_mono.le_iff_le).mpr (Nat.zero_le n))
  have hQ_lt_N1 : Q < (N : ℝ) + 1 := Nat.lt_floor_add_one Q
  by_cases hregime : (N : ℝ) + 1 ≤ K * (q n : ℝ)
  · -- Regime A (`N + 1 ≤ K q_n`): direct evaluation at `q = q_n` gives `< 1 / (2 K) < ε / 2`
    have hmem := uniformLittlewoodMinNat_le_of_mem hqn_pos hqn_le x y
    have hx_le : nearestIntDist ((q n : ℝ) * x) ≤ 1 / (q (n + 1) : ℝ) :=
      (nearestIntDist_le_abs_sub_int ((q n : ℝ) * x) (p n)).trans (le_of_lt (happrox n))
    have hy_le : nearestIntDist ((q n : ℝ) * y) ≤ 1 / 2 := nearestIntDist_le_half _
    have hprod : uniformLittlewoodMinNat N x y ≤ (1 / (q (n + 1) : ℝ)) * (1 / 2) :=
      hmem.trans (mul_le_mul hx_le hy_le (nearestIntDist_nonneg _) (by positivity))
    have hscale : uniformLittlewoodScale Q x y ≤
        (K * (q n : ℝ)) * ((1 / (q (n + 1) : ℝ)) * (1 / 2)) := by
      unfold uniformLittlewoodScale
      change Q * uniformLittlewoodMinNat N x y ≤ _
      have hQN : Q ≤ K * (q n : ℝ) := by linarith
      exact mul_le_mul hQN hprod (uniformLittlewoodMinNat_nonneg N x y) (by positivity)
    have hqnext_pos : (0 : ℝ) < (q (n + 1) : ℝ) := by
      have : (1 : ℝ) ≤ q (n + 1) := by exact_mod_cast (show 1 ≤ q (n + 1) by omega)
      linarith
    have hqn_rpos : (0 : ℝ) < (q n : ℝ) := by
      have : (1 : ℝ) ≤ q n := by exact_mod_cast hqn_pos
      linarith
    have hK_inv : (K * (q n : ℝ)) * ((1 / (q (n + 1) : ℝ)) * (1 / 2)) ≤ 1 / (2 * K) := by
      rw [show (K * (q n : ℝ)) * ((1 / (q (n + 1) : ℝ)) * (1 / 2)) =
          (K * (q n : ℝ)) / (2 * (q (n + 1) : ℝ)) by ring,
        div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [hratio_K2, hqn_rpos]
    have h2K_eps : 1 / (2 * K) ≤ ε := by
      rw [div_le_iff₀ (by positivity)]
      have h1 : 2 ≤ ε * (K - 2) := by
        have h2 : 2 / ε ≤ K - 2 := by linarith [hK_ge_eps]
        exact (div_le_iff₀ hε).mp h2 |> fun h => by linarith
      nlinarith [h1, hε]
    have hg_pos : 0 < goldenLittlewoodConstant := by linarith [goldenLittlewoodConstant_bounds.1]
    linarith [hscale.trans (hK_inv.trans h2K_eps), hg_pos]
  · -- Regime B (`K q_n < N + 1`): Stern–Brocot bracket has `q₁ ≤ q_n < (N + 1) / K`
    have hK_lt : K * (q n : ℝ) < (N : ℝ) + 1 := not_le.mp hregime
    let B := orderedSternBrocotBracket N hN2 x
    have hq1_le_qn : B.q1 ≤ q n :=
      orderedSternBrocotBracket_q1_le_of_approx hN2 hqn_pos hqn_le hN_lt (happrox n)
    have hq1_lt : K * (B.q1 : ℝ) < (N : ℝ) + 1 := by
      have hq1_r : (B.q1 : ℝ) ≤ (q n : ℝ) := by exact_mod_cast hq1_le_qn
      have hK_pos : 0 < K := by linarith
      nlinarith
    have hsmall : Nat.fib (2 * r - 1) * B.q1 ≤ N := by
      have hq1_ge1 : (1 : ℝ) ≤ B.q1 := by exact_mod_cast B.hq1_pos
      have hfib_r : ((Nat.fib (2 * r - 1) * B.q1 : ℕ) : ℝ) < (N : ℝ) + 1 := by
        push_cast
        nlinarith [hK_ge_fib, hq1_lt, hq1_ge1]
      have hlt_nat : Nat.fib (2 * r - 1) * B.q1 < N + 1 := by exact_mod_cast hfib_r
      omega
    have hsb := (B.small_bracket_oddFib_bound y hr1 hsmall).2
    have hdenom_gt : ((N : ℝ) + 1) * (1 - 1 / K) < ((N : ℝ) + 1) - (B.q1 : ℝ) := by
      have hK_ne : K ≠ 0 := by linarith
      have hid : ((N : ℝ) + 1) * (1 - 1 / K) = ((N : ℝ) + 1) - ((N : ℝ) + 1) / K := by ring
      rw [hid]
      have hdiv_gt : (B.q1 : ℝ) < ((N : ℝ) + 1) / K := (lt_div_iff₀ (by linarith)).mpr
        (by linarith)
      linarith
    have h1_sub_pos : 0 < 1 - 1 / K := by
      rw [sub_pos, div_lt_one (by linarith)]
      exact hK_gt1
    have hV_le : uniformLittlewoodMinNat N x y ≤ c_r / (((N : ℝ) + 1) * (1 - 1 / K)) := by
      rw [le_div_iff₀ (by positivity)]
      have hV0 := uniformLittlewoodMinNat_nonneg N x y
      have hstep : (((N : ℝ) + 1) * (1 - 1 / K)) * uniformLittlewoodMinNat N x y ≤
          (((N : ℝ) + 1) - (B.q1 : ℝ)) * uniformLittlewoodMinNat N x y :=
        mul_le_mul_of_nonneg_right (le_of_lt hdenom_gt) hV0
      linarith [hstep, hsb]
    have hFQ_le : uniformLittlewoodScale Q x y ≤ c_r / (1 - 1 / K) := by
      unfold uniformLittlewoodScale
      change Q * uniformLittlewoodMinNat N x y ≤ _
      have h1 : Q * uniformLittlewoodMinNat N x y ≤
          ((N : ℝ) + 1) * (c_r / (((N : ℝ) + 1) * (1 - 1 / K))) :=
        mul_le_mul (le_of_lt hQ_lt_N1) hV_le (uniformLittlewoodMinNat_nonneg N x y) (by positivity)
      have hN1_ne : ((N : ℝ) + 1) ≠ 0 := by positivity
      have h1K_ne : 1 - 1 / K ≠ 0 := ne_of_gt h1_sub_pos
      have h2 : ((N : ℝ) + 1) * (c_r / (((N : ℝ) + 1) * (1 - 1 / K))) = c_r / (1 - 1 / K) := by
        field_simp
      linarith
    -- Bound `c_r / (1 - 1 / K) - c_r = c_r / (K - 1) ≤ (1 / 2) / (2 / ε) = ε / 4 < ε / 2`
    have herr_K : c_r / (1 - 1 / K) ≤ c_r + ε / 2 := by
      have hKm1_pos : 0 < K - 1 := by linarith
      have hid : c_r / (1 - 1 / K) - c_r = c_r / (K - 1) := by
        have hK_ne : K ≠ 0 := by linarith
        have h1K_ne : 1 - 1 / K ≠ 0 := ne_of_gt h1_sub_pos
        have hKm1_ne : K - 1 ≠ 0 := ne_of_gt hKm1_pos
        field_simp
        ring
      have hcr_div : c_r / (K - 1) ≤ ε / 2 := by
        rw [div_le_iff₀ hKm1_pos]
        have hKm1_ge : 2 / ε ≤ K - 1 := by linarith [hK_ge_eps]
        have hmul_eps : 1 ≤ (ε / 2) * (K - 1) := by
          have h2 : 2 ≤ ε * (K - 1) := (div_le_iff₀ hε).mp hKm1_ge |> fun h => by linarith
          linarith
        have hcr0 : 0 ≤ c_r := by dsimp [c_r]; positivity
        linarith [hcr_lt1, hmul_eps]
      linarith
    linarith [hFQ_le, herr_K, hcr_le]

/-- **Symmetric Conditional Golden-Ratio Upper Bound**:
Whenever either `x` or `y` has divergent convergent ratios,
`L(x, y) ≤ 2 / (3 + √5) = (3 - √5) / 2`. -/
theorem uniformLittlewoodConstant_le_golden_of_divergent {x y : ℝ}
    (h : HasDivergentConvergentRatios x ∨ HasDivergentConvergentRatios y) :
    uniformLittlewoodConstant x y ≤ goldenLittlewoodConstant := by
  rcases h with hx | hy
  · exact uniformLittlewoodConstant_le_golden_of_divergent_left hx y
  · rw [uniformLittlewoodConstant_comm]
    exact uniformLittlewoodConstant_le_golden_of_divergent_left hy x

end TruthMines.LittlewoodConjecture
