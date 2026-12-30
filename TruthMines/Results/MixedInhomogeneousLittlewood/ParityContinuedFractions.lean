/-
Copyright (c) 2026 Truth Mines. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import TruthMines.Results.MixedInhomogeneousLittlewood.Basic
public import Mathlib.Algebra.Ring.Parity

open TruthMines.Core.Geometry.UnitCircleDistance

attribute [local simp] distInt_nonneg distInt_int_cast distInt_neg

/-!
# Parity-Controlled Continued Fractions and the Sharpened Parity-Legendre Inequality

Establishes the continued-fraction recurrence engine, Gauss-map injectivity, irrationality,
non-badly-approximable error bounds, and the sharp `(2B - 1) / (8B)` half-shift lower bound for
continued fractions `[0; b₀, b₁, b₂, ...]` whose initial partial quotient `b₀ ≥ 2B + 1` is odd
and whose subsequent partial quotients `b_{r+1} ≥ 2B` are all even:

1. **Convergent Recurrence and Alternating Error Theory (`cfP`, `cfQ`, `cfVal`,
   `HasAlternatingErrors`)**:
   Constructs `cfVal b = ⨆ m, cfP b (2m) / cfQ b (2m) ∈ (0, 1)`, proves uniqueness, irrationality
   (`irrational_of_hasAlternatingErrors`), Gauss-shift injectivity (`cfVal_injective`), and the
   exact conservation law `cfQ b (r + 1) * |err b θ r| + cfQ b r * |err b θ (r + 1)| = 1`.
2. **All-Odd Convergent Denominators & Sharpened Parity-Legendre Bound
   (`IsOddEvenBounded.odd_cfQ`, `IsOddEvenBounded.even_denom_mul_abs_sub_gt`,
   `IsOddEvenBounded.half_shift_mul_distInt_gt`)**:
   Whenever `b₀ ≥ 2B + 1` is odd and every `b_{r+1} ≥ 2B` (`B ≥ 1`) is even, every convergent
   denominator `cfQ b r` is odd, every coprime fraction `u / v` with even denominator `v ≥ 2`
   satisfies `v * |v * θ - u| > (2B - 1) / (2B)`, and every integer `t ≥ 1` satisfies
   `t * ‖t * θ - 1/2‖ > (2B - 1) / (8B) ≥ 1 / 8`.
3. **Matching Semi-Convergent Upper Witness
   (`IsOddEvenBounded.semi_convergent_witness_upper_bound`)**:
   When `b₁ = 2B`, the integer `t* = ((2B - 1) * b₀ + 1) / 2` satisfies
   `t* * ‖t* * θ - 1/2‖ < (2B - 1) / (8B) + 1 / (8B * b₀) + 1 / (4 * b₂)`.
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.Results.MixedInhomogeneousLittlewood

/-! ## Section 1: Convergent Recurrences and Determinant Identities -/

/-- Numerator `P_r` of the `r`-th convergent of `[0; b₀, b₁, b₂, ...]`, with `P₀ = 0`, `P₁ = 1`,
and `P_{r+2} = b_{r+1} * P_{r+1} + P_r`. -/
def cfP (b : ℕ → ℕ) : ℕ → ℤ
  | 0 => 0
  | 1 => 1
  | r + 2 => (b (r + 1) : ℤ) * cfP b (r + 1) + cfP b r

/-- Denominator `Q_r` of the `r`-th convergent of `[0; b₀, b₁, b₂, ...]`, with `Q₀ = 1`,
`Q₁ = b₀`, and `Q_{r+2} = b_{r+1} * Q_{r+1} + Q_r`. -/
def cfQ (b : ℕ → ℕ) : ℕ → ℤ
  | 0 => 1
  | 1 => (b 0 : ℤ)
  | r + 2 => (b (r + 1) : ℤ) * cfQ b (r + 1) + cfQ b r

theorem cfP_nonneg {b : ℕ → ℕ} (_hb : ∀ k, 1 ≤ b k) : ∀ r : ℕ, 0 ≤ cfP b r
  | 0 => by simp [cfP]
  | 1 => by simp [cfP]
  | r + 2 => by
    simp only [cfP]
    exact add_nonneg (mul_nonneg (Nat.cast_nonneg _) (cfP_nonneg _hb (r + 1))) (cfP_nonneg _hb r)

theorem cfQ_pos {b : ℕ → ℕ} (hb : ∀ k, 1 ≤ b k) : ∀ r : ℕ, 0 < cfQ b r
  | 0 => by simp [cfQ]
  | 1 => by
    simp only [cfQ]
    have h0 : 1 ≤ b 0 := hb 0
    omega
  | r + 2 => by
    simp only [cfQ]
    have h1 : 0 < cfQ b (r + 1) := cfQ_pos hb (r + 1)
    have h2 : 0 < cfQ b r := cfQ_pos hb r
    have hb1 : (1 : ℤ) ≤ (b (r + 1) : ℤ) := by exact_mod_cast hb (r + 1)
    nlinarith

theorem cfQ_strictMono {b : ℕ → ℕ} (hb : ∀ k, 1 ≤ b k) (hb0 : 2 ≤ b 0) : StrictMono (cfQ b) := by
  refine strictMono_nat_of_lt_succ fun r => ?_
  cases r with
  | zero =>
    simp only [cfQ]
    omega
  | succ k =>
    simp only [cfQ]
    have h1 : 0 < cfQ b (k + 1) := cfQ_pos hb (k + 1)
    have h2 : 0 < cfQ b k := cfQ_pos hb k
    have hbk : (1 : ℤ) ≤ (b (k + 1) : ℤ) := by exact_mod_cast hb (k + 1)
    nlinarith

theorem add_one_le_cfQ {b : ℕ → ℕ} (hb : ∀ k, 1 ≤ b k) (hb0 : 2 ≤ b 0) :
    ∀ r : ℕ, (r : ℤ) + 1 ≤ cfQ b r
  | 0 => by simp [cfQ]
  | r + 1 => by
    have ih := add_one_le_cfQ hb hb0 r
    have hlt : cfQ b r < cfQ b (r + 1) := cfQ_strictMono hb hb0 (Nat.lt_succ_self r)
    push_cast
    omega

/-- Fundamental one-step determinant identity `P_{r+1} Q_r - P_r Q_{r+1} = (-1)^r`. -/
theorem cfP_succ_mul_cfQ_sub (b : ℕ → ℕ) :
    ∀ r : ℕ, cfP b (r + 1) * cfQ b r - cfP b r * cfQ b (r + 1) = (-1 : ℤ) ^ r
  | 0 => by simp [cfP, cfQ]
  | r + 1 => by
    have ih := cfP_succ_mul_cfQ_sub b r
    have hstep :
        cfP b (r + 2) * cfQ b (r + 1) - cfP b (r + 1) * cfQ b (r + 2) =
          -(cfP b (r + 1) * cfQ b r - cfP b r * cfQ b (r + 1)) := by
      simp only [cfP, cfQ]
      ring
    rw [hstep, ih, pow_succ]
    ring

/-- Two-step determinant identity `P_{r+2} Q_r - P_r Q_{r+2} = (-1)^r * b_{r+1}`. -/
theorem cfP_add_two_mul_cfQ_sub (b : ℕ → ℕ) (r : ℕ) :
    cfP b (r + 2) * cfQ b r - cfP b r * cfQ b (r + 2) = (-1 : ℤ) ^ r * (b (r + 1) : ℤ) := by
  have hdet := cfP_succ_mul_cfQ_sub b r
  have hstep :
      cfP b (r + 2) * cfQ b r - cfP b r * cfQ b (r + 2) =
        (b (r + 1) : ℤ) * (cfP b (r + 1) * cfQ b r - cfP b r * cfQ b (r + 1)) := by
    simp only [cfP, cfQ]
    ring
  rw [hstep, hdet]
  ring

/-! ## Section 2: Convergent Limit `cfVal`, Alternating Errors, and Gauss-Shift Injectivity -/

/-- Real convergent `P_r / Q_r`. -/
noncomputable def cfRat (b : ℕ → ℕ) (r : ℕ) : ℝ :=
  (cfP b r : ℝ) / (cfQ b r : ℝ)

theorem cfRat_even_strictMono {b : ℕ → ℕ} (hb : ∀ k, 1 ≤ b k) :
    StrictMono (fun m : ℕ => cfRat b (2 * m)) := by
  refine strictMono_nat_of_lt_succ fun m => ?_
  unfold cfRat
  have hq1 : (0 : ℝ) < (cfQ b (2 * m) : ℝ) := by exact_mod_cast cfQ_pos hb (2 * m)
  have hq2 : (0 : ℝ) < (cfQ b (2 * m + 2) : ℝ) := by exact_mod_cast cfQ_pos hb (2 * m + 2)
  have hdet :
      (cfP b (2 * m + 2) : ℝ) * (cfQ b (2 * m) : ℝ) -
        (cfP b (2 * m) : ℝ) * (cfQ b (2 * m + 2) : ℝ) = (b (2 * m + 1) : ℝ) := by
    have hZ := cfP_add_two_mul_cfQ_sub b (2 * m)
    have hpow : (-1 : ℤ) ^ (2 * m) = 1 := by simp [pow_mul]
    rw [hpow, one_mul] at hZ
    exact_mod_cast hZ
  have hb_pos : (0 : ℝ) < (b (2 * m + 1) : ℝ) := by exact_mod_cast hb (2 * m + 1)
  have h2m : 2 * (m + 1) = 2 * m + 2 := by ring
  rw [h2m, div_lt_div_iff₀ hq1 hq2]
  linarith

theorem cfRat_odd_strictAnti {b : ℕ → ℕ} (hb : ∀ k, 1 ≤ b k) :
    StrictAnti (fun m : ℕ => cfRat b (2 * m + 1)) := by
  refine strictAnti_nat_of_succ_lt fun m => ?_
  unfold cfRat
  have hq1 : (0 : ℝ) < (cfQ b (2 * m + 1) : ℝ) := by exact_mod_cast cfQ_pos hb (2 * m + 1)
  have hq2 : (0 : ℝ) < (cfQ b (2 * m + 3) : ℝ) := by exact_mod_cast cfQ_pos hb (2 * m + 3)
  have hdet :
      (cfP b (2 * m + 3) : ℝ) * (cfQ b (2 * m + 1) : ℝ) -
        (cfP b (2 * m + 1) : ℝ) * (cfQ b (2 * m + 3) : ℝ) = -(b (2 * m + 2) : ℝ) := by
    have hZ := cfP_add_two_mul_cfQ_sub b (2 * m + 1)
    have hpow : (-1 : ℤ) ^ (2 * m + 1) = -1 := by simp [pow_add, pow_mul]
    rw [hpow, neg_one_mul] at hZ
    exact_mod_cast hZ
  have hb_pos : (0 : ℝ) < (b (2 * m + 2) : ℝ) := by exact_mod_cast hb (2 * m + 2)
  have h2m : 2 * (m + 1) + 1 = 2 * m + 3 := by ring
  rw [h2m, div_lt_div_iff₀ hq2 hq1]
  linarith

theorem cfRat_even_lt_odd_self {b : ℕ → ℕ} (hb : ∀ k, 1 ≤ b k) (m : ℕ) :
    cfRat b (2 * m) < cfRat b (2 * m + 1) := by
  unfold cfRat
  have hq1 : (0 : ℝ) < (cfQ b (2 * m) : ℝ) := by exact_mod_cast cfQ_pos hb (2 * m)
  have hq2 : (0 : ℝ) < (cfQ b (2 * m + 1) : ℝ) := by exact_mod_cast cfQ_pos hb (2 * m + 1)
  have hdet :
      (cfP b (2 * m + 1) : ℝ) * (cfQ b (2 * m) : ℝ) -
        (cfP b (2 * m) : ℝ) * (cfQ b (2 * m + 1) : ℝ) = 1 := by
    have hZ := cfP_succ_mul_cfQ_sub b (2 * m)
    have hpow : (-1 : ℤ) ^ (2 * m) = 1 := by simp [pow_mul]
    rw [hpow] at hZ
    exact_mod_cast hZ
  rw [div_lt_div_iff₀ hq1 hq2]
  linarith

theorem cfRat_even_lt_odd {b : ℕ → ℕ} (hb : ∀ k, 1 ≤ b k) (m n : ℕ) :
    cfRat b (2 * m) < cfRat b (2 * n + 1) := by
  let k := max m n
  have h1 : cfRat b (2 * m) ≤ cfRat b (2 * k) :=
    (cfRat_even_strictMono hb).monotone (le_max_left m n)
  have h2 : cfRat b (2 * k) < cfRat b (2 * k + 1) := cfRat_even_lt_odd_self hb k
  have h3 : cfRat b (2 * k + 1) ≤ cfRat b (2 * n + 1) :=
    (cfRat_odd_strictAnti hb).antitone (le_max_right m n)
  exact lt_of_le_of_lt h1 (lt_of_lt_of_le h2 h3)

/-- Limit value `[0; b₀, b₁, b₂, ...] = ⨆ m, P_{2m} / Q_{2m}`. -/
noncomputable def cfVal (b : ℕ → ℕ) : ℝ :=
  ⨆ m : ℕ, cfRat b (2 * m)

/-- Linear convergent error `Δ_r = Q_r * θ - P_r`. -/
def cfErr (b : ℕ → ℕ) (θ : ℝ) (r : ℕ) : ℝ :=
  (cfQ b r : ℝ) * θ - (cfP b r : ℝ)

/-- Structural characterization of a real number `θ` having strictly alternating convergent errors
`(-1)^r * (Q_r * θ - P_r) > 0` for all `r : ℕ`. -/
def HasAlternatingErrors (b : ℕ → ℕ) (θ : ℝ) : Prop :=
  ∀ r : ℕ, 0 < (-1 : ℝ) ^ r * cfErr b θ r

theorem hasAlternatingErrors_cfVal {b : ℕ → ℕ} (hb : ∀ k, 1 ≤ b k) :
    HasAlternatingErrors b (cfVal b) := by
  have hbdd : BddAbove (Set.range fun m : ℕ => cfRat b (2 * m)) := by
    refine ⟨cfRat b 1, ?_⟩
    rintro _ ⟨m, rfl⟩
    exact le_of_lt (cfRat_even_lt_odd hb m 0)
  intro r
  rcases Nat.even_or_odd r with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · have h2m : m + m = 2 * m := by ring
    rw [h2m]
    have hlt : cfRat b (2 * m) < cfVal b := by
      have hstep : cfRat b (2 * m) < cfRat b (2 * (m + 1)) :=
        cfRat_even_strictMono hb (Nat.lt_succ_self m)
      have hsup : cfRat b (2 * (m + 1)) ≤ cfVal b := le_ciSup hbdd (m + 1)
      exact lt_of_lt_of_le hstep hsup
    have hq_pos : (0 : ℝ) < (cfQ b (2 * m) : ℝ) := by exact_mod_cast cfQ_pos hb (2 * m)
    unfold cfRat at hlt
    have herr_pos : 0 < (cfQ b (2 * m) : ℝ) * cfVal b - (cfP b (2 * m) : ℝ) := by
      have := (div_lt_iff₀ hq_pos).mp hlt
      linarith
    have hpow : (-1 : ℝ) ^ (2 * m) = 1 := by simp [pow_mul]
    unfold cfErr
    rw [hpow, one_mul]
    exact herr_pos
  · have hlt : cfVal b < cfRat b (2 * m + 1) := by
      have hsup : cfVal b ≤ cfRat b (2 * (m + 1) + 1) :=
        ciSup_le fun k => le_of_lt (cfRat_even_lt_odd hb k (m + 1))
      have hstep : cfRat b (2 * (m + 1) + 1) < cfRat b (2 * m + 1) :=
        cfRat_odd_strictAnti hb (Nat.lt_succ_self m)
      exact lt_of_le_of_lt hsup hstep
    have hq_pos : (0 : ℝ) < (cfQ b (2 * m + 1) : ℝ) := by exact_mod_cast cfQ_pos hb (2 * m + 1)
    unfold cfRat at hlt
    have herr_neg : (cfQ b (2 * m + 1) : ℝ) * cfVal b - (cfP b (2 * m + 1) : ℝ) < 0 := by
      have := (lt_div_iff₀ hq_pos).mp hlt
      linarith
    have hpow : (-1 : ℝ) ^ (2 * m + 1) = -1 := by simp [pow_add, pow_mul]
    unfold cfErr
    rw [hpow]
    linarith

theorem cfErr_add_two (b : ℕ → ℕ) (θ : ℝ) (r : ℕ) :
    cfErr b θ (r + 2) = (b (r + 1) : ℝ) * cfErr b θ (r + 1) + cfErr b θ r := by
  simp only [cfErr, cfP, cfQ]
  push_cast
  ring

theorem HasAlternatingErrors.sign_mul_eq_abs {b : ℕ → ℕ} {θ : ℝ}
    (hθ : HasAlternatingErrors b θ) (r : ℕ) :
    (-1 : ℝ) ^ r * cfErr b θ r = |cfErr b θ r| := by
  have hpos := hθ r
  have habs : |(-1 : ℝ) ^ r * cfErr b θ r| = |cfErr b θ r| := by
    rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
  rw [← habs, abs_of_pos hpos]

theorem HasAlternatingErrors.cfErr_eq_sign_mul_abs {b : ℕ → ℕ} {θ : ℝ}
    (hθ : HasAlternatingErrors b θ) (r : ℕ) :
    cfErr b θ r = (-1 : ℝ) ^ r * |cfErr b θ r| := by
  rw [← hθ.sign_mul_eq_abs r, ← mul_assoc, ← pow_add, show r + r = 2 * r by ring]
  simp [pow_mul]

theorem HasAlternatingErrors.abs_cfErr_pos {b : ℕ → ℕ} {θ : ℝ}
    (hθ : HasAlternatingErrors b θ) (r : ℕ) :
    0 < |cfErr b θ r| := by
  rw [← hθ.sign_mul_eq_abs r]
  exact hθ r

theorem HasAlternatingErrors.theta_pos {b : ℕ → ℕ} {θ : ℝ}
    (hθ : HasAlternatingErrors b θ) : 0 < θ := by
  have h0 := hθ 0
  simpa [cfErr, cfP, cfQ] using h0

theorem HasAlternatingErrors.abs_cfErr_zero {b : ℕ → ℕ} {θ : ℝ}
    (hθ : HasAlternatingErrors b θ) : |cfErr b θ 0| = θ := by
  have h0 := hθ.theta_pos
  simp [cfErr, cfP, cfQ, abs_of_pos h0]

/-- Magnitude recurrence `|Δ_r| = b_{r+1} * |Δ_{r+1}| + |Δ_{r+2}|`. -/
theorem HasAlternatingErrors.abs_cfErr_rec {b : ℕ → ℕ} {θ : ℝ}
    (hθ : HasAlternatingErrors b θ) (r : ℕ) :
    |cfErr b θ r| = (b (r + 1) : ℝ) * |cfErr b θ (r + 1)| + |cfErr b θ (r + 2)| := by
  have hrec := cfErr_add_two b θ r
  have h0 := hθ.cfErr_eq_sign_mul_abs r
  have h1 := hθ.cfErr_eq_sign_mul_abs (r + 1)
  have h2 := hθ.cfErr_eq_sign_mul_abs (r + 2)
  rw [h0, h1, h2] at hrec
  have hmul := congrArg (fun x => (-1 : ℝ) ^ r * x) hrec
  have hpow1 : (-1 : ℝ) ^ r * (-1 : ℝ) ^ r = 1 := by
    rw [← pow_add, show r + r = 2 * r by ring]; simp [pow_mul]
  have hpow2 : (-1 : ℝ) ^ r * (-1 : ℝ) ^ (r + 1) = -1 := by
    rw [← pow_add, show r + (r + 1) = 2 * r + 1 by ring]; simp [pow_add, pow_mul]
  have hpow3 : (-1 : ℝ) ^ r * (-1 : ℝ) ^ (r + 2) = 1 := by
    rw [← pow_add, show r + (r + 2) = 2 * (r + 1) by ring]; simp [pow_mul]
  have hsimp :
      (-1 : ℝ) ^ r * ((-1 : ℝ) ^ (r + 2) * |cfErr b θ (r + 2)|) = |cfErr b θ (r + 2)| := by
    rw [← mul_assoc, hpow3, one_mul]
  have hsimpR :
      (-1 : ℝ) ^ r *
          ((b (r + 1) : ℝ) * ((-1 : ℝ) ^ (r + 1) * |cfErr b θ (r + 1)|) +
            (-1 : ℝ) ^ r * |cfErr b θ r|) =
        -(b (r + 1) : ℝ) * |cfErr b θ (r + 1)| + |cfErr b θ r| := by
    calc
      (-1 : ℝ) ^ r *
          ((b (r + 1) : ℝ) * ((-1 : ℝ) ^ (r + 1) * |cfErr b θ (r + 1)|) +
            (-1 : ℝ) ^ r * |cfErr b θ r|)
          = (b (r + 1) : ℝ) * (((-1 : ℝ) ^ r * (-1 : ℝ) ^ (r + 1)) * |cfErr b θ (r + 1)|) +
              ((-1 : ℝ) ^ r * (-1 : ℝ) ^ r) * |cfErr b θ r| := by ring
      _ = -(b (r + 1) : ℝ) * |cfErr b θ (r + 1)| + |cfErr b θ r| := by
            rw [hpow2, hpow1]; ring
  rw [hsimp, hsimpR] at hmul
  linarith

/-- Conservation identity `Q_{r+1} * |Δ_r| + Q_r * |Δ_{r+1}| = 1` for every `r : ℕ`. -/
theorem HasAlternatingErrors.conservation {b : ℕ → ℕ} {θ : ℝ}
    (hθ : HasAlternatingErrors b θ) (r : ℕ) :
    (cfQ b (r + 1) : ℝ) * |cfErr b θ r| + (cfQ b r : ℝ) * |cfErr b θ (r + 1)| = 1 := by
  have hdet :
      (cfP b (r + 1) : ℝ) * (cfQ b r : ℝ) - (cfP b r : ℝ) * (cfQ b (r + 1) : ℝ) = (-1 : ℝ) ^ r := by
    exact_mod_cast cfP_succ_mul_cfQ_sub b r
  have hlin :
      (cfQ b (r + 1) : ℝ) * cfErr b θ r - (cfQ b r : ℝ) * cfErr b θ (r + 1) = (-1 : ℝ) ^ r := by
    unfold cfErr
    linarith [show (cfQ b (r + 1) : ℝ) * ((cfQ b r : ℝ) * θ - (cfP b r : ℝ)) -
        (cfQ b r : ℝ) * ((cfQ b (r + 1) : ℝ) * θ - (cfP b (r + 1) : ℝ)) =
        (cfP b (r + 1) : ℝ) * (cfQ b r : ℝ) - (cfP b r : ℝ) * (cfQ b (r + 1) : ℝ) by ring]
  have hmul := congrArg (fun x => (-1 : ℝ) ^ r * x) hlin
  have hpow1 : (-1 : ℝ) ^ r * (-1 : ℝ) ^ r = 1 := by
    rw [← pow_add, show r + r = 2 * r by ring]; simp [pow_mul]
  have hr1 : (-1 : ℝ) ^ r * cfErr b θ r = |cfErr b θ r| := hθ.sign_mul_eq_abs r
  have hr2 : -((-1 : ℝ) ^ r * cfErr b θ (r + 1)) = |cfErr b θ (r + 1)| := by
    rw [← hθ.sign_mul_eq_abs (r + 1), pow_succ]
    ring
  calc
    (cfQ b (r + 1) : ℝ) * |cfErr b θ r| + (cfQ b r : ℝ) * |cfErr b θ (r + 1)|
        = (cfQ b (r + 1) : ℝ) * ((-1 : ℝ) ^ r * cfErr b θ r) +
            (cfQ b r : ℝ) * (-((-1 : ℝ) ^ r * cfErr b θ (r + 1))) := by rw [hr1, hr2]
    _ = (-1 : ℝ) ^ r * ((cfQ b (r + 1) : ℝ) * cfErr b θ r - (cfQ b r : ℝ) * cfErr b θ (r + 1)) := by
          ring
    _ = (-1 : ℝ) ^ r * (-1 : ℝ) ^ r := hmul
    _ = 1 := hpow1

theorem HasAlternatingErrors.abs_cfErr_lt_inv_cfQ_succ {b : ℕ → ℕ} {θ : ℝ}
    (hb : ∀ k, 1 ≤ b k) (hθ : HasAlternatingErrors b θ) (r : ℕ) :
    |cfErr b θ r| < 1 / (cfQ b (r + 1) : ℝ) := by
  have hcons := hθ.conservation r
  have hqr_pos : (0 : ℝ) < (cfQ b r : ℝ) := by exact_mod_cast cfQ_pos hb r
  have hqr1_pos : (0 : ℝ) < (cfQ b (r + 1) : ℝ) := by exact_mod_cast cfQ_pos hb (r + 1)
  have herr1_pos : 0 < |cfErr b θ (r + 1)| := hθ.abs_cfErr_pos (r + 1)
  have hprod_pos : 0 < (cfQ b r : ℝ) * |cfErr b θ (r + 1)| := mul_pos hqr_pos herr1_pos
  rw [lt_div_iff₀ hqr1_pos, mul_comm]
  linarith

/-- Uniqueness: at most one real number `θ` has strictly alternating convergent errors for `b`. -/
theorem HasAlternatingErrors.eq_of_both {b : ℕ → ℕ} {θ₁ θ₂ : ℝ}
    (hb : ∀ k, 1 ≤ b k) (hb0 : 2 ≤ b 0)
    (h₁ : HasAlternatingErrors b θ₁) (h₂ : HasAlternatingErrors b θ₂) :
    θ₁ = θ₂ := by
  by_contra hne
  have hpos : 0 < |θ₁ - θ₂| := abs_pos.mpr (sub_ne_zero.mpr hne)
  obtain ⟨r, hr⟩ := exists_nat_gt (2 / |θ₁ - θ₂|)
  have hqr_ge : ((r : ℝ) + 1) ≤ (cfQ b r : ℝ) := by exact_mod_cast add_one_le_cfQ hb hb0 r
  have hqr_pos : (0 : ℝ) < (cfQ b r : ℝ) := by exact_mod_cast cfQ_pos hb r
  have hqr1_pos : (0 : ℝ) < (cfQ b (r + 1) : ℝ) := by exact_mod_cast cfQ_pos hb (r + 1)
  have hqr1_ge1 : (1 : ℝ) ≤ (cfQ b (r + 1) : ℝ) := by
    have : (1 : ℤ) ≤ cfQ b (r + 1) := cfQ_pos hb (r + 1)
    exact_mod_cast this
  have hdiff : (cfQ b r : ℝ) * (θ₁ - θ₂) = cfErr b θ₁ r - cfErr b θ₂ r := by
    unfold cfErr; ring
  have hbound : (cfQ b r : ℝ) * |θ₁ - θ₂| < 2 := by
    have he1 : |cfErr b θ₁ r| < 1 / (cfQ b (r + 1) : ℝ) := h₁.abs_cfErr_lt_inv_cfQ_succ hb r
    have he2 : |cfErr b θ₂ r| < 1 / (cfQ b (r + 1) : ℝ) := h₂.abs_cfErr_lt_inv_cfQ_succ hb r
    have hinv_le : 1 / (cfQ b (r + 1) : ℝ) ≤ 1 := div_le_one_of_le₀ hqr1_ge1 (le_of_lt hqr1_pos)
    calc
      (cfQ b r : ℝ) * |θ₁ - θ₂| = |(cfQ b r : ℝ) * (θ₁ - θ₂)| := by
        rw [abs_mul, abs_of_pos hqr_pos]
      _ = |cfErr b θ₁ r - cfErr b θ₂ r| := by rw [hdiff]
      _ ≤ |cfErr b θ₁ r| + |cfErr b θ₂ r| := abs_sub _ _
      _ < 1 + 1 := by linarith
      _ = 2 := by norm_num
  have hlower : 2 < (cfQ b r : ℝ) * |θ₁ - θ₂| := by
    have h1 : 2 < (r : ℝ) * |θ₁ - θ₂| := (div_lt_iff₀ hpos).mp hr
    nlinarith
  linarith

theorem HasAlternatingErrors.eq_cfVal {b : ℕ → ℕ} {θ : ℝ}
    (hb : ∀ k, 1 ≤ b k) (hb0 : 2 ≤ b 0) (hθ : HasAlternatingErrors b θ) :
    θ = cfVal b :=
  hθ.eq_of_both hb hb0 (hasAlternatingErrors_cfVal hb)

/-- Every real number `θ` with strictly alternating convergent errors (`b₀ ≥ 2`, `b_k ≥ 1`) is
irrational. -/
theorem HasAlternatingErrors.irrational {b : ℕ → ℕ} {θ : ℝ}
    (hb : ∀ k, 1 ≤ b k) (hb0 : 2 ≤ b 0) (hθ : HasAlternatingErrors b θ) :
    Irrational θ := by
  rintro ⟨q, hq⟩
  let v : ℕ := q.den
  let u : ℤ := q.num
  have hv_pos : 0 < v := q.pos
  have hvR_pos : (0 : ℝ) < (v : ℝ) := Nat.cast_pos.mpr hv_pos
  have hθ_eq : θ = (u : ℝ) / (v : ℝ) := by
    rw [← hq]
    exact Rat.cast_def q
  obtain ⟨r, hr⟩ := exists_nat_gt (v : ℝ)
  have hqr1_ge : ((r : ℝ) + 2) ≤ (cfQ b (r + 1) : ℝ) := by
    have hZ : ((r + 1 : ℕ) : ℤ) + 1 ≤ cfQ b (r + 1) := add_one_le_cfQ hb hb0 (r + 1)
    have hR : (((r + 1 : ℕ) : ℝ) + 1) ≤ (cfQ b (r + 1) : ℝ) := by exact_mod_cast hZ
    push_cast at hR
    linarith
  have hqr1_pos : (0 : ℝ) < (cfQ b (r + 1) : ℝ) := by exact_mod_cast cfQ_pos hb (r + 1)
  let N : ℤ := cfQ b r * u - cfP b r * (v : ℤ)
  have hNR : (N : ℝ) = (v : ℝ) * cfErr b θ r := by
    dsimp [N, cfErr]
    rw [hθ_eq]
    push_cast
    field_simp
  have hN_ne : N ≠ 0 := by
    intro hNz
    have h0 : (N : ℝ) = 0 := by exact_mod_cast hNz
    rw [hNR] at h0
    have herr0 : cfErr b θ r = 0 := (mul_eq_zero.mp h0).resolve_left (ne_of_gt hvR_pos)
    have habs0 : |cfErr b θ r| = 0 := by simp [herr0]
    linarith [hθ.abs_cfErr_pos r]
  have hN_ge1 : (1 : ℝ) ≤ |(N : ℝ)| := by
    have : 1 ≤ N.natAbs := Int.natAbs_pos.mpr hN_ne
    rw [abs_intCast_eq_natAbs]
    exact_mod_cast this
  have hN_lt1 : |(N : ℝ)| < 1 := by
    rw [hNR, abs_mul, abs_of_pos hvR_pos]
    have herr_lt := hθ.abs_cfErr_lt_inv_cfQ_succ hb r
    calc
      (v : ℝ) * |cfErr b θ r| < (v : ℝ) * (1 / (cfQ b (r + 1) : ℝ)) :=
        mul_lt_mul_of_pos_left herr_lt hvR_pos
      _ = (v : ℝ) / (cfQ b (r + 1) : ℝ) := mul_one_div _ _
      _ < 1 := (div_lt_one hqr1_pos).mpr (by linarith)
  linarith

/-- If the partial quotients `b (r + 1)` are unbounded, then `θ` is **not badly approximable**:
for every `ε > 0` and every `M : ℕ`, there exists `q ≥ M` (`q ≥ 1`) with `q * ‖q * θ‖ < ε`. -/
theorem HasAlternatingErrors.not_badly_approximable {b : ℕ → ℕ} {θ : ℝ}
    (hb : ∀ k, 1 ≤ b k) (hb0 : 2 ≤ b 0)
    (hunb : ∀ K N : ℕ, ∃ r : ℕ, N ≤ r ∧ K ≤ b (r + 1))
    (hθ : HasAlternatingErrors b θ) :
    ∀ ε : ℝ, 0 < ε → ∀ M : ℕ, ∃ q : ℕ, M ≤ q ∧ 1 ≤ q ∧ (q : ℝ) * distInt ((q : ℝ) * θ) < ε := by
  intro ε hε M
  obtain ⟨K, hK⟩ := exists_nat_gt (max 1 (1 / ε))
  obtain ⟨r, hrM, hbK⟩ := hunb K M
  let q : ℕ := (cfQ b (r + 1)).toNat
  have hqZ_pos : 0 < cfQ b (r + 1) := cfQ_pos hb (r + 1)
  have hq_eq : (q : ℤ) = cfQ b (r + 1) := Int.toNat_of_nonneg (le_of_lt hqZ_pos)
  have hq1 : 1 ≤ q := by
    have : (1 : ℤ) ≤ (q : ℤ) := by rw [hq_eq]; exact hqZ_pos
    exact_mod_cast this
  have hqM : M ≤ q := by
    have hr_le : ((r + 1 : ℕ) : ℤ) + 1 ≤ (q : ℤ) := by
      rw [hq_eq]; exact add_one_le_cfQ hb hb0 (r + 1)
    omega
  refine ⟨q, hqM, hq1, ?_⟩
  have hqR_eq : (q : ℝ) = (cfQ b (r + 1) : ℝ) := by exact_mod_cast hq_eq
  have hqR_pos : (0 : ℝ) < (q : ℝ) := by positivity
  have hdist_le : distInt ((q : ℝ) * θ) ≤ |cfErr b θ (r + 1)| := by
    rw [hqR_eq]
    simpa [cfErr] using distInt_le_abs_sub_int ((cfQ b (r + 1) : ℝ) * θ) (cfP b (r + 1))
  have herr_lt : (cfQ b (r + 1) : ℝ) * |cfErr b θ (r + 1)| < 1 / (b (r + 1) : ℝ) := by
    have herr_inv := hθ.abs_cfErr_lt_inv_cfQ_succ hb (r + 1)
    have hqr2_pos : (0 : ℝ) < (cfQ b (r + 2) : ℝ) := by exact_mod_cast cfQ_pos hb (r + 2)
    have hqr_pos : (0 : ℝ) < (cfQ b r : ℝ) := by exact_mod_cast cfQ_pos hb r
    have hqr2_gt : (b (r + 1) : ℝ) * (cfQ b (r + 1) : ℝ) < (cfQ b (r + 2) : ℝ) := by
      simp only [cfQ]
      push_cast
      linarith
    have hb_pos : (0 : ℝ) < (b (r + 1) : ℝ) := by exact_mod_cast hb (r + 1)
    have hprod_lt : (cfQ b (r + 1) : ℝ) * |cfErr b θ (r + 1)| <
        (cfQ b (r + 1) : ℝ) / (cfQ b (r + 2) : ℝ) := by
      have hq1_pos : (0 : ℝ) < (cfQ b (r + 1) : ℝ) := by exact_mod_cast hqZ_pos
      calc
        (cfQ b (r + 1) : ℝ) * |cfErr b θ (r + 1)|
            < (cfQ b (r + 1) : ℝ) * (1 / (cfQ b (r + 2) : ℝ)) :=
              mul_lt_mul_of_pos_left herr_inv hq1_pos
        _ = (cfQ b (r + 1) : ℝ) / (cfQ b (r + 2) : ℝ) := mul_one_div _ _
    have hdiv_lt : (cfQ b (r + 1) : ℝ) / (cfQ b (r + 2) : ℝ) < 1 / (b (r + 1) : ℝ) := by
      rw [div_lt_div_iff₀ hqr2_pos hb_pos]
      nlinarith [show (0 : ℝ) < (cfQ b (r + 1) : ℝ) by exact_mod_cast hqZ_pos]
    exact lt_trans hprod_lt hdiv_lt
  have h1div_lt : 1 / (b (r + 1) : ℝ) < ε := by
    have h1 : 1 / ε < (K : ℝ) := lt_of_le_of_lt (le_max_right _ _) hK
    have h2 : (K : ℝ) ≤ (b (r + 1) : ℝ) := by exact_mod_cast hbK
    have hb_pos : (0 : ℝ) < (b (r + 1) : ℝ) := by exact_mod_cast hb (r + 1)
    have hmul : 1 < (b (r + 1) : ℝ) * ε := by
      have : 1 < (K : ℝ) * ε := (div_lt_iff₀ hε).mp h1
      nlinarith
    exact (div_lt_iff₀ hb_pos).mpr (by linarith)
  calc
    (q : ℝ) * distInt ((q : ℝ) * θ) ≤ (q : ℝ) * |cfErr b θ (r + 1)| :=
      mul_le_mul_of_nonneg_left hdist_le (le_of_lt hqR_pos)
    _ = (cfQ b (r + 1) : ℝ) * |cfErr b θ (r + 1)| := by rw [hqR_eq]
    _ < 1 / (b (r + 1) : ℝ) := herr_lt
    _ < ε := h1div_lt

/-- Gauss-map step for alternating errors: if `θ` has alternating errors for `b` (`∀ k, 2 ≤ b k`),
then `⌊1 / θ⌋ = b 0` and `(1 / θ) - b 0` has alternating errors for `fun k => b (k + 1)`. -/
theorem HasAlternatingErrors.floor_inv_and_shift {b : ℕ → ℕ} {θ : ℝ}
    (hb : ∀ k, 2 ≤ b k) (hθ : HasAlternatingErrors b θ) :
    ⌊1 / θ⌋ = (b 0 : ℤ) ∧ HasAlternatingErrors (fun k => b (k + 1)) (1 / θ - (b 0 : ℝ)) := by
  have hb1 : ∀ k, 1 ≤ b k := fun k => le_trans (by norm_num) (hb k)
  have hθ_pos : 0 < θ := hθ.theta_pos
  have hcons0 := hθ.conservation 0
  rw [hθ.abs_cfErr_zero] at hcons0
  simp only [cfQ, Int.cast_one, one_mul] at hcons0
  push_cast at hcons0
  have herr1_eq : cfErr b θ 1 = -|cfErr b θ 1| := by
    simpa using hθ.cfErr_eq_sign_mul_abs 1
  have herr1_lt_θ : |cfErr b θ 1| < θ := by
    have hrec0 := hθ.abs_cfErr_rec 0
    rw [hθ.abs_cfErr_zero] at hrec0
    have hb1_ge2 : (2 : ℝ) ≤ (b 1 : ℝ) := by exact_mod_cast hb 1
    have he1_pos : 0 < |cfErr b θ 1| := hθ.abs_cfErr_pos 1
    have he2_pos : 0 < |cfErr b θ 2| := hθ.abs_cfErr_pos 2
    nlinarith
  have hinv_eq : 1 / θ = (b 0 : ℝ) + |cfErr b θ 1| / θ := by
    rw [div_eq_iff (ne_of_gt hθ_pos)]
    calc
      1 = (b 0 : ℝ) * θ + |cfErr b θ 1| := hcons0.symm
      _ = ((b 0 : ℝ) + |cfErr b θ 1| / θ) * θ := by
        rw [add_mul, div_mul_cancel₀ _ (ne_of_gt hθ_pos)]
  have hfrac_pos : 0 < |cfErr b θ 1| / θ := div_pos (hθ.abs_cfErr_pos 1) hθ_pos
  have hfrac_lt1 : |cfErr b θ 1| / θ < 1 := (div_lt_one hθ_pos).mpr herr1_lt_θ
  have hfloor : ⌊1 / θ⌋ = (b 0 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    push_cast
    rw [hinv_eq]
    constructor <;> linarith
  refine ⟨hfloor, ?_⟩
  let b' : ℕ → ℕ := fun k => b (k + 1)
  let θ' : ℝ := 1 / θ - (b 0 : ℝ)
  have herr_pair : ∀ r : ℕ,
      cfErr b' θ' r = -cfErr b θ (r + 1) / θ ∧
        cfErr b' θ' (r + 1) = -cfErr b θ (r + 2) / θ := by
    intro r
    induction r with
    | zero =>
      refine ⟨?_, ?_⟩
      · simp only [cfErr, cfP, cfQ]
        dsimp [θ']
        push_cast
        field_simp [ne_of_gt hθ_pos]
        ring
      · simp only [cfErr, cfP, cfQ, b']
        dsimp [θ']
        push_cast
        field_simp [ne_of_gt hθ_pos]
        ring
    | succ k ih =>
      refine ⟨ih.2, ?_⟩
      rw [cfErr_add_two b' θ' k, ih.2, ih.1]
      have hrec := cfErr_add_two b θ (k + 1)
      dsimp [b']
      rw [hrec]
      ring
  intro r
  rw [(herr_pair r).1]
  have hnext := hθ (r + 1)
  have hnum : (-1 : ℝ) ^ r * (-cfErr b θ (r + 1) / θ) =
      ((-1 : ℝ) ^ (r + 1) * cfErr b θ (r + 1)) / θ := by
    rw [pow_succ]
    ring
  rw [hnum]
  exact div_pos hnext hθ_pos

/-- Injectivity of `cfVal` on sequences with partial quotients `≥ 2`: distinct partial-quotient
sequences yield distinct irrational real numbers. -/
theorem cfVal_injective {b₁ b₂ : ℕ → ℕ}
    (hb₁ : ∀ k, 2 ≤ b₁ k) (hb₂ : ∀ k, 2 ≤ b₂ k) (heq : cfVal b₁ = cfVal b₂) :
    b₁ = b₂ := by
  have key : ∀ n : ℕ, ∀ (c₁ c₂ : ℕ → ℕ),
      (∀ k, 2 ≤ c₁ k) → (∀ k, 2 ≤ c₂ k) → cfVal c₁ = cfVal c₂ → c₁ n = c₂ n := by
    intro n
    induction n with
    | zero =>
      intro c₁ c₂ hc₁ hc₂ hval
      have ha₁ := hasAlternatingErrors_cfVal (fun k => le_trans (by norm_num) (hc₁ k))
      have ha₂ := hasAlternatingErrors_cfVal (fun k => le_trans (by norm_num) (hc₂ k))
      have hf₁ := (ha₁.floor_inv_and_shift hc₁).1
      have hf₂ := (ha₂.floor_inv_and_shift hc₂).1
      rw [hval] at hf₁
      have hZ : (c₁ 0 : ℤ) = (c₂ 0 : ℤ) := hf₁.symm.trans hf₂
      exact_mod_cast hZ
    | succ m ih =>
      intro c₁ c₂ hc₁ hc₂ hval
      have ha₁ := hasAlternatingErrors_cfVal (fun k => le_trans (by norm_num) (hc₁ k))
      have ha₂ := hasAlternatingErrors_cfVal (fun k => le_trans (by norm_num) (hc₂ k))
      obtain ⟨hf₁, hs₁⟩ := ha₁.floor_inv_and_shift hc₁
      obtain ⟨hf₂, hs₂⟩ := ha₂.floor_inv_and_shift hc₂
      have hc0 : c₁ 0 = c₂ 0 := by
        rw [hval] at hf₁
        exact_mod_cast (hf₁.symm.trans hf₂)
      let c₁' : ℕ → ℕ := fun k => c₁ (k + 1)
      let c₂' : ℕ → ℕ := fun k => c₂ (k + 1)
      have hc₁' : ∀ k, 2 ≤ c₁' k := fun k => hc₁ (k + 1)
      have hc₂' : ∀ k, 2 ≤ c₂' k := fun k => hc₂ (k + 1)
      have hv₁' : 1 / cfVal c₁ - (c₁ 0 : ℝ) = cfVal c₁' :=
        hs₁.eq_cfVal (fun k => le_trans (by norm_num) (hc₁' k)) (hc₁' 0)
      have hv₂' : 1 / cfVal c₂ - (c₂ 0 : ℝ) = cfVal c₂' :=
        hs₂.eq_cfVal (fun k => le_trans (by norm_num) (hc₂' k)) (hc₂' 0)
      have hval' : cfVal c₁' = cfVal c₂' := by
        rw [← hv₁', ← hv₂', hval, hc0]
      exact ih c₁' c₂' hc₁' hc₂' hval'
  funext n
  exact key n b₁ b₂ hb₁ hb₂ heq


/-! ## Section 3: The Sharpened Parity-Legendre Inequality and `(2B - 1) / (8B)` Bound -/

/-- Parity-and-lower-bound hypothesis on partial quotients `[0; b₀, b₁, b₂, ...]`:
`1 ≤ B`, `b₀ ≥ 2B + 1` is odd, and every subsequent `b_{r+1} ≥ 2B` is even. -/
def IsOddEvenBounded (B : ℕ) (b : ℕ → ℕ) : Prop :=
  1 ≤ B ∧ Odd (b 0) ∧ 2 * B + 1 ≤ b 0 ∧ ∀ r : ℕ, Even (b (r + 1)) ∧ 2 * B ≤ b (r + 1)

theorem IsOddEvenBounded.one_le_B {B : ℕ} {b : ℕ → ℕ} (h : IsOddEvenBounded B b) : 1 ≤ B :=
  h.1

theorem IsOddEvenBounded.two_B_le {B : ℕ} {b : ℕ → ℕ} (h : IsOddEvenBounded B b) :
    ∀ k : ℕ, 2 * B ≤ b k
  | 0 => by have := h.2.2.1; omega
  | r + 1 => (h.2.2.2 r).2

theorem IsOddEvenBounded.two_le {B : ℕ} {b : ℕ → ℕ} (h : IsOddEvenBounded B b) (k : ℕ) :
    2 ≤ b k := by
  have hB := h.one_le_B
  have hk := h.two_B_le k
  omega

theorem IsOddEvenBounded.one_le {B : ℕ} {b : ℕ → ℕ} (h : IsOddEvenBounded B b) (k : ℕ) :
    1 ≤ b k :=
  le_trans (by norm_num) (h.two_le k)

/-- Under `IsOddEvenBounded B b`, **every** convergent denominator `cfQ b r` (`r ≥ 0`) is odd. -/
theorem IsOddEvenBounded.odd_cfQ {B : ℕ} {b : ℕ → ℕ} (h : IsOddEvenBounded B b) :
    ∀ r : ℕ, Odd (cfQ b r)
  | 0 => by simp [cfQ]
  | 1 => by
    simp only [cfQ]
    rcases h.2.1 with ⟨k, hk⟩
    exact ⟨(k : ℤ), by push_cast [hk]; ring⟩
  | r + 2 => by
    simp only [cfQ]
    rcases (h.2.2.2 r).1 with ⟨m, hm⟩
    rcases h.odd_cfQ r with ⟨k, hk⟩
    refine ⟨(m : ℤ) * cfQ b (r + 1) + k, ?_⟩
    have hmZ : (b (r + 1) : ℤ) = 2 * (m : ℤ) := by omega
    rw [hmZ, hk]
    ring

/-- Every even integer `v ≥ 2` falls strictly between two consecutive odd convergent denominators:
`cfQ b r < v < cfQ b (r + 1)`. -/
theorem IsOddEvenBounded.exists_cfQ_bracket {B : ℕ} {b : ℕ → ℕ} (h : IsOddEvenBounded B b)
    {v : ℤ} (hv2 : 2 ≤ v) (hveven : Even v) :
    ∃ r : ℕ, cfQ b r < v ∧ v < cfQ b (r + 1) := by
  let R : ℕ := v.toNat
  have hvR : (R : ℤ) = v := Int.toNat_of_nonneg (by omega)
  have hR_lt : v < cfQ b R := by
    have := add_one_le_cfQ h.one_le (h.two_le 0) R
    omega
  let S : Finset ℕ := (Finset.range (R + 1)).filter (fun r => cfQ b r ≤ v)
  have h0S : 0 ∈ S := by
    simp only [S, Finset.mem_filter, Finset.mem_range, cfQ]
    omega
  have hSne : S.Nonempty := ⟨0, h0S⟩
  let r : ℕ := S.max' hSne
  have hrS : r ∈ S := Finset.max'_mem S hSne
  have hr_range : r < R + 1 := (Finset.mem_filter.mp hrS).1 |> Finset.mem_range.mp
  have hr_le : cfQ b r ≤ v := (Finset.mem_filter.mp hrS).2
  have hr_lt_R : r < R := by
    by_contra hge
    have heq : r = R := by omega
    rw [heq] at hr_le
    omega
  have hnext_gt : v < cfQ b (r + 1) := by
    by_contra hle
    push Not at hle
    have hmem : r + 1 ∈ S := by
      simp only [S, Finset.mem_filter, Finset.mem_range]
      exact ⟨by omega, hle⟩
    have := Finset.le_max' S (r + 1) hmem
    omega
  have hr_ne : cfQ b r ≠ v := by
    intro heq
    rcases h.odd_cfQ r with ⟨k, hk⟩
    rcases hveven with ⟨m, hm⟩
    omega
  exact ⟨r, lt_of_le_of_ne hr_le hr_ne, hnext_gt⟩

private theorem semi_convergent_step_gt {B B' : ℕ} {b : ℕ → ℕ} {θ : ℝ}
    (h : IsOddEvenBounded B b) (hθ : HasAlternatingErrors b θ)
    (hB' : 1 ≤ B') (s : ℕ) (hbs1 : 2 * B' ≤ b (s + 1)) {c v : ℝ}
    (hc1 : 1 ≤ c) (hc_le : c ≤ (b (s + 1) : ℝ) - 1)
    (hv_eq : v = c * (cfQ b (s + 1) : ℝ) + (cfQ b s : ℝ)) :
    (2 * (B' : ℝ) - 1) / (2 * (B' : ℝ)) <
      v * (((b (s + 1) : ℝ) - c) * |cfErr b θ (s + 1)| + |cfErr b θ (s + 2)|) := by
  have hB'_pos : (0 : ℝ) < (B' : ℝ) := Nat.cast_pos.mpr hB'
  have hqs_pos : (0 : ℝ) < (cfQ b s : ℝ) := by exact_mod_cast cfQ_pos h.one_le s
  have hqs1_pos : (0 : ℝ) < (cfQ b (s + 1) : ℝ) := by exact_mod_cast cfQ_pos h.one_le (s + 1)
  have hΔs1_pos : 0 < |cfErr b θ (s + 1)| := hθ.abs_cfErr_pos (s + 1)
  have hΔs2_pos : 0 < |cfErr b θ (s + 2)| := hθ.abs_cfErr_pos (s + 2)
  have hcons_s1 :
      (cfQ b (s + 2) : ℝ) * |cfErr b θ (s + 1)| + (cfQ b (s + 1) : ℝ) * |cfErr b θ (s + 2)| = 1 :=
    hθ.conservation (s + 1)
  have hbs1_ge : 2 * (B' : ℝ) ≤ (b (s + 1) : ℝ) := by exact_mod_cast hbs1
  have hqs2_eq :
      (cfQ b (s + 2) : ℝ) = (b (s + 1) : ℝ) * (cfQ b (s + 1) : ℝ) + (cfQ b s : ℝ) := by
    simp only [cfQ]; push_cast; rfl
  have hquad : (b (s + 1) : ℝ) - 1 ≤ c * ((b (s + 1) : ℝ) - c) := by
    have : 0 ≤ (c - 1) * ((b (s + 1) : ℝ) - 1 - c) :=
      mul_nonneg (by linarith) (by linarith)
    nlinarith
  have hcoeff1 : (cfQ b (s + 2) : ℝ) - (cfQ b (s + 1) : ℝ) ≤ v * ((b (s + 1) : ℝ) - c) := by
    rw [hv_eq, hqs2_eq]
    nlinarith
  have hcoeff2 : (cfQ b (s + 1) : ℝ) ≤ v := by
    rw [hv_eq]
    nlinarith
  have hqs1_err_lt : (cfQ b (s + 1) : ℝ) * |cfErr b θ (s + 1)| < 1 / (2 * (B' : ℝ)) := by
    rw [lt_div_iff₀ (by positivity)]
    have hqs2_ge : (2 * (B' : ℝ)) * (cfQ b (s + 1) : ℝ) ≤ (cfQ b (s + 2) : ℝ) := by
      rw [hqs2_eq]; nlinarith
    have h1 := mul_le_mul_of_nonneg_right hqs2_ge (le_of_lt hΔs1_pos)
    have h2 := mul_pos hqs1_pos hΔs2_pos
    linarith
  calc
    (2 * (B' : ℝ) - 1) / (2 * (B' : ℝ)) = 1 - 1 / (2 * (B' : ℝ)) := by field_simp
    _ < 1 - (cfQ b (s + 1) : ℝ) * |cfErr b θ (s + 1)| := by linarith
    _ = ((cfQ b (s + 2) : ℝ) - (cfQ b (s + 1) : ℝ)) * |cfErr b θ (s + 1)| +
          (cfQ b (s + 1) : ℝ) * |cfErr b θ (s + 2)| := by linarith
    _ ≤ v * ((b (s + 1) : ℝ) - c) * |cfErr b θ (s + 1)| + v * |cfErr b θ (s + 2)| :=
          add_le_add
            (mul_le_mul_of_nonneg_right hcoeff1 (le_of_lt hΔs1_pos))
            (mul_le_mul_of_nonneg_right hcoeff2 (le_of_lt hΔs2_pos))
    _ = v * (((b (s + 1) : ℝ) - c) * |cfErr b θ (s + 1)| + |cfErr b θ (s + 2)|) := by ring

private theorem bracket_succ_mul_abs_sub_gt {B B' : ℕ} {b : ℕ → ℕ} {θ : ℝ}
    (h : IsOddEvenBounded B b) (hθ : HasAlternatingErrors b θ)
    (hB' : 1 ≤ B') (s : ℕ) (hbs1 : 2 * B' ≤ b (s + 1))
    {u v : ℤ} (hv2 : 2 ≤ v) (hcop : Int.gcd u v = 1)
    (hqr_lt : cfQ b (s + 1) < v) (hv_lt_qr1 : v < cfQ b (s + 2)) :
    (2 * (B' : ℝ) - 1) / (2 * (B' : ℝ)) < (v : ℝ) * |(v : ℝ) * θ - (u : ℝ)| := by
  have hB'_pos : (0 : ℝ) < (B' : ℝ) := Nat.cast_pos.mpr hB'
  have hB'1 : (1 : ℝ) ≤ (B' : ℝ) := by exact_mod_cast hB'
  have htarget_lt1 : (2 * (B' : ℝ) - 1) / (2 * (B' : ℝ)) < 1 := by
    rw [div_lt_one (by positivity)]
    linarith
  have hvR2 : (2 : ℝ) ≤ (v : ℝ) := by exact_mod_cast hv2
  have hvR_pos : (0 : ℝ) < (v : ℝ) := by linarith
  let c : ℤ := (-1 : ℤ) ^ s * (u * cfQ b s - v * cfP b s)
  let d : ℤ := (-1 : ℤ) ^ s * (v * cfP b (s + 1) - u * cfQ b (s + 1))
  have hdetZ := cfP_succ_mul_cfQ_sub b s
  have hpow2 : (-1 : ℤ) ^ s * (-1 : ℤ) ^ s = 1 := by
    rw [← pow_add, show s + s = 2 * s by ring]; simp [pow_mul]
  have hu_eq : u = c * cfP b (s + 1) + d * cfP b s := by
    dsimp [c, d]
    calc
      u = u * 1 := (mul_one u).symm
      _ = u * ((-1 : ℤ) ^ s * (-1 : ℤ) ^ s) := by rw [hpow2]
      _ = u * ((-1 : ℤ) ^ s * (cfP b (s + 1) * cfQ b s - cfP b s * cfQ b (s + 1))) := by
            rw [hdetZ]
      _ = (-1 : ℤ) ^ s * (u * cfQ b s - v * cfP b s) * cfP b (s + 1) +
            (-1 : ℤ) ^ s * (v * cfP b (s + 1) - u * cfQ b (s + 1)) * cfP b s := by ring
  have hv_eq : v = c * cfQ b (s + 1) + d * cfQ b s := by
    dsimp [c, d]
    calc
      v = v * 1 := (mul_one v).symm
      _ = v * ((-1 : ℤ) ^ s * (-1 : ℤ) ^ s) := by rw [hpow2]
      _ = v * ((-1 : ℤ) ^ s * (cfP b (s + 1) * cfQ b s - cfP b s * cfQ b (s + 1))) := by
            rw [hdetZ]
      _ = (-1 : ℤ) ^ s * (u * cfQ b s - v * cfP b s) * cfQ b (s + 1) +
            (-1 : ℤ) ^ s * (v * cfP b (s + 1) - u * cfQ b (s + 1)) * cfQ b s := by ring
  have hqs_pos : 0 < cfQ b s := cfQ_pos h.one_le s
  have hqs1_pos : 0 < cfQ b (s + 1) := cfQ_pos h.one_le (s + 1)
  have hqs_lt_qs1 : cfQ b s < cfQ b (s + 1) :=
    cfQ_strictMono h.one_le (h.two_le 0) (Nat.lt_succ_self s)
  have hd_ne0 : d ≠ 0 := by
    intro hdz
    rw [hdz, zero_mul, add_zero] at hu_eq hv_eq
    have hdvd_u : (c.natAbs : ℤ) ∣ u := by
      refine dvd_trans (Int.natAbs_dvd_self) ⟨cfP b (s + 1), hu_eq⟩
    have hdvd_v : (c.natAbs : ℤ) ∣ v := by
      refine dvd_trans (Int.natAbs_dvd_self) ⟨cfQ b (s + 1), hv_eq⟩
    have hdvd_gcd : c.natAbs ∣ Int.gcd u v :=
      Int.dvd_gcd hdvd_u hdvd_v
    rw [hcop] at hdvd_gcd
    have hc_abs1 : c.natAbs = 1 := Nat.dvd_one.mp hdvd_gcd
    rcases Int.natAbs_eq c with hc1 | hc1
    · rw [hc_abs1] at hc1; rw [hc1, Nat.cast_one, one_mul] at hv_eq; omega
    · rw [hc_abs1] at hc1; rw [hc1, Nat.cast_one] at hv_eq; nlinarith
  have hc_ne0 : c ≠ 0 := by
    intro hcz
    rw [hcz, zero_mul, zero_add] at hu_eq hv_eq
    have hdvd_u : (d.natAbs : ℤ) ∣ u := by
      refine dvd_trans (Int.natAbs_dvd_self) ⟨cfP b s, hu_eq⟩
    have hdvd_v : (d.natAbs : ℤ) ∣ v := by
      refine dvd_trans (Int.natAbs_dvd_self) ⟨cfQ b s, hv_eq⟩
    have hdvd_gcd : d.natAbs ∣ Int.gcd u v :=
      Int.dvd_gcd hdvd_u hdvd_v
    rw [hcop] at hdvd_gcd
    have hd_abs1 : d.natAbs = 1 := Nat.dvd_one.mp hdvd_gcd
    rcases Int.natAbs_eq d with hd1 | hd1
    · rw [hd_abs1] at hd1; rw [hd1, Nat.cast_one, one_mul] at hv_eq; omega
    · rw [hd_abs1] at hd1; rw [hd1, Nat.cast_one] at hv_eq; nlinarith
  have herr_lin :
      |(v : ℝ) * θ - (u : ℝ)| =
        abs ((c : ℝ) * |cfErr b θ (s + 1)| - (d : ℝ) * |cfErr b θ s|) := by
    have hlin : (v : ℝ) * θ - (u : ℝ) = (c : ℝ) * cfErr b θ (s + 1) + (d : ℝ) * cfErr b θ s := by
      have huR : (u : ℝ) = (c : ℝ) * (cfP b (s + 1) : ℝ) + (d : ℝ) * (cfP b s : ℝ) := by
        exact_mod_cast hu_eq
      have hvR : (v : ℝ) = (c : ℝ) * (cfQ b (s + 1) : ℝ) + (d : ℝ) * (cfQ b s : ℝ) := by
        exact_mod_cast hv_eq
      rw [huR, hvR]
      unfold cfErr
      ring
    let X : ℝ := (c : ℝ) * |cfErr b θ (s + 1)| - (d : ℝ) * |cfErr b θ s|
    have hfac : (v : ℝ) * θ - (u : ℝ) = (-1 : ℝ) ^ s * (-X) := by
      rw [hlin, hθ.cfErr_eq_sign_mul_abs (s + 1), hθ.cfErr_eq_sign_mul_abs s, pow_succ]
      dsimp [X]
      ring
    rw [hfac, abs_mul, abs_pow, show |(-1 : ℝ)| = 1 by norm_num, one_pow, one_mul, abs_neg]
  have hΔs_pos : 0 < |cfErr b θ s| := hθ.abs_cfErr_pos s
  have hΔs1_pos : 0 < |cfErr b θ (s + 1)| := hθ.abs_cfErr_pos (s + 1)
  have hΔs2_pos : 0 < |cfErr b θ (s + 2)| := hθ.abs_cfErr_pos (s + 2)
  have hcons_s := hθ.conservation s
  have hv_gt_qs1R : (cfQ b (s + 1) : ℝ) < (v : ℝ) := by exact_mod_cast hqr_lt
  have hqs_lt_qs1R : (cfQ b s : ℝ) < (cfQ b (s + 1) : ℝ) := by exact_mod_cast hqs_lt_qs1
  have hgt1_of_sum :
      |cfErr b θ (s + 1)| + |cfErr b θ s| ≤ |(v : ℝ) * θ - (u : ℝ)| →
        1 < (v : ℝ) * |(v : ℝ) * θ - (u : ℝ)| := by
    intro hsum
    calc
      1 = (cfQ b (s + 1) : ℝ) * |cfErr b θ s| + (cfQ b s : ℝ) * |cfErr b θ (s + 1)| :=
        hcons_s.symm
      _ < (cfQ b (s + 1) : ℝ) * (|cfErr b θ (s + 1)| + |cfErr b θ s|) := by nlinarith
      _ < (v : ℝ) * (|cfErr b θ (s + 1)| + |cfErr b θ s|) :=
        mul_lt_mul_of_pos_right hv_gt_qs1R (by linarith)
      _ ≤ (v : ℝ) * |(v : ℝ) * θ - (u : ℝ)| :=
        mul_le_mul_of_nonneg_left hsum (le_of_lt hvR_pos)
  by_cases hcd : c * d < 0
  · have hsum : |cfErr b θ (s + 1)| + |cfErr b θ s| ≤ |(v : ℝ) * θ - (u : ℝ)| := by
      rw [herr_lin]
      rcases lt_or_gt_of_ne hc_ne0 with hc_neg | hc_pos
      · have hd_pos : 1 ≤ d := by
          by_contra hle; have hd_neg : d ≤ -1 := by omega
          have : 0 < c * d := mul_pos_of_neg_of_neg hc_neg (by omega)
          omega
        have hcR : (c : ℝ) ≤ -1 := by exact_mod_cast (show c ≤ -1 by omega)
        have hdR : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd_pos
        have hneg : (c : ℝ) * |cfErr b θ (s + 1)| - (d : ℝ) * |cfErr b θ s| < 0 := by nlinarith
        rw [abs_of_neg hneg]
        nlinarith
      · have hd_neg : d ≤ -1 := by
          by_contra hge; have hd_pos : 1 ≤ d := by omega
          have : 0 < c * d := mul_pos hc_pos (by omega)
          omega
        have hcR : (1 : ℝ) ≤ (c : ℝ) := by exact_mod_cast (show 1 ≤ c by omega)
        have hdR : (d : ℝ) ≤ -1 := by exact_mod_cast hd_neg
        have hpos : 0 < (c : ℝ) * |cfErr b θ (s + 1)| - (d : ℝ) * |cfErr b θ s| := by nlinarith
        rw [abs_of_pos hpos]
        nlinarith
    exact lt_trans htarget_lt1 (hgt1_of_sum hsum)
  · push Not at hcd
    have hc_pos : 1 ≤ c := by
      by_contra hle
      have hc_neg : c ≤ -1 := by omega
      have hd_neg : d ≤ -1 := by
        by_contra hdge
        have hd_pos : 1 ≤ d := by omega
        have : c * d < 0 := mul_neg_of_neg_of_pos (by omega) (by omega)
        omega
      have : v < 0 := by rw [hv_eq]; nlinarith
      omega
    have hd_pos : 1 ≤ d := by
      by_contra hle
      have hd_neg : d ≤ -1 := by omega
      have : c * d < 0 := mul_neg_of_pos_of_neg (by omega) (by omega)
      omega
    have hc_le : c ≤ (b (s + 1) : ℤ) - 1 := by
      have hlt2 : c * cfQ b (s + 1) + cfQ b s < (b (s + 1) : ℤ) * cfQ b (s + 1) + cfQ b s := by
        calc
          c * cfQ b (s + 1) + cfQ b s ≤ c * cfQ b (s + 1) + d * cfQ b s := by nlinarith
          _ = v := hv_eq.symm
          _ < cfQ b (s + 2) := hv_lt_qr1
          _ = (b (s + 1) : ℤ) * cfQ b (s + 1) + cfQ b s := rfl
      have hlt_mul : c * cfQ b (s + 1) < (b (s + 1) : ℤ) * cfQ b (s + 1) := by linarith
      have hlt_c : c < (b (s + 1) : ℤ) := by nlinarith
      omega
    have hrec_s := hθ.abs_cfErr_rec s
    have hcR1 : (1 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc_pos
    have hcR_le : (c : ℝ) ≤ (b (s + 1) : ℝ) - 1 := by
      have : (c : ℝ) ≤ (((b (s + 1) : ℤ) - 1 : ℤ) : ℝ) := by exact_mod_cast hc_le
      push_cast at this
      exact this
    by_cases hd2 : 2 ≤ d
    · have hdR2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd2
      have hsum : |cfErr b θ (s + 1)| + |cfErr b θ s| ≤ |(v : ℝ) * θ - (u : ℝ)| := by
        rw [herr_lin, abs_sub_comm]
        have hpos : 0 < (d : ℝ) * |cfErr b θ s| - (c : ℝ) * |cfErr b θ (s + 1)| := by nlinarith
        rw [abs_of_pos hpos]
        nlinarith
      exact lt_trans htarget_lt1 (hgt1_of_sum hsum)
    · have hd1 : d = 1 := by omega
      have hvR_eq : (v : ℝ) = (c : ℝ) * (cfQ b (s + 1) : ℝ) + (cfQ b s : ℝ) := by
        rw [hd1, one_mul] at hv_eq
        exact_mod_cast hv_eq
      have herr_semi :
          |(v : ℝ) * θ - (u : ℝ)| =
            ((b (s + 1) : ℝ) - (c : ℝ)) * |cfErr b θ (s + 1)| + |cfErr b θ (s + 2)| := by
        rw [herr_lin, hd1, Int.cast_one, one_mul, abs_sub_comm]
        have hpos : 0 < |cfErr b θ s| - (c : ℝ) * |cfErr b θ (s + 1)| := by nlinarith
        rw [abs_of_pos hpos]
        linarith
      rw [herr_semi]
      exact semi_convergent_step_gt h hθ hB' s hbs1 hcR1 hcR_le hvR_eq

/-- **Sharpened Parity-Legendre Inequality**:
If `IsOddEvenBounded B b` and `HasAlternatingErrors b θ`, then for every coprime pair `(u, v)`
with even denominator `v ≥ 2`, `(2B - 1) / (2B) < v * |v * θ - u|`. -/
theorem IsOddEvenBounded.even_denom_mul_abs_sub_gt {B : ℕ} {b : ℕ → ℕ} {θ : ℝ}
    (h : IsOddEvenBounded B b) (hθ : HasAlternatingErrors b θ)
    {u v : ℤ} (hv2 : 2 ≤ v) (hveven : Even v) (hcop : Int.gcd u v = 1) :
    ((2 * (B : ℝ) - 1) / (2 * (B : ℝ))) < (v : ℝ) * |(v : ℝ) * θ - (u : ℝ)| := by
  have hB_pos : (0 : ℝ) < (B : ℝ) := Nat.cast_pos.mpr h.one_le_B
  have hB1 : (1 : ℝ) ≤ (B : ℝ) := by exact_mod_cast h.one_le_B
  have htarget_lt1 : (2 * (B : ℝ) - 1) / (2 * (B : ℝ)) < 1 := by
    rw [div_lt_one (by positivity)]
    linarith
  have hvR2 : (2 : ℝ) ≤ (v : ℝ) := by exact_mod_cast hv2
  have hvR_pos : (0 : ℝ) < (v : ℝ) := by linarith
  obtain ⟨r, hqr_lt, hv_lt_qr1⟩ := h.exists_cfQ_bracket hv2 hveven
  cases r with
  | zero =>
    -- Bracket 1 < v < b 0
    simp only [cfQ] at hqr_lt hv_lt_qr1
    have hθ_pos : 0 < θ := hθ.theta_pos
    have hcons0 := hθ.conservation 0
    rw [hθ.abs_cfErr_zero] at hcons0
    simp only [cfQ] at hcons0
    push_cast at hcons0
    have he1_pos : 0 < |cfErr b θ 1| := hθ.abs_cfErr_pos 1
    have hb0_ge : (2 * (B : ℝ)) ≤ (b 0 : ℝ) := by exact_mod_cast h.two_B_le 0
    have hθ_lt : θ < 1 / (2 * (B : ℝ)) := by
      rw [lt_div_iff₀ (by positivity)]
      nlinarith
    have hvθ_lt1 : (v : ℝ) * θ < 1 := by
      have hv_lt_b0 : (v : ℝ) < (b 0 : ℝ) := by exact_mod_cast hv_lt_qr1
      nlinarith
    rcases lt_trichotomy u 1 with hu_lt1 | rfl | hu_gt1
    · -- u ≤ 0: since gcd(u, v) = 1 and v ≥ 2, u ≠ 0, so u ≤ -1
      have hu_ne0 : u ≠ 0 := by
        intro huz
        rw [huz, Int.gcd_zero_left] at hcop
        have : 2 ≤ v.natAbs := by
          rcases Int.natAbs_eq v with hv | hv <;> omega
        omega
      have hu_le_neg1 : (u : ℝ) ≤ -1 := by
        have : u ≤ -1 := by omega
        exact_mod_cast this
      have habs_gt1 : 1 < |(v : ℝ) * θ - (u : ℝ)| := by
        have hpos_diff : 1 < (v : ℝ) * θ - (u : ℝ) := by nlinarith
        rw [abs_of_pos (by linarith)]
        exact hpos_diff
      have hprod_gt1 : 1 < (v : ℝ) * |(v : ℝ) * θ - (u : ℝ)| := by nlinarith
      exact lt_trans htarget_lt1 hprod_gt1
    · -- u = 1: semi-convergent 1 / v with 2 ≤ v ≤ b 0 - 1
      have habs_eq : |(v : ℝ) * θ - (1 : ℝ)| = ((b 0 : ℝ) - (v : ℝ)) * θ + |cfErr b θ 1| := by
        have h1 : (v : ℝ) * θ - (1 : ℝ) < 0 := by linarith
        rw [abs_of_neg h1]
        linarith
      have hv_le_b0m1 : (v : ℝ) ≤ (b 0 : ℝ) - 1 := by
        have : v ≤ (b 0 : ℤ) - 1 := by omega
        exact_mod_cast this
      have hquad : (b 0 : ℝ) - 1 ≤ (v : ℝ) * ((b 0 : ℝ) - (v : ℝ)) := by
        have : 0 ≤ ((v : ℝ) - 1) * ((b 0 : ℝ) - 1 - (v : ℝ)) :=
          mul_nonneg (by linarith) (by linarith)
        nlinarith
      push_cast
      rw [habs_eq]
      calc
        (2 * (B : ℝ) - 1) / (2 * (B : ℝ)) = 1 - 1 / (2 * (B : ℝ)) := by field_simp
        _ < 1 - θ := by linarith
        _ = ((b 0 : ℝ) - 1) * θ + |cfErr b θ 1| := by linarith
        _ ≤ (v : ℝ) * ((b 0 : ℝ) - (v : ℝ)) * θ + (v : ℝ) * |cfErr b θ 1| := by nlinarith
        _ = (v : ℝ) * (((b 0 : ℝ) - (v : ℝ)) * θ + |cfErr b θ 1|) := by ring
    · -- u ≥ 2: u - v * θ > 2 - 1 = 1
      have hu_ge2 : (2 : ℝ) ≤ (u : ℝ) := by
        have : (2 : ℤ) ≤ u := by omega
        exact_mod_cast this
      have habs_gt1 : 1 < |(v : ℝ) * θ - (u : ℝ)| := by
        rw [← abs_neg, neg_sub]
        have hpos_diff : 1 < (u : ℝ) - (v : ℝ) * θ := by linarith
        rw [abs_of_pos (by linarith)]
        exact hpos_diff
      have hprod_gt1 : 1 < (v : ℝ) * |(v : ℝ) * θ - (u : ℝ)| := by nlinarith
      exact lt_trans htarget_lt1 hprod_gt1
  | succ s =>
    exact bracket_succ_mul_abs_sub_gt h hθ h.one_le_B s (h.two_B_le (s + 1))
      hv2 hcop hqr_lt hv_lt_qr1

/-- **Main Half-Shift Parity Lower Bound**:
Under `IsOddEvenBounded B b` and `HasAlternatingErrors b θ`, every positive integer `t ≥ 1`
satisfies `(2B - 1) / (8B) < t * ‖t * θ - 1/2‖` (and in particular `1 / 8 < t * ‖t * θ - 1/2‖`). -/
theorem IsOddEvenBounded.half_shift_mul_distInt_gt {B : ℕ} {b : ℕ → ℕ} {θ : ℝ}
    (h : IsOddEvenBounded B b) (hθ : HasAlternatingErrors b θ) {t : ℕ} (ht : 1 ≤ t) :
    ((2 * (B : ℝ) - 1) / (8 * (B : ℝ))) < (t : ℝ) * distInt ((t : ℝ) * θ - 1 / 2) := by
  obtain ⟨N, hN⟩ := exists_abs_sub_int_eq_distInt ((t : ℝ) * θ - 1 / 2)
  rw [← hN]
  let U : ℤ := 2 * N + 1
  let V : ℤ := 2 * (t : ℤ)
  have hV_pos : 2 ≤ V := by dsimp [V]; omega
  let g : ℕ := Int.gcd U V
  have hg_pos : 1 ≤ g := Int.gcd_pos_of_ne_zero_right U (by dsimp [V]; omega)
  have hg_dvd_U : (g : ℤ) ∣ U := Int.gcd_dvd_left U V
  have hg_dvd_V : (g : ℤ) ∣ V := Int.gcd_dvd_right U V
  let u : ℤ := U / (g : ℤ)
  let v : ℤ := V / (g : ℤ)
  have hu_mul : u * (g : ℤ) = U := Int.ediv_mul_cancel hg_dvd_U
  have hv_mul : v * (g : ℤ) = V := Int.ediv_mul_cancel hg_dvd_V
  have hcop : Int.gcd u v = 1 := by
    have hmul_gcd := Int.gcd_mul_right u (g : ℤ) v
    rw [Int.natAbs_natCast, hu_mul, hv_mul] at hmul_gcd
    have hge : Int.gcd u v * g = 1 * g := by
      rw [one_mul]
      exact hmul_gcd.symm
    exact Nat.eq_of_mul_eq_mul_right hg_pos hge
  -- Since U = 2N + 1 is odd, g is odd; since V = 2t is even and V = v * g, v is even and ≥ 2
  have hg_odd : Odd (g : ℤ) := by
    rcases Int.even_or_odd (g : ℤ) with hg_even | hg_odd
    · exfalso
      rcases hg_even with ⟨k, hk⟩
      have h2U : (2 : ℤ) ∣ U := by
        refine ⟨u * k, ?_⟩
        calc
          U = u * (g : ℤ) := hu_mul.symm
          _ = u * (k + k) := by rw [hk]
          _ = 2 * (u * k) := by ring
      rcases h2U with ⟨m, hm⟩
      dsimp [U] at hm
      omega
    · exact hg_odd
  have hv_even : Even v := by
    rcases Int.even_or_odd v with hv_even | hv_odd
    · exact hv_even
    · exfalso
      have hprod_odd : Odd (v * (g : ℤ)) := hv_odd.mul hg_odd
      rw [hv_mul] at hprod_odd
      rcases hprod_odd with ⟨m, hm⟩
      dsimp [V] at hm
      omega
  have hv_pos : 0 < v := by
    have hgZ : 0 < (g : ℤ) := by exact_mod_cast hg_pos
    nlinarith
  have hv2 : 2 ≤ v := by
    rcases hv_even with ⟨m, hm⟩
    omega
  have hmain := h.even_denom_mul_abs_sub_gt hθ hv2 hv_even hcop
  have hgR1 : (1 : ℝ) ≤ (g : ℝ) := by exact_mod_cast hg_pos
  have hgR_sq : (1 : ℝ) ≤ (g : ℝ) ^ 2 := by nlinarith
  have hB1 : (1 : ℝ) ≤ (B : ℝ) := by exact_mod_cast h.one_le_B
  have hscale :
      (t : ℝ) * |((t : ℝ) * θ - 1 / 2) - (N : ℝ)| =
        ((g : ℝ) ^ 2 / 4) * ((v : ℝ) * |(v : ℝ) * θ - (u : ℝ)|) := by
    have huR : (U : ℝ) = (u : ℝ) * (g : ℝ) := by exact_mod_cast hu_mul.symm
    have hvR : (V : ℝ) = (v : ℝ) * (g : ℝ) := by exact_mod_cast hv_mul.symm
    have hUdef : (U : ℝ) = 2 * (N : ℝ) + 1 := by dsimp [U]; push_cast; ring
    have hVdef : (V : ℝ) = 2 * (t : ℝ) := by dsimp [V]; push_cast; ring
    have ht_eq : (t : ℝ) = (v : ℝ) * (g : ℝ) / 2 := by linarith
    have hdiff : ((t : ℝ) * θ - 1 / 2) - (N : ℝ) = ((g : ℝ) / 2) * ((v : ℝ) * θ - (u : ℝ)) := by
      linarith [show 2 * (((t : ℝ) * θ - 1 / 2) - (N : ℝ)) = (V : ℝ) * θ - (U : ℝ) by
        rw [hUdef, hVdef]; ring,
        show (V : ℝ) * θ - (U : ℝ) = (g : ℝ) * ((v : ℝ) * θ - (u : ℝ)) by
          rw [huR, hvR]; ring]
    rw [hdiff, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (g : ℝ) / 2), ht_eq]
    ring
  rw [hscale]
  have hpos_rhs : 0 < (v : ℝ) * |(v : ℝ) * θ - (u : ℝ)| := by
    have hnn : (0 : ℝ) < (2 * (B : ℝ) - 1) / (2 * (B : ℝ)) := by
      apply div_pos <;> linarith
    exact lt_trans hnn hmain
  calc
    (2 * (B : ℝ) - 1) / (8 * (B : ℝ))
        = (1 / 4 : ℝ) * ((2 * (B : ℝ) - 1) / (2 * (B : ℝ))) := by ring
    _ < (1 / 4 : ℝ) * ((v : ℝ) * |(v : ℝ) * θ - (u : ℝ)|) :=
          mul_lt_mul_of_pos_left hmain (by norm_num)
    _ ≤ ((g : ℝ) ^ 2 / 4) * ((v : ℝ) * |(v : ℝ) * θ - (u : ℝ)|) := by nlinarith

theorem IsOddEvenBounded.half_shift_mul_distInt_gt_one_eighth {B : ℕ} {b : ℕ → ℕ} {θ : ℝ}
    (h : IsOddEvenBounded B b) (hθ : HasAlternatingErrors b θ) {t : ℕ} (ht : 1 ≤ t) :
    (1 / 8 : ℝ) < (t : ℝ) * distInt ((t : ℝ) * θ - 1 / 2) := by
  have hB1 : (1 : ℝ) ≤ (B : ℝ) := by exact_mod_cast h.one_le_B
  have hB_pos : (0 : ℝ) < (B : ℝ) := by positivity
  have hle : (1 / 8 : ℝ) ≤ (2 * (B : ℝ) - 1) / (8 * (B : ℝ)) := by
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]
    linarith
  exact lt_of_le_of_lt hle (h.half_shift_mul_distInt_gt hθ ht)

/-- **Asymptotic Tail Half-Shift Lower Bound**:
If `IsOddEvenBounded B b` and `HasAlternatingErrors b θ`, and every partial quotient `b k` from
index `R ≥ 1` onward satisfies `2 * B' ≤ b k` (`1 ≤ B'`), then every integer `t ≥ 1` with
`cfQ b R < 2 * (t : ℤ)` satisfies `(2B' - 1) / (8B') < t * ‖t * θ - 1/2‖`. -/
theorem IsOddEvenBounded.tail_half_shift_mul_distInt_gt {B B' R : ℕ} {b : ℕ → ℕ} {θ : ℝ}
    (h : IsOddEvenBounded B b) (hθ : HasAlternatingErrors b θ)
    (hB' : 1 ≤ B') (hR : 1 ≤ R) (htail : ∀ k : ℕ, R ≤ k → 2 * B' ≤ b k)
    {t : ℕ} (ht : 1 ≤ t) (hgt : cfQ b R < 2 * (t : ℤ)) :
    ((2 * (B' : ℝ) - 1) / (8 * (B' : ℝ))) < (t : ℝ) * distInt ((t : ℝ) * θ - 1 / 2) := by
  obtain ⟨N, hN⟩ := exists_abs_sub_int_eq_distInt ((t : ℝ) * θ - 1 / 2)
  rw [← hN]
  let U : ℤ := 2 * N + 1
  let V : ℤ := 2 * (t : ℤ)
  let g : ℕ := Int.gcd U V
  have hg_pos : 1 ≤ g := Int.gcd_pos_of_ne_zero_right U (by dsimp [V]; omega)
  have hg_dvd_U : (g : ℤ) ∣ U := Int.gcd_dvd_left U V
  have hg_dvd_V : (g : ℤ) ∣ V := Int.gcd_dvd_right U V
  let u : ℤ := U / (g : ℤ)
  let v : ℤ := V / (g : ℤ)
  have hu_mul : u * (g : ℤ) = U := Int.ediv_mul_cancel hg_dvd_U
  have hv_mul : v * (g : ℤ) = V := Int.ediv_mul_cancel hg_dvd_V
  have hcop : Int.gcd u v = 1 := by
    have hmul_gcd := Int.gcd_mul_right u (g : ℤ) v
    rw [Int.natAbs_natCast, hu_mul, hv_mul] at hmul_gcd
    have hge : Int.gcd u v * g = 1 * g := by rw [one_mul]; exact hmul_gcd.symm
    exact Nat.eq_of_mul_eq_mul_right hg_pos hge
  have hg_odd : Odd (g : ℤ) := by
    rcases Int.even_or_odd (g : ℤ) with hg_even | hg_odd
    · exfalso
      rcases hg_even with ⟨k, hk⟩
      have h2U : (2 : ℤ) ∣ U := ⟨u * k, by rw [← hu_mul, hk]; ring⟩
      rcases h2U with ⟨m, hm⟩
      dsimp [U] at hm
      omega
    · exact hg_odd
  have hv_even : Even v := by
    rcases Int.even_or_odd v with hv_even | hv_odd
    · exact hv_even
    · exfalso
      have hprod_odd : Odd (v * (g : ℤ)) := hv_odd.mul hg_odd
      rw [hv_mul] at hprod_odd
      rcases hprod_odd with ⟨m, hm⟩
      dsimp [V] at hm
      omega
  have hv_pos : 0 < v := by
    have hgZ : 0 < (g : ℤ) := by exact_mod_cast hg_pos
    nlinarith
  have hv2 : 2 ≤ v := by rcases hv_even with ⟨m, hm⟩; omega
  have hscale :
      (t : ℝ) * |((t : ℝ) * θ - 1 / 2) - (N : ℝ)| =
        ((g : ℝ) ^ 2 / 4) * ((v : ℝ) * |(v : ℝ) * θ - (u : ℝ)|) := by
    have huR : (U : ℝ) = (u : ℝ) * (g : ℝ) := by exact_mod_cast hu_mul.symm
    have hvR : (V : ℝ) = (v : ℝ) * (g : ℝ) := by exact_mod_cast hv_mul.symm
    have hUdef : (U : ℝ) = 2 * (N : ℝ) + 1 := by dsimp [U]; push_cast; ring
    have hVdef : (V : ℝ) = 2 * (t : ℝ) := by dsimp [V]; push_cast; ring
    have ht_eq : (t : ℝ) = (v : ℝ) * (g : ℝ) / 2 := by linarith
    have hdiff : ((t : ℝ) * θ - 1 / 2) - (N : ℝ) = ((g : ℝ) / 2) * ((v : ℝ) * θ - (u : ℝ)) := by
      linarith [show 2 * (((t : ℝ) * θ - 1 / 2) - (N : ℝ)) = (V : ℝ) * θ - (U : ℝ) by
        rw [hUdef, hVdef]; ring,
        show (V : ℝ) * θ - (U : ℝ) = (g : ℝ) * ((v : ℝ) * θ - (u : ℝ)) by
          rw [huR, hvR]; ring]
    rw [hdiff, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (g : ℝ) / 2), ht_eq]
    ring
  rw [hscale]
  have hB'1 : (1 : ℝ) ≤ (B' : ℝ) := by exact_mod_cast hB'
  have hB'_pos : (0 : ℝ) < (B' : ℝ) := by positivity
  by_cases hg1 : g = 1
  · have hv_eq_V : v = 2 * (t : ℤ) := by
      have : v * 1 = V := by simpa [hg1] using hv_mul
      simpa [V] using this
    have hqR_lt_v : cfQ b R < v := by rw [hv_eq_V]; exact hgt
    obtain ⟨r, hqr_lt, hv_lt_qr1⟩ := h.exists_cfQ_bracket hv2 hv_even
    have hR_le_r : R ≤ r := by
      by_contra hlt
      have hr1_le : r + 1 ≤ R := by omega
      have hmono := (cfQ_strictMono h.one_le (h.two_le 0)).monotone hr1_le
      omega
    have hr_pos : 1 ≤ r := le_trans hR hR_le_r
    obtain ⟨s, rfl⟩ : ∃ s : ℕ, r = s + 1 := ⟨r - 1, by omega⟩
    have hbs1 : 2 * B' ≤ b (s + 1) := htail (s + 1) hR_le_r
    have hbr := bracket_succ_mul_abs_sub_gt h hθ hB' s hbs1 hv2 hcop hqr_lt hv_lt_qr1
    have hg1R : (g : ℝ) = 1 := by exact_mod_cast hg1
    rw [hg1R]
    calc
      (2 * (B' : ℝ) - 1) / (8 * (B' : ℝ))
          = (1 ^ 2 / 4 : ℝ) * ((2 * (B' : ℝ) - 1) / (2 * (B' : ℝ))) := by ring
      _ < (1 ^ 2 / 4 : ℝ) * ((v : ℝ) * |(v : ℝ) * θ - (u : ℝ)|) :=
            mul_lt_mul_of_pos_left hbr (by norm_num)
  · have hg3 : 3 ≤ g := by
      rcases hg_odd with ⟨m, hm⟩
      omega
    have hg3R : (3 : ℝ) ≤ (g : ℝ) := by exact_mod_cast hg3
    have hg_sq : (9 / 4 : ℝ) ≤ (g : ℝ) ^ 2 / 4 := by nlinarith
    have hmain := h.even_denom_mul_abs_sub_gt hθ hv2 hv_even hcop
    have hB1 : (1 : ℝ) ≤ (B : ℝ) := by exact_mod_cast h.one_le_B
    have hB_pos : (0 : ℝ) < (B : ℝ) := by positivity
    have hhalf_le : (1 / 2 : ℝ) ≤ (2 * (B : ℝ) - 1) / (2 * (B : ℝ)) := by
      rw [div_le_div_iff₀ (by norm_num) (by positivity)]
      linarith
    have hhalf_lt : (1 / 2 : ℝ) < (v : ℝ) * |(v : ℝ) * θ - (u : ℝ)| :=
      lt_of_le_of_lt hhalf_le hmain
    have htarget_lt : (2 * (B' : ℝ) - 1) / (8 * (B' : ℝ)) < 1 / 4 := by
      rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
      linarith
    nlinarith

/-- **Matching Semi-Convergent Upper Witness**:
When `b 1 = 2 * B`, the positive integer `t* = ((2B - 1) * b 0 + 1) / 2` satisfies
`1 ≤ t*`, `t* < 2 * B * b 0 + 1`, and
`t* * ‖t* * θ - 1/2‖ < (2B - 1) / (8B) + 1 / (8B * b 0) + 1 / (4 * b 2)`. -/
theorem IsOddEvenBounded.semi_convergent_witness_upper_bound {B : ℕ} {b : ℕ → ℕ} {θ : ℝ}
    (h : IsOddEvenBounded B b) (hb1 : b 1 = 2 * B) (hθ : HasAlternatingErrors b θ) :
    let t := ((2 * B - 1) * b 0 + 1) / 2
    1 ≤ t ∧ t < 2 * B * b 0 + 1 ∧
      (t : ℝ) * distInt ((t : ℝ) * θ - 1 / 2) <
        (2 * (B : ℝ) - 1) / (8 * (B : ℝ)) + 1 / (8 * (B : ℝ) * (b 0 : ℝ)) +
          1 / (4 * (b 2 : ℝ)) := by
  intro t
  have hB1 : 1 ≤ B := h.one_le_B
  have hb0_ge : 3 ≤ b 0 := by have := h.2.2.1; omega
  have hodd_2Bm1 : Odd (2 * B - 1) := ⟨B - 1, by omega⟩
  have hodd_prod : Odd ((2 * B - 1) * b 0) := hodd_2Bm1.mul h.2.1
  have h2t : 2 * t = (2 * B - 1) * b 0 + 1 := by
    dsimp [t]
    rcases hodd_prod with ⟨m, hm⟩
    have heven : 2 ∣ ((2 * B - 1) * b 0 + 1) := ⟨m + 1, by omega⟩
    exact Nat.mul_div_cancel' heven
  have ht1 : 1 ≤ t := by
    have h2Bm1_ge1 : 1 ≤ 2 * B - 1 := by omega
    have : 2 ≤ 2 * t := by rw [h2t]; nlinarith
    omega
  have ht_lt : t < 2 * B * b 0 + 1 := by
    have hlt_sub : 2 * B - 1 < 2 * B := by omega
    have : 2 * t < 2 * (2 * B * b 0 + 1) := by rw [h2t]; nlinarith
    omega
  refine ⟨ht1, ht_lt, ?_⟩
  have hcons0 := hθ.conservation 0
  rw [hθ.abs_cfErr_zero] at hcons0
  simp only [cfQ, Int.cast_one, one_mul] at hcons0
  push_cast at hcons0
  have hrec0 := hθ.abs_cfErr_rec 0
  rw [hθ.abs_cfErr_zero, hb1] at hrec0
  push_cast at hrec0
  have h2tR : 2 * (t : ℝ) = (2 * (B : ℝ) - 1) * (b 0 : ℝ) + 1 := by
    have hcast : ((2 * t : ℕ) : ℝ) = (((2 * B - 1) * b 0 + 1 : ℕ) : ℝ) := by exact_mod_cast h2t
    have hsub : ((2 * B - 1 : ℕ) : ℝ) = 2 * (B : ℝ) - 1 := by
      have : 1 ≤ 2 * B := by omega
      rw [Nat.cast_sub this]; push_cast; rfl
    push_cast at hcast
    rw [hsub] at hcast
    linarith
  have hprod_θ :
      2 * (t : ℝ) * θ = 2 * ((B : ℝ) - 1) + 1 + (|cfErr b θ 1| + |cfErr b θ 2|) := by
    have hb0θ : (b 0 : ℝ) * θ = 1 - |cfErr b θ 1| := by linarith
    calc
      2 * (t : ℝ) * θ = ((2 * (B : ℝ) - 1) * (b 0 : ℝ) + 1) * θ := by rw [h2tR]
      _ = (2 * (B : ℝ) - 1) * ((b 0 : ℝ) * θ) + θ := by ring
      _ = (2 * (B : ℝ) - 1) * (1 - |cfErr b θ 1|) + θ := by rw [hb0θ]
      _ = (2 * (B : ℝ) - 1) * (1 - |cfErr b θ 1|) + (2 * (B : ℝ) * |cfErr b θ 1| + |cfErr b θ 2|) := by
            linarith [hrec0]
      _ = 2 * ((B : ℝ) - 1) + 1 + (|cfErr b θ 1| + |cfErr b θ 2|) := by ring
  have hdist_le : distInt ((t : ℝ) * θ - 1 / 2) ≤ (|cfErr b θ 1| + |cfErr b θ 2|) / 2 := by
    have hle := distInt_le_abs_sub_int ((t : ℝ) * θ - 1 / 2) ((B : ℤ) - 1)
    have hdiff : ((t : ℝ) * θ - 1 / 2) - (((B : ℤ) - 1 : ℤ) : ℝ) =
        (|cfErr b θ 1| + |cfErr b θ 2|) / 2 := by
      push_cast
      linarith
    have hpos : 0 < (|cfErr b θ 1| + |cfErr b θ 2|) / 2 := by
      have := hθ.abs_cfErr_pos 1
      have := hθ.abs_cfErr_pos 2
      linarith
    rw [hdiff, abs_of_pos hpos] at hle
    exact hle
  -- Bound |Δ₁| < 1 / (2B * b₀) and |Δ₂| < |Δ₁| / b₂
  have hB_pos : (0 : ℝ) < (B : ℝ) := by positivity
  have hb0_pos : (0 : ℝ) < (b 0 : ℝ) := by exact_mod_cast (show 0 < b 0 by omega)
  have hb2_pos : (0 : ℝ) < (b 2 : ℝ) := by exact_mod_cast h.one_le 2
  have he1_lt : |cfErr b θ 1| < 1 / (2 * (B : ℝ) * (b 0 : ℝ)) := by
    have hcons1 := hθ.conservation 1
    have hq2_eq : (cfQ b 2 : ℝ) = 2 * (B : ℝ) * (b 0 : ℝ) + 1 := by
      simp only [cfQ, hb1]; push_cast; ring
    have he1_pos := hθ.abs_cfErr_pos 1
    have he2_pos := hθ.abs_cfErr_pos 2
    rw [hq2_eq] at hcons1
    simp only [cfQ] at hcons1
    rw [lt_div_iff₀ (by positivity)]
    nlinarith
  have he2_lt : |cfErr b θ 2| < |cfErr b θ 1| / (b 2 : ℝ) := by
    have hrec1 := hθ.abs_cfErr_rec 1
    have he3_pos := hθ.abs_cfErr_pos 3
    rw [lt_div_iff₀ hb2_pos]
    linarith
  have hsum_err_lt :
      |cfErr b θ 1| + |cfErr b θ 2| <
        (1 + 1 / (b 2 : ℝ)) / (2 * (B : ℝ) * (b 0 : ℝ)) := by
    have h1 : |cfErr b θ 1| + |cfErr b θ 2| < |cfErr b θ 1| * (1 + 1 / (b 2 : ℝ)) := by
      have : |cfErr b θ 1| * (1 + 1 / (b 2 : ℝ)) = |cfErr b θ 1| + |cfErr b θ 1| / (b 2 : ℝ) := by
        ring
      linarith
    have h2 : |cfErr b θ 1| * (1 + 1 / (b 2 : ℝ)) <
        (1 / (2 * (B : ℝ) * (b 0 : ℝ))) * (1 + 1 / (b 2 : ℝ)) :=
      mul_lt_mul_of_pos_right he1_lt (by positivity)
    have h3 : (1 / (2 * (B : ℝ) * (b 0 : ℝ))) * (1 + 1 / (b 2 : ℝ)) =
        (1 + 1 / (b 2 : ℝ)) / (2 * (B : ℝ) * (b 0 : ℝ)) := by ring
    linarith
  have htR_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast ht1
  have hstep1 :
      (t : ℝ) * distInt ((t : ℝ) * θ - 1 / 2) <
        ((t : ℝ) / 2) * ((1 + 1 / (b 2 : ℝ)) / (2 * (B : ℝ) * (b 0 : ℝ))) := by
    calc
      (t : ℝ) * distInt ((t : ℝ) * θ - 1 / 2)
          ≤ (t : ℝ) * ((|cfErr b θ 1| + |cfErr b θ 2|) / 2) :=
            mul_le_mul_of_nonneg_left hdist_le (le_of_lt htR_pos)
      _ = ((t : ℝ) / 2) * (|cfErr b θ 1| + |cfErr b θ 2|) := by ring
      _ < ((t : ℝ) / 2) * ((1 + 1 / (b 2 : ℝ)) / (2 * (B : ℝ) * (b 0 : ℝ))) :=
            mul_lt_mul_of_pos_left hsum_err_lt (by positivity)
  have hstep2 :
      ((t : ℝ) / 2) * ((1 + 1 / (b 2 : ℝ)) / (2 * (B : ℝ) * (b 0 : ℝ))) ≤
        (2 * (B : ℝ) - 1) / (8 * (B : ℝ)) + 1 / (8 * (B : ℝ) * (b 0 : ℝ)) +
          1 / (4 * (b 2 : ℝ)) := by
    have ht_half : (t : ℝ) / 2 = ((2 * (B : ℝ) - 1) * (b 0 : ℝ) + 1) / 4 := by linarith
    rw [ht_half]
    have hexpand :
        (((2 * (B : ℝ) - 1) * (b 0 : ℝ) + 1) / 4) *
            ((1 + 1 / (b 2 : ℝ)) / (2 * (B : ℝ) * (b 0 : ℝ))) =
          (2 * (B : ℝ) - 1) / (8 * (B : ℝ)) + 1 / (8 * (B : ℝ) * (b 0 : ℝ)) +
            (((2 * (B : ℝ) - 1) * (b 0 : ℝ) + 1) / (2 * (B : ℝ) * (b 0 : ℝ))) *
              (1 / (4 * (b 2 : ℝ))) := by
      field_simp
      ring
    rw [hexpand]
    have hfrac_le1 :
        ((2 * (B : ℝ) - 1) * (b 0 : ℝ) + 1) / (2 * (B : ℝ) * (b 0 : ℝ)) ≤ 1 := by
      rw [div_le_one (by positivity)]
      have : (3 : ℝ) ≤ (b 0 : ℝ) := by exact_mod_cast hb0_ge
      nlinarith
    have h1_4b2 : 0 < 1 / (4 * (b 2 : ℝ)) := by positivity
    nlinarith
  exact lt_of_lt_of_le hstep1 hstep2

end TruthMines.Results.MixedInhomogeneousLittlewood
