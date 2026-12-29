module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Set.Card
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import TruthMines.Results.LonelyRunnerSpectralGap.Statement

set_option autoImplicit false

/-!
# Statements: Shifted and Lacunary Lonely Runner Bounds

Public definitions and claim statements for `TruthMines.Results.LonelyRunnerShiftedLacunary`.
-/

@[expose] public section

namespace TruthMines.LonelyRunnerShiftedLacunary

open scoped BigOperators
open TruthMines.LonelyRunnerSpectralGap

/-- Closed-form shifted loneliness threshold `(2√3 - 3) / 10 ≈ 0.04641016` for weakly
superincreasing positive real speed sequences. -/
noncomputable def superincreasingShiftedThreshold : ℝ :=
  (2 * Real.sqrt 3 - 3) / 10

/-- Weakly superincreasing positive real speed sequence: `v 0 > 0` and `v (k + 1) ≥ ∑_{j ≤ k} v j`
for every `k : ℕ`. -/
def IsWeaklySuperincreasingReal (v : ℕ → ℝ) : Prop :=
  0 < v 0 ∧ ∀ k : ℕ, (∑ j ∈ Finset.range (k + 1), v j) ≤ v (k + 1)

/-- Positive real `λ`-lacunary speed sequence: `v 0 > 0` and `v (k + 1) ≥ λ * v k` for all `k`. -/
def IsLacunaryReal (lam : ℝ) (v : ℕ → ℝ) : Prop :=
  0 < v 0 ∧ ∀ k : ℕ, lam * v k ≤ v (k + 1)

/-- Closed-form shifted loneliness threshold `(√2 - 1) / 4 ≈ 0.10355339` for `2`-lacunary positive
real speed sequences (`v_{k+1} ≥ 2 v_k`). -/
noncomputable def twoLacunaryShiftedThreshold : ℝ :=
  (Real.sqrt 2 - 1) / 4

/-- Exact degree-`5` delay-differential polynomial
`P_5(τ) = -1 + 2(1 - τ)² - (4/3)(1 - 2τ)³ + (2/3)(1 - 3τ)⁴ - (4/15)(1 - 4τ)⁵`,
whose unique root `τ_* = 1 / c_* ∈ (1 / 5, 4 / 19)` determines the critical constant
`c_* ≈ 4.748496 ≈ 1.746874 e < 2 e`. -/
noncomputable def delayPoly5 (τ : ℝ) : ℝ :=
  -1 + 2 * (1 - τ) ^ 2 - (4 / 3 : ℝ) * (1 - 2 * τ) ^ 3 +
    (2 / 3 : ℝ) * (1 - 3 * τ) ^ 4 - (4 / 15 : ℝ) * (1 - 4 * τ) ^ 5

end TruthMines.LonelyRunnerShiftedLacunary

namespace TruthMines.Results.LonelyRunnerShiftedLacunary.Claim

open scoped BigOperators
open MeasureTheory
open TruthMines.LonelyRunnerSpectralGap
open TruthMines.LonelyRunnerShiftedLacunary

/-- All-`k ≥ 1` shifted lacunary Lonely Runner bound at `c = 37/5 = 7.4`. -/
def shifted_lacunary_lrc_all_k : Prop :=
  ∀ {k : ℕ}, 1 ≤ k → ∀ {v s : Fin k → ℝ},
    (∀ i : Fin k, 0 < v i) →
    (∀ (i : ℕ) (hi : i + 1 < k),
      (((k : ℝ) + 1) ^ ((37 / 5 : ℝ) / ((k : ℝ) + 1))) * v ⟨i, by omega⟩ ≤ v ⟨i + 1, hi⟩) →
    ∃ t : ℝ, 0 < t ∧ ∀ i : Fin k, (1 / ((k : ℝ) + 1)) ≤ distInt (v i * t + s i)

/-- Asymptotic shifted lacunary Lonely Runner bound for `c > 19/4 = 4.75 < 2e`. -/
def shifted_lacunary_lrc_sub_two_e : Prop :=
  ∀ {c : ℝ}, (19 / 4 : ℝ) < c →
    ∃ k₀ : ℕ, 1 ≤ k₀ ∧ ∀ {k : ℕ}, k₀ ≤ k →
      ∀ {v s : Fin k → ℝ},
        (∀ i : Fin k, 0 < v i) →
        (∀ (i : ℕ) (hi : i + 1 < k),
          (1 + c * Real.log ((k : ℝ) + 1) / ((k : ℝ) + 1)) * v ⟨i, by omega⟩ ≤ v ⟨i + 1, hi⟩) →
        ∃ t : ℝ, 0 < t ∧ ∀ i : Fin k, (1 / ((k : ℝ) + 1)) ≤ distInt (v i * t + s i)

/-- Asymptotic shifted lacunary Lonely Runner bound above any `α ∈ [37/8, 5]` with `delayPoly5 (1/α) > 0`. -/
def shifted_lacunary_lrc_above_delayPoly5 : Prop :=
  ∀ {α c : ℝ},
    (37 / 8 : ℝ) ≤ α → α ≤ 5 → α < c →
    0 < delayPoly5 (1 / α) →
    ∃ k₀ : ℕ, 1 ≤ k₀ ∧ ∀ {k : ℕ}, k₀ ≤ k →
      ∀ {v s : Fin k → ℝ},
        (∀ i : Fin k, 0 < v i) →
        (∀ (i : ℕ) (hi : i + 1 < k),
          (1 + c * Real.log ((k : ℝ) + 1) / ((k : ℝ) + 1)) * v ⟨i, by omega⟩ ≤ v ⟨i + 1, hi⟩) →
        ∃ t : ℝ, 0 < t ∧ ∀ i : Fin k, (1 / ((k : ℝ) + 1)) ≤ distInt (v i * t + s i)

/-- Shifted tail-lacunary Lonely Runner bound with arbitrary slowest `⌊(k+1)/7⌋` speeds at `c > 5`. -/
def shifted_tail_lacunary_lrc_seventh_prefix : Prop :=
  ∀ {c : ℝ}, 5 < c →
    ∃ k₀ : ℕ, 1 ≤ k₀ ∧ ∀ {k m₀ : ℕ}, k₀ ≤ k → m₀ ≤ (k + 1) / 7 →
      ∀ {v s : Fin k → ℝ},
        (∀ i : Fin k, 0 < v i) →
        Monotone v →
        (∀ (j : ℕ) (hj : j + 1 < k), m₀ - 1 ≤ j →
          (1 + c * Real.log ((k : ℝ) + 1) / ((k : ℝ) + 1)) * v ⟨j, by omega⟩ ≤ v ⟨j + 1, hj⟩) →
        ∃ t : ℝ, 0 < t ∧ ∀ i : Fin k, (1 / ((k : ℝ) + 1)) ≤ distInt (v i * t + s i)

/-- Shifted weakly superincreasing loneliness `(2√3 - 3) / 10` for infinite sequences. -/
def weakly_superincreasing_shifted_loneliness_infinite : Prop :=
  ∀ {v s : ℕ → ℝ},
    IsWeaklySuperincreasingReal v →
    ∃ t : ℝ, ∀ k : ℕ, superincreasingShiftedThreshold ≤ distInt (v k * t + s k)

/-- Shifted superincreasing loneliness `(2√3 - 3) / 10 > 9/194` for finite integer sequences. -/
def superincreasing_int_shifted_loneliness_finite : Prop :=
  ∀ {n : ℕ} {v : Fin n → ℤ} {s : Fin n → ℝ},
    (∀ i : Fin n, 0 < v i) →
    (∀ i : Fin n, 0 < (i : ℕ) →
      (∑ j ∈ Finset.univ.filter (· < i), v j) ≤ v i) →
    ∃ t ∈ Set.Ico (0 : ℝ) 1, ∀ i : Fin n,
      superincreasingShiftedThreshold ≤ distInt ((v i : ℝ) * t + s i) ∧
        (9 : ℝ) / 194 < distInt ((v i : ℝ) * t + s i)

/-- Shifted superincreasing positive measure `≥ (15/16)^k` at threshold `δ = 1/94`. -/
def superincreasing_positive_measure_one_over_94 : Prop :=
  ∀ {k : ℕ} {v : Fin k → ℤ} {s : Fin k → ℝ},
    (∀ i : Fin k, 0 < v i) →
    (∀ i : Fin k, 0 < (i : ℕ) →
      (∑ j ∈ Finset.univ.filter (· < i), v j) < v i) →
    (15 / 16 : ℝ) ^ k ≤
      (volume {t ∈ Set.Ico (0 : ℝ) 1 |
        ∀ i : Fin k, (1 / 94 : ℝ) ≤ distInt ((v i : ℝ) * t + s i)}).toReal

/-- Shifted superincreasing positive measure `≥ (14/15)^k` at threshold `δ = 1/91`. -/
def superincreasing_positive_measure_one_over_91_same_base : Prop :=
  ∀ {k : ℕ} {v : Fin k → ℤ} {s : Fin k → ℝ},
    (∀ i : Fin k, 0 < v i) →
    (∀ i : Fin k, 0 < (i : ℕ) →
      (∑ j ∈ Finset.univ.filter (· < i), v j) < v i) →
    (14 / 15 : ℝ) ^ k ≤
      (volume {t ∈ Set.Ico (0 : ℝ) 1 |
        ∀ i : Fin k, (1 / 91 : ℝ) ≤ distInt ((v i : ℝ) * t + s i)}).toReal

/-- Shifted superincreasing positive measure `≥ (12/13)^k` at threshold `δ = 1/90`. -/
def superincreasing_positive_measure_one_over_90 : Prop :=
  ∀ {k : ℕ} {v : Fin k → ℤ} {s : Fin k → ℝ},
    (∀ i : Fin k, 0 < v i) →
    (∀ i : Fin k, 0 < (i : ℕ) →
      (∑ j ∈ Finset.univ.filter (· < i), v j) < v i) →
    (12 / 13 : ℝ) ^ k ≤
      (volume {t ∈ Set.Ico (0 : ℝ) 1 |
        ∀ i : Fin k, (1 / 90 : ℝ) ≤ distInt ((v i : ℝ) * t + s i)}).toReal

/-- Shifted `2`-lacunary loneliness `(√2 - 1) / 4` for infinite sequences. -/
def two_lacunary_shifted_loneliness_infinite : Prop :=
  ∀ {v s : ℕ → ℝ},
    IsLacunaryReal 2 v →
    ∃ t : ℝ, ∀ k : ℕ, twoLacunaryShiftedThreshold ≤ distInt (v k * t + s k)

/-- Shifted `2`-lacunary loneliness `(√2 - 1) / 4 > 1/10` for finite integer sequences. -/
def two_lacunary_int_shifted_loneliness_finite : Prop :=
  ∀ {n : ℕ} {v : Fin n → ℤ} {s : Fin n → ℝ},
    (∀ i : Fin n, 0 < v i) →
    (∀ i : Fin n, (h : (i : ℕ) + 1 < n) → 2 * v i ≤ v ⟨(i : ℕ) + 1, h⟩) →
    ∃ t ∈ Set.Ico (0 : ℝ) 1, ∀ i : Fin n,
      twoLacunaryShiftedThreshold ≤ distInt ((v i : ℝ) * t + s i) ∧
        (1 : ℝ) / 10 < distInt ((v i : ℝ) * t + s i)

/-- Shifted per-dyadic-block `C = 1` bound `δ = 3/125` on positive real sets `T ⊆ [t₀, ∞)`. -/
def per_dyadic_block_1_real_shifted_loneliness : Prop :=
  ∀ {T : Set ℝ} {t₀ : ℝ} (s : ℝ → ℝ),
    0 < t₀ →
    (∀ v ∈ T, t₀ ≤ v) →
    (∀ (j : ℤ) {v₁ v₂ : ℝ}, v₁ ∈ T → v₂ ∈ T →
      (2 : ℝ) ^ j < v₁ ∧ v₁ ≤ (2 : ℝ) ^ (j + 1) →
      (2 : ℝ) ^ j < v₂ ∧ v₂ ≤ (2 : ℝ) ^ (j + 1) → v₁ = v₂) →
    ∃ θ : ℝ, ∀ v ∈ T, (3 / 125 : ℝ) ≤ distInt (v * θ + s v)

/-- Shifted per-dyadic-block `C = 1` bound `δ = 3/125` on positive integer sets `T ⊆ ℤ_{>0}`. -/
def per_dyadic_block_1_int_shifted_loneliness : Prop :=
  ∀ {T : Set ℤ} (s : ℤ → ℝ),
    (∀ v ∈ T, 0 < v) →
    (∀ j : ℤ,
      {v ∈ T | (2 : ℝ) ^ j < (v : ℝ) ∧ (v : ℝ) ≤ (2 : ℝ) ^ (j + 1)}.ncard ≤ 1) →
    ∃ θ ∈ Set.Ico (0 : ℝ) 1, ∀ v ∈ T, (3 / 125 : ℝ) ≤ distInt ((v : ℝ) * θ + s v)

end TruthMines.Results.LonelyRunnerShiftedLacunary.Claim
