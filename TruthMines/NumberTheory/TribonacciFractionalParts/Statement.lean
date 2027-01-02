module

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Data.Int.Interval
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Topology.Algebra.Order.Floor

/-!
# Definitions and Claims for Cloitre's §7 Tribonacci Fractional-Part Open Problem

Declares the forward Tribonacci sequence `tribonacciFwd`, the fractional-part ratio sum
`tribonacciFractSum`, Cloitre's half-density conjecture (`arXiv:2607.20960v1`, §7, p. 11),
and the proved headline claims:
- `Claim.cloitreTribonacci_lower_2_div_5_iff`: equivalent `(0, 2 n / 5]` range reduction.
- `Claim.tribonacciFractSumAboveTwoDivFiveTendsto`: unconditional upper three-fifths limit `3 / 10`.
- `Claim.tribonacciFractSumAsymptoticWindow`: unconditional `[3/10 - ε, 7/10 + ε]` asymptotic window.
- `Claim.tribonacciFractSumPointwiseL1LowerBound`: unconditional pointwise `L¹` lower bound.
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.NumberTheory.TribonacciFractionalParts

open Filter Topology

/-- Forward Tribonacci sequence `T(n)` (`n : ℕ`):
`T(0) = 0, T(1) = 1, T(2) = 1, T(n + 3) = T(n + 2) + T(n + 1) + T(n)`
(`arXiv:2607.20960v1`, §7, p. 11). -/
def tribonacciFwd : ℕ → ℤ
  | 0 => 0
  | 1 => 1
  | 2 => 1
  | n + 3 => tribonacciFwd (n + 2) + tribonacciFwd (n + 1) + tribonacciFwd n

/-- Tribonacci fractional-part ratio sum `𝒯(n) = ∑_{1 ≤ k ≤ n} {T_n / T_k}`
(`arXiv:2607.20960v1`, §7, p. 11). -/
noncomputable def tribonacciFractSum (n : ℕ) : ℝ :=
  (Finset.Icc 1 n).sum (fun k => Int.fract ((tribonacciFwd n : ℝ) / (tribonacciFwd k : ℝ)))

/-- **Cloitre's §7 Tribonacci Fractional-Part Density Problem**
(`arXiv:2607.20960v1`, §7, p. 11):
Does `𝒯(n) = ∑_{1 ≤ k ≤ n} {T_n / T_k}` satisfy `𝒯(n) = (1 / 2) n + o(n)` as `n → ∞`? -/
def cloitreTribonacciHalfDensityConjecture : Prop :=
  Asymptotics.IsLittleO Filter.atTop
    (fun n : ℕ => tribonacciFractSum n - (1 / 2 : ℝ) * (n : ℝ))
    (fun n : ℕ => (n : ℝ))

/-! ## Claims -/

/-- **Equivalent `(0, 2 n / 5]` Range Reduction of Cloitre's §7 Tribonacci Problem**:
`𝒯(n) = (1 / 2) n + o(n)` is equivalent to
`(1 / n) ∑_{1 ≤ k ≤ ⌊2 n / 5⌋} {T_n / T_k} → 1 / 5`. -/
def Claim.cloitreTribonacci_lower_2_div_5_iff : Prop :=
  cloitreTribonacciHalfDensityConjecture ↔
    Tendsto
      (fun n : ℕ =>
        ((Finset.Icc 1 (2 * n / 5)).sum
          (fun k => Int.fract ((tribonacciFwd n : ℝ) / (tribonacciFwd k : ℝ)))) / (n : ℝ))
      atTop (nhds (1 / 5 : ℝ))

/-- **Upper Three-Fifths `(2 n / 5, n]` Limit for Cloitre's §7 Sum**:
`lim_{n → ∞} (1 / n) ∑_{k = ⌊2 n / 5⌋ + 1}^n {T_n / T_k} = 3 / 10`. -/
def Claim.tribonacciFractSumAboveTwoDivFiveTendsto : Prop :=
  Tendsto
    (fun n : ℕ =>
      ((Finset.Icc (2 * n / 5 + 1) n).sum
        (fun k => Int.fract ((tribonacciFwd n : ℝ) / (tribonacciFwd k : ℝ)))) / (n : ℝ))
    atTop (nhds (3 / 10 : ℝ))

/-- **Unconditional Full-Sum Asymptotic Window**:
for every `ε > 0`, eventually `(3 / 10 - ε) n ≤ 𝒯(n) ≤ (7 / 10 + ε) n`. -/
def Claim.tribonacciFractSumAsymptoticWindow : Prop :=
  ∀ {ε : ℝ}, 0 < ε →
    ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
      ((3 / 10 : ℝ) - ε) * (n : ℝ) ≤ tribonacciFractSum n ∧
      tribonacciFractSum n ≤ ((7 / 10 : ℝ) + ε) * (n : ℝ)

/-- **Pointwise `L¹` Non-Approximability Lower Bound**:
for every `ω : ℕ → ℕ → ℝ` and `ε > 0`, eventually
`∑_{1 ≤ k ≤ n} |{T_n / T_k} - ω n (n / k)| ≥ (3 / 10 - ε) n`. -/
def Claim.tribonacciFractSumPointwiseL1LowerBound : Prop :=
  ∀ (ω : ℕ → ℕ → ℝ) {ε : ℝ}, 0 < ε →
    ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
      ((3 / 10 : ℝ) - ε) * (n : ℝ) ≤
        (Finset.Icc 1 n).sum
          (fun k => |Int.fract ((tribonacciFwd n : ℝ) / (tribonacciFwd k : ℝ)) - ω n (n / k)|)

end TruthMines.NumberTheory.TribonacciFractionalParts
