import TruthMines.Frontier
import TruthMines.ApproxUnionClosed.BlockConstructions

/-!
# Named Questions and Frontier for Approximate (`k`-)Union-Closed Set Systems

This module registers the settled theorems and remaining open problems for approximate
(`k`-)union-closed set systems and Frankl's union-closed sets conjecture:

## Settled
* `ApproxKUnionClosedAllRegimesPositiveFrequency` (**proved**): for all `k ≥ 2` and all
  `c ∈ (0, 1]`, the sharp mean-constrained entropy constant `approxKUnionClosedConst k c` is
  strictly positive (exceeding `exp(-k (k + ln k + 1) / ((k - 1) c)) > 0`), and every sufficiently
  large `c`-approximate `k`-union-closed family contains an element of frequency
  `> approxKUnionClosedConst k c - ε`, extending Chase–Lovett (`arXiv:2211.11689`),
  Yuster (`arXiv:2302.12276`), and Ho (`arXiv:2601.19327`) across the entire previously trivial
  regime `c ∈ (0, 1]`.
* `ApproxUnionClosedHalfSandwichAndBenchmarks` (**proved**): exact `c = 1` recovery
  `approxUnionClosedConst 1 = (3 - √5) / 2` (and finite recovery for all `2 ≤ |ℱ|`), concrete
  rational benchmarks `approxUnionClosedConst (9/10) > 8/25`, `approxUnionClosedConst (4/5) > 13/50`,
  `97/1000 < approxUnionClosedConst (1/2) ≤ 1/4`, `approxUnionClosedConst (1/4) > 11/1250`, and
  disjoint-block upper bounds `approxUnionClosedConst (1 / m) ≤ 1 / (2 m)` for all `m ≥ 1`.
* `MeanConstrainedMultivariateEntropySharpInequality` (**proved**): for all `k ≥ 2` and all
  `x₀ ∈ (0, 1)` with `1 ≤ x₀^k + x₀`, any `k` independent finite distributions on `[0, 1]` with
  means `≥ x₀` satisfy `E[h(X₁ ⋯ X_k)] ≥ (h(x₀^k) / (k h(x₀))) ∑_{i=1}^k E[h(X_i)]`.

## Open
* `FranklUnionClosedConjecture` (**open**): every finite union-closed family `ℱ` with `2 ≤ |ℱ|`
  contains an element of frequency `≥ 1 / 2`.
* `ApproxUnionClosedLinearSmallCScaling` (**open**): whether there exists an absolute constant
  `γ > 0` such that for every `c ∈ (0, 1]` and `ε > 0`, every sufficiently large `c`-approximate
  union-closed family contains an element of frequency `> γ * c - ε` (matching the `O(c)` upper
  bound `1 / (2 m)` at `c = 1 / m` established by `exists_approxUnionClosed_max_freq_lt`).
-/

set_option autoImplicit false

namespace TruthMines.ApproxUnionClosed

open Real Set

/-! ## Settled questions -/

/-- Strictly positive universal frequency constants for `c`-approximate `k`-union-closed set
systems across **all** `k ≥ 2` and **all** `c ∈ (0, 1]`, with explicit closed-form lower bound
`exp(-k (k + ln k + 1) / ((k - 1) c))`. -/
@[open_question, search_keys "2211.11689" "2302.12276" "2601.19327" "approximate union-closed" "almost k-union-closed" "Chase" "Lovett" "Yuster"]
def ApproxKUnionClosedAllRegimesPositiveFrequency : Prop :=
  ∀ (k : ℕ), 2 ≤ k → ∀ (c : ℝ), 0 < c → c ≤ 1 →
    0 < approxKUnionClosedConst k c ∧
    Real.exp (-((k : ℝ) * ((k : ℝ) + Real.log (k : ℝ) + 1) / (((k : ℝ) - 1) * c))) <
      approxKUnionClosedConst k c ∧
    ∀ (ε : ℝ), 0 < ε →
      ∃ N₀ : ℕ, ∀ {α : Type} [DecidableEq α] (ℱ : Finset (Finset α)),
        IsApproxKUnionClosed k c ℱ → N₀ ≤ ℱ.card →
          ∃ a ∈ ℱ.biUnion id, approxKUnionClosedConst k c - ε < elemFreq ℱ a

/-- Proof of `ApproxKUnionClosedAllRegimesPositiveFrequency`. -/
theorem approxKUnionClosedAllRegimesPositiveFrequency_proved :
    ApproxKUnionClosedAllRegimesPositiveFrequency := by
  intro k hk c hc0 hc1
  have hspec := approxKUnionClosedConst_spec hk hc0 hc1
  exact ⟨hspec.1, hspec.2.2.2.2,
    fun _ hε => exists_card_threshold_approxKUnionClosed hk hc0 hc1 hε⟩

/-- Exact `c = 1` recovery, concrete rational lower bounds at `c ∈ {9/10, 4/5, 1/2, 1/4}`, and
disjoint-block `1 / (2 m)` upper bounds at `c = 1 / m` (`m ≥ 1`) for `c`-approximate union-closed
set systems. -/
@[open_question, search_keys "2211.11689" "Chase" "Lovett" "approximate union-closed set systems" "Boppana"]
def ApproxUnionClosedHalfSandwichAndBenchmarks : Prop :=
  approxUnionClosedConst 1 = (3 - Real.sqrt 5) / 2 ∧
  (∀ (α : Type) [DecidableEq α] (ℱ : Finset (Finset α)),
    2 ≤ ℱ.card → IsUnionClosed ℱ →
      ∃ a ∈ ℱ.biUnion id, (3 - Real.sqrt 5) / 2 ≤ elemFreq ℱ a) ∧
  (8 : ℝ) / 25 < approxUnionClosedConst (9 / 10) ∧
  (13 : ℝ) / 50 < approxUnionClosedConst (4 / 5) ∧
  ((97 : ℝ) / 1000 < approxUnionClosedConst (1 / 2) ∧
    approxUnionClosedConst (1 / 2) ≤ 1 / 4) ∧
  (11 : ℝ) / 1250 < approxUnionClosedConst (1 / 4) ∧
  (∀ m : ℕ, 1 ≤ m → approxUnionClosedConst (1 / (m : ℝ)) ≤ 1 / (2 * (m : ℝ)))

/-- Proof of `ApproxUnionClosedHalfSandwichAndBenchmarks`. -/
theorem approxUnionClosedHalfSandwichAndBenchmarks_proved :
    ApproxUnionClosedHalfSandwichAndBenchmarks :=
  ⟨approxUnionClosedConst_one,
   fun _ _ _ hcard huc => exists_freq_ge_of_unionClosed hcard huc,
   approxUnionClosedConst_nine_tenths_gt,
   approxUnionClosedConst_four_fifths_gt,
   approxUnionClosedConst_one_half_sandwich,
   approxUnionClosedConst_one_fourth_gt,
   fun _ hm => approxUnionClosedConst_inv_nat_le hm⟩

/-- Sharp mean-constrained `k`-variable Boppana–Chase–Lovett–Yuster entropy inequality across the
entire supercritical regime `1 ≤ x₀^k + x₀`. -/
@[open_question, search_keys "Boppana" "2211.11689" "2302.12276" "2601.19327" "binary entropy" "union-closed"]
def MeanConstrainedMultivariateEntropySharpInequality : Prop :=
  ∀ (β : Type) [DecidableEq β] (k : ℕ), 2 ≤ k →
    ∀ (x₀ : ℝ), 0 < x₀ → x₀ < 1 → 1 ≤ x₀ ^ k + x₀ →
      ∀ (s : Finset β) (w val : Fin k → β → ℝ),
        (∀ i : Fin k, ∀ a ∈ s, 0 ≤ w i a) →
        (∀ i : Fin k, ∑ a ∈ s, w i a = 1) →
        (∀ i : Fin k, ∀ a ∈ s, val i a ∈ Icc 0 1) →
        (∀ i : Fin k, x₀ ≤ ∑ a ∈ s, w i a * val i a) →
          (binEntropy (x₀ ^ k) / ((k : ℝ) * binEntropy x₀)) *
              ∑ i : Fin k, ∑ a ∈ s, w i a * binEntropy (val i a) ≤
            ∑ v ∈ Fintype.piFinset (fun _ : Fin k => s),
              (∏ i : Fin k, w i (v i)) * binEntropy (∏ i : Fin k, val i (v i))

/-- Proof of `MeanConstrainedMultivariateEntropySharpInequality`. -/
theorem meanConstrainedMultivariateEntropySharpInequality_proved :
    MeanConstrainedMultivariateEntropySharpInequality :=
  fun _ _ _ hk _ hx₀0 hx₀1 hge s w val hwnn hws hvm hm =>
    mean_constrained_multivariate_entropy_bound hk hx₀0 hx₀1 hge s w val hwnn hws hvm hm

/-! ## Open questions -/

/-- Frankl's Union-Closed Sets Conjecture (1979): every finite union-closed family of at least two
sets contains an element belonging to at least half of its sets. -/
@[open_question, search_keys "union-closed sets conjecture" "Frankl's conjecture" "abundant element"]
def FranklUnionClosedConjecture : Prop :=
  ∀ (α : Type) [DecidableEq α] (ℱ : Finset (Finset α)),
    2 ≤ ℱ.card → IsUnionClosed ℱ →
      ∃ a ∈ ℱ.biUnion id, (1 : ℝ) / 2 ≤ elemFreq ℱ a

/-- Linear small-`c` scaling problem for `c`-approximate union-closed set systems: does there exist
an absolute constant `γ > 0` such that every sufficiently large `c`-approximate union-closed family
contains an element of frequency `> γ * c - ε`, matching the `O(c)` disjoint-block upper bound
`1 / (2 m)` at `c = 1 / m`? -/
@[open_question, search_keys "2211.11689" "approximate union-closed set systems" "Chase" "Lovett"]
def ApproxUnionClosedLinearSmallCScaling : Prop :=
  ∃ γ : ℝ, 0 < γ ∧
    ∀ (c : ℝ), 0 < c → c ≤ 1 → ∀ (ε : ℝ), 0 < ε →
      ∃ N₀ : ℕ, ∀ {α : Type} [DecidableEq α] (ℱ : Finset (Finset α)),
        IsApproxUnionClosed c ℱ → N₀ ≤ ℱ.card →
          ∃ a ∈ ℱ.biUnion id, γ * c - ε < elemFreq ℱ a

end TruthMines.ApproxUnionClosed
