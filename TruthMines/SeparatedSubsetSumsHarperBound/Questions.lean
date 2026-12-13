import TruthMines.Frontier
import TruthMines.SeparatedSubsetSumsHarperBound.NotikConjecture

/-!
# Named Questions and Frontier for Separated Subset Sums at the Harper Bound

Let `f_ℤ(n)` (`intDistinctSubsetSumMin n`, **Erdős Problem #1 / OEIS A276661**) denote the minimum
possible maximum entry among `n` positive integers whose `2^n` subset sums are pairwise distinct,
and let `f_ℝ(n)` (`realSeparatedThreshold n`) denote the infimum of `max_i x_i` over positive real
`n`-tuples `x = (x_1, ..., x_n)` whose `2^n` subset sums are pairwise separated by at least `1`.
(Erdős's classical exponential-growth conjecture `f_ℤ(n) ≥ c · 2^n` was disproved in 2026 by
Adamczewski and Bloom, `arXiv:2609.25050` / `github.com/tadamcz/erdos1`; see Notik
`arXiv:2611.17360v1`, Section 1.)

### Prior Literature on the Harper Bound

* **Simone Costa and Stefano Della Fiore** (`arXiv:2609.27941v1`, August 2026, Theorem 1.1 and
  Proposition 2.2) proved via discrete hypercube bandwidth that
  `f_ℤ(n) ≥ H_n := ∑_{j=0}^{n-1} C(j, ⌊j/2⌋)` for every `n ≥ 1`, which is tight for `1 ≤ n ≤ 5`
  (`1, 2, 4, 7, 13`). Exact integer values were previously computed up to `n = 8` by Lunnon (1988)
  and for `n = 9` (`f_ℤ(9) = 161`) by Borwein and Mossinghoff (2003; cf. Grossman in OEIS A276661),
  with an unrefereed, uncertified search reporting `f_ℤ(10) = 309` (Dyson 2025, cited in Notik §1).
* **Esther Notik** (`arXiv:2611.17360v1`, October 2026) observed that the Harper argument extends
  to positive real `1`-separated tuples (`f_ℝ(n) ≥ H_n`, Proposition 1.2), certified exact equality
  `f_ℝ(n) = f_ℤ(n)` for `1 ≤ n ≤ 8` (`f_ℝ(6) = 24`, `f_ℝ(7) = 44`, `f_ℝ(8) = 84`, Theorem B,
  settling `6 ≤ n ≤ 8`), and conjectured in **Section 7, Item 4** that `f_ℝ(n) ≥ H_n + 1` holds
  for every `n ≥ 6`.
* Subsequent reductions of `f_ℝ(n) ≥ H_n + 1` to `f_ℤ(n) ≥ H_n + 1` (Schubr 2026; Malek 2026)
  settle `n = 9` via Borwein–Mossinghoff's `f_ℤ(9) = 161 > 148 = H_9` (and `n = 10` conditionally
  on Dyson's uncertified `f_ℤ(10) = 309 > 274 = H_{10}`), while leaving all `n ≥ 11` (and
  unconditionally all `n ≥ 10`) open.

This module registers our unconditional resolution of Esther Notik's Conjecture for **all `n ≥ 6`**
(`f_ℝ(n) ≥ H_n + 1` and `f_ℤ(n) ≥ H_n + 1`; see also `realSeparatedThreshold_eq_harperH_iff` and
`intDistinctSubsetSumMin_eq_harperH_iff` in `NotikConjecture.lean` for the exact `n ≤ 5` sharpness
characterizations), alongside two open questions in `#frontier`: Notik's real-vs-integer equality
question (`f_ℝ(n) = f_ℤ(n)` for all `n ≥ 1`, `arXiv:2611.17360v1`, Section 7, Item 5) and the
second-order departure `f_ℝ(n) ≥ H_n + 2` for all `n ≥ 8`.
-/

set_option autoImplicit false

namespace TruthMines.SeparatedSubsetSumsHarperBound

/-! ## Settled questions -/

/-- **Esther Notik's Conjecture on Real `1`-Separated Subset Sums (`arXiv:2611.17360v1`, §7 Item 4)**:
For every `n ≥ 6`, every positive real `n`-tuple `x : Fin n → ℝ` whose `2^n` subset sums are
pairwise separated by at least `1` has a coordinate `≥ harperH n + 1`, and equivalently
`((harperH n + 1 : ℕ) : ℝ) ≤ realSeparatedThreshold n`. -/
@[open_question, search_keys "Esther Notik conjecture" "separated subset sums" "Harper bound H_n + 1" "arXiv 2611.17360"]
def EstherNotikConjecture : Prop :=
  ∀ n : ℕ, 6 ≤ n →
    ((harperH n + 1 : ℕ) : ℝ) ≤ realSeparatedThreshold n ∧
    ∀ x : Fin n → ℝ, IsOneSeparatedPosTuple n x →
      ∃ i : Fin n, ((harperH n + 1 : ℕ) : ℝ) ≤ x i

theorem estherNotikConjecture_proved : EstherNotikConjecture :=
  fun _ hn => ⟨notik_conjecture_realSeparatedThreshold hn, fun _ hx => notik_conjecture_real hn hx⟩

/-- **Strict Harper `+ 1` Lower Bound for Integer Distinct Subset Sums (`OEIS A276661`)**:
For every `n ≥ 6`, `harperH n + 1 ≤ intDistinctSubsetSumMin n` (every `n`-element set of positive
integers with distinct subset sums has maximum entry at least `H_n + 1`, strictly improving the
general `H_n` bound of Costa and Della Fiore, `arXiv:2609.27941v1`; see
`intDistinctSubsetSumMin_eq_harperH_iff` in `NotikConjecture.lean` for the exact `n ≤ 5` sharpness
characterization). -/
@[open_question, search_keys "distinct subset sums Harper bound" "H_n + 1 lower bound" "OEIS A276661" "Costa Della Fiore 2609.27941"]
def ErdosDistinctSubsetSumsStrictHarperThreshold : Prop :=
  ∀ n : ℕ, 6 ≤ n → harperH n + 1 ≤ intDistinctSubsetSumMin n

theorem erdosDistinctSubsetSumsStrictHarperThreshold_proved :
    ErdosDistinctSubsetSumsStrictHarperThreshold :=
  fun _ hn => harperH_succ_le_intDistinctSubsetSumMin hn

/-! ## Open next questions in the vein -/

/-- **Esther Notik's Real-vs-Integer Equality Question (`arXiv:2611.17360v1`, §7 Item 5)**:
Does `realSeparatedThreshold n = intDistinctSubsetSumMin n` (`f_ℝ(n) = f_ℤ(n)`) hold for every
dimension `n ≥ 1`? (Notik `arXiv:2611.17360v1`, Theorem B, certified `f_ℝ(n) = f_ℤ(n)` for all
`1 ≤ n ≤ 8`, while exhibiting sign chambers for `n ≥ 6` whose unique LP optimum is half-integral.) -/
@[open_question, search_keys "Notik open problem 5" "real vs integer separated subset sums" "f_R(n) = f_Z(n)" "arXiv 2611.17360"]
def RealEqualsIntegerSeparatedSubsetSumThreshold : Prop :=
  ∀ n : ℕ, 1 ≤ n → realSeparatedThreshold n = (intDistinctSubsetSumMin n : ℝ)

/-- **Second-Order Departure Beyond `n = 7` (`f_ℝ(n) ≥ H_n + 2` for all `n ≥ 8`)**:
By Lunnon (1988) and Notik (`arXiv:2611.17360v1`, Theorem B; cf. OEIS A276661),
`f_ℝ(6) = f_ℤ(6) = 24 = H_6 + 1` and `f_ℝ(7) = f_ℤ(7) = 44 = H_7 + 1` both exceed `H_n` by only
`1`, whereas `f_ℝ(8) = f_ℤ(8) = 84 = H_8 + 6` (`H_8 = 78`). Does `f_ℝ(n) ≥ H_n + 2` hold for all
`n ≥ 8`? -/
@[open_question, search_keys "real separated subset sums H_n + 2" "Notik separated subset sums" "OEIS A276661 n >= 8"]
def RealSeparatedSubsetSumsHarperPlusTwoFromEight : Prop :=
  ∀ n : ℕ, 8 ≤ n → ((harperH n + 2 : ℕ) : ℝ) ≤ realSeparatedThreshold n

end TruthMines.SeparatedSubsetSumsHarperBound
