import TruthMines.Frontier
import TruthMines.KaryLegendrePairs.MainTheorems

/-!
# Named Questions and Frontier for `k`-ary Legendre Pairs

This module registers the settled structure theorems on composite `k`-ary Legendre pairs and
Theorem 5 of Kotsireas, Liu, and Winterhof, *"$k$-ary Legendre pairs"* (`arXiv:2611.31067v1`,
November 2026), together with the sharp remaining open questions at `k = 14, 15, ...` and
Conjecture 10 for `#frontier` and `#frontier_json`.
-/

set_option autoImplicit false

namespace TruthMines.KaryLegendrePairs

open scoped Matrix

/-! ## Settled questions -/

/-- **Odd Prime-Power Generalization of Theorem 1 and Corollary 6**
(`arXiv:2611.31067v1`, Sections 2–3):
For every odd prime `p` and exponent `e ≥ 1`, any `(p ^ e)`-ary Legendre pair of length `ℓ ≥ 2`
satisfies `p ∣ ℓ + 1` and yields a Butson Hadamard matrix `H(2 p^e, 2ℓ + 2)` (proved in
`MainTheorems.lean` via Theorem 5 (Part I) after `k`-ary scaling). -/
@[open_question, search_keys "k-ary Legendre pairs" "2611.31067" "Butson Hadamard"]
def OddPrimePowLegendreButson : Prop :=
  ∀ (p e ℓ : ℕ) [NeZero ℓ],
    Nat.Prime p → Odd p → 1 ≤ e → 2 ≤ ℓ →
    ∀ A B : ZMod ℓ → ℂ, IsKaryLegendrePair (p ^ e) A B →
      p ∣ (ℓ + 1) ∧
      ∃ H : Matrix (Fin (2 * ℓ + 2)) (Fin (2 * ℓ + 2)) ℂ,
        IsButsonHadamard (2 * p ^ e) (2 * ℓ + 2) H

theorem oddPrimePowLegendreButson_proved : OddPrimePowLegendreButson := by
  intro p e ℓ _ hp hpOdd he hℓ A B hLP
  have h := odd_prime_pow_theoremFive_and_butsonHadamard hp hpOdd he hLP hℓ
  exact ⟨h.1, h.2.2⟩

/-- **Butson Hadamard Existence for Composite Alphabets with `-1 ∈ ⟨2⟩ (mod k_odd)`**
(`arXiv:2611.31067v1`, Section 3, page 8):
For every `k = 2 ^ a * m` with `m > 0` odd and `-1 ∈ ⟨2⟩ (mod m)`, every `k`-ary Legendre pair
of length `ℓ` yields a Butson Hadamard matrix `H(2k, 2ℓ + 2)` when `a = 0` and `H(k, 2ℓ + 2)`
when `a ≥ 1` (proved in `MainTheorems.lean` by showing Theorem 5 holds after `k`-ary scaling and,
when `4 ∣ k`, swapping components). Together with `OddPrimePowLegendreButson` (which covers `k = 7`
and all odd prime powers), this resolves every `2 ≤ k < 14`, including all composite alphabets
`k ∈ {4, 6, 8, 9, 10, 12}`. -/
@[open_question, search_keys "k-ary Legendre pairs" "composite Legendre pair Butson Hadamard" "2611.31067"]
def NegOneInTwoSubgroupLegendreButson : Prop :=
  ∀ (a m ℓ : ℕ) [NeZero ℓ],
    0 < m → Odd m → NegOneInTwoSubgroup m →
    ∀ A B : ZMod ℓ → ℂ, IsKaryLegendrePair (2 ^ a * m) A B →
      (a = 0 → ∃ H : Matrix (Fin (2 * ℓ + 2)) (Fin (2 * ℓ + 2)) ℂ,
        IsButsonHadamard (2 * (2 ^ a * m)) (2 * ℓ + 2) H) ∧
      (1 ≤ a → ∃ H : Matrix (Fin (2 * ℓ + 2)) (Fin (2 * ℓ + 2)) ℂ,
        IsButsonHadamard (2 ^ a * m) (2 * ℓ + 2) H)

theorem negOneInTwoSubgroupLegendreButson_proved : NegOneInTwoSubgroupLegendreButson := by
  intro a m ℓ _ hm hmOdd hneg A B hLP
  constructor
  · intro ha0
    subst ha0
    have hLP' : IsKaryLegendrePair m A B := by simpa using hLP
    have hH := (negOneInTwoSubgroup_odd_theoremFive_and_butsonHadamard hm hmOdd hneg hLP').2.2
    simpa using hH
  · intro ha1
    exact (negOneInTwoSubgroup_even_theoremFive_and_butsonHadamard ha1 hm hmOdd hneg hLP).2

/-! ## Open next questions in the vein -/

/-- **Existence of a Zero-Sum `14`-ary Legendre Pair**
(smallest open boundary of the composite-`k` Theorem 5 question in `arXiv:2611.31067v1`, page 8):
Does there exist a `14`-ary Legendre pair `(A, B)` of some length `ℓ ≥ 2` with `seqSum A = 0`?
By `not_borderEven_of_zero_left_of_not_dvd_four`, any such pair cannot satisfy the border
conditions of Theorem 5 (Part II) under any `14`-ary root-of-unity scaling. -/
@[open_question, search_keys "k-ary Legendre pairs" "composite Legendre pair Butson Hadamard" "2611.31067"]
def FourteenAryZeroSumLegendrePairExists : Prop :=
  ∃ (ℓ : ℕ) (_ : NeZero ℓ) (A B : ZMod ℓ → ℂ),
    2 ≤ ℓ ∧ IsKaryLegendrePair 14 A B ∧ seqSum A = 0

/-- **Universal Automatic Satisfaction of Theorem 5 for All Composite `k`**
(`arXiv:2611.31067v1`, page 8):
Does every `k`-ary Legendre pair (`k ≥ 2`, `ℓ ≥ 2`) admit a `k`-ary scaling (possibly after
swapping components) whose border coordinates satisfy Theorem 5? Settled affirmatively here for
all prime powers and all `k = 2^a * m` with `-1 ∈ ⟨2⟩ (mod m)` (in particular all `k < 14`);
first open cases are `k = 14, 15, 21, 28, 30`. -/
@[open_question, search_keys "k-ary Legendre pairs" "composite Legendre pair Butson Hadamard" "2611.31067"]
def CompositeKaryTheoremFiveAlwaysHolds : Prop :=
  ∀ (k ℓ : ℕ) [NeZero ℓ], 2 ≤ k → 2 ≤ ℓ →
    ∀ A B : ZMod ℓ → ℂ, IsKaryLegendrePair k A B →
      (Odd k →
        ∃ u v : ℂ, u ^ k = 1 ∧ v ^ k = 1 ∧
          borderOddZ (seqSum (fun j => u * A j)) (seqSum (fun j => v * B j)) ^ (2 * k) = 1 ∧
          borderOddW (primRoot (2 * k))
            (seqSum (fun j => u * A j)) (seqSum (fun j => v * B j)) ^ (2 * k) = 1) ∧
      (Even k →
        (∃ u v : ℂ, u ^ k = 1 ∧ v ^ k = 1 ∧
          borderEvenX (seqSum (fun j => u * A j)) (seqSum (fun j => v * B j)) ^ k = 1 ∧
          borderEvenY (seqSum (fun j => u * A j)) (seqSum (fun j => v * B j)) ^ k = 1) ∨
        (∃ u v : ℂ, u ^ k = 1 ∧ v ^ k = 1 ∧
          borderEvenX (seqSum (fun j => u * B j)) (seqSum (fun j => v * A j)) ^ k = 1 ∧
          borderEvenY (seqSum (fun j => u * B j)) (seqSum (fun j => v * A j)) ^ k = 1))

/-- **Conjecture 10 of Kotsireas, Liu, and Winterhof** (`arXiv:2611.31067v1`, page 13):
Ternary Legendre pairs exist for every admissible length `ℓ ≥ 2` with `ℓ ≡ 2 (mod 3)`. -/
@[open_question, search_keys "ternary Legendre" "k-ary Legendre pairs" "2611.31067"]
def TernaryLegendrePairAllAdmissibleLengths : Prop :=
  ∀ (ℓ : ℕ) [NeZero ℓ], 2 ≤ ℓ → ℓ % 3 = 2 →
    ∃ A B : ZMod ℓ → ℂ, IsKaryLegendrePair 3 A B

end TruthMines.KaryLegendrePairs
