import TruthMines.Frontier
import TruthMines.TotientDivisorJumpShifts.NonSquarefreeThreeFactorThreshold
import TruthMines.TotientDivisorJumpShifts.IdealPteFourPrimeThreshold

/-!
# Named Questions and Frontier for Simultaneous Totient and Divisor-Sum Jumps

This module registers the settled theorems and remaining open problems around simultaneous
jumps of Euler's totient function `φ` and the sum-of-divisors function `σ`,

`φ(n + h) = φ(n) + h` and `σ(n + h) = σ(n) + h`,

advancing the general-shift (`h ≥ 1`) program initiated by Owen Blume and Jacob Mayle,
*"Simultaneous jumps of the totient and sum-of-divisors functions at squarefree integers"*
(`arXiv:2612.11267v1`, December 2026), and connecting to the `h = 12` prime-quadruplet problem
of Himaghna Roy Choudhury and Shicheng Wei (`arXiv:2606.10331`, OEIS `A056777`) and
prime octuplets (OEIS `A022012`).
-/

set_option autoImplicit false

namespace TruthMines.TotientDivisorJumpShifts

/-! ## Settled questions -/

/-- **Unconditional Primality Characterization for Shifts Not Divisible by `4`**
(removing the squarefree hypothesis of Blume and Mayle, `arXiv:2612.11267v1`, Theorem 1,
for all `4 ∤ h`):
For every integer `n ≥ 2` and every shift `h ≥ 1` with `¬ 4 ∣ h`, the simultaneous jump equations
`φ(n + h) = φ(n) + h` and `σ(n + h) = σ(n) + h` hold if and only if both `n` and `n + h` are
prime. -/
@[open_question, search_keys "2612.11267" "simultaneous jumps of the totient and sum-of-divisors" "unconditional non-multiple of four"]
def UnconditionalNonMultipleOfFourJumpPrimality : Prop :=
  ∀ n h : ℕ, 2 ≤ n → 1 ≤ h → ¬ 4 ∣ h →
    (SimultaneousJump n h ↔ Nat.Prime n ∧ Nat.Prime (n + h))

theorem unconditionalNonMultipleOfFourJumpPrimality_proved :
    UnconditionalNonMultipleOfFourJumpPrimality :=
  fun _ _ hn hh hnot4 => simultaneousJump_iff_prime_pair_of_not_four_dvd hn hh hnot4

/-- **Prime-Square Endpoint Exclusion and Composite Prime-Power Pair Exclusion**:
For every positive shift `h ≥ 1`, no prime square `p^2` can appear as either endpoint `n` or
`n + h` of a simultaneous totient and divisor-sum jump, and no pair of composite prime powers
`(p^a, q^b)` (`a, b ≥ 2`) can satisfy the simultaneous jump equations. -/
@[open_question, search_keys "2612.11267" "2606.10331" "simultaneous jumps prime square exclusion"]
def PrimeSquareSimultaneousJumpExclusion : Prop :=
  (∀ p n h : ℕ, Nat.Prime p → 1 ≤ n → 1 ≤ h →
    ¬ SimultaneousJump (p ^ 2) h ∧ (n + h = p ^ 2 → ¬ SimultaneousJump n h)) ∧
  (∀ p q a b h : ℕ, Nat.Prime p → Nat.Prime q → 2 ≤ a → 2 ≤ b → 1 ≤ h →
    p ^ a + h = q ^ b → ¬ SimultaneousJump (p ^ a) h)

theorem primeSquareSimultaneousJumpExclusion_proved :
    PrimeSquareSimultaneousJumpExclusion :=
  ⟨fun _ _ _ hp hn hh =>
    ⟨not_prime_sq_left_of_simultaneousJump hp hh,
     fun hnh => not_prime_sq_right_of_simultaneousJump hn hp hh hnh⟩,
   fun _ _ _ _ _ hp hq ha hb hh hsum =>
    not_composite_prime_pow_pair_of_simultaneousJump hp hq ha hb hh hsum⟩

/-- **Sharp `Ω ≤ 3` Non-Squarefree Minimal Shift (`h = 852`) and Blume–Mayle Theorem 1 Counterexample**:
Among composite simultaneous jumps with `Ω(n) ≤ 3` and `Ω(n + h) ≤ 3` where at least one endpoint
is non-squarefree, the minimal shift is `h = 852` (attained at `(2431, 3283) = (11*13*17, 7^2*67)`
with `8 ∤ 852`, showing why the squarefree hypothesis in Blume–Mayle Theorem 1 is essential for
`h ≡ 4 (mod 8)`). -/
@[open_question, search_keys "2612.11267" "non-squarefree three prime factor jump" "852"]
def NonSquarefreeThreeFactorMinimalShift : Prop :=
  (∀ n h : ℕ, 2 ≤ n → 1 ≤ h →
    omegaCount n ≤ 3 → omegaCount (n + h) ≤ 3 →
    (¬ Squarefree n ∨ ¬ Squarefree (n + h)) →
    SimultaneousJump n h → 852 ≤ h) ∧
  SimultaneousJump 2431 852 ∧ ¬ 8 ∣ 852

theorem nonSquarefreeThreeFactorMinimalShift_proved :
    NonSquarefreeThreeFactorMinimalShift :=
  ⟨fun _ _ hn hh h1 h2 hns hj => non_squarefree_three_factor_h_ge_852 hn hh h1 h2 hns hj,
   witness_2431_3283_jump.1, by decide⟩

/-- **Universal `32 ∣ h` Divisibility for Four-Prime Simultaneous Jumps**:
For every simultaneous jump between two products of four distinct primes (whether odd or even),
the shift `h` is divisible by `32`, and an even solution is realized at `h = 768`
(`2 * 379 * 1009 * 1069 → 2 * 461 * 571 * 1553`). -/
@[open_question, search_keys "2612.11267" "four prime simultaneous jump" "32 divides shift"]
def FourPrimeThirtyTwoDvdShift : Prop :=
  (∀ n h p₁ p₂ p₃ p₄ q₁ q₂ q₃ q₄ : ℕ,
    IsFourPrimeProd n p₁ p₂ p₃ p₄ →
    IsFourPrimeProd (n + h) q₁ q₂ q₃ q₄ →
    1 ≤ h → SimultaneousJump n h → 32 ∣ h) ∧
  SimultaneousJump (2 * 379 * 1009 * 1069) 768

theorem fourPrimeThirtyTwoDvdShift_proved :
    FourPrimeThirtyTwoDvdShift :=
  ⟨fun _ _ _ _ _ _ _ _ _ _ hp hq hh hj => four_prime_thirty_two_dvd_shift hp hq hh hj,
   witness_817594718_817595486_jump.1⟩

/-- **Ideal Degree-3 Prouhet–Tarry–Escott Four-Prime Threshold (`h = 5760`, OEIS `A022012`)**:
Every ideal degree-3 PTE simultaneous jump between two products of four distinct primes satisfies
`576 ∣ h` and `5760 ≤ h`, with equality if and only if the eight primes form an OEIS `A022012`
octuplet `(p, p+2, p+6, p+12, p+14, p+20, p+24, p+26)` (minimal witness at `p = 17`,
`657169 → 662929`). -/
@[open_question, search_keys "2612.11267" "A022012" "Prouhet-Tarry-Escott four prime 5760"]
def IdealPteFourPrimeThreshold : Prop :=
  (∀ n h p₁ p₂ p₃ p₄ q₁ q₂ q₃ q₄ : ℕ,
    IsFourPrimeProd n p₁ p₂ p₃ p₄ →
    IsFourPrimeProd (n + h) q₁ q₂ q₃ q₄ →
    1 ≤ h → SimultaneousJump n h →
    p₁ + p₂ + p₃ + p₄ = q₁ + q₂ + q₃ + q₄ →
    576 ∣ h ∧ 5760 ≤ h ∧
      (h = 5760 ↔
        q₁ = p₁ + 2 ∧ q₂ = p₁ + 6 ∧ p₂ = p₁ + 12 ∧ p₃ = p₁ + 14 ∧
        q₃ = p₁ + 20 ∧ q₄ = p₁ + 24 ∧ p₄ = p₁ + 26)) ∧
  SimultaneousJump 657169 5760

theorem idealPteFourPrimeThreshold_proved :
    IdealPteFourPrimeThreshold :=
  ⟨fun _ _ _ _ _ _ _ _ _ _ hp hq hh hj hpte =>
    ideal_pte_four_prime_sharp_threshold hp hq hh hj hpte,
   witness_657169_662929_jump.1⟩

/-! ## Open next questions in the vein -/

/-- **Roy Choudhury–Wei Length-12 Simultaneous Jump Conjecture**
(`arXiv:2606.10331`, Conjecture 1.3; OEIS `A056777`):
Are every composite solution `n ≥ 4` to `φ(n + 12) = φ(n) + 12` and `σ(n + 12) = σ(n) + 12`
of the prime-quadruplet semiprime form `n = p * (p + 8)`, `n + 12 = (p + 2) * (p + 6)` with
`p, p + 2, p + 6, p + 8` all prime? -/
@[open_question, search_keys "2606.10331" "A056777" "simultaneous jumps of length 12"]
def LengthTwelveSimultaneousJumpSemiprimeConjecture : Prop :=
  ∀ n : ℕ, IsCompositeNat n → SimultaneousJump n 12 →
    ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 2) ∧ Nat.Prime (p + 6) ∧ Nat.Prime (p + 8) ∧
      n = p * (p + 8)

/-- **Infinitude of `k`-Prime Simultaneous Jumps**
(Blume and Mayle, `arXiv:2612.11267v1`, Section 1 & Section 4; OEIS `A383393`):
For every `k ≥ 2`, do there exist infinitely many distinct shifts `h ≥ 1` and arbitrarily large
`n` such that `n` and `n + h` are each products of `k` distinct primes and satisfy
`SimultaneousJump n h`? -/
@[open_question, search_keys "2612.11267" "A383393" "simultaneous jumps squarefree k primes"]
def InfinitelyManyKPrimeSimultaneousJumps : Prop :=
  ∀ k : ℕ, 2 ≤ k →
    ∀ N₀ H₀ : ℕ, ∃ n h : ℕ, N₀ ≤ n ∧ H₀ ≤ h ∧ 1 ≤ h ∧
      Squarefree n ∧ Squarefree (n + h) ∧
      n.primeFactors.card = k ∧ (n + h).primeFactors.card = k ∧
      SimultaneousJump n h

end TruthMines.TotientDivisorJumpShifts
