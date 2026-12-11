import TruthMines.Frontier
import TruthMines.GrimmConjecture.Defs
import TruthMines.GrimmConjecture.SmoothKernelSharpThreshold
import TruthMines.GrimmConjecture.ErdosSelfridgePrimeGapBounds
import TruthMines.GrimmConjecture.HallMarginAndGreedyBarriers

set_option autoImplicit false

namespace TruthMines.GrimmConjecture

/-!
# Frontier Registry for Grimm's Conjecture (1969)

Registers two open conjectures (**Grimm's Conjecture** and **Weak Grimm's Conjecture**) together
with five pure-kernel settled theorems (non-weakening smooth-kernel Hall equivalence, sharp `k ≥ 6`
triple-smooth resolution and all-length composite corollary, Erdős–Selfridge factorial–prime-counting
and sub-Baker–Harman–Pintz `< 21 / 40 = 0.525` prime-gap consequences, Hall-margin-zero and greedy
deadlock barriers, and Laishram–Murty's sharp `m ≥ 3` dyadic Grimm-function barrier `g(2 ^ m) < 2 ^ m`).
-/

/-! ## Open Conjectures -/

/-- **Open Question**: Grimm's Conjecture (1969) — every block `[n, n + k - 1]` of `k` consecutive
composite integers admits `k` pairwise distinct prime divisors `p_i ∣ (n + i)`. -/
@[open_question, search_keys "Grimm's conjecture" "consecutive composite numbers" "distinct prime divisors" "Carl Albert Grimm 1969"]
def GrimmConsecutiveCompositeQuestion : Prop :=
  GrimmPrimeDivisorConjecture

/-- **Open Question**: Weak Grimm's Conjecture (Grimm 1969; Erdős–Selfridge 1971) — the product of
any `k` consecutive composite integers has at least `k` distinct prime factors. -/
@[open_question, search_keys "Weak Grimm's conjecture" "Erdos Selfridge 1971" "prime factors of consecutive composite integers"]
def WeakGrimmPrimeCountQuestion : Prop :=
  WeakGrimmPrimeDivisorConjecture

/-! ## Settled Reductions, Sharp Partial Resolutions, and Method Barriers -/

/-- **Settled Reduction**: Non-weakening smooth-kernel Hall equivalence for `[n, n + k - 1]`
(`n ≥ 2`) together with unconditional resolution of Grimm's Conjecture for all composite blocks of
length `k ≤ 5`. -/
@[open_question, search_keys "Grimm conjecture smooth kernel" "Hall marriage condition consecutive integers" "Grimm conjecture small k"]
def GrimmSmoothKernelHallEquivalenceQuestion : Prop :=
  (∀ n k : ℕ, 2 ≤ n →
    (HasDistinctPrimeDivisors n k ↔
      ∀ T ⊆ smoothKernel n k, T.card ≤ (T.biUnion Nat.primeFactors).card)) ∧
  (∀ n k : ℕ, k ≤ 5 → IsCompositeBlock n k → HasDistinctPrimeDivisors n k)

theorem grimmSmoothKernelHallEquivalenceQuestion_holds :
    GrimmSmoothKernelHallEquivalenceQuestion :=
  ⟨fun _ _ hn => hasDistinctPrimeDivisors_iff_smoothKernel_hall hn,
   fun _ _ hk hcomp => grimm_of_length_le_five hk hcomp⟩

/-- **Settled Sharp Threshold & Partial Resolution**: Every interval `[n, n + k - 1]` (`n ≥ 2`) of
length `k ≥ 6` with at most three `(k - 1)`-smooth members satisfies `HasDistinctPrimeDivisors n k`
(improving Yi Yu's Dec 2026 `k ≥ 64` threshold to the exact sharp threshold `k ≥ 6`, witnessed by
failure on `[8, 12]` at `k = 5`), and every composite block of *any* length `k` with at most three
`(k - 1)`-smooth members satisfies Grimm's Conjecture unconditionally. -/
@[open_question, search_keys "Grimm conjecture smooth numbers" "three smooth members Grimm conjecture" "sharp threshold Grimm conjecture"]
def SharpTripleSmoothGrimmThresholdQuestion : Prop :=
  (∀ n k : ℕ, 2 ≤ n → 6 ≤ k → (smoothKernel n k).card ≤ 3 → HasDistinctPrimeDivisors n k) ∧
  ((smoothKernel 8 5).card = 3 ∧ ¬ HasDistinctPrimeDivisors 8 5) ∧
  (∀ n k : ℕ, IsCompositeBlock n k → (smoothKernel n k).card ≤ 3 → HasDistinctPrimeDivisors n k)

theorem sharpTripleSmoothGrimmThresholdQuestion_holds :
    SharpTripleSmoothGrimmThresholdQuestion :=
  ⟨fun _ _ hn hk hcard => hasDistinctPrimeDivisors_of_smoothKernel_card_le_three hn hk hcard,
   smoothKernel_eight_five_card_and_failure,
   fun _ _ hcomp hcard => grimm_of_smoothKernel_card_le_three hcomp hcard⟩

/-- **Settled Prime-Gap Consequence**: Exact Erdős–Selfridge rising-factorial / large-prime
divisibility `k! * ∏_{p > k} p ∣ ∏_{x ∈ [n, n + k - 1]} x`, universal Weak-Grimm inequality
`k! * (k + 1) ^ (k - π(k)) ≤ (n + k - 1) ^ k`, and an explicit primorial modulus `A ≥ 1` with
effective exponent `A / (2 * A - φ(A)) < 21 / 40 = 0.525` forcing composite-run lengths strictly
below the unconditional Baker–Harman–Pintz (2001) prime-gap exponent under Weak Grimm. -/
@[open_question, search_keys "Erdos Selfridge Grimm conjecture prime gaps" "Weak Grimm conjecture prime gap bound" "Baker Harman Pintz Grimm"]
def ErdosSelfridgeSubRecordPrimeGapQuestion : Prop :=
  (∀ n k : ℕ, k.factorial * (largePrimeSupport n k).prod id ∣ blockProduct n k) ∧
  (∀ n k : ℕ, 1 ≤ n → 1 ≤ k → HasWeakGrimmCount n k →
    k.factorial * (k + 1) ^ (k - Nat.primeCounting k) ≤ (n + k - 1) ^ k) ∧
  (WeakGrimmPrimeDivisorConjecture →
    ∃ A : ℕ,
      1 ≤ A ∧
      40 * A < 21 * (2 * A - A.totient) ∧
      ∀ n k : ℕ, A ≤ k → IsCompositeBlock n k →
        (k + 1) ^ ((2 * A - A.totient) * k) ≤
          (k + 1) ^ (A * A) * (6 * n) ^ (A * k))

theorem erdosSelfridgeSubRecordPrimeGapQuestion_holds :
    ErdosSelfridgeSubRecordPrimeGapQuestion :=
  ⟨factorial_mul_largePrimeSupport_prod_dvd_blockProduct,
   fun _ _ hn hk hw => weakGrimm_factorial_mul_pow_le hn hk hw,
   weakGrimm_forces_sub_baker_harman_pintz_composite_runs⟩

/-- **Settled Structural & Algorithmic Barriers**: Infinitely many distinct composite runs contain
nonempty `(k - 1)`-smooth subsets with zero Hall surplus (`|N(T)| = |T|`), and both left-to-right
largest-prime-first and smallest-prime-first sequential greedy selectors deadlock on genuine
composite runs (`[24, 27]` and `[90, 96]`) where Grimm's Conjecture holds. -/
@[open_question, search_keys "Grimm conjecture Hall margin zero" "Grimm conjecture greedy algorithm barrier" "consecutive composite Hall surplus"]
def HallMarginZeroAndGreedyDeadlockBarrierQuestion : Prop :=
  (∃ startSeq : ℕ → ℕ,
    (∀ t₁ t₂ : ℕ, 1 ≤ t₁ → t₁ < t₂ → startSeq t₁ < startSeq t₂) ∧
    ∀ t : ℕ, 1 ≤ t →
      IsCompositeBlock (startSeq t) 3 ∧
      HasDistinctPrimeDivisors (startSeq t) 3 ∧
      ∃ T : Finset ℕ,
        T.Nonempty ∧
        T ⊆ smoothKernel (startSeq t) 3 ∧
        (T.biUnion Nat.primeFactors).card = T.card) ∧
  ((IsCompositeBlock 24 4 ∧ HasDistinctPrimeDivisors 24 4 ∧ greedyLargestRun 24 4 = none) ∧
   (IsCompositeBlock 90 7 ∧ HasDistinctPrimeDivisors 90 7 ∧ greedySmallestRun 90 7 = none))

theorem hallMarginZeroAndGreedyDeadlockBarrierQuestion_holds :
    HallMarginZeroAndGreedyDeadlockBarrierQuestion := by
  obtain ⟨h24, h90⟩ := greedy_largest_and_smallest_prime_deadlocks_on_composite_runs
  exact ⟨infinitely_many_hall_margin_zero_composite_runs,
    ⟨⟨h24.1, h24.2.1, h24.2.2.1⟩, ⟨h90.1, h90.2.1, h90.2.2.1⟩⟩⟩

/-- **Settled Laishram–Murty Dyadic Grimm-Function Barrier**: For every `m ≥ 3`, the dyadic block
`[2 ^ m + 1, 2 ^ (m + 1)]` fails `HasDistinctPrimeDivisors` (`g(2 ^ m) < 2 ^ m`, Laishram and
Murty 2012, Theorem 1.1), whereas at `m = 2` (`[5, 6, 7, 8]`) `HasDistinctPrimeDivisors` holds. -/
@[open_question, search_keys "Laishram Murty 2012 Grimm conjecture" "Grimm function power of two" "distinct prime divisors dyadic interval"]
def LaishramMurtyDyadicGrimmBarrierQuestion : Prop :=
  (∀ m : ℕ, 3 ≤ m → ¬ HasDistinctPrimeDivisors (2 ^ m + 1) (2 ^ m)) ∧
  HasDistinctPrimeDivisors (2 ^ 2 + 1) (2 ^ 2)

theorem laishramMurtyDyadicGrimmBarrierQuestion_holds :
    LaishramMurtyDyadicGrimmBarrierQuestion :=
  ⟨fun _ hm => not_hasDistinctPrimeDivisors_dyadic_block hm,
   hasDistinctPrimeDivisors_dyadic_two⟩

end TruthMines.GrimmConjecture
