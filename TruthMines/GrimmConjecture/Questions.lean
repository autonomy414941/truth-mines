import TruthMines.GrimmConjecture.Defs
import TruthMines.GrimmConjecture.SmoothKernelSharpThreshold
import TruthMines.GrimmConjecture.ErdosSelfridgePrimeGapBounds

set_option autoImplicit false

namespace TruthMines.GrimmConjecture

/-!
# Frontier Registry for Grimm's Conjecture (1969)

The registry contains Grimm's Conjecture and Weak Grimm's Conjecture, both open.
Three further propositions have proofs below. They cover the smooth-kernel Hall
equivalence and lengths up to 5, the sharp triple-smooth threshold and its all-length
composite corollary, and conditional bounds on composite runs.
-/

/-! ## Open Conjectures -/

/-- **Open Question**: Grimm's Conjecture (1969) — every block `[n, n + k - 1]` of `k` consecutive
composite integers admits `k` pairwise distinct prime divisors `p_i ∣ (n + i)`. -/
def GrimmConsecutiveCompositeQuestion : Prop :=
  GrimmPrimeDivisorConjecture

/-- **Open Question**: Weak Grimm's Conjecture (Grimm 1969; Erdős–Selfridge 1971) — the product of
any `k` consecutive composite integers has at least `k` distinct prime factors. -/
def WeakGrimmPrimeCountQuestion : Prop :=
  WeakGrimmPrimeDivisorConjecture

/-! ## Reductions, Partial Results, and Conditional Bounds -/

/-- **Settled Reduction**: Non-weakening smooth-kernel Hall equivalence for `[n, n + k - 1]`
(`n ≥ 2`) together with unconditional resolution of Grimm's Conjecture for all composite blocks of
length `k ≤ 5`. -/
def GrimmSmoothKernelHallEquivalenceQuestion : Prop :=
  (∀ n k : ℕ, 2 ≤ n →
    (HasDistinctPrimeDivisors n k ↔
      ∀ T ⊆ smoothKernel n k, T.card ≤ (T.biUnion Nat.primeFactors).card)) ∧
  (∀ n k : ℕ, k ≤ 5 → IsCompositeBlock n k → HasDistinctPrimeDivisors n k)

theorem grimmSmoothKernelHallEquivalenceQuestion_holds :
    GrimmSmoothKernelHallEquivalenceQuestion :=
  ⟨fun _ _ hn => hasDistinctPrimeDivisors_iff_smoothKernel_hall hn,
   fun _ _ hk hcomp => grimm_of_length_le_5 hk hcomp⟩

/-- **Settled Sharp Threshold & Partial Resolution**: Every interval `[n, n + k - 1]` (`n ≥ 2`) of
length `k ≥ 6` with at most three `(k - 1)`-smooth members satisfies `HasDistinctPrimeDivisors n k`
(improving Yi Yu's Dec 2026 `k ≥ 64` threshold to the exact sharp threshold `k ≥ 6`, witnessed by
failure on `[8, 12]` at `k = 5`), and every composite block of *any* length `k` with at most three
`(k - 1)`-smooth members satisfies Grimm's Conjecture unconditionally. -/
def SharpTripleSmoothGrimmThresholdQuestion : Prop :=
  (∀ n k : ℕ, 2 ≤ n → 6 ≤ k → (smoothKernel n k).card ≤ 3 → HasDistinctPrimeDivisors n k) ∧
  ((smoothKernel 8 5).card = 3 ∧ ¬ HasDistinctPrimeDivisors 8 5) ∧
  (∀ n k : ℕ, IsCompositeBlock n k → (smoothKernel n k).card ≤ 3 → HasDistinctPrimeDivisors n k)

theorem sharpTripleSmoothGrimmThresholdQuestion_holds :
    SharpTripleSmoothGrimmThresholdQuestion :=
  ⟨fun _ _ hn hk hcard => hasDistinctPrimeDivisors_of_smoothKernel_card_le_3 hn hk hcard,
   smoothKernel_8_5_card_and_failure,
   fun _ _ hcomp hcard => grimm_of_smoothKernel_card_le_3 hcomp hcard⟩

/-- **Settled Prime-Gap Consequence**: Exact Erdős–Selfridge rising-factorial / large-prime
divisibility `k! * ∏_{p ∈ largePrimeSupport n k} p ∣ ∏_{x ∈ [n, n + k - 1]} x`, for positive `n, k` the Weak-Grimm inequality
`k! * (k + 1) ^ (k - π(k)) ≤ (n + k - 1) ^ k`, and an explicit primorial modulus `A ≥ 1` with
effective exponent `A / (2 * A - φ(A)) < 21 / 40 = 0.525` in the conditional bound for
composite blocks of length `k ≥ A` under Weak Grimm. -/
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

end TruthMines.GrimmConjecture
