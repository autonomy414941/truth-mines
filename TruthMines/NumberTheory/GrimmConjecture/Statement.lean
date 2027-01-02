module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.Nat.PrimeFin
public import Mathlib.Data.Nat.Totient
public import Mathlib.NumberTheory.PrimeCounting

/-!
# Definitions and Claims for Grimm's Conjecture (1969)

Defines composite blocks, distinct prime divisor assignments, the `(k - 1)`-smooth kernel,
Weak Grimm's Conjecture, block products, large prime supports, and the three proved claims:
1. `Claim.grimmSmoothKernelHallEquivalenceQuestion_holds`
2. `Claim.sharpTripleSmoothGrimmThresholdQuestion_holds`
3. `Claim.erdosSelfridgeSubRecordPrimeGapQuestion_holds`
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.NumberTheory.GrimmConjecture

/-- An integer `m : ℕ` is composite if `2 ≤ m` and `m` is not prime. -/
def IsComposite (m : ℕ) : Prop :=
  2 ≤ m ∧ ¬ m.Prime

instance instDecidablePredIsComposite : DecidablePred IsComposite :=
  fun _ => inferInstanceAs (Decidable (_ ∧ _))

/-- `[n, n + k - 1]` is a block of `k` consecutive composite integers. -/
def IsCompositeBlock (n k : ℕ) : Prop :=
  ∀ x ∈ Finset.Ico n (n + k), IsComposite x

instance instDecidableIsCompositeBlock (n k : ℕ) : Decidable (IsCompositeBlock n k) :=
  inferInstanceAs (Decidable (∀ x ∈ Finset.Ico n (n + k), IsComposite x))

/-- `[n, n + k - 1]` admits pairwise distinct prime divisors, one dividing each member. -/
def HasDistinctPrimeDivisors (n k : ℕ) : Prop :=
  ∃ f : { x // x ∈ Finset.Ico n (n + k) } → ℕ,
    (∀ x, (f x).Prime ∧ f x ∣ x.1) ∧ Function.Injective f

/-- Weak Grimm prime-divisor count on `[n, n + k - 1]`: the union of prime divisors of members of
`[n, n + k - 1]` has cardinality at least `k`. -/
def HasWeakGrimmCount (n k : ℕ) : Prop :=
  k ≤ ((Finset.Ico n (n + k)).biUnion Nat.primeFactors).card

/-- **Weak Grimm's Conjecture (Grimm 1969; Erdős–Selfridge 1971)**: the product of `k` consecutive
composite integers has at least `k` distinct prime divisors. -/
def WeakGrimmPrimeDivisorConjecture : Prop :=
  ∀ n k : ℕ, IsCompositeBlock n k → HasWeakGrimmCount n k

/-- The critical `(k - 1)`-smooth kernel of `[n, n + k - 1]`: those members `x ∈ [n, n + k - 1]`
whose prime divisors are all strictly less than `k`. -/
def smoothKernel (n k : ℕ) : Finset ℕ :=
  (Finset.Ico n (n + k)).filter (fun x => ∀ p ∈ x.primeFactors, p < k)

/-- The product `∏_{x ∈ [n, n + k - 1]} x` of the `k` consecutive integers starting at `n`. -/
def blockProduct (n k : ℕ) : ℕ :=
  (Finset.Ico n (n + k)).prod id

/-- Prime divisors strictly greater than `k` dividing at least one member of `[n, n + k - 1]`. -/
def largePrimeSupport (n k : ℕ) : Finset ℕ :=
  ((Finset.Ico n (n + k)).biUnion Nat.primeFactors).filter (fun p => k < p)

/-! ## Settled questions -/

/-- **Settled Reduction**: Non-weakening smooth-kernel Hall equivalence for `[n, n + k - 1]`
(`n ≥ 2`) together with unconditional resolution of Grimm's Conjecture for all composite blocks of
length `k ≤ 5`. -/
def GrimmSmoothKernelHallEquivalenceQuestion : Prop :=
  (∀ n k : ℕ, 2 ≤ n →
    (HasDistinctPrimeDivisors n k ↔
      ∀ T ⊆ smoothKernel n k, T.card ≤ (T.biUnion Nat.primeFactors).card)) ∧
  (∀ n k : ℕ, k ≤ 5 → IsCompositeBlock n k → HasDistinctPrimeDivisors n k)

/-- **Settled Sharp Threshold & Partial Resolution**: Every interval `[n, n + k - 1]` (`n ≥ 2`) of
length `k ≥ 6` with at most three `(k - 1)`-smooth members satisfies `HasDistinctPrimeDivisors n k`
(improving Yi Yu's Dec 2026 `k ≥ 64` threshold to the exact sharp threshold `k ≥ 6`, witnessed by
failure on `[8, 12]` at `k = 5`), and every composite block of *any* length `k` with at most three
`(k - 1)`-smooth members satisfies Grimm's Conjecture unconditionally. -/
def SharpTripleSmoothGrimmThresholdQuestion : Prop :=
  (∀ n k : ℕ, 2 ≤ n → 6 ≤ k → (smoothKernel n k).card ≤ 3 → HasDistinctPrimeDivisors n k) ∧
  ((smoothKernel 8 5).card = 3 ∧ ¬ HasDistinctPrimeDivisors 8 5) ∧
  (∀ n k : ℕ, IsCompositeBlock n k → (smoothKernel n k).card ≤ 3 → HasDistinctPrimeDivisors n k)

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

/-! ## Claims -/

def Claim.grimmSmoothKernelHallEquivalenceQuestion_holds : Prop :=
  GrimmSmoothKernelHallEquivalenceQuestion

def Claim.sharpTripleSmoothGrimmThresholdQuestion_holds : Prop :=
  SharpTripleSmoothGrimmThresholdQuestion

def Claim.erdosSelfridgeSubRecordPrimeGapQuestion_holds : Prop :=
  ErdosSelfridgeSubRecordPrimeGapQuestion

end TruthMines.NumberTheory.GrimmConjecture
