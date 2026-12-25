module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.IsPrimePow
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.ZMod.Basic

set_option autoImplicit false

/-!
# Statements for Davenport's Constant on Homocyclic Groups and the van Emde Boas–Kruyswijk Conjecture

Declares homocyclic groups `HomocyclicGroup n r`, indexed zero-sumfree sequences, the van Emde
Boas–Kruyswijk conjecture and per-`(n, r)` predicate, the sharpened composite and odd-double rank
thresholds, and the formally settled claims (`Claim.*`).
-/

@[expose] public section

namespace TruthMines.Results.DavenportConstantHomocyclicBounds

open scoped BigOperators

/-- The rank-`r` homocyclic group `(ℤ/nℤ)^r` of exponent `n`. -/
abbrev HomocyclicGroup (n r : ℕ) : Type := Fin r → ZMod n

/-- An indexed sequence of length `len` over an additive group `G`. -/
abbrev IndexedSeq (G : Type*) (len : ℕ) : Type _ := Fin len → G

/-- The subset sum of an indexed sequence `S` over an index subset `I`. -/
def subseqSum {G : Type*} [AddCommMonoid G] {len : ℕ}
    (S : IndexedSeq G len) (I : Finset (Fin len)) : G :=
  ∑ i ∈ I, S i

/-- An indexed sequence `S` over `G` is **zero-sumfree** if every nonempty index subset has
nonzero sum in `G`. -/
def IsZeroSumFree {G : Type*} [AddCommMonoid G] {len : ℕ}
    (S : IndexedSeq G len) : Prop :=
  ∀ I : Finset (Fin len), I.Nonempty → subseqSum S I ≠ 0

/-- `AdmitsZeroSumFreeOfLength G len` holds when `G` admits a zero-sumfree sequence of length `len`. -/
def AdmitsZeroSumFreeOfLength (G : Type*) [AddCommMonoid G] (len : ℕ) : Prop :=
  ∃ S : IndexedSeq G len, IsZeroSumFree S

/-- `EverySeqHasNonemptyZeroSum G len` holds when every sequence of length `len` over `G` admits a
nonempty zero-sum subsequence (`len ≥ D(G)`). -/
def EverySeqHasNonemptyZeroSum (G : Type*) [AddCommMonoid G] (len : ℕ) : Prop :=
  ∀ S : IndexedSeq G len, ¬ IsZeroSumFree S

/-- The classical basis lower bound `r * (n - 1) + 1` for `D(C_n^r)`. -/
def homocyclicClassicalBound (n r : ℕ) : ℕ :=
  r * (n - 1) + 1

/-- The 1969 van Emde Boas–Kruyswijk homocyclic conjecture at `(n, r)`:
`D(C_n^r) = r * (n - 1) + 1`. -/
def VanEmdeBoasKruyswijkAt (n r : ℕ) : Prop :=
  AdmitsZeroSumFreeOfLength (HomocyclicGroup n r) (r * (n - 1)) ∧
    EverySeqHasNonemptyZeroSum (HomocyclicGroup n r) (homocyclicClassicalBound n r)

/-- The global 1969 van Emde Boas–Kruyswijk conjecture across all positive exponents and ranks. -/
def VanEmdeBoasKruyswijkConjecture : Prop :=
  ∀ n r : ℕ, 1 ≤ n → 1 ≤ r → VanEmdeBoasKruyswijkAt n r

/-- Sharpened composite rank threshold `R_n^* = 9 * (2 * (P * Q) + 1 - P - Q) - 1`,
strictly improving the `9 * (2 * (P * Q) + 1 - P - Q)` threshold of Gao–Geroldinger–Wang–Zeng
(`arXiv:2611.24775v5`, Theorem 1.1) by one rank across every nontrivial coprime factorization
`n = P * Q`. -/
def sharpenedRankThreshold (P Q : ℕ) : ℕ :=
  9 * (2 * (P * Q) + 1 - P - Q) - 1

/-- The five-halves linear rank threshold `R_{2k} = 5 * k` for even exponents `n = 2 * k` with
odd `k ≥ 3` (`n ≡ 2 (mod 4)`). -/
def oddDoubleRankThreshold (k : ℕ) : ℕ :=
  5 * k

/-- Refutation of the 1969 van Emde Boas–Kruyswijk Homocyclic Davenport Conjecture. -/
def Claim.vanEmdeBoasKruyswijkHomocyclicConjecture_disproved : Prop :=
  ¬ VanEmdeBoasKruyswijkConjecture

/-- **Complete Prime-Power Exponent Dichotomy for the van Emde Boas–Kruyswijk Equality**:
For every integer `n ≥ 2`, the equality `D(C_n^r) = r * (n - 1) + 1` holds across all positive
ranks `r ≥ 1` if and only if `n` is a prime power (`IsPrimePow n`). -/
def Claim.vanEmdeBoasKruyswijkPrimePowerDichotomy : Prop :=
  ∀ n : ℕ, 2 ≤ n → ((∀ r : ℕ, 1 ≤ r → VanEmdeBoasKruyswijkAt n r) ↔ IsPrimePow n)

/-- **Sharpened Composite Homocyclic Davenport Lower Bound (`R_n^* = 9(2n + 1 - P - Q) - 1`)**:
For all coprime integers `P, Q > 1` (`n = P * Q`) and every rank `r ≥ 1`, `C_{P*Q}^r` admits a
zero-sumfree sequence of length `r * (P * Q - 1) + (r - 1) / (9 * (2 * (P * Q) + 1 - P - Q) - 2)`,
strictly improving the composite rank threshold `9 * (2 * n + 1 - P - Q)` of
Gao–Geroldinger–Wang–Zeng (`arXiv:2611.24775v5`, Theorem 1.1) by one rank across every
non-prime-power exponent. -/
def Claim.sharpenedCompositeHomocyclicDavenportBound : Prop :=
  (∀ P Q : ℕ, 1 < P → 1 < Q → Nat.Coprime P Q →
    sharpenedRankThreshold P Q < 9 * (2 * (P * Q) + 1 - P - Q)) ∧
  (∀ P Q r : ℕ, 1 < P → 1 < Q → Nat.Coprime P Q → 1 ≤ r →
    AdmitsZeroSumFreeOfLength (HomocyclicGroup (P * Q) r)
      (r * (P * Q - 1) + (r - 1) / (sharpenedRankThreshold P Q - 1)))

/-- **Five-Halves Linear Rank Davenport Bound for Odd-Double Exponents (`n = 2k`, odd `k ≥ 3`)**:
For every odd integer `k ≥ 3` (`n = 2 * k ≡ 2 (mod 4)`) and every rank `r ≥ 1`, `C_{2k}^r` admits
a zero-sumfree sequence of length `r * (2 * k - 1) + (r - 1) / (5 * k - 1)`; in particular,
`D(C_{2k}^r) > r * (2 * k - 1) + 1` for every rank `r ≥ 5 * k`. -/
def Claim.oddDoubleStarLeafLinearDavenportBound : Prop :=
  ∀ k r : ℕ, 3 ≤ k → Odd k → 1 ≤ r →
    AdmitsZeroSumFreeOfLength (HomocyclicGroup (2 * k) r)
      (r * (2 * k - 1) + (r - 1) / (oddDoubleRankThreshold k - 1))

end TruthMines.Results.DavenportConstantHomocyclicBounds
