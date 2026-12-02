import TruthMines.Frontier
import TruthMines.WeaklyZeroDivisorConnectivity.Main

/-!
# Named Questions and Frontier for Weakly Zero-Divisor Graph Connectivity

This module registers the complete resolution of both open problems posed at the end of Mohd Shariq
and Jitender Kumar, *On the vertex connectivity of the weakly zero-divisor graph of commutative
rings* (`arXiv:2609.02103`), together with the universal complete-multipartite and prime-ideal
minimal cut-set classification of `WΓ(R)`.

Note: `Main.lean` proves all theorems universe-polymorphically (`R : Type*`); the frontier
propositions below instantiate `R : Type` (`Type 0`).

## Settled
* `ReducedInfiniteMinimalPrimesWeaklyZeroDivisorConnectivity` (**proved**): settles Problem 5.1 of
  `arXiv:2609.02103` — every reduced commutative ring `R : Type` with infinitely many minimal
  primes has a nonzero zero-divisor and satisfies
  `vertexConnectivity (weaklyZeroDivisorGraph R) = minDegree (weaklyZeroDivisorGraph R)`.
* `ArbitraryCommRingWeaklyZeroDivisorConnectivityClassification` (**proved**): settles Problem 5.2
  of `arXiv:2609.02103` (for all non-Artinian commutative rings with `Z(R)* ≠ ∅`) and in fact all
  commutative rings `R : Type` with `Z(R)* ≠ ∅` simultaneously — `weaklyZeroDivisorGraph R` is
  complete multipartite, has an edge whenever nontrivial, satisfies
  `vertexConnectivity = minDegree`, and its minimal cut-sets are precisely `(primeZeroDivisorClass P)ᶜ`
  for minimal primes `P` whose localization is a field with nontrivial `primeZeroDivisorClass P`.
-/

set_option autoImplicit false

namespace TruthMines.WeaklyZeroDivisorConnectivity

open _root_.WeaklyZeroDivisorConnectivity

/-! ## Settled questions -/

/-- Affirmative resolution of Problem 5.1 of Shariq and Kumar (`arXiv:2609.02103`): every reduced
commutative ring `R : Type` with infinitely many minimal primes has at least one nonzero
zero-divisor and satisfies
`vertexConnectivity (weaklyZeroDivisorGraph R) = minDegree (weaklyZeroDivisorGraph R)`. -/
@[open_question, search_keys "2609.02103" "Shariq" "Kumar" "weakly zero-divisor graph" "vertex connectivity"]
def ReducedInfiniteMinimalPrimesWeaklyZeroDivisorConnectivity : Prop :=
  ∀ (R : Type) [CommRing R] [IsReduced R],
    (minimalPrimes R).Infinite →
    Nonempty (NonzeroZeroDivisor R) ∧
      vertexConnectivity (weaklyZeroDivisorGraph R) = minDegree (weaklyZeroDivisorGraph R)

/-- Proof of `ReducedInfiniteMinimalPrimesWeaklyZeroDivisorConnectivity`. -/
theorem reducedInfiniteMinimalPrimesWeaklyZeroDivisorConnectivity_proved :
    ReducedInfiniteMinimalPrimesWeaklyZeroDivisorConnectivity :=
  fun R _ _ hInf => reduced_infiniteMinimalPrimes_connectivity_eq_minDegree R hInf

/-- Complete resolution of Problem 5.2 of Shariq and Kumar (`arXiv:2609.02103`) and universal
classification for every commutative ring `R : Type` with identity having at least one nonzero
zero-divisor (covering all non-Artinian and all Artinian rings alike):
`weaklyZeroDivisorGraph R` is complete multipartite, has an edge whenever nontrivial, satisfies
`vertexConnectivity = minDegree`, and its minimal cut-sets are precisely the complements
`(primeZeroDivisorClass P)ᶜ` for minimal primes `P` whose localization is a field and whose
zero-divisor class is nontrivial. -/
@[open_question, search_keys "2609.02103" "Shariq" "Kumar" "weakly zero-divisor graph" "vertex connectivity"]
def ArbitraryCommRingWeaklyZeroDivisorConnectivityClassification : Prop :=
  ∀ (R : Type) [CommRing R] [Nonempty (NonzeroZeroDivisor R)],
    Equivalence (nonAdjRel R) ∧
    (Nontrivial (NonzeroZeroDivisor R) →
      ∃ left right : NonzeroZeroDivisor R, (weaklyZeroDivisorGraph R).Adj left right) ∧
    vertexConnectivity (weaklyZeroDivisorGraph R) = minDegree (weaklyZeroDivisorGraph R) ∧
    ∀ cutSet : Set (NonzeroZeroDivisor R),
      IsMinimalCutSet (weaklyZeroDivisorGraph R) cutSet ↔
        ∃ (primeIdeal : Ideal R) (hPrime : primeIdeal.IsPrime),
          letI : primeIdeal.IsPrime := hPrime
          primeIdeal ∈ minimalPrimes R ∧
          IsField (Localization.AtPrime primeIdeal) ∧
          (primeZeroDivisorClass primeIdeal).Nontrivial ∧
          cutSet = (primeZeroDivisorClass primeIdeal)ᶜ

/-- Proof of `ArbitraryCommRingWeaklyZeroDivisorConnectivityClassification`. -/
theorem arbitraryCommRingWeaklyZeroDivisorConnectivityClassification_proved :
    ArbitraryCommRingWeaklyZeroDivisorConnectivityClassification :=
  fun R _ _ => weaklyZeroDivisorGraph_completeMultipartite_and_cutSets R

end TruthMines.WeaklyZeroDivisorConnectivity
