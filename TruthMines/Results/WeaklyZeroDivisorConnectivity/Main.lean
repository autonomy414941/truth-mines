module

public import Mathlib.Algebra.GroupWithZero.Basic
public import Mathlib.RingTheory.Artinian.Ring
public import TruthMines.Results.WeaklyZeroDivisorConnectivity.PrimeIdealClassification

/-!
# Universal Vertex Connectivity of Weakly Zero-Divisor Graphs

This module combines the complete-multipartite structure theorem (`WeaklyZeroDivisorGraph.lean`),
the cardinal connectivity theorem for complete multipartite graphs
(`CompleteMultipartiteConnectivity.lean`), and the prime-ideal field-localization classification of
minimal cut-sets (`PrimeIdealClassification.lean`) to settle **both** open problems posed at the
end of Mohd Shariq and Jitender Kumar, *On the vertex connectivity of the weakly zero-divisor graph
of commutative rings* (`arXiv:2609.02103`):

1. **Universal theorem** (`weaklyZeroDivisorGraph_vertexConnectivity_eq_minDegree_proof`): for **every**
   commutative ring `R` with identity (universe-polymorphic `R : Type*`) having at least one
   nonzero zero-divisor, `vertexConnectivity (weaklyZeroDivisorGraph R) = minDegree (weaklyZeroDivisorGraph R)`.
2. **Reduced rings with infinitely many minimal primes**
   (`reduced_infiniteMinimalPrimes_connectivity_eq_minDegree_proof`): resolves Problem 5.1 of
   `arXiv:2609.02103` affirmatively (and shows `Nonempty (NonzeroZeroDivisor R)` holds
   automatically whenever `(minimalPrimes R).Infinite`).
3. **Non-Artinian commutative rings** (`nonArtinian_connectivity_eq_minDegree_proof`): resolves
   Problem 5.2 of `arXiv:2609.02103` completely for all non-Artinian commutative rings with
   `Z(R)* ≠ ∅`.
4. **Bundled structure and cut-set classification**
   (`weaklyZeroDivisorGraph_completeMultipartite_and_cutSets_proof`): packages complete-multipartite
   structure, non-edgelessness, `κ = δ`, and the exact prime-ideal minimal cut-set classification.
-/

set_option autoImplicit false

@[expose] public section


namespace TruthMines.Results.WeaklyZeroDivisorConnectivity

/-- For every commutative ring `R` with at least one nonzero zero-divisor,
`weaklyZeroDivisorGraph R` is connected. -/
theorem weaklyZeroDivisorGraph_connected_proof (R : Type*) [CommRing R]
    [Nonempty (NonzeroZeroDivisor R)] :
    (weaklyZeroDivisorGraph R).Connected :=
  connected_of_completeMultipartite (nonAdjRel_equivalence R)
    (fun _ => exists_adj_of_nontrivial R)

/-- **Universal vertex connectivity theorem**: for every commutative ring `R` with identity having
at least one nonzero zero-divisor, the cardinal vertex connectivity of `weaklyZeroDivisorGraph R`
equals its cardinal minimum degree. -/
theorem weaklyZeroDivisorGraph_vertexConnectivity_eq_minDegree_proof (R : Type*) [CommRing R]
    [Nonempty (NonzeroZeroDivisor R)] :
    vertexConnectivity (weaklyZeroDivisorGraph R) = minDegree (weaklyZeroDivisorGraph R) :=
  vertexConnectivity_eq_minDegree_of_completeMultipartite (nonAdjRel_equivalence R)

/-- **Resolution of Problem 5.1 (`arXiv:2609.02103`)**: every reduced commutative ring `R` with
infinitely many minimal primes automatically has a nonzero zero-divisor and satisfies
`vertexConnectivity (weaklyZeroDivisorGraph R) = minDegree (weaklyZeroDivisorGraph R)`. -/
theorem reduced_infiniteMinimalPrimes_connectivity_eq_minDegree_proof (R : Type*) [CommRing R]
    [IsReduced R] (hInf : (minimalPrimes R).Infinite) :
    Nonempty (NonzeroZeroDivisor R) ∧
      vertexConnectivity (weaklyZeroDivisorGraph R) = minDegree (weaklyZeroDivisorGraph R) := by
  have : Nonempty (NonzeroZeroDivisor R) :=
    nonempty_nonzeroZeroDivisor_of_infinite_minimalPrimes hInf
  exact ⟨inferInstance, weaklyZeroDivisorGraph_vertexConnectivity_eq_minDegree_proof R⟩

/-- **Resolution of Problem 5.2 (`arXiv:2609.02103`)**: every non-Artinian commutative ring `R`
with at least one nonzero zero-divisor satisfies
`vertexConnectivity (weaklyZeroDivisorGraph R) = minDegree (weaklyZeroDivisorGraph R)`. -/
theorem nonArtinian_connectivity_eq_minDegree_proof (R : Type*) [CommRing R]
    (_ : ¬ IsArtinianRing R) [Nonempty (NonzeroZeroDivisor R)] :
    vertexConnectivity (weaklyZeroDivisorGraph R) = minDegree (weaklyZeroDivisorGraph R) :=
  weaklyZeroDivisorGraph_vertexConnectivity_eq_minDegree_proof R

/-- Complete structural summary for `weaklyZeroDivisorGraph R` on any commutative ring `R` with at
least one nonzero zero-divisor: non-adjacency is an equivalence relation (complete multipartite),
every nontrivial instance has an edge, `vertexConnectivity = minDegree`, and minimal cut-sets are
precisely the complements of nontrivial `primeZeroDivisorClass P` for minimal primes `P` whose
localization is a field. -/
theorem weaklyZeroDivisorGraph_completeMultipartite_and_cutSets_proof (R : Type*) [CommRing R]
    [Nonempty (NonzeroZeroDivisor R)] :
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
          cutSet = (primeZeroDivisorClass primeIdeal)ᶜ :=
  ⟨nonAdjRel_equivalence R,
    fun _ => exists_adj_of_nontrivial R,
    weaklyZeroDivisorGraph_vertexConnectivity_eq_minDegree_proof R,
    isMinimalCutSet_weaklyZeroDivisorGraph_iff⟩

end TruthMines.Results.WeaklyZeroDivisorConnectivity
