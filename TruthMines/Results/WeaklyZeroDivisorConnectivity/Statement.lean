module

public import Mathlib.Algebra.Field.IsField
public import Mathlib.Algebra.GroupWithZero.Basic
public import Mathlib.Algebra.Ring.Defs
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.RingTheory.Artinian.Ring
public import Mathlib.RingTheory.Ideal.MinimalPrime.Basic
public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import Mathlib.SetTheory.Cardinal.Basic
public import Mathlib.SetTheory.Cardinal.Order

/-!
# Definitions and Claims for Vertex Connectivity of Weakly Zero-Divisor Graphs

Defines `IsNonzeroZeroDivisor`, `NonzeroZeroDivisor`, `weaklyZeroDivisorGraph`, `nonAdjRel`,
`vertexDegree`, `minDegree`, `IsCutSet`, `IsMinimalCutSet`, `vertexConnectivity`,
`primeZeroDivisorClass`, and the headline claims settling Problems 5.1 and 5.2 of
Shariq and Kumar (`arXiv:2609.02103`).
-/

set_option autoImplicit false

open Cardinal

@[expose] public section

namespace TruthMines.Results.WeaklyZeroDivisorConnectivity


/-- An element of a commutative ring `R` is a nonzero zero-divisor if it is nonzero and has a
nonzero annihilator in `R`. -/
def IsNonzeroZeroDivisor {R : Type*} [CommRing R] (elem : R) : Prop :=
  elem ≠ 0 ∧ ∃ ann : R, ann ≠ 0 ∧ elem * ann = 0

/-- The vertex type `Z(R)*` of nonzero zero-divisors of a commutative ring `R`. -/
abbrev NonzeroZeroDivisor (R : Type*) [CommRing R] :=
  { elem : R // IsNonzeroZeroDivisor elem }

/-- The weakly zero-divisor graph `WΓ(R)` on the nonzero zero-divisors of a commutative ring `R`.
Distinct vertices `left` and `right` are adjacent iff there exist nonzero elements
`leftAnn ∈ ann(left)` and `rightAnn ∈ ann(right)` with `leftAnn * rightAnn = 0`. -/
def weaklyZeroDivisorGraph (R : Type*) [CommRing R] : SimpleGraph (NonzeroZeroDivisor R) where
  Adj left right :=
    left ≠ right ∧
    ∃ leftAnn rightAnn : R,
      leftAnn ≠ 0 ∧ leftAnn * left.val = 0 ∧
      rightAnn ≠ 0 ∧ rightAnn * right.val = 0 ∧
      leftAnn * rightAnn = 0
  symm := ⟨by
    rintro left right ⟨hNe, leftAnn, rightAnn, hLeftNe, hLeftMul, hRightNe, hRightMul, hProd⟩
    exact ⟨hNe.symm, rightAnn, leftAnn, hRightNe, hRightMul, hLeftNe, hLeftMul,
      by rw [mul_comm]; exact hProd⟩⟩
  loopless := ⟨fun _ hAdj => hAdj.1 rfl⟩

/-- Non-adjacency relation on the weakly zero-divisor graph `WΓ(R)`. -/
def nonAdjRel (R : Type*) [CommRing R] (left right : NonzeroZeroDivisor R) : Prop :=
  ¬ (weaklyZeroDivisorGraph R).Adj left right

/-- The cardinal degree `#(G.neighborSet vertex)` of a vertex in a simple graph `G`. -/
noncomputable def vertexDegree.{u} {V : Type u} (G : SimpleGraph V) (vertex : V) : Cardinal.{u} :=
  #(G.neighborSet vertex)

/-- The cardinal minimum degree `⨅ vertex, vertexDegree G vertex` of a simple graph `G`. -/
noncomputable def minDegree.{u} {V : Type u} (G : SimpleGraph V) : Cardinal.{u} :=
  ⨅ vertex : V, vertexDegree G vertex

/-- A vertex subset `cutSet` is a cut-set of `G` if deleting `cutSet` leaves two distinct vertices
in different connected components of the induced subgraph `G.induce cutSetᶜ`. -/
def IsCutSet.{u} {V : Type u} (G : SimpleGraph V) (cutSet : Set V) : Prop :=
  ∃ leftVertex rightVertex : V,
    ∃ (hLeft : leftVertex ∉ cutSet) (hRight : rightVertex ∉ cutSet),
      leftVertex ≠ rightVertex ∧
      ¬ (G.induce cutSetᶜ).Reachable ⟨leftVertex, hLeft⟩ ⟨rightVertex, hRight⟩

/-- A cut-set `cutSet` of `G` is minimal if no proper subset of `cutSet` is a cut-set of `G`. -/
def IsMinimalCutSet.{u} {V : Type u} (G : SimpleGraph V) (cutSet : Set V) : Prop :=
  IsCutSet G cutSet ∧ ∀ subSet : Set V, subSet ⊂ cutSet → ¬ IsCutSet G subSet

/-- The cardinal vertex connectivity `κ(G)` of a simple graph `G`: the minimum cardinality of a
cut-set when one exists, and `minDegree G` when `G` is complete (no cut-set exists). -/
noncomputable def vertexConnectivity.{u} {V : Type u} (G : SimpleGraph V) : Cardinal.{u} :=
  open Classical in
  if _ : ∃ cutSet : Set V, IsCutSet G cutSet then
    ⨅ cutSet : { cutSet : Set V // IsCutSet G cutSet }, #(cutSet.val)
  else
    minDegree G

/-- For an ideal `primeIdeal` of `R`, the set of nonzero zero-divisors whose annihilator meets
`primeIdeal` trivially: `{ w ∈ Z(R)* | ann(w) ∩ primeIdeal = {0} }`. -/
def primeZeroDivisorClass {R : Type*} [CommRing R] (primeIdeal : Ideal R) :
    Set (NonzeroZeroDivisor R) :=
  { vertex : NonzeroZeroDivisor R |
      ∀ ann : R, ann * vertex.val = 0 → ann ∈ primeIdeal → ann = 0 }

/-- Affirmative resolution of Problem 5.1 of Shariq and Kumar (`arXiv:2609.02103`) at `Type 0`. -/
def ReducedInfiniteMinimalPrimesWeaklyZeroDivisorConnectivity : Prop :=
  ∀ (R : Type) [CommRing R] [IsReduced R],
    (minimalPrimes R).Infinite →
    Nonempty (NonzeroZeroDivisor R) ∧
      vertexConnectivity (weaklyZeroDivisorGraph R) = minDegree (weaklyZeroDivisorGraph R)

/-- Complete resolution of Problem 5.2 of Shariq and Kumar (`arXiv:2609.02103`) and universal
classification for every commutative ring `R : Type` with `Z(R)* ≠ ∅`. -/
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

/-- For every commutative ring `R` with at least one nonzero zero-divisor,
`weaklyZeroDivisorGraph R` is connected. -/
def Claim.weaklyZeroDivisorGraph_connected.{u} : Prop :=
  ∀ (R : Type u) [CommRing R] [Nonempty (NonzeroZeroDivisor R)],
    (weaklyZeroDivisorGraph R).Connected

/-- Universal vertex connectivity theorem: for every commutative ring `R` with identity having
at least one nonzero zero-divisor, `vertexConnectivity (weaklyZeroDivisorGraph R) = minDegree (weaklyZeroDivisorGraph R)`. -/
def Claim.weaklyZeroDivisorGraph_vertexConnectivity_eq_minDegree.{u} : Prop :=
  ∀ (R : Type u) [CommRing R] [Nonempty (NonzeroZeroDivisor R)],
    vertexConnectivity (weaklyZeroDivisorGraph R) = minDegree (weaklyZeroDivisorGraph R)

/-- Resolution of Problem 5.1 (`arXiv:2609.02103`): every reduced commutative ring `R` with
infinitely many minimal primes has a nonzero zero-divisor and satisfies `κ(WΓ(R)) = δ(WΓ(R))`. -/
def Claim.reduced_infiniteMinimalPrimes_connectivity_eq_minDegree.{u} : Prop :=
  ∀ (R : Type u) [CommRing R] [IsReduced R],
    (minimalPrimes R).Infinite →
    Nonempty (NonzeroZeroDivisor R) ∧
      vertexConnectivity (weaklyZeroDivisorGraph R) = minDegree (weaklyZeroDivisorGraph R)

/-- Resolution of Problem 5.2 (`arXiv:2609.02103`): every non-Artinian commutative ring `R`
with at least one nonzero zero-divisor satisfies `κ(WΓ(R)) = δ(WΓ(R))`. -/
def Claim.nonArtinian_connectivity_eq_minDegree.{u} : Prop :=
  ∀ (R : Type u) [CommRing R],
    ¬ IsArtinianRing R → [Nonempty (NonzeroZeroDivisor R)] →
    vertexConnectivity (weaklyZeroDivisorGraph R) = minDegree (weaklyZeroDivisorGraph R)

/-- Complete structural summary for `weaklyZeroDivisorGraph R` on any commutative ring `R` with
`Z(R)* ≠ ∅`. -/
def Claim.weaklyZeroDivisorGraph_completeMultipartite_and_cutSets.{u} : Prop :=
  ∀ (R : Type u) [CommRing R] [Nonempty (NonzeroZeroDivisor R)],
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

/-- Settled question wrapper for Problem 5.1 (`Type 0`). -/
def Claim.reducedInfiniteMinimalPrimesWeaklyZeroDivisorConnectivity : Prop :=
  ReducedInfiniteMinimalPrimesWeaklyZeroDivisorConnectivity

/-- Settled question wrapper for Problem 5.2 and universal classification (`Type 0`). -/
def Claim.arbitraryCommRingWeaklyZeroDivisorConnectivityClassification : Prop :=
  ArbitraryCommRingWeaklyZeroDivisorConnectivityClassification

end TruthMines.Results.WeaklyZeroDivisorConnectivity
