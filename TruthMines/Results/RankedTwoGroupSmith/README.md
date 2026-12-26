# Ranked Smith profiles over elementary abelian two-groups

## Results

Let G = F₂^g, let N > 0, and work over the actual additive group
algebra R = (ℤ/2^N)[G]. Take an ordered spanning list v_j and
strictly increasing weights a_j. If ρ_j is the binary dimension of the
span of v_i for i < j, call an index a pivot when its vector is not
in the preceding span. Repetitions, zero vectors and arbitrary quotient
identifications are allowed.

The first theorem computes the complete finite-reduction profile of

    A = diag(2^e₁, ..., 2^eᵣ, 0_t) + Σ_j 2^a_j ([v_j] − 1) C_j.

The C_j are arbitrary square group-algebra matrices of size r+t;
there is no simultaneous diagonalization or commutativity assumption.
Require e_i ≤ a_j and, at pivot indices only, require the lower-right
t-by-t block of C_j to have nonzero determinant after augmentation and
reduction modulo two.

The cokernel has cardinality 2^E, where

    E = t N + 2^g Σ_i min(N, e_i)
        + t Σ_{j pivot} 2^(g−ρ_j−1) min(N, a_j+ρ_j).

For compatible two-adic presentations, these finite cardinalities at
every precision determine the entire two-primary elementary-divisor
profile and free rank. The formal claim is directly about actual finite
reductions; it neither presumes an abstract Smith decomposition nor
asserts an arithmetic realization.

The weighted Cayley multigraph corollary is on the actual vertex-indexed
matrix with diagonal degrees minus weighted adjacency entries. For
direction multiplicities 2^a_j (2u_j+1), its profile is the formula above
with r=0, t=1. A connected graph in this family therefore has the
two-primary cyclic factors with exponents a_j+ρ_j and multiplicities
2^(g−ρ_j−1), with trivial factors removed. The free summand of the
unreduced Laplacian cokernel accounts for the factor 2^N. Loops cancel.

For example, the weighted square with independent directions of
multiplicities 2 and 8 has two-primary exponents 1,1,4. In the ranked
family with an odd first multiplicity and nonzero corresponding
direction, its cyclic-factor count agrees with Gao et al.'s generic
count; the formula determines every exponent, not just their number.

Finally consider every binary linear character evaluated as a sign in
the coefficient ring, including the trivial character. At precision
N ≥ a_j+g+1 for every j,

    ∏_χ #coker(A_χ) = 2^(gt) #coker(A).

This is the exact integral comparison, not a claim that the character
change of basis is invertible at two. In particular it applies to ranked
noncommuting presentations, not just scalar graph Laplacians.

## Proof structure

* Factor both ways through the initial diagonal and use triangular
  unit operations to remove the off-diagonal blocks without dividing
  by its entries. The Schur correction preserves the residual
  augmentations at the pivots.
* Split an actual retained nonzero vector from the binary space using
  a linear functional taking it to one. In the algebra of that
  direction use the basis 1, x=[v]−1, with x²=−2x.
  After extracting the least power of two the action has blocks
  [[U,0],[V,U−2V]]. The first coefficient makes V a unit, and
  U=2U₁ with U₁ having zero residual augmentation. The exact Schur
  complement is 2U(I−V⁻¹U₁). The right factor is a unit. Restore the
  scalar and continue on the projected list with an additional
  external factor of two. No nonunit is cancelled in a residue ring.
* The rank of each preceding span falls by one upon projection, and
  membership of later directions is preserved modulo that projection.
  Induction gives the multiplicities and shifts. Finite additive
  kernel and cokernel cardinalities agree.
* The coefficient coordinates of the group algebra identify scalar
  multiplication by the weighted augmentation difference with the
  actual Cayley Laplacian action.
* The full binary dual space splits at the same direction. Characters
  nontrivial in that direction yield an invertible block times
  2^(a₀+1). Characters trivial in that direction descend to the
  projected presentation. Induction counts all character fibers.
  The difference between the character and integral exponents is gt.

## Prior literature and scope

Gao, Marx-Kuo, McDonald and Yuen,
[*Sandpile groups of Cayley graphs of F_2^r*](https://arxiv.org/abs/1912.06919),
Communications in Algebra 52 (2024), Section 1.1, Theorems 1.1–1.3 and
Proposition 1.11, treat actual Cayley multigraphs with generator
multiplicities. They give the generic cyclic-factor count,
nongeneric bounds, a bound on the largest factor, and the group-algebra
description. The mathematical delta here is the full elementary
divisor profile for the strictly valuation-ranked family, in every
rank and every quotient, and its extension to block matrices.

Luengo, [*The Dancing Sand Theorem*](https://hexagonmath.org/2610.00205v2)
and [the associated formalization](https://github.com/tretoef-estrella/dancing-sand-theorem),
gives the whole profile of the ordinary and folded hypercubes. This
package does not address that equal-weight problem. Betzer,
*Sandpile groups of Cayley graphs over F_2^r: Sylow-2 structure,
isospectral counterexamples, and Boolean incidence algebra*,
[DOI 10.5281/zenodo.22065778](https://doi.org/10.5281/zenodo.22065778),
is closely related, including weighted squares; the complete primary
text could not be retrieved in our search, so direct comparison with
its full statements remains an unchecked gap.

Shaibat, [*Selmer groups at one auxiliary prime and growth in cyclic
fields*](https://hexagonmath.org/pdf/2612.03059v1), Proposition 2 and
Section 4, concerns square Selmer presentations and exact group-ring
calculations for cyclic extensions at odd primes at least five. The
ranked binary calculation above is a noncyclic algebraic analogue.
If an arithmetic Selmer presentation has these hypotheses, the
character discrepancy supplies its exact integral comparison;
existence of such an arithmetic presentation is not asserted here.
This is not a proof of any part of BSD without that additional
arithmetic work.

The prior-art check on 2026-12-26 UTC included these primary sources,
existing repository modules, and active/recent result scopes. No
priority claim is made.
