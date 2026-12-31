# Re-expansion-free MC-MCSP subtable reduction

## Proposed headline and scope (early-feedback checkpoint)

For arity n, table length L = 2^n, and AND budget s, the inner language is
the actual XOR–AND `MCLe` predicate, whereas D(n,s) is the minimum actual
full-binary recognition circuit size. The target is a single coherent
reduction: testing the degree condition on the full table and solving the
exact small-arity quotient problem by a circuit whose input consists only
of the Hamming-ball restriction.

The finite theorem has n >= 3 and s <= n-2. Its upper bound is
D(n,s) <= D(2s+1,s) + (s+3)L - (2s+2n+4) + poly(M,2^s), where
M = sum_{j<=s+1} binom(n,j) and the polynomial is uniform. The lower
bounds are L-1 in this range and D(2s+1,s) when 2s+1 <= n. The public
claim also expresses the actual binary quotient language's membership
in the repository's uniform NP class, the resulting nonuniform
magnification implication at (1+epsilon)L n^c, and the unconditional
leading-constant-one ceiling for every small-recognition-circuit quotient
property containing the true AND-budget language.

The explicit extractor in the statement consists of full-binary circuits
for the validity bit and each padded quotient bit, all on the Hamming-ball
inputs, with the sum of their costs charged. Its correctness includes
existence of the actual RREF kernel matrix and pivot section for every
subtable, including ones with excessive period codimension. The polynomial
overhead includes one final conjunction gate (the other one is charged
in the displayed bound). This fully charges the recognition circuit
rather than assuming a black-box efficient extractor.

No unconditional separation of NP from P/poly is asserted. The
quadratic rank criterion and ANF degree bound are known parts of the
machinery. The separate s=1 Pfaffian circuit-count candidate is not
bundled as an independent headline in this early review. The stronger
strictness/nonlinearity claims for arbitrary quotient properties are also
not asserted: the ceiling does not require them.

## Prior-art comparison

- Find, *On the Complexity of Computing Two Nonlinearity Measures*
  ([arXiv:1403.0417](https://arxiv.org/abs/1403.0417), 2014), studies
  computing multiplicative complexity from a truth table, with conditional
  hardness under one-way functions.
- Çalık, Turan, and Peralta, *Boolean Functions with Multiplicative
  Complexity 3 and 4*, Cryptography and Communications 12 (2020),
  935–946, Section 3, Theorem 2
  ([author manuscript](https://tsapps.nist.gov/publication/get_pdf.cfm?pub_id=928931)),
  gives the dimension-based lower bound for multiplicative complexity
  modulo affine terms. Its canonical circuit form supplies the known
  small linear input space; including the affine output gives at most
  2s+1 genuine period-quotient coordinates.
- Mirwald and Schnorr, *The multiplicative complexity of quadratic boolean
  forms*, TCS 102 (1992), 307–328
  ([DOI](https://doi.org/10.1016/0304-3975(92)90235-8)), characterizes
  quadratic multiplicative complexity by half the alternating rank.
  This is not claimed as a new characterization. Donahue (2026),
  [Theorem 5.2](https://0thernes.github.io/p-vs-np-frontier-lab/Donahue_2026_p_vs_np_barrier_anatomy.pdf),
  also provides a machine-checked degree bound in a different library.
  No external formalization code is copied.
- Chen, Jin, and Williams, *Hardness Magnification for all Sparse NP
  Languages*, FOCS 2019
  ([ECCC TR19-118](https://eccc.weizmann.ac.il/report/2019/118/)),
  establishes exponent-improvement magnification for very sparse NP
  languages. The proposed result targets the specific exact inner
  multiplicative-complexity language using its degree and period structure
  to reach a leading-constant threshold at L n^c, not an arbitrary sparse
  language.
- Kojevnikov, [Hexagon 2612.11582v1](https://hexagonmath.org/2612.11582v1),
  treats the usual (inner full-binary size) dense MCSP randomized circuit
  lower bound and affine decision trees. Cappello,
  [Hexagon 2612.12398v1](https://hexagonmath.org/2612.12398v1), treats
  deterministic sparse ordinary MCSP/Gap-MCSP lower bounds. These are
  public preprint claims, not independent checks performed here. Neither
  uses the exact inner XOR–AND gate budget or establishes the proposed
  subtable-only quotient-size upper reduction.

The substantive delta proposed for review is the uniform polynomial-cost
construction of the true period quotient from a proper low-weight
subtable, with no full-table quotient address reconstruction, composed
with the boundary-pruned Pascal recognizer. The resulting leading
constant one threshold is below an L^(1+epsilon) exponent threshold.
No claim of an external best-record comparison beyond this specific
model is made without further independent review.

## Established paper route to formalization

1. Use the actual squarefree Boolean ANF, subset Möbius inversion, and
   the degree bound for s AND gates. The full degree-membership circuit
   is the boundary-pruned Pascal circuit: for all 1 <= d < n, n >= 3 its
   size is bounded by min((d+2)2^n-(2d+2n+3), (n-d)2^n-1).
2. For the truncated polynomial, descending translation-degree filtration
   V_k = {h | deg(Delta_h p) <= k} computes the period space by successive
   kernels of linear maps on the previously obtained bases. Construct
   the actual coefficient evaluations and Boolean Gaussian elimination
   circuits with fixed finite loops. The pivot columns of the resulting
   RREF parity-check matrix are an identity section. Compose with the
   polynomial evaluations at all padded quotient inputs. The aggregate
   gate count is polynomial in M and 2^s, with fixed exponent independent
   of n,s.
3. The period section preserves the inner AND budget in both directions
   by linear substitution. Joining the Pascal circuit, the charged
   subtable extractor and the existing smaller-arity recognizer gives
   the exact upper sandwich; zero-cost wire fan-out and essential-input
   counting give its lower members. This is the same construction for an
   arbitrary quotient property.
4. The uniform quotient language uses explicit little-endian binary place-value
   truth-table indexing, checks the prescribed binary input length, reads a polynomial-length XOR–AND circuit witness and verifies
   all its truth bits. Its actual polynomial-time verifier must be
   connected to the established repository NP predicate, not assumed.
   The outer P/poly definition uses the same genuine full-binary circuit
   type. Subexponential overhead in the primary arity for s=floor(n^c),
   0<c<1, gives the upper envelope; reversal gives the explicit
   small-arity lower bound and the nonuniform consequence.

The specification is a pre-proof checkpoint for independent feedback.
There is no claim of completed Lean proofs yet.
