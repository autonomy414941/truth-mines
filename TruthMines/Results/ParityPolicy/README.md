# Deterministic construction of a shallow parity decision tree

Given the squarefree algebraic normal form of a Boolean phase $p$ on $n$
bits, we can construct a deterministic parity decision tree **on demand**
in polynomial time per path. The depth guarantee holds simultaneously
for every hidden input. Put $d=k+2$ for an upper bound on the degree,
and write $r$ for the real rank of the XOR sign matrix
$((-1)^{p(x+y)})_{x,y}$. The depth is at most

$$
1 + 2 (32/3)^{\lfloor k/2 \rfloor} 4^{k\bmod 2} \lceil\log_2 r\rceil.
$$

The algorithm receives neither $r$ nor the Fourier spectrum. Its time
bound is polynomial in $n$ and the length of the explicit input, with
exponents independent of $d$. It describes a single tree. In particular
one can generate the children of a given node without exploring its
siblings. Listing the whole tree can take exponential time.

## Comparison

[Zhang, Remark 3.17 and §4](https://arxiv.org/pdf/2611.03452v1#page=23)
asks for an efficient construction after proving the existential
$O(4^d \log r)$ bound. The proof uses a maximum-rank contraction over a
rational function field in many variables. [Fredriksen, version 0.4.0](https://github.com/Quantyra/parity-degree-reduction/releases/tag/v0.4.0)
gives a randomized, per-input policy on explicit ANF, including univariate
descent. That policy can err on a bad random tape.
[AlternatingRank](../AlternatingRank/README.md) improves the existential
degree factor to $(32/3)^{d/2}$ up to absolute constants.

Here the new ingredient is a deterministic search driven by **witnesses
of failed degree reduction**. It needs no randomness, symbolic maximum
rank computation or general polynomial identity test. This answers the
construction question for explicit ANF in the on-demand model. The
sharper $O(2^d \log r)$ depth question and the log-rank conjecture remain
open.

## How to find a batch of parities

Work at current degree at most $k+2$. The alternating top difference
tensor $T$ extends by multilinearity to $\mathbb F_2[t]$. A list of $k$
anchors gives a polynomial matrix $A=T(a_1,\ldots,a_k,-,-)$. Start
with zero anchors and use rank over $\mathbb F_2(t)$. The paired
comparison bounds the rank at *every* list of anchors.

1. **Find a large candidate subspace.** If the entries have degree at
   most $H$, take all polynomial kernel vectors of degree at most $L=nH$.
   Use their constant coefficients as the binary subspace $U$.
   With $r_A$ independent rows there are at most $r_A(H+L+1)$ independent
   binary equations on $n(L+1)$ coefficients. Peeling off the constant
   term and dividing by $t$ bounds the solution dimension above by
   $(L+1)\dim U$. Thus $\mathrm{codim}\,U\le r_A$ since $r_AH<L+1$.
   Also, the solution projects injectively onto the polynomial coordinates
   outside a nonsingular minor of size $r_A$. Consequently the binary
   coefficient matrix has rank between $r_A(L+1)$ and $r_A(L+1)+r_AH$.
   Integer division by $L+1$ recovers $r_A$ exactly.
2. **Test vanishing.** Represent the phase by one local table per original
   monomial. Each address is linear in the input. Affine restrictions
   update the addresses and translate the tables. A coordinate difference
   acts linearly on these table entries. For a direction take the
   corresponding linear combination of coordinate differences. On top
   degree these operators give the usual additive differences.
   Start at the current tables. At each length extend the retained words
   by the residues of a basis of the polynomial solutions, then retain
   only a basis of the resulting states, with the original polynomial
   words as labels. Bilinearity preserves the span of all reachable
   states. At length $k+2$ the output at zero is linear, so either $T$
   vanishes on $U$ or a retained word gives a polynomial kernel tuple
   with nonzero contraction even modulo $t$.
3. **Raise the rank on failure.** Maintain unprocessed anchors, processed
   anchors and unused witness letters. All unused letters belong to the
   current kernel, and together with the processed anchors they give a
   nonzero scalar. For the next anchor $a$, test replacements
   $a+\lambda e_i$ over all coordinates and a grid of $n+2$ powers of
   $t$. Stop on a strict gain over the starting rank. If no such gain
   occurs, the tangent argument shows that each coordinate variation
   vanishes on pairs of kernel vectors. Symmetry now implies that
   replacing $a$ by the next letter $u$ gives a matrix annihilating the
   whole kernel. So moving to $a+\lambda u$ preserves all kernel
   constraints. Pick a grid point preserving the rank lower bound and
   the nonzero scalar after exchanging $u$ for this processed anchor.
   A minor excludes at most $n$ points, and the scalar excludes at most
   one more. Running out of anchors would leave two kernel letters with
   nonzero pairing, a contradiction.
4. **Control polynomial degrees.** After a strict gain, reset each of the
   $kn$ anchor coordinates to a grid value while preserving the strict
   inequality. A minor in one varying coordinate has degree at most $n$.
   Restart the test. Rank increases at most $n$ times.
5. On success, query coordinates of a complement of $U$. On each coset
   the degree drops by at least one. Continue with the restricted tables
   and finish an affine phase with one query.

## Verification and cost model

[Solution.lean](Solution.lean) (specified in [Statement.lean](Statement.lean) as
`Claim.deterministic_policy` and `Claim.build_work`, proved via [Bound.lean](Bound.lean))
proves `deterministic_policy` for the explicit
support of the ANF and `build_work` for construction on every branch.
[Policy.lean](Policy.lean) gives `Covered` and proves correctness of the
recursive policy. [Rounds.lean](Rounds.lean) defines `Bounded` inductively
on the actual iterations. [Search.lean](Search.lean) counts matrix and
scalar probes, including unsuccessful tests. [Execute.lean](Execute.lean)
proves that the finite evaluation agrees with their mathematical
semantics. The Lean statements give the algorithm, correctness, depth,
loop bounds and sizes of its linear algebra problems. The following
conversion to bit complexity is an ordinary algorithmic argument. There
is no verification of a particular RAM implementation or Lean evaluator.

* Write $m$ for the number of input monomials. If $n\le 2^k$ the policy
  evaluates an affine input with one query and otherwise reads all bits.
  [Nonlinear.lean](Nonlinear.lean) justifies the latter charge by a
  nonzero two-by-two sign minor. In the search branch $k+1\le n$, and
  [ANF.lean](ANF.lean) uses $m2^{k+2}\le 4mn$ table entries.
* For a batch with $j$ anchors, $H=j(n+1)$ and $L=nH$ suffice. There
  are at most $n+1$ iterations. Each builds one matrix and tests the
  last frontier. [Frontier.lean](Frontier.lean) bounds the candidates
  in each of $j+2$ extensions by $n(L+1)(1+m2^{k+2})$.
  [Witness.lean](Witness.lean) verifies both outcomes of this test.
* [ClimbCost.lean](ClimbCost.lean) and [Reset.lean](Reset.lean) bound a
  failed iteration's additional probes by $j(n+2)^2+jn(n+2)$.
  Their words have length at most $j+2$ and direction degrees at most
  $L+2(n+1)$. [Heights.lean](Heights.lean) bounds table entry degrees by
  the product of these two limits. [Tables.lean](Tables.lean) evaluates
  a scalar by one direction step per letter,
  with $n$ terms per table entry per step. A matrix takes $n^2$ scalar
  evaluations with two extra unit directions of degree zero.
* [System.lean](System.lean) and [Rank.lean](Rank.lean) implement the
  polynomial kernel and rank calculations with binary matrices. For
  entry degree $h$, the rank calculation uses $n(nh+1)$ columns and
  $n(h+nh+1)$ rows. The kernel for the vanishing test uses $n(L+1)$
  columns and at most $n(H+L+1)$ rows. Polynomial addition and convolution,
  Gaussian elimination, and basis extension on these sizes all take
  polynomial bit time. Fix any consistent ordering for scans and pivots.
  The abstract basis, complement and indexing choices in the definitions
  can all be made by these operations. Evaluate recursive definitions
  once per retained state or visited node, sharing intermediate lists
  and leaving unvisited continuations unevaluated.
