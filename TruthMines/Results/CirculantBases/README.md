# The sharp exponential rate for circulants and additive bases

Fix a real number $0<c<e$. For every sufficiently large $k$ and then
**every sufficiently large $d$ depending on $k$**, the maximum $M(d,k)$
in each of the following problems satisfies

$$
\left(\frac{cd}{k}\right)^k \le M(d,k) \le
\left(\frac{ed}{k}\right)^k.
$$

| Maximum | Lean theorem in [Solution.lean](Solution.lean) |
| --- | --- |
| Order of a directed circulant of degree $d$ and diameter $k$ | `circulant_rate` with $b=1$ |
| Order of an undirected circulant of degree $d$ and diameter $k$ | `circulant_rate` with $b=2$ |
| Order of a cyclic group covered by exactly $k$ summands from a set of size at most $d$ | `cyclic_rate` with $b=1$ |
| Same with a symmetric set | `cyclic_rate` with $b=2$ |
| Last value of an initial interval covered with at most $k$ stamps of at most $d$ positive denominations | `postage_rate` |

The Lean statements give a witness at the lower end and a universal bound
at the upper end. Thus the normalized quantity $k M(d,k)^{1/k}/d$ has
sharp constant $e$ in this order of limits. The thresholds can be very
large. The proofs leave open the precise asymptotic coefficient for fixed
$k$ and do not require the existence of a fixed-$k$ limit.

[Solution.lean](Solution.lean) also treats the inverse question.
For every $0<c<e$, all sufficiently large $k$, and then **every**
sufficiently large $N$, `prescribed_rate` gives a budget $d$ with
$(cd/k)^k\le N$ sufficient for each of two constructions, a symmetric
$k$-fold basis modulo $N$ and an interval basis through $N$. Conversely
every budget $d$ covering either target satisfies $N\le(ed/k)^k$,
even allowing an extra element and dropping symmetry in the cyclic case.

## Comparison

[Bevan, Erskine and Lewis](https://arxiv.org/pdf/1506.04962) define the
directed and undirected extrema $DCC(d,k)$ and $CC(d,k)$ in Section 1.
Their Theorem 15 and Corollaries 16–17 give large-$k$ lower constants
$1.27378$ and $1.20431$, respectively, on the scale above. The result here
reaches every $c<e$ in both problems. In their notation this determines
all four large-diameter limits of $R_C^\pm$ and $R_D^\pm$. Their
Corollary 19 gives an upper constant about $0.78506$ for the minimum
cyclic basis size divided by $k N^{1/k}$ along a subsequence of moduli.
The prescribed-target version here achieves every constant above $1/e$
for all sufficiently large moduli, even under symmetry.

For the postage problem, compare [Faust and Tait, v1, Theorem 1.3 and
Lemma 2.3](https://arxiv.org/pdf/2507.23627v1), which use an order-two
construction of [Jia and Shen](https://doi.org/10.1137/15M1013237) and a
carry correction. The construction in v1 targets an upper constant
$\sqrt{3}/2$ for the minimum size divided by $k N^{1/k}$. The
[preprint was withdrawn](https://arxiv.org/abs/2507.23627) with a gap
reported in the lower-bound proof. The proofs here are independent of
its claims.

## Explicit bounds and conventions

For fixed $k$ and every sufficiently large $d$, the construction gives
$d^k\le A_k k! N$ for the following choices of $A_k$.

| Target $N$ | $A_k$ | Range | Proof |
| --- | ---: | --- | --- |
| Cyclic order, unrestricted | $128 k^2$ | $k\ge 1$ | [factorial_bound](Solution.lean) |
| Cyclic order, symmetric | $256 k^2$ | $k\ge 1$ | [factorial_bound](Solution.lean) |
| Circulant order, either type | $4096 (k-1)^2$ | $k\ge 2$ | [circulant_bound](Solution.lean) |
| Postage interval endpoint | $2048 (k-1)^2$ | $k\ge 2$ | [postage_bound](Solution.lean) |

For a prescribed sufficiently large $N$ and fixed $k\ge 2$, the common
budget in `prescribed_bound` satisfies $d^k\le 16384(k-1)^2 k!N$.

* [`HasBasis`](Statement.lean) `k b d n` permits repetitions. Zero, if used, costs one
  element. Symmetry is required for $b=2$ and optional for $b=1$.
* [`Circulant`](Statement.lean) `k b d n` uses the step set together with zero, hence exactly
  $d+1$ elements. The nonzero steps are the outgoing edges at each vertex
  by translation. All residues are reachable in $k$ padded steps and some
  residue fails to be reachable in $k-1$. The step set is symmetric if and
  only if $b=2$, so the directed case has a non-reversible arc.
* [`Stamps`](Statement.lean) `k d N` covers $[0,N]$ with exactly $k$ nonnegative summands.
  The construction counts zero in $d$. The upper bound allows $d+1$
  elements, so one may pad sums of at most $k$ positive stamps with zeros.

## Construction

1. **Many interchangeable directions.** [Directions.lean](Directions.lean)
   removes the restriction to $k+2$ directions in the direct products of
   Bevan, Erskine and Lewis (Lemma 6, Theorems 7 and 9, Observation 11).
   For any fixed finite index set choose distinct integers $f_i$ and put
   $M_{ij}=f_i^j$ for $0\le j<k$. Let $D$ be the product of the absolute
   determinants of all ordered choices of $k$ distinct rows. These
   determinants are nonzero. Work modulo $wq^k$ with $q$ coprime to $D$.
   Use the digits and directions
   $x_j=wq^jD^{k-1-j}$ and $v_i=\sum_j M_{ij}x_j$.
   Any selected $k$ rows recover each $D x_j$ by the adjugate formula.
   In particular $D x_0=wD^k$ generates the multiples of $w$.
   Since $q x_j=D x_{j+1}$ and $q x_{k-1}=0$, each $q v_i$ in the
   selection is a combination of the selected directions with total
   absolute coefficient sum at most a constant $C$ independent of $q,w$.
   For $q>C$, take a representation minimizing the sum of absolute
   coefficients. Replacing a signed block of $q$ by this combination
   would decrease the sum if any coefficient had magnitude above
   $(q+C)/2$. This gives the short digits simultaneously for every choice.

2. **Restricted sums in the quotient.** [Averaging.lean](Averaging.lean)
   and [Restricted.lean](Restricted.lean) use $m=128k^3+k$ labels, with
   $b=1$ or $2$ available signs. There are $P=\binom{m}{k-1}b^{k-1}$
   signed patterns on distinct indices. Set $w=2P+1$. Two different
   patterns differ by a unit in some coordinate, since $w$ is odd.
   For uniform labels modulo $w$ the collision probability is at most
   $1/w$. Counting ordered collisions gives an assignment whose image
   contains at least $w/6$ residues. Each greedy translate leaves at most
   $5/6$ of the remaining residues uncovered. Another $64k^2$ labels
   suffice to supply the translations, one per representation, giving
   exactly $k$ distinct indices. Label values may repeat.

3. **Lift to arbitrary budgets.** [Lift.lean](Lift.lean) replaces a
   signed label by the progression $\pm a_i+t v_i$ with $2|t|\le q+C$.
   First represent the target modulo $w$. The chosen directions then
   correct the discrepancy by any multiple of $w$. Radices congruent
   to $1$ modulo $D$ suffice to fit every large budget.
   [FactorialBound.lean](FactorialBound.lean) bounds the loss in this
   construction and counts multisets for the converse.

4. **Spend one summand on the target constraint.** For the graph, lift
   the nonzero steps and choose the kernel size to fill the remaining
   degree exactly. Using the full kernel corrects every discrepancy in
   one step. The order exceeds the counting bound for one less step.
   For postage, lift residues to nonnegative integers and add a multiple
   of the modulus. Ordinary radix digits cover the initial interval where
   the correction might be negative. For a prescribed cyclic order, lift
   to balanced representatives and allow multiples of either sign before
   reducing modulo the requested order.

5. **Take the exponential rate.** Counting gives at most
   $\binom{d+k}{k}$ unordered sums including a free zero. Stirling's
   inequalities give the upper rate $e$ and absorb each polynomial loss
   in the lower bound for any fixed $c<e$.

## Verification

From the repository root, run

```sh
lake build TruthMines.Results.CirculantBases.Solution
python3 -E -B tools/verify_lean.py --compiled TruthMines/Results/CirculantBases/*.lean
```
