# Sharp randomized metric distortion with five candidates

The lower-bound elections of [Charikar and Ramakrishnan, §4, equation (3)](https://arxiv.org/pdf/2111.03694#page=8)
are sharp for five candidates and unrestricted metrics. The optimal factor satisfies

$$2.0632328304 < D_5 \le 2.0632328305.$$

This settles the five-candidate sharpness question in
[Conjecture 1](https://arxiv.org/pdf/2111.03694#page=18).
The displayed bound 2.06323 there is rounded down and is false as a literal upper bound.
The question for arbitrary candidate counts remains open.

The proof combines Lean with an [independently checked integer certificate](../../../../certificates/randomized-metric-distortion-five/README.md).
The Lean theorems make the external obligation explicit as `Five.Certificate`.
The computation covers 980,508 supports and uses more than a billion leaves.
The proof of the **lower** direction and both numerical estimates on the
lower-bound family are entirely in Lean.

## Statement and exact value

The rule sees the complete rankings of any nonempty finite electorate. It
chooses one lottery before learning the metric. Its expected sum of voter
distances must be at most $D$ times the sum for **every** benchmark
candidate, simultaneously for all consistent metrics.

* [Statement.lean](Statement.lean) gives two models. In `Attainable`, all
  labels are distinct metric points and comparisons are strict. In
  `WeaklyAttainable`, voter distances respect the rankings weakly and
  different labels may represent the same point. No division by a social
  cost is used.
* [Sharp.lean](Sharp.lean) proves `sharp` and `sharp_weak`. Each of these
  guarantees is equivalent to `TwoLevel.Family (1/2) D`. The theorem
  `enclosure` gives a common **least** achievable factor in the interval above.
  The result does not require the mechanism to solve either restricted
  linear program proposed in §7 of the paper.

Explicitly, take $x\ge y\ge z>0$, $v=1-x-y-z\ge 0$, $v/2\le z$.
These give the five weights $x,y,z,v/2,v/2$. Put $e=1-x$, $t=z+v$ and

$$a=\frac{e^2+y^2+z^2+v^2/2}{2e},\qquad
b=\frac{t^2+z^2+v^2/2}{2et},\qquad c=\frac{3v}{4t}.$$

Keep the triples with $a,b\ge 0$, $a+b\le 1$, $0\le c\le 1$, $a+b+c\ge 1$.
Then the answer is

$$D_5=\sup\left(1+\frac{1-x^2-y^2-z^2-v^2/2}{1-xa-yb-z(1-a-b)}\right).$$

The denominator is at least $1-x>0$. This is the parametrization in
[the two-level proof](../TwoLevel/README.md) with two tail names. That proof
already forces the lower bound even for equidistant candidates and strict
rankings. [Enclosure.lean](Enclosure.lean) uses the point
$(x,y,z)=(0.30433,0.29082,0.20348)$ for the strict lower endpoint. For the
upper endpoint it clears denominators and verifies a homogeneous quintic in
$x-y,y-z,z-v/2,v/2$ by [kernel-checked subdivision](../Four/Quintic.lean).

## Reducing arbitrary metrics

Write $L=(D-1)/2$. For a nonnegative vector $u$ with a zero, take
$l_v(j)$ to be the minimum of $u$ at or after $j$ in ballot $v$ and $d_v$
to be the maximum of $u_i-u_k$ over pairs with $i$ at or before $k$.
The test for this row is

$$\sum_j p_j\sum_v(l_v(j)-L d_v)\le 0.$$

For a benchmark $a$, set $u_j$ equal to its distance to $j$.
By consistency and the triangle inequality, a voter's distance to $j$
exceeds the distance to $a$ by at most $l_v(j)$, and $d_v$ is at most
twice the distance to $a$. Thus passing all tests suffices.
[Rows.lean](Rows.lean) proves homogeneity, so it suffices to take $\sum_j u_j=1$.

The two sparsifications below use the [four-candidate project's
finite separation lemma](../Four/Alternatives.lean) in arbitrary dimension.

1. [Extreme.lean](Extreme.lean) selects rows on which no nontrivial
   two-sided perturbation keeps the suffix minima and drops affine. At a
   failing lottery maximize the violation and then the squared norm
   among maximizers. Any such perturbation would contradict the second
   maximum. Compactness of the lottery simplex gives finitely many of
   these rigid rows whose open violations cover it. Separation gives
   a positive combination strictly positive in every candidate column.
2. [Thin.lean](Thin.lean) holds this combination fixed. There are just
   five strict column inequalities in the voter weights. A second
   separation gives at most five ballots. Approximate the weights by
   rationals while preserving strictness, then replicate voters.
   On this smaller support **select rigid rows again**. This time the
   separation needs at most five rows, with rigidity relative to the
   smaller support.
3. [Deletion.lean](Deletion.lean) deletes a name using the four-candidate
   [layers](../Four/Layers.lean) and [row feasibility](../Four/Reduction.lean).
   The lifted lottery passes every row retaining a zero on the
   surviving names. A unanimous comparison also suffices for deletion.
   If a dominated name is the only zero, assigning zero to its dominator
   preserves each suffix minimum and cannot increase the drop. This
   argument applies even to unanimity created by thinning.
4. [Small.lean](Small.lean) concludes that each name must be the unique
   zero of a selected row. Otherwise deletion contradicts separation.
   There are at most five rows, so this accounts for all of them. A
   singleton row has one zero and all other coordinates equal. If all
   five singletons occur, the [sharp two-level result](../TwoLevel/Sharp.lean)
   gives a lottery. Otherwise one specified singleton is absent.

## The remaining systems

For each choice of missing singleton, pass **all** the other required
rows simultaneously at $L=1329/2500=0.5316$. This gives distortion
$2.0632$, strictly below the lower endpoint above. There is consequently
no need to resolve the singular behavior of the all-singleton optimum
by numerical subdivision.

* [Fixed.lean](Fixed.lean) keeps every coordinate equality, the zero
  coordinates, and every tie among maximal drops within each ballot.
  A sufficiently small perturbation preserving these equalities keeps
  a common minimizer on every suffix and a common maximizing pair on
  every ballot. Rigidity therefore forces every such direction to be
  a scaling.
* [Rays.lean](Rays.lean) deletes the zero coordinate. It constructs
  three independent equations in the four remaining coordinates,
  then uses signed minors to give the normalized row explicitly.
  The predicate `Required` in the certificate ranges over this finite
  family. It can include rows that are unnecessary for a particular
  separation.
* [Bridge.lean](Bridge.lean) pads to five distinct rankings using
  zero-frequency ballots. Every active equation is still active, and
  every originally required comparison is still present.
* [Certificate.lean](Certificate.lean) specifies a tree for each
  support and omission. [Cone.lean](Cone.lean) proves that the two
  children cover the parent at every bisection and that the integer
  lottery vectors at a leaf extend to a valid lottery on its entire
  cone, including the boundary. The argument works for real frequencies.

The [certificate guide](../../../../certificates/randomized-metric-distortion-five/README.md)
explains the remaining correspondence with the executable checker. The
enumeration, symmetry reduction and integer tree checks are outside the
Lean kernel. No floating-point decision is trusted.
