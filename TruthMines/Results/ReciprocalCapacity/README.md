# A compact partition criterion for reciprocal integrability

The Results entry points in `TruthMines.Results.ReciprocalCapacity` are [Statement.lean](Statement.lean) and [Solution.lean](Solution.lean).

## The circle problem

Question 3 of [Tianle Liu, *Universal Beta Incidence Angles*,
Section 10](https://arxiv.org/pdf/2609.00603#page=35) asks which singular
circle measures satisfy the absolute secant condition (3.1).

**Theorem** ([`secant_iff_clustered`](Secant.lean)). Let $\mu$ be any
finite Borel measure on the circle of circumference $\pi$. Then

$$
\int |\cos(\varphi-\alpha)|^{-1}\,d\mu(\alpha)<\infty
\qquad\text{for Lebesgue almost every }\varphi
$$

if and only if $\mu$ admits **one countable partition**, up to a
$\mu$-null set, into pairwise disjoint compact sets $K_i$ of length
zero such that, writing $m_i=\mu(K_i)$,

$$
\sum_i\operatorname{diam} K_i <\infty,\qquad
\sum_i m_i\log^+(1/m_i)<\infty .
$$

At zero mass the entropy summand is zero. For a probability measure the
second sum is the Shannon entropy of the index of the piece containing
a random point. The two tests involve just the sizes and masses of
the pieces of the source. There is no exceptional set to find in the
space of evaluation points. Atoms and continuous parts are both allowed.

### Relation to the known sufficient condition

[Liu's Theorem 8.6](https://arxiv.org/pdf/2609.00603#page=29) proves
sufficiency for an arrangement of compact clusters with null
orthogonality shadows, summable radii $\rho_i$ and finite
$\sum_i m_i\log(e/\rho_i)$, allowing one exceptional compact cluster.
On the projective circle the shadow condition is exactly length zero,
since orthogonality acts by a quarter turn on unit representatives.
The new direction is **necessity of an entropy-controlled compact
decomposition**. The partition can even be chosen disjoint. In
particular, for a probability measure take radii
$\rho_i=2\max(m_i,\operatorname{diam}K_i)$ for positive-mass pieces.
These are summable, and $\rho_i\ge m_i$ bounds the logarithmic cost by
one plus the entropy. The finitely many pieces with $\rho_i>1/4$ can
be combined into the exceptional compact null set. Chordal distance
is bounded by angular distance when lifting a small cluster around a
fixed unit representative.

This also clarifies the role of [Liu's Theorem 8.4](https://arxiv.org/pdf/2609.00603#page=27).
For arbitrary placements of a prescribed sequence of point masses the
entropy of the individual weights is decisive. For a *fixed* measure,
there is freedom to group points. Even infinitely many atoms of infinite
individual entropy on one compact null set require just one piece.

### How to get one partition

Liu's Theorem 8.1 and Corollary 8.3 give pointwise series tests.
The first part of the proof passes through two equivalent geometric
conditions, each using one choice independent of the evaluation point
at a given budget.

* For every $\varepsilon>0$ there is a closed $F$ of complementary
  length less than $\varepsilon$ such that
  $\sum_{n\ge0}\mu(\{x:d(x,F)<2^{-n}\})<\infty$.
* For every $\varepsilon>0$ there is a countable family of arcs
  $B(x_i,3\cdot 2^{-n_i})$, $n_i\ge0$, such that
  $\sum_i 2^{-n_i}<\varepsilon$ and
  $\sum_{j\ge0}\mu(\{x:x\text{ is missed by every arc with }n_i\le j\})<\infty$.

The last sum is the integral of the least covering depth. These
conditions do not give compact null pieces directly. An arc of a
good cover can contain a dense set of atoms, and refining it into
compact null sets can cost arbitrarily much entropy.

Fix a sequence of covers with summable budgets. In each, assign a
point to its first covering arc, breaking ties measurably. Let $D_k$
denote the least depth for cover $k$. The measures
$\tau_k=(1+D_k)\mu$ are finite, with no bound assumed on their growth.
Work on a single measurable null carrier of $\mu$. At step $k$, within
the remainder, take one compact subset of each assigned cell, losing
less than $2^{-k}$ in total for **the next measure** $\tau_{k+1}$.
This is possible by inner regularity. Consequently the selected pieces
have summable diameters and finite total mass-weighted depth. This
last inference uses the preceding step's control of the current
measure, even when the new cover has enormous mean depth on the
original measure. The coding inequality

$$
m\log^+(1/m)\le 2^{-dn} + (d\log 2)\,nm
$$

gives finite entropy, with $d=1$ here. The argument works in
dimension $d$ with $d$-th powers of diameters.

For the converse, each positive-mass compact piece gets a dyadic
collar of width at most its mass, with depth at most
$1+\log^+(1/m_i)/\log 2$. Zero-mass pieces get arbitrarily small
collars of summable widths. The total volume of the collars is finite.
Shrinking all widths by a common dyadic factor makes their total
volume tend to zero by compactness, nullity and dominated convergence.
For every such shrinkage the mean depth stays finite.

* [Entropy.lean](Entropy.lean) defines `Clustered` and proves the
  coding inequalities.
* [Selection.lean](Selection.lean), [Layer.lean](Layer.lean) and
  [Partition.lean](Partition.lean) construct the disjoint pieces.
* [Gluing.lean](Gluing.lean) and [ClusterCriterion.lean](ClusterCriterion.lean)
  prove the converse and the resulting equivalence for proper separable
  metric spaces with the volume bounds below and an upper bound
  $\sigma(B(x,r))\le A r^d$ for all $r>0$, $A<\infty$, $d\ge1$.
* [Secant.lean](Secant.lean) includes `secant_coe`, which checks the
  quotient-circle kernel against the formula on real representatives.
  The kernel takes the value infinity at a pole.

## A partition of projected volume in every dimension

The first part of Liu's Question 1 asks for an intrinsic energy or
capacity condition equivalent to almost everywhere convergence of the
Wiener series (8.3). By Liu's Theorem 8.1 this is the almost everywhere
finiteness of the following integral for a finite Borel measure $\mu$
on the unit sphere of a real Euclidean space $E$ of dimension $d\ge 1$.

$$
I_\mu(u)=\int |\langle a,u\rangle|^{-1}\,d\mu(a).
$$

Write $V$ for ambient volume. Form the **single finite measure**

$$
\nu(A)=\int V\{z\in B(0,3):z-\langle a,z\rangle a\in A\}\,d\mu(a).
$$

This construction depends only on the unoriented directions with their
masses. A simultaneous rotation of all directions rotates the measure
and preserves the tests. The following are equivalent.

1. $I_\mu(u)<\infty$ for almost every $u$ on the unit sphere with
   respect to surface measure.
2. There is one countable partition up to $\nu$-null sets into disjoint
   compact $V$-null sets $K_i$ with
   $\sum_i(\operatorname{diam} K_i)^d<\infty$ and
   $\sum_i \nu(K_i)\log^+(1/\nu(K_i))<\infty$.
3. For every $\varepsilon>0$ there is a closed $F\subseteq E$ with
   $V(F^c)<\varepsilon$ and
   $\sum_{n\ge0}\nu(\{x:d(x,F)<2^{-n}\})<\infty$.
4. For every $\varepsilon>0$ there are countably many balls
   $B(x_i,3\cdot 2^{-n_i})$ in $E$, $n_i\ge0$, with
   $\sum_i 2^{-dn_i}<\varepsilon$ and finite $\nu$-integral of the
   least covering depth, with depth infinity at uncovered points.

This gives a geometric test relevant to the capacity part of
Question 1. The partition in this result concerns projected
volume in $E$. Pieces from different hyperplanes may be grouped
together, and a single hyperplane may meet many pieces. The
theorem makes no assertion about the existence of a partition of
the original normals in higher dimensions, or the separate issue
of purely unrectifiable carriers of positive finite length.

### Why project a bounded ball?

For $0<r\le1$, let $T(a,x,r)$ be the set counted in the definition
of $\nu(B(x,r))$. It is empty when $|\langle a,x\rangle|\ge r$.
The two estimates used in the proof are

$$
r V(T(a,x,r))\le 4V(B(0,2r)),\qquad
V(B(0,r/4))\le r V(T(a,x,r))
\quad\text{if } \|x\|<1,\ 4|\langle a,x\rangle|<r,
$$

where the first bound holds for every $x$. To see both, introduce an
extra coordinate $t$ with $|t-\langle a,z\rangle|<r$. The resulting
set in $E\times\mathbb R$ lies inside $|t|<4$, $z\in B(x+ta,2r)$.
Under the conditions of the second bound it contains $|t|<1$,
$z\in B(x+ta,r/4)$. Tonelli gives the constants.

The bounds compare the critical potential $K_\nu$ defined below with
the dyadic reciprocal series, with a fixed factor four shift in scale
on the lower side. The two are finite together in the open unit ball.
The upper comparison holds everywhere, and $K_\nu$ vanishes for
$\|x\|\ge7$. This supplies the finite-volume hypothesis below.
Homogeneity of the reciprocal integral transfers the exceptional
sets between sphere and ambient space.

* [Euclidean.lean](Euclidean.lean) and [Tubes.lean](Tubes.lean)
  prove the ball and tube estimates.
* [Shadow.lean](Shadow.lean) constructs $\nu$ and proves the support bound.
* [Comparison.lean](Comparison.lean) proves both series comparisons.
* [Sphere.lean](Sphere.lean) gives `reciprocal_iff_clustered`,
  `reciprocal_iff_capacity` and `reciprocal_iff_coverable` for all
  positive finite dimensions.

## The estimates behind the criteria

In a separable metric space with an s-finite Borel reference measure
$\sigma$ and a finite Borel source measure $\mu$, put $r_n=2^{-n}$.
Assume $d\in\mathbb N$, $0<c\le C<\infty$ and
$2c\le 2^{dn}\sigma(B(x,r_n))\le 2^{dn}\sigma(B(x,4r_n))\le C$
uniformly. Define

$$
K_\mu(x)=\sum_{n\ge0}2^{dn}\mu(B(x,r_n)),\qquad
L_\mu(F)=\sum_{n\ge0}\mu(\{x:d(x,F)<r_n\}).
$$

For any closed $F$, $\int_F K_\mu\,d\sigma\le C L_\mu(F)$.
Conversely, for every measurable $E$ there is a closed $F$ with

$$
c\,\sigma(F^c)\le C\,\sigma(E^c),\qquad
c\,L_\mu(F)\le\int_E K_\mu\,d\sigma
$$

**simultaneously for all finite source measures** $\mu$. Remove dyadic
balls with less than $c r_n^d$ of their volume in $E$. A disjoint
selection controls the total volume of the enlarged balls by the volume
already lost. Every ball meeting the remaining closed set sees enough
of $E$ to reverse the first integral estimate by Tonelli.

When the support of $K_\mu$ has finite volume, almost everywhere
finiteness is therefore equivalent to the closed-set test. A second
packing argument gives exactly the countable cover criterion above
with budget $\sum_i 2^{-dn_i}$. It preserves control of the scale at
which each point is first covered.

* [Collars.lean](Collars.lean) and [Packing.lean](Packing.lean) give
  the two integral inequalities.
* [Criterion.lean](Criterion.lean) passes between estimates and
  almost everywhere finiteness.
* [Covers.lean](Covers.lean) converts between closed sets and covers.
* [Dyadic.lean](Dyadic.lean) compares the inverse and the dyadic series.
