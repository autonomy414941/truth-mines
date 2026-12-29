# Bounded groups that act nearly trivially

Let $X$ be a real or complex Banach space. A bounded group $G$ of automorphisms
of $X$ *acts nearly trivially* on $X$ if $X=F\oplus H$, where $F$ is
finite-dimensional, $H$ is closed, both are $G$-invariant, and every $g\in G$
acts on $H$ as a scalar. Let $GL_f(X)$ be the group of automorphisms of the form
$1+K$ with $K$ of finite rank. *SOT-closed* means closed in $GL(X)$ for the
strong operator topology, the topology of pointwise convergence on $X$.

**Theorem 1.** Let $G$ be a bounded subgroup of $GL(X)$ such that $g-1$ has rank
at most $R$ for every $g\in G$. Then $X=F\oplus H$, where $F$ is $G$-invariant
with $\dim F\le2R$, $H$ is closed, and every $g\in G$ is the identity on $H$.

**Theorem 2.** The following are equivalent.

1. $X$ contains no subspace isomorphic to $c_0$.
2. A bounded SOT-closed subgroup of $GL(X)$ acts nearly trivially on $X$ if each
   of its elements is the sum of a scalar and a finite-rank operator.
3. Every bounded SOT-closed subgroup of $GL_f(X)$ acts nearly trivially on $X$.

**Corollaries.** (a) If $X$ is reflexive, then every bounded SOT-closed subgroup
of $GL_f(X)$ acts nearly trivially. (b) Suppose that $X$ contains no copy of
$c_0$ and that every surjective linear isometry of $X$ is the sum of a scalar
and a finite-rank operator. Then the group of all these isometries acts nearly
trivially.

Theorem 1 does not need completeness, and separability is not assumed anywhere.
If a single automorphism acts nearly trivially, then it is the sum of a scalar
and a finite-rank operator. So (2) applies whenever each element of the group
acts nearly trivially by itself.

| Lean declaration | Content |
| :--- | :--- |
| `ActsNearlyTrivially`, `IsScalarPlusFiniteRank`, `IsSOTClosed`, `isometryGroup` in [Statement.lean](Statement.lean) | near triviality, sums of a scalar and a finite-rank operator, SOT-closed groups, isometry group |
| `IsBoundedGroup`, `IsFiniteRankPerturbation`, `ContainsC0` in [DiscreteGroupsOfFiniteRankPerturbations](../DiscreteGroupsOfFiniteRankPerturbations) | bounded groups, membership in $GL_f(X)$, copies of $c_0$ |
| `exists_isCompl_of_finrank_range_le` in [Statement.lean](Statement.lean) / [Solution.lean](Solution.lean) (proved in [Main.lean](Main.lean)) | Theorem 1 |
| `tfae_not_containsC0` in [Statement.lean](Statement.lean) / [Solution.lean](Solution.lean) (proved in [Main.lean](Main.lean)) | Theorem 2 |
| `actsNearlyTrivially_of_reflexive`, `isometryGroup_actsNearlyTrivially` in [Statement.lean](Statement.lean) / [Solution.lean](Solution.lean) (proved in [Main.lean](Main.lean)) | the corollaries |

## Problems answered

All references are to Ferenczi and Rosendal,
[*On isometry groups and maximal symmetry*](https://arxiv.org/abs/1106.5020)
(Duke Math. J. 162, 2013), in the numbering of the arXiv version. There
$F_T=\mathrm{im}(T-\mathrm{Id})$, and $\mathrm{Isom}_f(X)$ is the group of the
isometries in $GL_f(X)$. Near triviality is their Definition 3.6.

1. **Problem 8.10**: "Let $X$ be a Banach space, $G\leqslant\mathrm{Isom}_f(X)$
   and assume that $\sup\{\dim F_T\mid T\in G\}<\infty$. Must $G$ act nearly
   trivially on $X$?" By Theorem 1 the answer is yes, and the finite-dimensional
   summand has dimension at most twice the supremum.
2. **The second case of Theorem 5.8.** Let $X$ be separable and reflexive, and
   let $G$ be a bounded SOT-closed subgroup of $GL_f(X)$. Theorem 5.8 (Theorem
   1.7 in the introduction) gives a $G$-invariant decomposition
   $X=X_1\oplus X_2\oplus X_3\oplus X_4$ in which no nonzero vector of $X_1$ has
   a relatively compact orbit. If $X_1=0$, then $G$ acts nearly trivially, and
   if $X_1\ne0$, then $X_1$ has a complemented subspace with a Schauder basis.
   Section 8.3 says: "to prove Conjecture 8.1, one is tempted to eliminate the
   second option in Theorem 5.8", and calls Problem 8.10 an intermediate step
   for this. By Corollary (a) the group $G$ always acts nearly trivially, so all
   orbits are relatively compact, and the case $X_1\ne0$ does not occur. By
   Theorem 2, the property of $X$ that matters is the absence of $c_0$.

   Their Corollary 4.15 has the same hypotheses and concludes that $G$ acts
   nearly trivially or that $X$ has a complemented subspace with a Schauder
   basis. The first conclusion therefore always holds. The second one is a
   property of $X$ alone. It can hold at the same time, and nothing is said about
   it here.
3. **From single isometries to the isometry group.** The introduction says: "The
   main problem is then to investigate when we can proceed from single
   isometries acting nearly trivially to an understanding of the global structure
   of the isometry group $\mathrm{Isom}(X)$." By Corollary (b), if $X$ contains
   no copy of $c_0$ and each isometry acts nearly trivially, then so does the
   isometry group.

Their Theorem 6.6 says that each single isometry of $X$ acts nearly trivially if
$X$ contains no unconditional basic sequence and has the $\lambda\mathrm{Id}+S$
property, that is, every operator on $X$ is the sum of a scalar and a strictly
singular operator. Such a space contains no copy of $c_0$. So by Corollary (b)
its isometry group acts nearly trivially, for every equivalent norm, and by their
Proposition 7.5 it has no equivalent maximal norm if it is infinite-dimensional.
Ferenczi and Rosendal proved this for separable reflexive spaces without a
Schauder basis (Corollary 6.7). The real hereditarily indecomposable space of
Gowers and Maurey is an example to which their corollary does not apply directly,
because it has a basis. These consequences use their Theorem 6.6 and are not
formalized here.

## Closest known results

- For bounded $G\leqslant GL_f(X)$, Ferenczi and Rosendal proved that $G$ acts
  nearly trivially if and only if all ranges of $g-1$, $g\in G$, lie in one
  finite-dimensional subspace (Lemma 3.7), and that this holds if $G$ is finitely
  generated (Lemma 3.8). The averaging argument that bounds the dimension by $2R$
  is classical for finite groups. Theorem 1 combines these facts: the bound does
  not depend on the number of generators.
- They also proved that $G$ acts nearly trivially if $X^*$ is separable, $G$ is
  SOT-closed, and all $G$-orbits are relatively compact (Theorem 3.10).
- For separable reflexive $X$ and bounded $G\leqslant GL_f(X)$ that need not be
  SOT-closed, they proved that $G$ acts nearly trivially or $X$ has a
  complemented subspace with a finite-dimensional decomposition (Theorem 4.16).
  For $G=\mathrm{Isom}_f(X)$ this is Proposition 2.9 in the survey of Cabello
  Sánchez, Ferenczi and Randrianantoanina,
  [*On Mazur rotations problem and its multidimensional versions*](https://arxiv.org/abs/2012.08344).
  Without closedness near triviality can fail: $\mathrm{Isom}_f(\ell_2)$ contains
  the sign changes of finitely many coordinates. So the theorems here do not
  sharpen that dichotomy.
- The package
  [DiscreteGroupsOfFiniteRankPerturbations](../DiscreteGroupsOfFiniteRankPerturbations)
  proves that $X$ contains $c_0$ if and only if $GL_f(X)$ has an infinite bounded
  SOT-discrete subgroup. Together with the proof of Theorem 5.8 this gives
  Corollary (a) for separable $X$. Theorem 2 does not use Theorem 5.8, and it
  covers groups that are not discrete, spaces that are not reflexive or not
  separable, and groups containing scalars.
- The package
  [HereditarilyIndecomposableIsometries](../HereditarilyIndecomposableIsometries)
  proves that isometry groups of complex hereditarily indecomposable spaces act
  nearly trivially. Corollary (b) gives another proof, because these spaces
  contain no copy of $c_0$ and, by step 1 of the proof there, each of their
  isometries is the sum of a scalar and a finite-rank operator.

## Proof

By renorming, a bounded group $G$ becomes a group of isometries.

**Theorem 1**
([MovedSpaceDimension.lean](../../Core/Analysis/FiniteDimensionalIsometry/MovedSpaceDimension.lean),
[Basic.lean](Basic.lean), [Main.lean](Main.lean)). For a subgroup $\Gamma$ of $G$
let $F_\Gamma$ be the span of the ranges of $g-1$, $g\in\Gamma$. If $\Gamma$ is
finitely generated, then $F_\Gamma$ is finite-dimensional and $\Gamma$-invariant,
and $\Gamma$ fixes no nonzero vector of $F_\Gamma$. Averaging gives $g\in\Gamma$
with $\dim F_\Gamma\le2\,\mathrm{rank}(g-1)\le2R$. Every finite set of vectors in
$F=F_G$ lies in some $F_\Gamma$ of this kind, so $\dim F\le2R$. Let $H$ be the
space of the vectors fixed by $G$. The group acts by isometries with bounded
orbits on each affine space $x+F$, so it has a fixed point there, and
$X=F\oplus H$.

**Theorem 2, (1) implies (2)** ([ClosedGroups.lean](ClosedGroups.lean),
[InfiniteProducts.lean](InfiniteProducts.lean)). Let $X$ contain no copy of
$c_0$. We may assume that $X$ is infinite-dimensional.

1. *Scalars.* If $g=c+K$ belongs to $G$, with $K$ of finite rank, then $c$ is an
   eigenvalue of $g$, so $|c|=1$. The operators $c^{-1}g$ form a bounded subgroup
   $G_1$ of $GL_f(X)$. If $G_1$ acts nearly trivially, then so does $G$. By the
   last step for Theorem 1, it remains to exclude that the ranges of $g-1$,
   $g\in G_1$, span an infinite-dimensional space.
2. *Growing ranks*
   ([RankGrowth.lean](../DiscreteGroupsOfFiniteRankPerturbations/RankGrowth.lean),
   [BoundedSums.lean](../DiscreteGroupsOfFiniteRankPerturbations/BoundedSums.lean)).
   In that case there are $s_0,s_1,\dots\in G_1$ such that $s_n-1$ has rank
   larger than $n$, and $\|s_nw-w\|\le2^{-n-1}\|w\|$ for all $w$ in the sum of
   the ranges of $s_i-1$, $i<n$. The finite sums of the operators $s_n-1$ then
   have norm at most $4$.
3. *Infinite products.* Since $X$ contains no copy of $c_0$, the series
   $\sum_n(s_nx-x)$ converges unconditionally for every $x$, by a theorem of
   Bessaga and Pełczyński. For $A\subseteq\mathbb N$ let $p_n$ be the product of
   the $s_i$ with $i\in A$ and $i<n$, with later factors on the left. For $m<n$
   the vector $p_nx-p_mx$ differs from the sum of the $s_ix-x$ with $i\in A$ and
   $m\le i<n$ by at most $2^{1-m}\|x\|$. So $p_nx$ converges, uniformly in $A$,
   to a vector $h_Ax$. The isometry $h_A$ is surjective: its range is closed, and
   it contains the ranges of all $s_i-1$, because the later factors almost fix
   them.
4. *Category.* Some $h_A$ is not the sum of a scalar and a finite-rank operator.
   Otherwise let $C_R$ be the set of all $A$ for which $h_A-c$ has rank at most
   $R$ for some scalar $c$ with $|c|\le R$. These sets are closed in the Cantor
   space and cover it. By the Baire category theorem, one of them contains all
   $A$ with a prescribed finite beginning. If $A$ is finite, then only $c=1$ is
   possible. Take a finite $A$ with this beginning, and add one large index $n$.
   Then $s_n=h_{A\cup\{n\}}h_A^{-1}$, so the rank of $s_n-1$ is at most $2R$ for
   all large $n$, a contradiction.
5. *Conclusion.* The partial products of $h_A$ have the form $c_ng_n$ with
   $g_n\in G$ and $|c_n|=1$. By compactness of the set of these scalars, some
   $c^{-1}h_A$ with $|c|=1$ is a pointwise limit of elements of $G$. So it
   belongs to $G$, and $h_A$ is the sum of a scalar and a finite-rank operator, a
   contradiction.

**(2) implies (3)** is clear, and **(3) implies (1)**
([DiscreteGroups.lean](DiscreteGroups.lean)). If $X$ contains $c_0$, then
$GL_f(X)$ has an infinite bounded SOT-discrete subgroup $G$, by
[SignChanges.lean](../DiscreteGroupsOfFiniteRankPerturbations/SignChanges.lean).
A bounded SOT-discrete group is SOT-closed. If $G$ acted nearly trivially, then
the ranges of $g-1$ would lie in one finite-dimensional subspace, and $G$ would
be finite, because bounded sets in this subspace are totally bounded.

## Scope

The following remarks are not formalized.

- Boundedness cannot be omitted in either theorem. Let $X$ be
  infinite-dimensional and $0\ne e\in X$. The operators $x\mapsto x+f(x)e$ with
  $f\in X^*$ and $f(e)=0$ form an SOT-closed subgroup of $GL_f(X)$ with $R=1$
  that does not act nearly trivially.
- In (2) and (3) the group must be closed. The sign changes of finitely many
  coordinates form a bounded subgroup of $GL_f(\ell_2)$ that does not act nearly
  trivially.
- The bound $2R$ in Theorem 1 cannot be replaced by a number smaller than $2R-1$.
  Let $(\mathbb Z/2)^k$ act on $\mathbb R^{2^k-1}$ through its nontrivial
  characters. Every element different from $1$ is $-1$ in exactly $2^{k-1}$
  coordinates. So $R=2^{k-1}$, and $F$ is the whole space, of dimension $2R-1$.
