# Discrete groups of finite-rank perturbations of the identity

Let $X$ be a real or complex Banach space, and let $GL_f(X)$ be the group of
automorphisms of $X$ of the form $1+F$ with $F$ of finite rank. A subgroup of
$GL(X)$ is *SOT-discrete* if it is discrete in the strong operator topology, the
topology of pointwise convergence on $X$.

**Theorem.** The space $X$ contains a subspace isomorphic to $c_0$ if and only if
$GL_f(X)$ has an infinite bounded SOT-discrete subgroup.

**Corollary.** If $X$ is reflexive, then every bounded SOT-discrete subgroup of
$GL_f(X)$ is finite.

Separability is not assumed.

| Lean declaration | Content |
| :--- | :--- |
| `ContainsC0`, `IsFiniteRankPerturbation`, `IsBoundedGroup`, `IsSOTDiscrete` in [Statement.lean](Statement.lean) | copies of $c_0$, membership in $GL_f(X)$, boundedness, SOT-discreteness |
| `containsC0_iff_exists_infinite_isSOTDiscrete` in [Statement.lean](Statement.lean) / [Solution.lean](Solution.lean) (proved in [Main.lean](Main.lean)) | the theorem |
| `finite_of_isSOTDiscrete_of_reflexive` in [Statement.lean](Statement.lean) / [Solution.lean](Solution.lean) (proved in [Main.lean](Main.lean)) | the corollary |

## Problems answered

1. **Question 8.4** of Antunes, Ferenczi, Grivaux and Rosendal,
   [*Light groups of isomorphisms of Banach spaces and invariant LUR renormings*](https://arxiv.org/abs/1711.03482)
   (Pacific J. Math. 301, 2019): "Does there exist a reflexive space $X$ with an
   SOT-discrete infinite bounded group $G\leqslant GL(X)$ such that all elements
   of $G$ are finite rank perturbations of the identity?" By the corollary, there
   is no such space. Their Proposition 6.1 constructs infinite bounded
   SOT-discrete groups of finite-rank perturbations of the identity on $c_0$, and
   they write about this example: "One may wonder about the role of the space
   $c_0$ in this construction." By the theorem, a space without a copy of $c_0$
   has no such groups.
2. **Problem 5.6** in the survey of Cabello Sánchez, Ferenczi and
   Randrianantoanina,
   [*On Mazur rotations problem and its multidimensional versions*](https://arxiv.org/abs/2012.08344):
   "Find a separable reflexive space $X$ and a bounded subgroup of $GL_f(X)$
   which is infinite and discrete for the SOT." None exists. Their Problem 5.7
   asks whether, for separable reflexive $X$, all orbits on the unit sphere of a
   bounded SOT-discrete subgroup $G$ of $GL_f(X)$ are discrete. They are, because
   $G$ is finite.
3. Question 8.4 is stated again as **Question 5.1** in the survey of Antunes and
   Beanland,
   [*Surjective isometries on Banach sequence spaces: a survey*](https://arxiv.org/abs/2110.11786).

## Closest known results

- Ferenczi and Rosendal,
  [*On isometry groups and maximal symmetry*](https://arxiv.org/abs/1106.5020)
  (Duke Math. J. 162, 2013), asked in Problem 8.11 for a separable space $X$ and
  an infinite bounded SOT-discrete subgroup of $GL_f(X)$. Antunes, Ferenczi,
  Grivaux and Rosendal answered this with sign changes on the space $c$ of
  convergent sequences, which is isomorphic to $c_0$. Their Proposition 4.3
  shows that the isometries $(x_k)\mapsto(\varepsilon_kx_k)$ of $c$, with signs
  $\varepsilon_k=\pm1$ that are eventually constant, form an SOT-discrete group.
  The example is the subgroup of index two in which the signs are eventually
  $+1$, that is, the group of the sign changes of finitely many coordinates.
  Only this subgroup is contained in $GL_f(c)$: if the signs are eventually
  $-1$, as for $-1$ itself, then the isometry minus the identity has infinite
  rank. (Remark 4.4 of their paper attributes the finite-rank property to the
  whole group.) If $X$ is separable and contains $c_0$, then $c_0$ is
  complemented in $X$ by Sobczyk's theorem, so the example extends to $X$, as in
  their Theorem 4.6 on cyclic groups. The new part of the theorem is the
  converse: such a group can exist only if $X$ contains $c_0$.
- Theorem 5.8 of Ferenczi and Rosendal is about separable reflexive $X$ and
  bounded subgroups $G$ of $GL_f(X)$ that are closed in $GL(X)$ for the strong
  operator topology. The identity component $G_0$ is open in $G$ and acts nearly
  trivially on $X$, and $G/G_0$ is countable and locally finite. There is a
  $G$-invariant decomposition $X=X_1\oplus X_2\oplus X_3\oplus X_4$ in which no
  nonzero vector of $X_1$ has a relatively compact orbit, and $G$ acts nearly
  trivially on $X$ if $X_1=0$. Their theorem does not decide whether $X_1\neq0$
  can occur, and in Section 8.3 they suggest eliminating this case as a way to
  prove their Conjecture 8.1. Their proof shows that $G$ acts on $X_1$ as an
  SOT-discrete group. By the corollary above this group is finite, hence $X_1=0$,
  and $G$ acts nearly trivially on $X$. The package
  [NearlyTrivialGroupActions](../NearlyTrivialGroupActions) proves this directly,
  for all Banach spaces that contain no copy of $c_0$.
- Antunes, Ferenczi, Grivaux and Rosendal note that a negative answer to Question
  8.4 implies that isometry groups of separable reflexive complex hereditarily
  indecomposable spaces act nearly trivially. The package
  [HereditarilyIndecomposableIsometries](../HereditarilyIndecomposableIsometries)
  proves this for all complex hereditarily indecomposable spaces, without using
  Question 8.4.

## Proof

1. **Renorming** ([Renorming.lean](Renorming.lean),
   [InfiniteDiscreteGroups.lean](InfiniteDiscreteGroups.lean)). A bounded group
   $G$ acts by isometries for the equivalent norm $\sup_{g\in G}\|gx\|$. So it is
   enough to study an infinite group $G$ of isometries $g$ of a real normed space
   $E$ for which $g-1$ has finite rank.
2. **Convergent sequences** ([Rank.lean](Rank.lean),
   [RankGrowth.lean](RankGrowth.lean),
   [ConvergentSequences.lean](ConvergentSequences.lean)). There is a sequence
   $\Gamma_0,\Gamma_1,\dots$ in $G$, in which no element occurs infinitely often,
   that converges, along a nonprincipal ultrafilter, at every vector of the form
   $\Gamma_mx-x$.

   Let $F$ be the span of the vectors $gx-x$ with $g\in G$ and $x\in E$. If $F$
   is finite-dimensional, then any sequence of distinct elements will do, because
   $F$ is invariant and bounded sequences in finite-dimensional spaces converge
   along ultrafilters. Now let $F$ be infinite-dimensional. Then $\Gamma_n$ can be
   chosen such that $\Gamma_n-1$ has rank at least $n$. These ranks are finite, so
   no element occurs infinitely often. The stronger statement about the ranks is
   used in [NearlyTrivialGroupActions](../NearlyTrivialGroupActions).

   Let $V$ be the union of the finite-dimensional $G$-invariant subspaces, which
   is a subspace of $E$. If $F\subseteq V$, then any elements $\Gamma_n$ with
   ranks as required will do. They exist by averaging over finitely generated
   subgroups
   ([MovedSpaceDimension.lean](../../Core/Analysis/FiniteDimensionalIsometry/MovedSpaceDimension.lean)).
   Otherwise, fix $T\in G$ for which the range of $T-1$ is not contained in $V$.
   The intersection of this range with $V$ lies in a finite-dimensional invariant
   subspace $U$. In $E/U$, no nonzero vector in the range of the operator induced
   by $T-1$ has an orbit that spans a finite-dimensional subspace. The theorem on
   almost orthogonal conjugates from
   [OrthogonalConjugates.lean](../../Core/Analysis/FiniteDimensionalIsometry/OrthogonalConjugates.lean)
   therefore gives conjugates $T_n$ of $T$ as follows. Let $Q_n$ be the projection
   of $E/U$ onto the range of the operator induced by $T_n-1$, along its kernel.
   Then $\|Q_nQ_m\|\le2^{-n-1}$ for $m<n$. Let $D$ be the space of all
   $z\in E/U$ for which $2^n\|Q_nz\|$ is bounded. It contains the ranges of the
   operators induced by $T_n-1$.

   Let $\Gamma_n$ be a product of $n$ of the $T_i$ with sufficiently large
   indices, chosen one after the other. The ranks are first estimated in $E/U$.
   There the operator induced by $\Gamma_n-1$ has rank at least $n$, because each
   new factor $T_i$ induces an operator different from the identity, and the range
   of the operator induced by $T_i-1$ meets the range obtained so far only in $0$.
   In $E$ itself the ranges of the $T_i-1$ can have a common nonzero vector in
   $U$. But the quotient map sends the range of $\Gamma_n-1$ onto the range of the
   induced operator, so $\Gamma_n-1$ also has rank at least $n$.

   On $D$ the operators induced by $\Gamma_n$ converge to the identity. For
   $z=\Gamma_mx-x$ the vectors $\Gamma_nz-z$ are bounded and tend to zero modulo
   $U$ as $n\to\infty$. Hence $\Gamma_nz$ converges along the ultrafilter.
3. **Bounded sums** ([BoundedSums.lean](BoundedSums.lean)). There are
   $s_0,s_1,\dots\in G\setminus\{1\}$ such that $\|\sum_{n\in A}(s_n-1)\|\le4$ for
   every finite set $A$ of indices.

   Let $L$ be the space of the vectors at which the sequence $\Gamma_n$ converges
   along the ultrafilter. By step 2 it contains the range of $s-1$ for every
   product $s$ of elements $\Gamma_n^{\pm1}$. On a finite-dimensional subspace of
   $L$, infinitely many members of the sequence are close to each other. Two of
   them, $\Gamma_i$ and $\Gamma_j$, are different, and $\Gamma_i^{-1}\Gamma_j\ne1$
   is close to the identity on this subspace. In this way $s_n\neq1$ is
   chosen, by induction on $n$, with $\|s_nw-w\|\le2^{-n-1}\|w\|$ for all $w$ in
   the sum of the ranges of $s_i-1$, $i<n$. Let $h$ be the product of the $s_n$
   with $n\in A$, in decreasing order of the indices. Then
   $\sum_{n\in A}(s_n-1)$ differs from $h-1$ by an operator of norm at most
   $\sum_{n\in A}2^{-n}\le2$, and $\|h-1\|\le2$ because $h$ is an isometry.
4. **A copy of $c_0$** ([InfiniteDiscreteGroups.lean](InfiniteDiscreteGroups.lean),
   [ContainsC0.lean](ContainsC0.lean)). If $G$ is SOT-discrete, then there are
   finitely many vectors and $\varepsilon>0$ such that every $g\in G\setminus\{1\}$
   moves one of these vectors by at least $\varepsilon$. So for one of them, $z$,
   we have $\|s_nz-z\|\ge\varepsilon$ for infinitely many $n$. The finite sums of
   the vectors $s_nz-z$ are bounded, and $X$ contains $c_0$ by a theorem of
   Bessaga and Pełczyński. That theorem is proved here with Rosenthal's lemma.
5. **Sign changes** ([SignChanges.lean](SignChanges.lean)). Conversely, let $X$
   contain $c_0$. By the Hahn–Banach theorem there are vectors $w_n\in X$,
   equivalent to the unit vectors of $c_0$, and a bounded sequence of
   biorthogonal functionals $f_n$ on $X$. Put $v_n=w_{n+1}$ and
   $\varphi_n=f_{n+1}+f_0$. Then $\varphi_m(v_n)=\delta_{mn}$, and
   $\varphi_m(w_0)=1$ for all $m$. The operators
   $x\mapsto x-2\sum_{n\in A}\varphi_n(x)v_n$ with $A$ finite form an infinite
   bounded subgroup of $GL_f(X)$. It is SOT-discrete, because the $\varphi_n$ are
   uniformly bounded and $\varphi_n(gw_0-w_0)=-2$ if $g$ is the operator given by
   $A$ and $n\in A$.
6. **Reflexive spaces** ([Reflexive.lean](Reflexive.lean)). It is standard that a
   reflexive space contains no copy of $c_0$. With $w_n$ and $f_n$ as in step 5,
   the functional $\varphi\mapsto\sum_n\varphi(w_n)$ on $X^*$ would be evaluation
   at a vector $x$ in the closed span of the $w_n$. Then $f_n(x)=1$ for all $n$,
   whereas $f_n(y)\to0$ for every $y$ in this closed span.

## Scope

- In the corollary, neither boundedness nor the finite-rank condition can be
  omitted, even for Hilbert spaces. The automorphisms that multiply a fixed line
  by an integer power of $2$ and are the identity on its orthogonal complement
  form an infinite SOT-discrete subgroup of $GL_f(X)$ that is not bounded. The
  powers of the bilateral shift on $\ell_2(\mathbb Z)$ form an infinite bounded
  SOT-discrete group that is not contained in $GL_f(X)$.
- The theorem does not describe the bounded subgroups of $GL_f(X)$ that are not
  SOT-discrete. For groups that are closed in the strong operator topology, see
  [NearlyTrivialGroupActions](../NearlyTrivialGroupActions).
