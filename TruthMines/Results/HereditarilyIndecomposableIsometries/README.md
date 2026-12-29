# Isometry groups of hereditarily indecomposable spaces

A Banach space is *hereditarily indecomposable* (HI) if it is
infinite-dimensional and none of its closed subspaces is the topological direct
sum of two infinite-dimensional closed subspaces.

**Theorem.** Let $X$ be a complex HI space. Then $X=F\oplus H$, where $F$ is
finite-dimensional, $H$ is closed, and both are invariant under every surjective
linear isometry of $X$. Every surjective linear isometry of $X$ acts on $H$ as
multiplication by a scalar of modulus one.

In the terminology of Ferenczi and Rosendal, the isometry group of $X$ *acts
nearly trivially* on $X$. Separability, reflexivity and the absence of a basis
are not assumed. Being HI does not depend on the choice of an equivalent norm,
so the theorem applies to every equivalent norm on $X$.

| Lean declaration | Content |
| :--- | :--- |
| `IsHereditarilyIndecomposable` in [Statement.lean](Statement.lean) | the definition of a complex HI space |
| `isometryGroup_acts_nearly_trivially` in [Statement.lean](Statement.lean) / [Solution.lean](Solution.lean) (proved in [Main.lean](Main.lean)) | the theorem |

## Problems answered

1. **Conjecture 8.1** of Ferenczi and Rosendal,
   [*On isometry groups and maximal symmetry*](https://arxiv.org/abs/1106.5020)
   (Duke Math. J. 162, 2013): "Let $X$ be a complex HI space. Then the group of
   isometries acts nearly trivially on $X$." Their Definition 1.5 says that a
   bounded group $G$ acts nearly trivially on $X$ if there is a $G$-invariant
   decomposition $X=F\oplus H$ in which $F$ is finite-dimensional and $G$ acts
   by trivial isometries, that is, by unimodular scalars, on $H$.
2. **Problem 5.10** in the survey of Cabello Sánchez, Ferenczi and
   Randrianantoanina,
   [*On Mazur rotations problem and its multidimensional versions*](https://arxiv.org/abs/2012.08344):
   show that a complex HI space does not admit an almost transitive norm, "or
   even, that the isometry group acts almost trivially on $X$". The theorem is
   the second, stronger statement.

By Proposition 7.5 of Ferenczi and Rosendal, a norm on an infinite-dimensional
space whose isometry group acts nearly trivially is not maximal. Together with
the theorem this shows that no complex HI space has an equivalent maximal norm,
and in particular none has an equivalent almost transitive norm. This
consequence is not formalized here.

## Closest known results

- Ferenczi and Rosendal proved the statement for complex HI spaces that are
  separable, reflexive and have no Schauder basis (Theorem 1.8 and Corollary
  6.8). If a basis is allowed, their Theorem 6.9 applies to the subgroup
  $\mathcal G=\mathrm{Isom}_f(X)$ of the isometries $g$ for which $g-1$ has
  finite rank. Either $\mathcal G$ acts nearly trivially, or there is a
  $\mathcal G$-invariant decomposition $X=F\oplus H$ with $F$ finite-dimensional
  such that $\mathcal G$ acts on $H$ as a countable, discrete, locally finite
  group and no nonzero vector of $H$ has a relatively compact $\mathcal G$-orbit.
  The scalars are treated separately: every isometry of $X$ is a unimodular
  scalar times an element of $\mathcal G$, so the full isometry group acts on $H$
  by unimodular multiples of the elements of $\mathcal G$ and is itself neither
  countable nor discrete there. Steps 2 and 3 below exclude the second case for
  $\mathcal G$, and step 6 restores the scalars. For non-reflexive examples, such
  as the Argyros–Haydon space, Ferenczi and Rosendal write in Section 8.1 that
  "nothing is known about the global behaviour of $\mathrm{Isom}(X)$".
- They also proved that each single isometry of a complex HI space acts nearly
  trivially (Theorem 6.6), improving a result of Räbiger and Ricker. This is
  step 1 below. The decomposition obtained there depends on the isometry.
- Antunes, Ferenczi, Grivaux and Rosendal,
  [*Light groups of isomorphisms of Banach spaces and invariant LUR renormings*](https://arxiv.org/abs/1711.03482)
  (Pacific J. Math. 301, 2019), observe that a negative answer to their Question
  8.4, on discrete groups of finite-rank perturbations of the identity of a
  reflexive space, would imply the statement for separable reflexive complex HI
  spaces. The proof below does not go through that question. The question itself
  has a negative answer, which is proved in
  [DiscreteGroupsOfFiniteRankPerturbations](../DiscreteGroupsOfFiniteRankPerturbations).

## Proof

Call an isometry $g$ *finitary* if $g-1$ has finite rank, and let $\mathcal G$
be the group of finitary isometries.

1. **Single isometries** ([Gelfand.lean](Gelfand.lean),
   [Decomposition.lean](Decomposition.lean), [Separation.lean](Separation.lean),
   [Essential.lean](Essential.lean), [Lacunary.lean](Lacunary.lean),
   [SingleIsometry.lean](SingleIsometry.lean)). Every isometry of $X$ is a
   unimodular scalar plus an operator of finite rank. An HI space has no
   normalized sequence whose finite coordinate projections are induced by
   contractions of $X$, up to errors with sum at most $1/2$. Powers of an
   isometry with infinitely many eigenvalues would produce such a sequence.
   Gelfand's theorem, that an isometry with spectrum $\{1\}$ is the identity,
   handles the rest.
2. **Almost orthogonal conjugates** ([Averaging.lean](../../Core/Analysis/FiniteDimensionalIsometry/Averaging.lean),
   [MovingProjection.lean](../../Core/Analysis/FiniteDimensionalIsometry/MovingProjection.lean),
   [AverageProjection.lean](../../Core/Analysis/FiniteDimensionalIsometry/AverageProjection.lean),
   [OrthogonalConjugates.lean](../../Core/Analysis/FiniteDimensionalIsometry/OrthogonalConjugates.lean)). Let $T\ne1$ belong
   to a group $\Gamma$ of finitary isometries of a real normed space, and let
   $P$ be the projection onto the range of $T-1$ along the fixed space of $T$.
   Suppose that the orbits of all nonzero vectors in the range of $P$ span
   infinite-dimensional subspaces. Then some conjugate $gPg^{-1}$ is almost
   orthogonal to any finite number of given conjugates $hPh^{-1}$, $h\in s$.

   Let $r$ be the rank of $P$, and choose $N$ so large that $|s|\,r^2/N$ is
   smaller than a bound $\kappa$ that depends only on $r$ and on the required
   precision. By compactness of the unit sphere in the range of $P$, there is a
   finite set $t\subseteq\Gamma$ such that, for every nonzero $x$ in this range,
   the vectors $gx$ with $g\in t$ span a subspace of dimension at least $N$.
   Choose a finite-dimensional subspace $L$ containing the ranges of $g-1$ for
   all $g\in s\cup t\cup\{T\}$, and let $\Gamma_0$ be the subgroup of all
   $g\in\Gamma$ for which the range of $g-1$ is contained in $L$. Then $L$ is
   invariant under $\Gamma_0$ and has a $\Gamma_0$-invariant inner product, for
   which $P$ restricts to an orthogonal projection of rank $r$.

   The closed convex hull of the conjugates of this projection under $\Gamma_0$
   contains a positive operator $Z$ commuting with $\Gamma_0$. Its eigenvalues on
   the range of $P$ have multiplicity at least $N$, so they are at most $r/N$.
   Hence there is $g\in\Gamma_0$ for which the traces of $gPg^{-1}$ against the
   given conjugates have sum less than $\kappa$. By Auerbach's theorem in
   dimension $2r$, small traces give small norms, with constants depending only
   on $r$.
3. **Finite-dimensional orbits**
   ([InvariantSubspace.lean](InvariantSubspace.lean)). If $\Gamma$ acts on an HI
   space, the assumption in step 2 fails. Otherwise there are conjugates
   $Q_1,Q_2,\dots$ of $P$ that are pairwise almost orthogonal. The operators
   $1-Q_n$ are contractions, and their products separate unit vectors in the
   ranges of the $Q_n$, which contradicts the property of HI spaces in step 1.
   So some nonzero vector in the range of $T-1$ has an orbit spanning a
   finite-dimensional subspace.
4. **A uniform rank bound** ([RankBound.lean](RankBound.lean)). Suppose that the
   vectors in finite-dimensional $\Gamma$-invariant subspaces are dense in an HI
   space. Then the closure of $\Gamma$ in the topology of pointwise convergence
   is compact and consists of surjective isometries. By step 1 it is a countable
   union of closed sets on which the rank of the finite-rank part is bounded. By
   the Baire category theorem and compactness, the rank of $g-1$ is bounded for
   $g\in\Gamma$.
5. **The moved space is finite-dimensional** ([MovedSpace.lean](../../Core/Analysis/FiniteDimensionalIsometry/MovedSpace.lean),
   [InducedActions.lean](../../Core/Analysis/FiniteDimensionalIsometry/InducedActions.lean),
   [MovedSpaceDimension.lean](../../Core/Analysis/FiniteDimensionalIsometry/MovedSpaceDimension.lean),
   [FiniteMovedSpace.lean](FiniteMovedSpace.lean)). Let $F$ be the span of the
   vectors $gy-y$ with $g\in\mathcal G$, and $V\subseteq F$ the sum of its
   finite-dimensional invariant subspaces. No nonzero vector of $F$ is fixed by
   $\mathcal G$. On a finite-dimensional invariant subspace $U$ without nonzero
   fixed vectors, averaging gives $g\in\mathcal G$ for which $g-1$ has rank at
   least $\tfrac12\dim U$. Step 4, applied to the closure of $V$, therefore
   shows that $V$ is finite-dimensional. If $F\ne V$, then step 3, applied to
   the HI space $X/V$, gives a finite-dimensional invariant subspace of $F$ that
   is not contained in $V$, a contradiction.
6. **The decomposition** ([MovedSpace.lean](../../Core/Analysis/FiniteDimensionalIsometry/MovedSpace.lean),
   [Main.lean](Main.lean)). Let $H$ be the space of vectors fixed by
   $\mathcal G$. The group acts on each affine space $x+F$ by isometries with
   bounded orbits, so it has a fixed point there, and $X=F\oplus H$. By step 1
   every isometry of $X$ is a unimodular scalar times an element of $\mathcal G$.

The dimension-dependent invariant form, Euclidean model, and finite-dimensional
averaging theorems are provided by
[Core/Analysis/FiniteDimensionalIsometry](../../Core/Analysis/FiniteDimensionalIsometry/README.md).

## Scope

- The theorem is about complex-linear isometries of complex spaces. Real HI
  spaces are not covered: step 1 uses the complex scalars. Ferenczi and Rosendal
  point out in Section 6.2 that operators on a real HI space need not be
  strictly singular perturbations of scalars, and that it is not clear whether
  their Corollary 6.8 extends to the real case. If all operators on a real HI
  space are strictly singular perturbations of scalars, then the statement
  follows from their Theorem 6.6 and
  [NearlyTrivialGroupActions](../NearlyTrivialGroupActions).
- The existence of HI spaces is a theorem of Gowers and Maurey (J. Amer. Math.
  Soc. 6, 1993). It is not formalized here and not used in the proof.
