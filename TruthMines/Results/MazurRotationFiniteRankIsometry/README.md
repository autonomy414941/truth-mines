# Convex-transitive and maximal norms with a finite-rank isometry

Let $X$ be a normed space with a surjective linear isometry $T\neq 1$ such that
$T-1$ has finite rank. For a unit vector $x$, write $K(x)$ for the closed convex
hull of the orbit of $x$ under the surjective linear isometries of $X$.

**Theorem 1.** Let $X$ be real or complex. If its norm is convex-transitive,
that is, if every $K(x)$ is the closed unit ball, then the norm of $X$ comes
from an inner product.

**Theorem 2.** Let $X$ be real. If its norm is maximal and, for some
$\delta>0$, every $K(x)$ contains the ball of radius $\delta$, then the norm of
$X$ comes from an inner product.

A norm is maximal if no equivalent norm has a strictly larger group of
surjective linear isometries. Transitive norms are almost transitive, almost
transitive norms are convex-transitive, and convex-transitive norms are maximal.
Completeness and separability are not assumed. For a nonzero real normed space
the hypotheses of Theorem 1 are also necessary, because an inner product space
is transitive and has reflections.

| Lean theorem in [Statement.lean](Statement.lean) / [Solution.lean](Solution.lean) (proved in [Main.lean](Main.lean)) | Content |
| :--- | :--- |
| `innerProductSpaceable_of_convexTransitive_of_finiteRank_isometry` | Theorem 1 |
| `innerProductSpaceable_of_almostTransitive_of_finiteRank_isometry` | Theorem 1 for almost transitive norms |
| `innerProductSpaceable_of_maximalNorm_of_finiteRank_isometry` | Theorem 2 |
| `innerProductSpaceable_iff_convexTransitive_and_finiteRank_isometry` | the characterization of real inner product spaces |

The conclusion is Mathlib's `InnerProductSpaceable X`, the parallelogram law;
`InnerProductSpace.ofNorm` turns it into an inner product inducing the given
norm.

## Problems answered

1. **Cabello Sánchez's problem.** "Let $X$ be a space with an (almost)
   transitive norm, and which admits a non-trivial finite-dimensional isometry.
   Must $X$ be Hilbertian?" This is Problem 8.9 in Ferenczi and Rosendal,
   [*On isometry groups and maximal symmetry*](https://arxiv.org/abs/1106.5020)
   (Duke Math. J. 162, 2013), and Problem 5.4 in the survey of Cabello Sánchez,
   Ferenczi and Randrianantoanina,
   [*On Mazur rotations problem and its multidimensional versions*](https://arxiv.org/abs/2012.08344).
   The answer is yes.
2. **Reflections in convex-transitive spaces.** Talponen,
   [*Convex-transitive characterizations of Hilbert spaces*](https://arxiv.org/abs/0705.2526)
   (Proc. Roy. Soc. Edinburgh Sect. A 139, 2009), writes that "it is not even
   known if each real convex-transitive Banach space with an isometric
   reflection vector [...] is isometrically a Hilbert space". This is the case
   of Theorem 1 in which $T-1$ has rank one. The answer is yes.
3. **The identity component of the isometry group.** Becerra Guerrero and
   Rodríguez-Palacios proved Theorems 1 and 2 for real Banach spaces with an
   isometric reflection, assuming in addition that the identity component $G_0$
   of the isometry group, in the strong operator topology, is nontrivial
   (*Isometric reflections on Banach spaces after a paper of A. Skorik and
   M. Zaidenberg*, Rocky Mountain J. Math. 30, 2000, Corollaries 3.6 and 3.7).
   In the survey
   [*Transitivity of the norm on Banach spaces*](https://matematicas.unex.es/~extracta/Vol-17-1/17j1bece.pdf)
   (Extracta Math. 17, 2002, p. 30) they write: "We do not know if the
   assumption in [9, Corollary 3.6] and Corollary 3.8 that $G_0$ is non trivial
   can be removed." It can be removed from both.

The Banach–Mazur rotation problem itself remains open: a separable transitive
space is not known to have a nontrivial finite-rank isometry.

## Closest known results

- *Almost transitive, rank one.* An almost transitive real Banach space with an
  isometric reflection is a Hilbert space (Skorik and Zaidenberg,
  [*On isometric reflexions in Banach spaces*](https://arxiv.org/abs/math/9512204)).
  Cabello Sánchez proved the complex version, for isometries $T$ with $T-1$ of
  rank one. Both are stated as Theorems 2.16 and 2.17 in the survey of Becerra
  Guerrero and Rodríguez-Palacios.
- *Convex-transitive or maximal, rank one.* Besides the two corollaries in
  item 3 above, a convex-transitive complex Banach space with a one-dimensional
  hermitian projection is a Hilbert space (Kalton and Wood, *Orthonormal systems
  in Banach spaces and their applications*, Math. Proc. Cambridge Philos. Soc.
  79, 1976; Theorem 2.33 of the survey).
- *The finite-rank isometries alone act transitively.* Then the space is a
  Hilbert space (Cabello Sánchez, *A theorem on isotropic spaces*, Studia Math.
  133, 1999). Talponen,
  [*Special symmetries of Banach spaces isomorphic to Hilbert spaces*](https://arxiv.org/abs/0809.1789),
  relaxed transitivity to convex transitivity under that group, for spaces
  isomorphic to a Hilbert space. Here one nontrivial finite-rank isometry
  suffices and no isomorphism is assumed.
- A separable reflexive convex-transitive space with a nontrivial finite-rank
  isometry has a Schauder basis (Ferenczi and Rosendal, Section 7).

## Proof

Write $G$ for the group of surjective linear isometries.

1. **An adjoint on finite-rank operators**
   ([InvariantForm.lean](../../Core/Analysis/FiniteDimensionalIsometry/InvariantForm.lean), [AdjointPairs.lean](AdjointPairs.lean)).
   Auerbach's theorem gives every finite-dimensional space $M$ an invariant
   inner product that is comparable to the norm with constants depending only on
   $\dim M$. Applied to subspaces containing the ranges involved, it shows that
   $g-1\mapsto g^{-1}-1$ extends to an involution on the span $\mathcal A$ of
   the operators $g-1$ of finite rank, and that $a^*ay=ry$ implies
   $\lVert ay\rVert^2\le C(\dim M)\,r\,\lVert y\rVert^2$. Hence $\mathcal A$
   contains a self-adjoint idempotent $e\ne0$ for which every self-adjoint
   element of $e\mathcal Ae$ is a real multiple of $e$.
2. **A form on the range of $e$** ([CornerForm.lean](CornerForm.lean)). For
   $S\in G$ one has $(eS^{-1}e)(eSe)=\mu(S)e$ with $\mu(S)\ge0$. The operators
   $e$ and $S^{-1}eS$ live on a space of dimension at most $2\dim M$, so the
   bound in step 1 is uniform in $S$. The normalised compressions
   $\mu(S)^{-1/2}eSe$ therefore generate a bounded group, and Auerbach's theorem
   gives a form on the range of $e$ for which $eSe$ and $eS^{-1}e$ are mutually
   adjoint for all $S\in G$.
3. **An invariant form on a dense subspace**
   ([ConvexTransitive.lean](ConvexTransitive.lean)). The form extends to a
   symmetric $G$-invariant form on the span $V$ of the translates $S(eX)$. It is
   positive: every $x\in V$ is fixed by a self-adjoint idempotent of
   $\mathcal A$, built one translate at a time, along which positivity is
   visible.
4. **An invariant inner product.** By the Cauchy–Schwarz inequality, the
   functional represented by $x\in V$ is bounded on every orbit in $V$. If every
   $K(x)$ contains the ball of radius $\delta$, this bounds the form on $V$ from
   above and below by multiples of $\lVert x\rVert^2$. Since $V$ is dense, the
   form extends to a $G$-invariant inner product on $X$ that induces an
   equivalent norm $N$.
5. **Maximality.** The reflections of this inner product preserve $N$. If the
   norm of $X$ is maximal, they are isometries of $X$, and since they act
   transitively on the spheres of $N$, the norm of $X$ is a multiple of $N$.
   Theorem 1 follows, because a convex-transitive norm is maximal.
