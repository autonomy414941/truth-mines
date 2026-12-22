# Convex-transitive norms with a finite-rank isometry

**Theorem.** Let $X$ be a real or complex normed space whose norm is
convex-transitive: for every unit vector $x$, the closed convex hull of the
orbit of $x$ under the surjective linear isometries of $X$ is the closed unit
ball. If $X$ has a surjective linear isometry $T\neq 1$ such that $T-1$ has
finite rank, then the norm of $X$ comes from an inner product.

Every almost transitive norm is convex-transitive, so the theorem covers
almost transitive and transitive norms. Completeness and separability are not
assumed. For a nonzero real normed space the two hypotheses together are also
necessary, because an inner product space is transitive and has reflections.

| Lean theorem in [Main.lean](Main.lean) | Content |
| :--- | :--- |
| `innerProductSpaceable_of_convexTransitive_of_finiteRank_isometry` | the theorem, over $\mathbb R$ or $\mathbb C$ |
| `innerProductSpaceable_of_almostTransitive_of_finiteRank_isometry` | the almost transitive case |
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
   of the theorem in which $T-1$ has rank one. The answer is yes.

The Banach–Mazur rotation problem itself remains open: a separable transitive
space is not known to have a nontrivial finite-rank isometry.

## Closest known results

- *Almost transitive, rank one.* An almost transitive real Banach space with an
  isometric reflection is a Hilbert space (Skorik and Zaidenberg,
  [*On isometric reflexions in Banach spaces*](https://arxiv.org/abs/math/9512204)).
  Cabello Sánchez proved the complex version, for isometries $T$ with $T-1$ of
  rank one. Both are stated as Theorems 2.16 and 2.17 in the survey of Becerra
  Guerrero and Rodríguez-Palacios,
  [*Transitivity of the norm on Banach spaces*](https://matematicas.unex.es/~extracta/Vol-17-1/17j1bece.pdf).
- *Convex-transitive, rank one.* A convex-transitive real Banach space with an
  isometric reflection is a Hilbert space if the identity component of its
  isometry group, in the strong operator topology, is nontrivial (Corollary 3.8
  of the same survey). The theorem here removes that hypothesis.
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
   ([InvariantForm.lean](InvariantForm.lean), [AdjointPairs.lean](AdjointPairs.lean)).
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
4. **Convex transitivity.** By the Cauchy–Schwarz inequality, the functional
   represented by $x\in V$ is bounded on every orbit in $V$, hence on the unit
   ball. This forces the form to equal $\kappa\lVert x\rVert^2$ on $V$ with
   $\kappa>0$. Since $V$ is dense, the parallelogram law holds on $X$.
