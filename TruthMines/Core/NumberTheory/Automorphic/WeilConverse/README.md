# Weil's primitive-twist converse theorem

**Theorem.** This foundation for the approved
[Core/README.md](../../../README.md) (formerly GL(n) automorphic, converse-theorem stage) proves
`weil_primitive_twist_converse : WeilPrimitiveTwistConverse` in
[`Theorem.lean`](Theorem.lean), with the full statement in [`Basic.lean`](Basic.lean).
This classical theorem concerns arbitrary level $N$ over
$\mathbb Q$, positive integral weight $k$, and nebentypus $\chi$. It is
not a restatement of the already proved conductor-one Hecke converse theorem
and is not the full adelic GL(2) or GL(3) converse.

## Classical statement and normalizations

Take two polynomial-growth coefficient sequences $a,b$ with zero constant
terms. For every primitive Dirichlet character $\psi$ modulo $q$ prime to
$MN$ (with $M>0$ fixed), including the primitive trivial character of
conductor one, assume the gamma-completed twisted series extend to entire
functions bounded in finite vertical strips. With the positive-exponential
Gauss sum $\tau(\psi)=\sum_{u\bmod q}\psi(u)e^{2\pi i u/q}$ the required
functional equation is

$$
\Lambda(a,\psi,s)=
i^k\chi(q)\psi(N)\frac{\tau(\psi)^2}{q}\,
(Nq^2)^{k/2-s}\Lambda(b,\bar\psi,k-s).
$$

The target returns actual holomorphic Mathlib modular forms on $\Gamma_1(N)$,
together with their $\Gamma_0(N)$ nebentypus laws (respectively $\chi$ and
$\bar\chi$), the two original Fourier expansions, and their Fricke relation.
A determinant-one Fricke matrix represents $z\mapsto-1/(Nz)$; this agrees
with the classical slash normalization despite Mathlib's different global
convention for matrices of arbitrary positive determinant. At composite
level the cuspidal conclusion is separate: if the original Dirichlet series
converges absolutely at $k-\delta$ for some $\delta>0$, the target also
returns actual cusp forms. Entireness alone is not substituted for vanishing
at every cusp.

## Proof structure

- `Basic.lean` reuses the upstream [Hecke analytic interfaces](../HeckeConverse/README.md),
  Mathlib Dirichlet characters, standard additive characters and Gauss sums.
  `ScaledReflection.lean` derives the scaled two-function identity from the
  actual inverse Mellin integrals. `Fricke.lean` then proves
  `primitive_fricke` for every primitive twist at every admissible conductor
  by holomorphic uniqueness, with the normalized matrix and its exact scalar.
- `TwistAveraging.lean` proves `primitive_twist_expansion`: a finite sum of
  rational translates of the actual Fourier function equals the Gauss sum
  times the inverse-character twist. The proof checks the sign by evaluating
  the standard additive character on the cusp parameter. It does not divide
  by a Gauss sum or assume a transformation law.
- `CharacterOrthogonality.lean` proves that annihilation by all nonprincipal
  characters at prime conductor leaves one residue-independent component.
  `MatrixComparison.lean` proves that the two signed translation laws for a
  pair of prime diagonal entries force that discrepancy to vanish: composing
  the slash actions gives an actual matrix of trace $4/(pq)-2$ in $(-2,-1)$.
- `EllipticRigidity.lean` proves `weil_elliptic_lemma` for precisely such
  a matrix and the actual positive-weight slash action. The first nonzero
  analytic coefficient at an interior fixed point would force the denominator
  eigenvalue to have finite order; then its sum with its inverse would be a
  rational algebraic integer, contradicting the nonintegral trace.
- `PrimeTwists.lean`, `IntegralLifts.lean`, `SignedRelations.lean` and
  `TwoPrime.lean` now derive both signed relations from the original twists,
  including the nonquadratic inverse-character convention, the exact parity
  factor in the pair of Gauss sums, and cancellation of the nebentypus values.
  For instance, if a character modulo five takes $2$ to $i$, the multiplier
  from changing variables by $2$ is $-i$, not $i$.
- `PrimeSelection.lean` uses Dirichlet's theorem twice with both primes
  above the prescribed excluded product. `Nebentypus.lean` and
  `FrickeCharacter.lean` derive the full $\Gamma_0(N)$ character laws for
  both series. The extra absolute convergence is needed only for the
  all-cusp vanishing criterion. `Height.lean` bounds $y^s|f(x+iy)|$ from
  absolute convergence at $s>0$.
- `StripBound.lean` gives the transported estimate
  $|(f\vert_k A)(x+iy)|\ll y^{s-k}$ on a fixed-width strip when the lower-left
  entry of $A$ is nonzero. At each cusp the translated slash-invariant form
  has a positive period. Via the exponential cusp parameter, every polynomial
  bound is $o(1/|q|)$ and the singularity is removable
  (`RemovableCusp.lean`). For $s<k$ the same estimate tends to zero.
  `AllCusps.lean` and `Theorem.lean` apply this both to $A=\gamma$ and
  to $A=W_N\gamma$, using absolute convergence only for the first series.
  For a zero lower-left entry the existing vanishing at infinity suffices.

**Literature.** [A. Weil, *Über die Bestimmung Dirichletscher Reihen durch
Funktionalgleichungen*, Math. Ann. 168 (1967), 149–156, Satz 2](https://link.springer.com/article/10.1007/BF01361551).
For the explicit modern Gauss-sum convention see [R. S. Steiner, *Near
Counterexamples to Weil's Converse Theorem*, introduction](https://www.numdam.org/item/JTNB_2019__31_2_313_0.pdf#page=3).
The cusp-growth distinction follows Weil's original formulation. This
formalization targets the entire, zero-constant-term version, not the more
general meromorphic formulation or sharp restrictions on the number of twists.
