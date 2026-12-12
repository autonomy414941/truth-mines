---
status: settled
---

# Artin holomorphy supplies the regular cofactor

The missing Lean premise in [Artin GRH and Stepanov barriers](artin-grh-stepanov-barriers.md), `ArtinRegularCofactorFactorization`, is a classical consequence of Artin holomorphy. See J. W. Cogdell, [L-functions and non-abelian class field theory, from Artin to Langlands, pp. 7–9](https://people.math.osu.edu/cogdell.1/Artin-www.pdf#page=7) for the regular representation argument and [pp. 12–13](https://people.math.osu.edu/cogdell.1/Artin-www.pdf#page=12) for induction and additivity at ramified primes.

For a finite Galois extension $L/K$ with group $G$, fix a nontrivial irreducible $\rho$. Remove the trivial constituent and one copy of $\rho$ from the regular representation. Its remaining Artin product is

$$
g(s)=\prod_{\chi\in\widehat G,\ \chi\ne 1}
L(s,\chi)^{\chi(1)-\mathbf 1_{\chi=\rho}}.
$$

All exponents are nonnegative, so Artin holomorphy makes $g$ entire. For any $f$ matching the Euler product of $\rho$ on $\Re s>1$, Artin formalism gives $\zeta_L=\zeta_K f g$ there. Under Dedekind ERH, the entire functions $Z_F=(s-1)\zeta_F$ satisfy $Z_L=Z_K f g$ everywhere by continuation. Hence every zero of $f$ in $\Re s>0$ is on the critical line, and vanishing orders add. The same induction argument for the permutation representation on $G/H$ gives the subfield formula for $L^H$.

[PR #242](https://github.com/tomato414941/truth-mines/pull/242) contains reusable Lean proofs for ramified coset factors and the Mathlib Dedekind zeta Euler product. The factorization alone gives no upper bound of one on the multiplicity of a nonreal zero of $f$.
