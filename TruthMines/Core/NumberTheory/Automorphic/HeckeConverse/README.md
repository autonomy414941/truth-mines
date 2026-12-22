# Hecke's converse theorem at level one

**Classical result.** Let $k>0$ be an even integer. If a Dirichlet series
$D(s)=\sum_{n\ge1}a_n n^{-s}$ converges at one point, suppose its completion
$\Lambda(s)=(2\pi)^{-s}\Gamma(s)D(s)$ on a right half-plane extends to an
entire function, is bounded on each finite-width vertical strip, and satisfies
$\Lambda(s)=i^k\Lambda(k-s)$. Then the series
$\sum_{n\ge1}a_n\exp(2\pi i n\tau)$ represents a holomorphic cusp form
of weight $k$ on the full modular group.

Import `TruthMines.Core.NumberTheory.Automorphic.HeckeConverse.Theorem`.
The statement `hecke_converse_of_dirichlet_convergence` starts with **ordinary
convergence of the naturally ordered partial sums at one point**, not absolute
convergence, a bound on the coefficients, modularity, or an Euler product.
The explicit condition $a_0=0$ fixes the indexing convention for Mathlib's
`LSeries`, which ignores the zeroth term. `hecke_level_one_converse` is the
equivalent version for polynomially growing coefficients. Each conclusion
gives a Mathlib `CuspForm 𝒮ℒ (k : ℤ)` and a convergent Fourier expansion
with exactly the original coefficients at every point of the upper half-plane.

## How the analytic hypotheses give the modular law

1. Ordinary convergence forces the Dirichlet summands to tend to zero and hence
   bounds the coefficients by a polynomial. The Fourier series then converges
   locally normally on the open unit disk. Its pullback by the cusp parameter is
   holomorphic, invariant under translation by $T$, and vanishes at infinity.
2. For $\sigma\ge1$, Euler's integral and two gamma recurrences give
   $|\Gamma(\sigma+it)|\le\Gamma(\sigma+2)/(1+t^2)$. Choose $\sigma$ beyond
   both the absolute-convergence and the completion-agreement thresholds.
   Invert the gamma factor termwise; the dominating function has a summable
   coefficient part and an integrable vertical part. The factor $(2\pi)^{-s}$
   changes the positive argument from $y$ to $2\pi y$, giving exactly $f(iy)$.
3. Shift the inverse Mellin contour from $\sigma$ to $k-\sigma$ using the
   existing Core rectangle theorem. Damping by $\exp(\epsilon s^2)$ controls
   the horizontal sides using strip boundedness alone. Dominated convergence
   removes the damping on the two boundary lines **before** reflecting.
   No symmetry of the damping factor, interior rapid decay, or contour-shift
   hypothesis is needed.
4. Change $t$ to $-t$ on the reflected line and apply the given functional
   equation. This gives $f(i/y)=(iy)^k f(iy)$ for every $y>0$.
   The identity theorem promotes agreement on the positive imaginary axis to
   the $S$-law throughout the upper half-plane. The generators $S,T$ and the
   single cusp orbit of the full modular group give the actual cusp form.

## Modules and the automorphic interface

| Module | Reusable result |
| --- | --- |
| `Basic` | Dirichlet completion, strip bounds, finite rectangle shift, cusp-form assembly from the two generator laws |
| `Contour` | `mellinInv_line_shift` for any entire function bounded in strips, assuming integrability only on the two boundary lines |
| `Fourier` | Normal convergence, holomorphy, translation invariance, and vanishing for the actual Fourier series |
| `Gamma` | `gamma_line_bound` and `gamma_vertical`, with no Stirling estimate assumed |
| `RightLine` | `inverse_gamma_dirichlet`: termwise right-line Mellin inversion for any absolutely convergent coefficient sequence |
| `MellinLaw` | `reflected_vertical` and `inverse_reflection` for **distinct** original/dual functions and arbitrary complex root number; `fourier_axis` for the self-dual full-level hypotheses |
| `Theorem` | `hecke_level_one_converse` and `hecke_converse_of_dirichlet_convergence` |

This is the holomorphic, conductor-one case of the **converse-theorem stage**
of the approved [GL(n) automorphic foundation](../../../FOUNDATIONS.md).
The scalar Archimedean inversion, contour shift, and two-function reflection
steps apply term by term to a different series and its dual. A higher-level
Jacquet–Langlands or Weil converse requires additional input, in particular
the transformation laws supplied by twists and extraction of the relevant
modular or adelic group; the $S,T$ argument alone is specific to level one.
No general twisted GL(2) or GL(3) converse theorem, Satake classification,
or adelic lifting is asserted. Existing Mathlib `LSeries`, gamma, Mellin,
slash actions, and cusp forms and Core's
[`ExtendedRiemannHypothesis.Rectangle`](../../ExtendedRiemannHypothesis/Rectangle.lean)
are used directly; no competing type for a representation or eigenvalue
parameter is introduced. Mathlib's `NumberTheory.ModularForms.LFunction`
proves the opposite (forward) direction from a modular form.

**References.** E. Hecke, *Über die Bestimmung Dirichletscher Reihen durch
ihre Funktionalgleichung*, Math. Ann. **112** (1936), 664–699.
The entire full-level formulation is given in [K. Conrad, *Modular Forms*,
§9, p. 36](https://ctnt-summer.math.uconn.edu/wp-content/uploads/sites/1632/2016/02/CTNTmodularforms.pdf#page=36).
See also the [Stanford converse theorem seminar, Lecture 1, Theorem 2](https://math.stanford.edu/~conrad/conversesem/Notes/L1.pdf).
