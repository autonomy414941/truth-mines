# Quadratic base-change Hasse–Weil Euler products

The classical quadratic twist relation is stated in Tim Dokchitser, *Notes on
the Parity Conjecture*, §2.6, pp. 14–15, with the local Euler factors and
Artin formalism in §3, Definition 3.4 and the following identities
([arXiv:1009.5389v2](https://arxiv.org/pdf/1009.5389)).
The good-reduction polynomial and its L-series interpretation are
classical in J. H. Silverman, *The Arithmetic of Elliptic Curves*, 2nd ed.,
GTM 106, V Theorem 2.4 and Appendix C §16.
Here we establish the central-order consequence using the actual Mathlib
Hasse–Weil L-series and a direct finite-field argument. We do not assume the
quadratic L-series factorization or an abstract Frobenius trace recurrence.

- `QuadraticFiniteFieldEuler` proves the degree-two point-count identity
  using the genuine anti-invariant twist points and Lang's trace surjection.
- `quadratic_prime_split_or_inert` (`Arith/Prime/QuadraticSplitting.lean`, namespace
  `TruthMines.Core.NumberTheory.Arith`) proves the actual splitting and
  residue degrees away from twice the radicand.
- `QuadraticLocalEulerBridge`, `QuadraticResidueEulerCases` and
  `quadratic_goodLocalEuler_product` (`QuadraticGoodPrimeEuler.lean`) identify the
  completion-local polynomials with the genuine residue-field curve and
  establish the factorization at every prime outside the explicitly finite
  set dividing twice the radicand or the integral discriminant. The already
  proved integral-good-reduction comparison is shared through
  `LocalMinimalPolynomials`.
- `QuadraticGlobalEulerProduct` regroups the absolutely convergent actual
  Euler product over finite-place fibers; the exceptional finite factors
  have meromorphic continuations and are analytic nonzero on Re(s)>1/2
  by `FinitePlaceAnalyticUnit`.
- `quadratic_corrected_hasseWeil_product` (`QuadraticCorrectedContinuation.lean`)
  gives the integral-model Euler identity with explicit finite correction.
  The general `BSD.actual_quadratic_central_order_continuation`
  (`BSD/QuadraticAnalyticDescent.lean`) constructs the actual continuation
  from the two factors holomorphic at one and proves the exact sum of
  their central orders for any caller's quadratic presentation over
  abstract number fields. `BSD.actual_quadratic_euler_correction` exhibits
  the finite Euler quotient and the coordinate isomorphisms to its
  integral models.

The result is the classical central-order identity and does not claim the
uncorrected equality at all exceptional primes. The finite correction is
explicit and is proved to be an analytic unit at one, which is sufficient
for the analytic rank and weak BSD comparisons. It is not a leading-term
identity for strong BSD. See [BSD](../../BSD/README.md) for the arithmetic
descent, internal integral scaling and all-rank cancellation theorems.
The general cancellation theorem constructs the missing continuation as
a normalized quotient, rather than assuming it.
