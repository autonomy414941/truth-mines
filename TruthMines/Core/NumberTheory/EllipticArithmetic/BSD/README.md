# Arithmetic comparisons for the number-field BSD quotient

The arithmetic objects are Mathlib's actual number-field Hasse–Weil Euler product,
the all-place continuous Galois-cohomological Sha kernel, the intrinsic adelic
Tamagawa measure, and the relative number-field canonical heights. The modules
do not assert the Birch and Swinnerton-Dyer conjecture. The quadratic
analytic comparison below derives the weak BSD two-out-of-three comparison from the
actual corrected Euler identity and arithmetic hypotheses, not the strong leading term.

## Classical comparisons

- **Model independence.** `bsdLeadingTerm_variableChange` and
  `strongBSD_variableChange_iff` (`ModelInvariance.lean`) prove independence
  from arbitrary rational Weierstrass coordinate transformations. This is
  a comparison of the entire arithmetic quantity, not just a change to the
  specification: local Euler polynomials, the product of the archimedean and nonarchimedean
  measure factors, relative height regulator, torsion and the all-place
  Sha kernel all agree. Each local factor scales by the local differential
  modulus, and the factors cancel globally by the product formula
  (Milne, *Arithmetic Duality Theorems*, I §7, p. 94). No global minimal
  equation is needed. The reusable cohomological coordinate-change comparison
  `pointShaEquiv_eqVariableChange` lives in
  [Selmer/PointModelChange.lean](../Selmer/PointModelChange.lean).
- **Restriction and quadratic decomposition.**
  [Selmer/ShaBaseChange.lean](../Selmer/ShaBaseChange.lean) proves
  `finite_pointSha_of_le`, constructs the actual restriction/corestriction
  maps `pointShaQuadraticSplit` and `pointShaQuadraticCombine`, proves both
  doubling identities, and derives finiteness and all odd torsion and
  odd-primary equivalences. `exists_quadraticSha_split` requires only the
  quadratic extension and elliptic curve. The cocycle formula is proved for
  the existing native transfer by Shapiro and the coefficient trace in
  [Cohomology/IndexTwoCorestriction.lean](../Cohomology/IndexTwoCorestriction.lean).
  The odd-prime rank consequence appears in K. Ono and M. Papanikolas,
  *Quadratic twists of modular forms and elliptic curves*,
  [Lemma 3.1, p. 9](https://uva.theopenscholar.com/files/ken-ono/files/068.pdf#page=9);
  here the additive equivalences hold on the actual Sha subgroups.
  See also Shiga, [Remark 4.10](https://arxiv.org/pdf/2411.12316#page=12)
  for the quadratic odd-torsion comparison over the rationals, and
  the finite extension restriction/corestriction argument in Milne,
  ADT I §7 (the finite-index annihilation uses the classical transfer
  identity; the actual locally trivial kernel and integral maps are proved here).
- **Degree-two isogenies.**
  [TwoIsogenyArithmetic.lean](../TwoIsogenyArithmetic.lean) proves
  `numberFieldNeronTateHeight_twoIsogenyHom`,
  `card_range_twoIsogenyKummerHom_mul_dual`,
  `mordellWeilRegulator_twoIsogeny_kummer`, and
  `finite_pointSha_twoIsogeny_iff`. These are canonical-height, dual Kummer
  index, regulator/torsion and genuine all-place Sha comparisons.
  The chosen nonzero rational two-torsion point is exactly the transported
  distinguished point in `exists_twoIsogeny_normalForm`;
  `exists_twoIsogenySha_of_rational_twoTorsion` identifies its genuine
  Vélu kernel and states both doubling identities for the named induced maps.
  See Silverman, *The Arithmetic of Elliptic Curves*, VIII §9 Proposition 9.1,
  Theorem 9.3 and X §4 Proposition 4.9 (the height normal form and degree-two
  descent). Milne, *Arithmetic Duality Theorems*, I Lemma 7.1(b), and the
  proof of I Theorem 7.3, supply the finiteness and index comparison context.
  The explicit maps also identify the odd-primary groups, not merely their
  finiteness.

- **Quadratic central-order and weak BSD descent.**
  [QuadraticAnalyticDescent.lean](QuadraticAnalyticDescent.lean) proves
  `actual_quadratic_euler_correction` and
  `actual_quadratic_central_order_continuation` and
  `actual_quadratic_central_order_eq` over arbitrary number fields and
  quadratic field extensions, with all denominator clearing internal
  (`QuadraticIntegralPresentation.lean`). The Euler correction is exhibited
  as a finite quotient over the explicit set of primes dividing twice the
  integral radicand or the integral discriminant, for models isomorphic
  to the caller's models; `exists_quadratic_central_order_presentation`
  supplies the presentation when it is not already given.
  `weakBSD_quadratic_synthesis`, `weakBSD_quadratic_cancel` and
  `weakBSD_quadratic_descent_of_rank_le_order` concern the analytic-rank
  clauses separately from Sha finiteness. Applications to Sha are
  `weakBSDAndFiniteSha_quadratic_synthesis`,
  `weakBSDAndFiniteSha_quadratic_cancel` (true two-out-of-three, including
  the construction of the missing meromorphic continuation by normalization
  of the quotient), and `weakBSDAndFiniteSha_quadratic_rankZero_descent`
  (requiring the two factor continuations holomorphic at one, as the
  rank-zero instance of the general one-sided order comparison).
  `WeakBSD` over abstract number fields follows the Core `StrongBSD`
  convention of global meromorphic continuation holomorphic at one, not
  the stronger entire-continuation and explicit-basis convention of `NumberFieldWeakBsdFor` in the
  CyclicCubicTwoPartBsd result.
  They use the existing exact Sha and Mordell–Weil comparisons together with
  the actual [quadratic Euler products](../LFunction/QuadraticBaseChange/README.md).
  The classical relation is Dokchitser,
  [*Notes on the Parity Conjecture*, §2.6 and §3](https://arxiv.org/pdf/1009.5389);
  Silverman, *The Arithmetic of Elliptic Curves*, 2nd ed., V Theorem 2.4
  and Appendix C §16 specify the finite-field zeta polynomial and L-series,
  and Exercise X.10.16 gives the rank comparison. The finite correction is
  an analytic unit at the central point; no equality of the strong-BSD
  leading term or all exceptional local factors is asserted.

## Normalizations and limits

The relative height pairing on the diagonal is twice the canonical height;
the intrinsic adelic measure includes the discriminant factor
`|disc F|^{-1/2}`. At complex places `complexInfiniteGauge` uses
`|ω ∧ ω̄|` (twice the period-lattice covolume); a convention multiplying this
measure by an additional two changes the total by `2^r₂(F)`. The vocabulary
`bsdLeadingTerm` uses `Nat.card` (zero for an infinite group), and
`StrongBSD` separately requires Sha finiteness. The meromorphic continuation
predicate requires holomorphy specifically at one; it does not assert entire
continuation.

J. W. S. Cassels, *Arithmetic on curves of genus 1. VIII. On conjectures
of Birch and Swinnerton-Dyer*, J. Reine Angew. Math. 217 (1965), 180–199,
[§1, equations (1.25)–(1.29)](https://doi.org/10.1515/crll.1965.217.180)
is the broader setting for the arithmetic comparisons. The local volume
relation (1.26), unconditional degree-two isogeny L-series equality,
and the uncorrected quadratic bad-prime equality are not proved here. The finite-group kernel/cokernel product identities are not the
individual dual-kernel pairing identification in Milne I §7, pp. 96–98. No
unproved classical theorem is assumed in the stated arithmetic comparisons.
