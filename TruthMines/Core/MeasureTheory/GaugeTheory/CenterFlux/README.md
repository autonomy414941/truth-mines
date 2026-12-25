# Center twists and static fundamental charges on the Wilson torus

The target is the static-charge criterion in Appendix I.C of E. Tomboulis and
L. G. Yaffe, [*Finite temperature SU(2) lattice gauge theory*](https://inspirehep.net/literature/16018),
Commun. Math. Phys. **100** (1985), 313–341, equations (A1.8)–(A1.9).
We use the existing periodic four-dimensional SU(2) Wilson action, normalized
product Haar law and half trace. This is a formalization of an established
theorem, not a solution of confinement or the continuum mass-gap problem.

## Source and formal statement

Use separation axis `0` of period `2M`, winding axis `d ≠ 0` of period `L d`,
and two remaining transverse axes. Each Polyakov line winds once in direction
`d`. Reverse the fundamental Wilson character on the complete coclosed stack
of (0, `d`)-plaquettes with both base coordinates zero. If `Zminus` and `Z`
are the twisted and ordinary partition functions, write `F = (1 - Zminus/Z)/2`.
This is the *electric-sector weight* (the paper's exponential of minus the
electric free energy divided by temperature), not the free energy itself.
Moving the stack in the winding direction leaves `F` unchanged.

[Page 332, Appendix I.C](https://scispace.com/pdf/finite-temperature-su-2-lattice-gauge-theory-530spmhqyk.pdf#page=20)
bounds the two normalized winding traces at half the spatial period:
(A1.8) gives `G(M) ≤ 2 √F`. For `0 < r ≤ M`, (A1.9) states the free-energy
per separation is at least the electric free energy divided by `2M`, minus
the logarithmic correction `(T/M) log 2`. Substituting `G(r) = exp(-V(r)/T)`
gives the power form implemented here:

```
|G(r)|^(2M) ≤ (4 F)^r,     0 ≤ r ≤ M.
```

The power form also covers vanishing weights and correlations and the
trivial origin bound. No divisibility between the separation and the
period is required. For `r > 0` the bound improves on the elementary
unit bound only if `4F < 1`. Neither a uniform estimate for `F` nor
a continuum gap is proved. The direct SU(2) rectangle–flux inequality of Tomboulis and Yaffe,
recapitulated in [Kanazawa, Theorem 1](https://arxiv.org/abs/0808.3442),
instead bounds a *single* normalized trace by twice an area power of `F`;
it is not the two-Polyakov-trace theorem proved here.

## Proof architecture

1. [Twist](Twist.lean), [Insertion](Insertion.lean) and [Sheets](Sheets.lean):
   an explicit central translation of link variables transports the sheets
   and preserves the product Haar integral. The product identity for two
   sheets is used on disjoint stacks, not for the square of one local density.
2. [Electric](Electric.lean) and [Polyakov](Polyakov.lean): reflection exchanges
   the two stacks. A bounded boundary observable that is odd under the link
   change has zero twisted insertion against it. The reflected square of
   `1 - insertion` is exactly `4 F`. The first winding holonomy changes sign
   once and the holonomy on the opposite plane is untouched.
3. [Representative](Representative.lean) moves the sheet by an explicit central
   translation of the separation links to obtain the fixed zero-coordinate flux.
4. [Correlator](Correlator.lean) and [GeometricBound](GeometricBound.lean):
   site and link reflections give positivity and the adjacent log-convexity
   inequalities for the true Polyakov two-point function. A finite geometric
   maximum principle interpolates between the endpoint and zero separation,
   without assuming a positive lower bound for any of the correlations.
5. [StaticQuark](StaticQuark.lean): the all-distance bound follows for every
   nonnegative coupling, any nonzero periods off axis 0, and every even
   separation-axis period. No power-of-two restriction is used.

## Related formal work

[YMGap/TomboulisYaffe](https://github.com/latticedefect/ym_gap/blob/master/YMGap/TomboulisYaffe.lean)
bounds the normalized vortex and electric-sector weights on a different
lattice and states the single-rectangle inequality as a proposition. Those
sector bounds are not an all-distance estimate on the two winding
fundamental traces. No result about that external proposition is claimed.

[Eriksson, Theorem 1](https://airr.science/papers/ARR-2026-2AEFVB7NTX8XVA1F/)
relates twisted partition functions to electric-sector weights for general
rank. The observable bounded here instead is a two-point function of
fundamental winding traces at arbitrary finite separation.
