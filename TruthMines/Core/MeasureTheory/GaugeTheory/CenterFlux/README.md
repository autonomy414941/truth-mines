# Center twists and static fundamental charges on the Wilson torus

The target is the static-charge criterion in Appendix I.C of E. Tomboulis and
L. G. Yaffe, [*Finite temperature SU(2) lattice gauge theory*](https://inspirehep.net/literature/16018),
Commun. Math. Phys. **100** (1985), 313–341, equations (A1.8)–(A1.9).
We use the existing periodic four-dimensional SU(2) Wilson action, normalized
product Haar law and half trace. This is a formalization of an established
theorem, not a solution of confinement or the continuum mass-gap problem.

Write the reflection-axis period as `2M`, and let `d` be any other axis. A
time-like Polyakov line winds once around the *entire* period in direction
`d`. On a coclosed stack of (reflection-axis, `d`)-plaquettes fix the two
base coordinates and vary both transverse coordinates freely. Reverse the
sign of the fundamental Wilson character on exactly this stack. With twisted
and ordinary partition functions `Zminus` and `Z`, set
`F = (1 - Zminus / Z) / 2`. If `G(r)` denotes the two-point function of the
normalized Polyakov traces at axial separation `r`, the source bound reads

```
|G(r)|^(2M) ≤ (4 F)^r,     0 ≤ r ≤ M.
```

The power form includes zero correlations without defining a logarithm at
zero. At opposite planes the squared expectation is bounded by `4 F`, also
for different transverse base points. No infinite-volume or uniform weak
coupling estimate for `F` is claimed. The static-charge theorem concerns
the product of **two winding traces**; the related sharp inequality for the
trace of **one contractible rectangular Wilson loop** is a different statement
and is not asserted here.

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
3. [Correlator](Correlator.lean) and [GeometricBound](GeometricBound.lean):
   site and link reflections give positivity and the adjacent log-convexity
   inequalities for the true Polyakov two-point function. A finite geometric
   maximum principle interpolates between the endpoint and zero separation,
   without assuming a positive lower bound for any of the correlations.
4. [StaticQuark](StaticQuark.lean): the all-distance bound follows for every
   nonnegative coupling, every nonzero transverse period, and every even
   reflection period. No power-of-two restriction is used.
