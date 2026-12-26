# A weighted rigidity argument for several smooth degenerate rotating horizons

This is a paper submission for early mathematical review. There is no
claim of a completed global formalization.

**Theorem under review.** Let a smooth four-dimensional, one-ended,
asymptotically flat stationary vacuum exterior be I⁺-regular in the
sense of Chruściel–Costa, with nonempty future horizon. Assume each
rotating component has zero mean surface gravity. Then the exterior
is Kerr and the horizon is connected. No restriction on the number
of components, on nonrotating components, on the magnitude of the
rotation, on individual periods or on trapped rays is needed. More
generally the proposed proof allows rotating positive-mean components
if they satisfy (1) of weighted-multiple-horizons.md. That test is
open in general.

## Reading order

1. linear-dilaton-current.md §§1–3 gives the period-independent change
   of variables and conventions. The current in §§4–5 is not used.
2. weighted-electric.md gives the electric scalar curvature identity,
   the weighted lapse equation and the horizon estimate. Its §4 is
   an interim scope note. The next documents address the analytic
   questions left there, except the extra test in the rotating
   positive-gravity case.
3. electric-boundary-compact.md gives the boundary and exhaustion
   argument with one electric sign. Its final use of periods can be
   omitted.
4. weighted-multiple-horizons.md gives the graphs, the outer and
   inner geometry and the assembly. In §6 stop at vanishing of
   the two nonnegative squares.
5. electric-flat-equality.md finishes directly from those equalities
   and the parallel spinor. This replaces the appeal to an earlier
   vanishing-period rigidity argument.

## Supporting material

The connected-horizon.tex sections used here are the original product,
positive mass, end coordinates, proper-time estimate and f<1. The
light cone and all parts using a Harrison primitive are unnecessary.
The subcritical comparison metrics in stationary-penrose.md §§1–5
provide temporal coordinates on an arbitrary prescribed compact core.
The shifting formula in spectral-gauge-and-area.md is used at
nonrotating components. For convenience, to recover their estimate
apply the shift with Y=0. A negative principal eigenvalue at a
subcritical parameter gives a negative-expansion outward variation,
contradicting the first-arrival argument in connected-horizon.tex
§7, with the subcritical causal metrics in place of the charged
ones. Divide by the positive eigenfunction and integrate, exactly
as for the unshifted vacuum operator, keeping the additional
C_λ κ² term in the curvature integral. At f=0 the coefficient is
4λ+(8/3)λ³ψ². Let λ increase to one. This proves the numerical
inequality used in weighted-electric.md without a primitivity input.

For rotating components of zero mean gravity use #999 on the abstract
two-sided collar and the near-horizon limit as explained in
rotating-throat-revised.md §3. Its compact regularity subsection
provides further details of the tilted graph charts. The nonrotating
end estimates are included for comparison. For positive mean
rotating components only, see the local Killing collar argument of
komar-support.md §1 as qualified by mixed-collars-correction.md §1.
The remaining portions of those supporting papers are not hypotheses
of the new proof.
