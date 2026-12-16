# Algebraic candidate isolation after the rational completion

Factor each reduced primitive eliminant over Z. For every irreducible
factor isolate its real roots in (0,1) with rational intervals, of
width at most 2^-20. The factor results are in algebraic-cert-0..3.
There are 40 such roots from 36 factors, with pairwise disjoint
isolating intervals. Every interval lies in (1/5,27/50). The least
degree of an irreducible factor with a root in this interval is 4.
Thus the rational harmonic conclusion extends to every positive
algebraic parameter s of degree <=3, subject to the same hypotheses.
Reciprocal substitution preserves algebraic degree, and s=1 is
already covered. These are *limiting signed-energy coincidence
candidates*, not six-body configurations, even when the original
Euler gap positivity check passes.

Reproduce the factor and interval certificates via

    for k in 0 1 2 3; do python algebraic-exception-audit.py "$k"; done

The main rational argument does not require factoring; its finite
field proof is independently exact and faster. These factorizations
use SymPy integer polynomial factorization and Sturm isolation.


## None of the 40 can be removed solely as an unphysical Euler gap

For each isolating interval, independently evaluate the indicated
energy equation at its two rational endpoints. The Euler gap ratio
is bracketed on the *positive* ray by a rational interval procedure:
the descending signs of the quintic coefficients are + + + - - -
and its constant and leading coefficients have opposite signs,
so there is exactly one positive root. Every interval decision
evaluates the quintic with exact Fraction arithmetic, and the
energy cube is evaluated on the resulting rational enclosure.
There is no floating-point decision in the endpoint tests.

    python exact-energy-crossings.py

This certifies opposite strict signs at the endpoints of all
40 disjoint intervals, with no same-sign or unresolved case.
Since the energy equation is continuous and all eliminant roots
are isolated, each interval's predicted root is an actual
limiting energy coincidence for the corresponding physical
three-body energy and one of the reduced signed magnitudes.
For the two-term cubes this implication is exact: writing the
signed real cube roots u,v of A,B with u>0 and |v|<u, the
nonreal alternatives (u+omega v)^3 have nonzero imaginary part
when v!=0, and if v=0 the unique possible cube is u^3. Thus
no real root is an artefact of cubing. This does *not* mean
the required six-body signed pole or an infinite physical
fibre exists at any of those values. Ruling them out requires
more than this complete limiting-energy comparison.
