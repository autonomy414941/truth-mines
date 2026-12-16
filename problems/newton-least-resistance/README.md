# Newton's problem of least resistance

Status: open

## Target

Determine the least Newtonian resistance over all convex bodies of
prescribed height M and unit disk base. In the formulation of
[Wachsmuth, Section 1](https://arxiv.org/pdf/2511.09177#page=2)
minimize the integral of 1/(1+|∇u|²) over all concave functions with
values in [0,M] on the open disk. The immediate aim is sharp
small-height asymptotics beyond the first-order perimeter estimate.

**Published argument.** Newton's body of revolution does not minimize
over this class (Brock, Ferone and Kawohl, 1996). Later results on
conical parts and infinite height are in
[Lokutsievskiy, Wachsmuth and Zelikin](https://doi.org/10.1007/s00526-021-02118-y).
Neither the general convex optimizer nor the optimal value is known.
A flat top with slope one at the rim gives π(1−M+M²/2). The tangent
bound p²/(1+p²) ≤ p/2 and the level perimeter bound give π(1−M).

**Argument to check.** Seek a matching second-order lower bound
with cubic error via a polynomial calibration g(u). Concavity gives
−x·∇u ≥ |∇u|−u. Replace u by its nonincreasing radial envelope
v(x)=sup{u(tx): t≥1, tx in disk}. Where −x·∇u>0 the envelope agrees
with u. Integrate the one-sided dilation differences of g(v) by
scaling the disk. Bad tangents with −x·∇u small compared with the
slope p force a deficit of order p in the envelope on a fixed ball,
which should absorb the possible loss of order p². No symmetry or
regularity of the optimizer should be assumed.

## Turn 1, stronger target

**Argument to check.** Determine the sharp order of the gain from
breaking rotational symmetry as M tends to zero. Brock, Ferone and
Kawohl prove a strict gain. Seek matching cubic bounds above and
below for the gap between the two optimal values. This would also
determine the unrestricted second-order expansion.

**Argument.** Use g(t)=(1/2−M+5M²)t+3t²/4. For p≥1/2 the exact
slack p/2−p²/(1+p²) absorbs the first-order error of the tangent
by completing the square. For normals making a small radial
projection, let D be the supremum of slopes with −x·∇u < p/4.
Then D≤2M. One such supporting plane of slope greater than D/2
forces v≤M−D/16 throughout a radius 1/8 ball in the interior.
Use this gain to absorb the possible D² loss. Integrate outward
finite differences of g(v) on a slightly shrunken disk and let
the shrinkage tend to zero.

**Argument.** Parametrize M=L+L²/2 and put R=1−L.
A radial dual bound compares r p²/(1+p²) with R p/2.
For explicit competitors set d=r−R and use the flat top M,
then M−d−d²/2 on the rim plus a perturbation
ε d(L−d) times one of ±cos(nθ), ±sin(nθ) with nL near 5.
The baseline is strongly concave on the rim. Taylor estimates
should leave convexity intact for small fixed ε. Averaging the
four objectives cancels first variations. The tangential square
term should outweigh the radial one, giving a cubic gain over
even the best radial profile.

**Lean (turn 1).** The unrestricted lower bound is checked in
NewtonResistance.LowerBound, theorem Admissible.lower_bound.
For every concave u on the open unit disk with values in [0,M],
M≤1/10000, J(u)≥π(1−M+M²/2−10M³). The interior deficit bound
and dilation integration above work with the total Fréchet
derivative, without any smoothness assumption. The next steps
are sharp radial comparison and the nonradial competitors.

**Lean (turn 1).** Admissible.radial_saving in NewtonResistance.RadialBound
proves B=π−J≤π(L−L³/3+4L⁴) for radial u at M=L+L²/2, L≤1/100.
Use a one-sided difference of the radial trace in the dual bound,
integrating over radii away from a vanishing boundary layer.
For the rim perturbation the selected scalar is ε=1/1000, and
5≤nL≤6. Plan to control the angular Taylor remainder by telescoping
the nth power of the unit complex ratio between the two directions.
