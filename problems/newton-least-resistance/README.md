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
