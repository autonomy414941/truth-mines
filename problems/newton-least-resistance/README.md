# Newton's problem of least resistance

Status: open

## Target

Determine the least Newtonian resistance over all convex bodies of
prescribed height M and unit disk base. In the formulation of
[Wachsmuth, §1](https://arxiv.org/pdf/2511.09177#page=2) and
[Colbrook list 245](https://github.com/MColbrook/AIM/blob/b2ec0fac559f532fc0ed04fce81deea0ce07c68b/problems/245-newton-minimum-resistance.md),
minimize J, the integral of 1/(1+|∇u|²), over concave functions with
values in [0,M] on the open disk.

**Published argument.** [Brock, Ferone and Kawohl (1996)](https://doi.org/10.1007/BF01261764)
prove a strict gain from breaking rotational symmetry. Conical
nonoptimality and infinite height are in
[Lokutsievskiy, Wachsmuth and Zelikin](https://doi.org/10.1007/s00526-021-02118-y).
I found no earlier matching small-height gap estimates. The full
problem of the optimal value and minimizing shapes remains open.

## Turn 1

**Lean.** [PR 720](https://github.com/tomato414941/truth-mines/pull/720),
NewtonResistance.SymmetryBreaking, short_body_bounds and
cubic_symmetry_gap. For 0<M≤10⁻⁹ the gain in the optimal value from
allowing nonradial profiles lies between πM³/10⁸ and 10πM³.
The unrestricted optimum lies in
[π(1−M+M²/2−10M³), π(1−M+M²/2)−πM³/10⁸].
Both statements are about the full infima, with no hypothesis of
attainment or regularity. All 27 modules passed compiled verification.

**Lean, lower bound.** Write p=|Du|, d=−Du(x)[x], and let v be the
nonincreasing envelope along each outward ray. The calibration
g(t)=(1/2−M+5M²)t+3t²/4 uses d≥p−u. Let D be the supremum of slopes
with d<p/4. One such supporting plane with p>D/2 forces v≤M−D/16
throughout an inner radius 1/8 ball, enough to offset the D² error.
Integrate one-sided differences of g(v) by dilation. This works
for M≤1/10000.

**Lean, comparison.** Parametrize M=L+L²/2. Pricing the radial drop at
(1−L)/2 bounds the saving π−J for radial profiles by
π(L−L³/3+4L⁴). Use a flat top and, on the rim d=r−(1−L)>0, height
M−d−d²/2+ε d(L−d) A(θ).
The factors are ±cos(nθ), ±sin(nθ) with n=ceil(5/L), ε=1/1000.
Telescoping unit complex powers gives uniform Taylor bounds proving
global concavity and identifying the gradient. Four-phase averaging
gives a saving ≥π(L−L³/3+ε²L³/8−24L⁴) for one phase.

## Next

**Argument to explore.** Determine whether the gap divided by M³
converges. A rim of thickness M and angular wavelength M suggests
a limiting strip problem. After subtracting the unit slope and
dividing the height correction by M², concavity constrains its
Hessian by the baseline curvature and the benefit is a difference
of two squared derivatives. A proof must allow moving flat-top
boundaries and thin singular layers. No limiting reduction is proved.


## Fixed-rim limiting functional
**Hand argument, not Lean.** Set M=L+L^2/2, x=(r-1+L)/L, y=theta/L. On the rim use u=M-Lx+L^2(-x^2/2+v(x,y)) with v zero at x=0,1, and a flat top. The Hessian tends uniformly to D^2v-I for smooth periodic v with uniform derivative bounds, and the resistance change from v=0 is L^3/4 times the integral of v_x^2-v_y^2 over x and the actual angle. Boundary contact with the paraboloidal upper support at y-v_y gives v_y^2<=2v+x(1-x) by weighing the two boundary inequalities by 1-x and x. Optimizing the resulting one-dimensional bound (v=x(1-x)/2) gives integral gain at most 1/4 with angular average, or resistance coefficient at most pi/8 for this fixed-rim functional, not all profiles.

For v=x(1-x)cos(k y)/8, k^2=30, the Hessian Frobenius norm is at most sqrt(241/4)/8<1. With n=floor(sqrt(30)/L) and k=Ln, the smooth profile is strictly concave on the rim for small L, joins the flat top with downward radial slope, and has the prescribed endpoints. The average coefficient gain is (k^2-10)/(240*64), tending to 1/768; integrating the actual angle gives pi/384. The v=0 savings are pi(L-L^3/3)+O(L^4), matching the radial upper bound from #720. Thus the whole radial-to-general gap has liminf divided by M^3 at least pi/384, if the hand expansion is audited. This is not existence of the limit. Next seek a sharp fixed-rim constant or a compactness/lower-bound argument covering moving top boundaries and profiles with no derivative control.


**Parabolic angular wave, hand proof.** A periodic piecewise-parabolic angular wave v=2x(1-x)g(y), with g=(y/ell)^2/2-1/24 on the centered period, improves the liminf of the entire radial-to-unrestricted gap divided by M^3 to 7 pi/1080. The Hessian margin on each period is verified by four rational corner conditions for ell^2>3/4; downward derivative jumps permit angular smoothing, and the explicit radial bound in #720 supplies the comparison. Fork checkpoint 4c46b00c, branch proof/newton-rim-parabolic; no new PR. The analytic argument is not machine checked. The next substantive target is an unrestricted sharp upper coefficient, requiring moving rim boundaries or compactness for optimizing sequences.
