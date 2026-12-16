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
