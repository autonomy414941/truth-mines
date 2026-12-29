# Logarithmic regularity and two different continuation problems

These are conditional paper results for vacuum rigidity, with [a Lean proof of the growth comparison](Growth.lean) and [exact symbolic tests](check.py). They cover some nonquasianalytic classes. There is **no proof here for arbitrary smooth metrics**.

For $\beta\ge0$ write $\mathcal C_\beta$ for local derivative bounds $C^{j+1} j!\log(e+j)^{\beta j}$ in metric charts, as in [Regularity](Regularity.md). The range $\beta>1$ allows nontrivial smooth functions flat on a whole side. Neither the proofs nor the hypotheses identify a metric from its Taylor series in that range.

## Timelike faces

In a vacuum metric of class $\mathcal C_\beta$, $\beta\le3/2$, every Killing field on one side of a smooth timelike hypersurface extends near each contact. The statement also has a version requiring only a bound for repeated differentiation in one timelike coordinate of a curvature variation. This coordinate need not be the stationary one.

* [Estimate](Estimate.md) gives the more general wave and transport result with derivative loss $A(j)$ satisfying $\int^\infty ds/(sA(s)^{2/3})=\infty$ and the specified growth and monotonicity assumptions. The key step localizes interpolation at the residual logarithmic size of the weighted field. This replaces its full logarithmic norm cost $H$ by $H-\tau H'$ up to a controlled variance term.
* [Regularity](Regularity.md) verifies the normal extension and curvature operations, and gives an explicit local Ricci-flat null-front counterexample to removing the spacelike-normal requirement. The theorem is consistent with [Hörmander's Gevrey counterexamples](https://doi.org/10.4310/MRL.2000.v7.n5.a7), whose sufficient summability criterion for counterexamples includes logarithmic exponents above $2$. Compare the quasianalytic Holmgren results of [Fürdös](https://arxiv.org/abs/1805.11320) and [Fürdös–Nenning–Rainer–Schindl](https://arxiv.org/abs/1904.07634). The directional estimate here concerns bounds on the solution.

## A degenerate horizon

For a compact smooth nonexpanding horizon with stationary cuts, mean surface gravity zero, nontrivial rotation and non-gradient affine one-form, as in [Degenerate collar](../DegenerateCollar/README.md), the affine generator extends as a Killing field if the metric is of class $\mathcal C_\beta$, $\beta<3/2$, near the horizon. **No angular twist inequality is imposed.** This includes closed as well as dense rotation. For example the leading data giving transverse ratio $4/3$ on the [extremal ring](../DegenerateCollar/Examples.md) are allowed. No claim that a given smooth perturbation obeys the derivative bounds follows from agreement of leading data.

* [Cylinder](Cylinder.md) uses the stationary reduction for parallel-frame curvature and a linear weight in $s=-\log|\rho|$. It allows a loss in the single intrinsic Killing direction $K$ instead of requiring a favorable sign. It suffices to have rapid radial decay and the indicated bounds on cut Lie derivatives along $K$ of the curvature variation. There is an endpoint version with an extra smallness condition on the sequence of derivative bounds.
* [Affine](Affine.md) checks these bounds from metric regularity. It uses the smooth horizon jet result of [Chruściel, Theorem 1.3](https://arxiv.org/abs/2612.43415), the intrinsic field of [Dunajski–Lucietti](https://arxiv.org/abs/2306.17512), Killing transport of the formal jet along the horizon and an invariant choice of regular affine cuts. The cylindrical proof uses neither the character estimate of the smooth strict-twist argument nor a Diophantine condition.

## Global consequence in dimension five

Use the smooth stationary asymptotically flat globally hyperbolic vacuum exterior, stationary splitting, and end assumptions of [Timelike tubes](../TimelikeTubes/README.md). Suppose the metric locally satisfies $\mathcal C_{3/2}$ throughout the open exterior. Then **every commuting Killing germ in the sufficiently far end extends globally**. This follows immediately from the timelike result and [End §2](../TimelikeTubes/End.md). In particular one independent such germ yields a global effective isometric circle commuting with stationarity.

Alternatively mark a connected compact region of the spatial section as in that theorem. Require the following.

1. Its stationary boundary cylinders are timelike, one sufficiently far in the end. Each has an open neighborhood with locally constant dimension of the commuting Killing germs, and some cylinder has a commuting germ independent of the stationary field.
2. Every two-sided inextendible zero-stationary-energy null geodesic trapped spatially in this compact region has a conjugate pair.

Then the global circle exists. Indeed the timelike result supplies (L), and [Focusing](../TimelikeTubes/Focusing.md) gives the end germ. This version allows ordinary zero-energy trapping. Condition 2 holds for all balanced Pomeransky–Sen'kov exteriors and persists on each fixed compact region under sufficiently small stationary $C^2$ perturbation, as proved in [Rings](../TimelikeTubes/Rings.md) and [Index §3](../TimelikeTubes/Index.md). Condition 1 follows at a regular rotating nondegenerate generator collar with timelike generator just outside, or at the smooth [strict-twist collar](../DegenerateCollar/README.md) using the timelike span. At a degenerate collar of the present result, when $K$ belongs to the algebra of the closure torus of $S$, the following gives the same conclusion even without the twist inequality.

In normalized coordinates, if $K$ is in that algebra it acts by isometries throughout the collar. At each point of the fixed level $\rho=\epsilon$ use the Killing field $U-\epsilon K$, tangent to this level and commuting with $T$. Its squared norm there is
$$
 \epsilon^2\big(|K|^2-c\Gamma-2|K|^2+|K|^2+O(\epsilon)\big)
 =\epsilon^2(-c\Gamma+O(\epsilon)),
$$
strictly negative uniformly by compactness. The level is timelike, and local analyticity from a timelike Killing field gives the required locally constant germ dimension. The germ $U$ is independent of $T$ as the rotation is nontrivial. This membership of $K$ is automatic if $S$ has a two-dimensional closure torus. The joint closure of $S,K$ is a torus, and rank three is impossible by the transitive flat-section argument in [Degenerate collar](../DegenerateCollar/README.md). For periodic $S$ with an independent $K$ on the section, the cylinder theorem alone does not prove $K$ extends. Without a timelike span or another reason for germ regularity, one still needs the corresponding part of condition 1.

## Verification and limits

[Growth.lean](Growth.lean) uses a general nondecreasing cost $G$ and loss $D\ge1$, with $G$ here shifted by one relative to the two estimates. From
$$
 c\le G'(x)\big(1+D(x)^3(G(x)/x)^2\big)
$$
it proves $D(t)G(t)/t\ge\min(1,c/10)$ on the doubled half-line, and compares any primitive of $G(x)/x^2$ with a primitive of $1/(xD(x))$. It proves unboundedness of the former at $D(x)=\log x$. Constants in an upper bound for the loss can be absorbed by reducing $c$. This checks the endpoint growth mechanism. It does not formalize the PDE estimates, the geometric arguments or the prior rigidity inputs. The [Python checks](check.py) use exact symbolic arithmetic for the five-dimensional vacuum example, the two variance signs, the quadratic chain rule through order twelve and the cylindrical multiplier. No convergence inference uses sampling.

The remaining problems include smooth continuation through timelike faces with uncontrolled high derivatives, the unrestricted degenerate collar, and elimination of the trapped-ray obstruction or an alternative way to reach the end. No analytic regularity or derivative bounds of the strength used here have been deduced from the general stationary black-hole assumptions.
