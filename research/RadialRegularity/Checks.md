# Scope, tests and examples

## Flat functions

There are flat nonzero arrays satisfying (1) for $A(j)=\log(e+j)^{3/2}$. Take
$$
       a(\rho)=\exp(-\exp(\rho^{-2}))\quad (\rho>0)
$$
and zero on the other side, multiplied by a smooth fixed cut tensor of zero torus average. For small $\rho$ and $|z-\rho|\le c\rho^3$ we have $|z^{-2}-\rho^{-2}|\le Cc$ by integration on the line segment. Choosing $c$ small gives $\operatorname{Re}\exp(z^{-2})\ge c_0\exp(\rho^{-2})$. Cauchy's inequality then gives
$$
 |a^{(j)}(\rho)|\le j! c^{-j} v^{3j/2}\exp(-c_0 e^v),\qquad v=\rho^{-2}.
$$
At each order the right side tends to zero as $v\to\infty$. Its maximum over $v\ge1$ is bounded by $j! C^{j+1} \log(e+j)^{3j/2}$, since the variable part decreases for $v\ge C_1\log(e+j)$. This verifies the claim.

In contrast, even the larger logarithm times iterated logarithm in (18) cannot include $a(\rho)=\exp(-1/\rho)$ extended by zero. If it did, use (10) with $j=\lceil\rho^{-2}\rceil$ and $A(j)\le j^{1/4}$ for large $j$. This would give $a(\rho)\le C\rho^{-1/2}(C_1\sqrt\rho)^j$, impossible as $\rho\downarrow0$. For a nonzero cut factor of zero torus average these are actual tests of the projected derivative hypothesis as a bound on arrays. Neither example is asserted to arise as the curvature defect of a vacuum metric.

A radius-independent angular norm bound would not give the proof of (17). In the estimate (14) the derivatives $\rho^j\partial_\rho^j$ pay a cost involving $\rho A_t$. The $1$ in $1+\rho_I A_t$ covers the lower derivative terms. In (16) the same $A_t$ controls the average log radius. This is why dropping $\rho_I$ before (15) could lose the endpoint. A check at a model borderline profile is $Q(t)\asymp\log\log t$, $G(t)/t\asymp1/\log t$. The lower bound with **no** exponential factor on the right of (17) would be compatible with the single logarithmic endpoint for this profile.

## Earlier results and counterexamples

* The smooth horizon construction and formal jets use [Chruściel, Theorem 1.3](https://arxiv.org/abs/2612.43415), [Dunajski–Lucietti](https://arxiv.org/abs/2306.17512) and the angular jet analysis of [Zhou, §2](https://arxiv.org/abs/2611.11495) as detailed in [Intrinsic jets](../IntrinsicJets/README.md). The existence of a commuting affine generator to all orders is essential here. Taylor vanishing of the noninvariant part by itself would not settle the collar.
* The [critical comparison](../Critical/README.md) and the [dense comparison](../Dense/README.md) give radial constraint estimates in this gauge. We only take the source bounds and the symmetric form. For instance the [extreme ring](../DegenerateCollar/Examples.md) has the unfavorable leading sign. For such data $\mathcal Q$ need not be positive. In (3) of Cylinder the entire negative $K$ term is kept and its cost is handled by a real energy pairing. No strict or borderline angular test is imported.
* A wave with a smooth freely chosen coefficient is a different problem. In particular the adverse-sign examples discussed in [Degenerate collar](../DegenerateCollar/README.md) and the flat null front in [Regularity §3](../LogarithmicContinuation/Regularity.md#3-a-genuine-nonanalytic-class-and-the-role-of-the-normal) do not give vacuum counterexamples to the rotating theorem in the stated geometry with (1). The null front is a reminder that the timelike continuation statement used for the application requires a spacelike normal.

## Verification

[Delayed.lean](Delayed.lean) verifies the scalar cubic gain, the pointwise delay inequality and the finite-interval primitive bound. In the first result take $d^3=1+D_0^2$, so $1\le d\le C D_0^{2/3}$ by (16). For the third result use a primitive $P$ of $w$ and take $F'$ to be $w(x-a)\min(1,q'(x))$, continuous here. The square bracket $w+b(F+P-P(\cdot-a))$ in the argument has nonpositive derivative. The theorem applies without differentiating $A$.

[check.py](check.py) tests the tidal equation from full metric two-jets in normalized coordinates with nonconstant transverse scale, the noncommuting inverse-product difference for (9), scalar commutator and cancellation identities, the Euler power formula through order 22, and the tilt formulas on an exact finite distribution. Run it with Python and SymPy. All tests use exact arithmetic. The geometric and PDE results are paper proofs. The Lean checks concern real-variable comparison only and no black-hole theorem is claimed to be formalized.
