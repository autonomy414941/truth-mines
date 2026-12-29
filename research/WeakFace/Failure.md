# What a failure on a weakly convex face would have to contain

Let $M$ be the closed spatial section in [Weight](Weight.md). Use a time orientation invariant by the stationary flow. The Lorentz metric $j_0=q_0^{-1}$ on the quotient inherits a time orientation from horizontal lifts since $T$ is spacelike. Assume the weak condition (W) of [the statement](README.md) on $M$.

Given a commuting Killing field on the negative collar, let $F\subset M$ consist of the points where it has no commuting Killing extension to a neighborhood. Equivalently use the Gaussian extension of [System §2](System.md#2-extending-a-commuting-germ-along-the-whole-cylinder) and ask where its deformation tensor fails to vanish on any collar neighborhood. Indeed any Killing extension must satisfy that same Gaussian initial value ODE. For comparison of two metrics one can instead use the analogous failure set for equality. Assume $F$ nonempty. It is compact. Let
$$
 E=\{(y,X):y\in F,\ |X|_{\rm aux}=1,\ X\text{ future},
       \ \xi=j_0(X,\cdot),\quad q_0(\xi)=q'_0(\xi)=0\}.
$$

**Necessary conditions.**

* There is a probability measure $\mu$ on $E$ with
$$
 \int_E\left[2(D^2_{j_0} f)(X,X)+q_0''(\xi)f(y)\right]\,d\mu\le0
                    \quad\text{for every smooth } f\ge0 . \tag{1}
$$
In particular $\int_E q_0''(\xi)\,d\mu\le0$.
* There is a possibly different probability measure $\nu$ on $E$ with
$$
                \int_E df(X)\,d\nu=0\quad\text{for every smooth } f . \tag{2}
$$
* There is a Lipschitz curve in $F$ defined on the entire real line, with velocity almost everywhere in the convex hull of $E_y$. It is future causal for $j_0$ with speed bounded below. Its two tails have infinite auxiliary length. In case there is just one tested future unit direction at each point in the projection of the support of $\nu$, this curve is $C^1$ and tangent to that null direction at every point.

The last assertion supplies a curve in the stationary quotient. It does not give a spacetime null geodesic, exclude curves with conjugate points or assert that the quotient is causal. The convex hull and the distinction between the two measures are important.

## 1. Localizing the speed test to the failure set

If a smooth $w>0$ on $M$ satisfies
$$
       2D^2_{j_0} w(X,X)+q''_0(\xi)w>0
$$
on $E$, the same strict inequality holds on the tested directions in a neighborhood of $F$ by compactness. Here and below an empty set of tested directions is allowed. Use [Lapse](Lapse.md) with a fixed spatial cutoff one near $F$ supported in that neighborhood. The original deformation and all differences in the system vanish on an open collar over every compact subset of $M\setminus F$. Coordinate changes fixing the face preserve this assertion after shrinking. Thus the extra spatial cutoff errors are zero for sufficiently small radial support, and the estimate applies just as on the closed face. For two metrics use the exact subtraction in [Patch §3](Patch.md#3-estimate-through-the-edge). This gives the contradiction $F=\varnothing$.

Consequently $E$ is nonempty. The image in $C(E)$ of smooth nonnegative $w$ by this displayed linear expression is a convex cone disjoint from the functions strictly positive on $E$. Indeed one could add a small positive constant to an admissible nonnegative $w$. Separation from the open cone gives a nonzero positive functional nonpositive on the image, proving (1) by Riesz representation and normalization. If there were a smooth $f$ with $df(X)>0$ on $E$, then $w=\exp(\lambda f)$ would pass the test for large $\lambda$ by the positive term $2\lambda^2 df(X)^2$ after division by $w$. Separate the linear subspace of such derivative evaluations for arbitrary $f$ from the strictly positive cone to get (2).

## 2. From a current to a complete curve

Embed $M$ smoothly in Euclidean space, using the induced auxiliary norm for convenience. A change of auxiliary normalization in (2) is absorbed by a positive bounded reweighting of the measure. Define the probability $m$ by projection of $\nu$, let $F_0=\operatorname{supp}m\subset F$, and define the vector measure $J$ by pushing down $X\,d\nu$. Then $|J|\le m$, and (2) applied to restrictions of test functions gives distributional divergence zero in the ambient Euclidean space.

Convolve $J,m$ with the positive normalized Gaussian kernel of variance $\epsilon^2$ to get $J_\epsilon,m_\epsilon$. The smooth field $v_\epsilon=J_\epsilon/m_\epsilon$ has norm at most one. Its complete flow preserves the probability density $m_\epsilon$, by $\operatorname{div}(m_\epsilon v_\epsilon)=0$ and the Jacobian equation. For each fixed time interval $[-L,L]$, average over initial points of this law. The expected integral of distance to $F_0$ on the interval is at most $C L\epsilon$, by invariance and the Gaussian convolution. Take $L$ through the positive integers and $\epsilon\to0$ with $L\epsilon\to0$. Select trajectories with this integral tending to zero. Since distance along them is 1-Lipschitz, on each bounded time interval they converge uniformly in distance to $F_0$. A subsequence converges locally uniformly to a Lipschitz curve $y$ in $F_0$ by compactness and equicontinuity.

For $z_\epsilon\to p\in F_0$, every limiting velocity $v_\epsilon(z_\epsilon)$ is in the convex hull of the fiber of $\operatorname{supp}\nu$ at $p$. Indeed each is a normalized Gaussian average. For any fixed $\delta>0$ the contribution from outside the $\delta$ ball around $p$ tends to zero exponentially relative to the contribution from the $\delta/4$ ball of positive $m$-mass. Use compactness of the support and let $\delta$ decrease. At a differentiability point of $y$, for any neighborhood of this compact convex hull, enlarged by a small Euclidean ball, the velocities along the approximating trajectories lie in the enlargement on a sufficiently short common interval about that point for all sufficiently large indices. Otherwise one could take intervals tending to zero and contradict the limiting-velocity assertion. Average, pass to the limit in the endpoints, and take difference quotients to prove the desired inclusion for $y'$.

A smooth covector field positive on future causal unit vectors exists by the time orientation. Its values there are bounded below uniformly by compactness. Thus no such convex hull contains zero, and each lies inside the future causal cone. This gives the speed bound. In the single-direction case compactness gives continuity of the unique unit direction on $F_0$, so the integral equation gives $C^1$ regularity. The transition to a different auxiliary metric, if needed, uses the same proof with ambient vector lengths uniformly bounded and the original normalized fibers.

The proof uses no assumption that the failure set has a smooth edge. In the closed-ray example of [Examples §1](Examples.md#1-a-persistent-closed-family-in-the-stationary-quotient) measures of the indicated types exist on the whole family of tangent directions, yet [Boost](Boost.md) proves uniqueness by a different argument.
