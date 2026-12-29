# Smooth stationary waves in a trapped black-ring region

**Two counterexamples for the continuation step.** Use the exact Pomeransky–Sen'kov vacuum black ring $g$ with
$$
               \nu=1/9,\qquad \lambda=667/1000
$$
in the notation of [Durkee](https://arxiv.org/abs/0812.0235). The stationary and angular coordinates are $t$ and $\alpha=(\phi,\psi)$ and the base variables are $x,y$. Put $T=\partial_t$. Take the open exterior. All supports below are spatial, or equivalently invariant by $T$. They lie in a single compact region of principal torus orbits strictly inside the ergoregion and away from both the horizon and spatial infinity.

**A source-free scalar wave with a change of metric.** There are smooth stationary Lorentzian metrics $g_i$ converging to $g$ in $C^\infty$, equal to $g$ outside the indicated region, and nonzero smooth stationary real fields $f_i$ supported there with
$$
                         \Box_{g_i} f_i=0 .                        \tag{1}
$$
The metrics have exactly the same volume density, base block and vanishing mixed orbit-base block as $g$. The time differential $dt$ stays temporal. The entire algebra of global Killing fields commuting with $T$ for $g_i$ is **one-dimensional**. The horizon and end germs of the original rotations still exist on open collars. No $g_i$ is Ricci flat. In fact the stationary Einstein restriction is crucial to the distinction between this theorem and Hawking rigidity.

**A real scalar potential on the original ring.** With no change of $g$ there is a nonzero real stationary smooth $u$ and a real stationary smooth $V$, supported as above, with
$$
                         \Box_g u + V u=0 .                        \tag{2}
$$
Here the potential is freely chosen. Its size in the interior of the support is unrestricted.

For both constructions there is a compact disc $D$ in the base and a defining coordinate $s$ increasing from $\partial D$ into $D$. Write $W(s)$ for the unweighted $L^2$ norm of the respective solution on $0<s'<s$ including the three angular variables consisting of the boundary parameter and the two orbit angles. All metrics and coefficients are smooth through $s=0$. Uniformly near that boundary, for **every** fixed $l,N$ the error $g_i-g$ in (1), or $V$ in (2), has $C^l$ norm on $0<s'<s$ bounded by $C_{l,N} W(s)^N$. The constants and width may depend on the example. The solutions are nonzero arbitrarily close on the positive side. In particular $\Box_g f_i$ in (1) satisfies the same smallness estimate.

For any nondecreasing $A\ge1$ with
$$
                  \int_2^\infty\frac{dv}{v A(v)^{2/3}}<\infty      \tag{3}
$$
one can arrange in both examples
$$
         \|\partial_\alpha^{\beta} b\|_\infty\le
                         C^{n+1}n!\,A(n)^n,\quad n=|\beta|\ge1,   \tag{4}
$$
for the solution and for the error in the preceding paragraph. This includes every single logarithmic power strictly above $3/2$ and every Gevrey order strictly above one in the angles. The base dependence is smooth. The corresponding divergent case precludes such compact support by the [timelike directional estimate](../SharpFace/Regularity.md), since all regular defining levels in the base are timelike, and near each principal point a constant combination of $T$ and the two rotations is timelike. These directions are used as coordinate vectors and need not be symmetries of the deformed metric.

## Argument

* [Region](Region.md) verifies an analytic angular turning level bounding a disc in the actual ergoregion. The proof uses strict estimates on a rational rectangle. It works without a numerical approximation to a circular orbit.
* [Modes](Modes.md) constructs the exact real oscillations in a collar of this disc. Each mode is elliptic as a base equation. We solve a coercive Dirichlet problem up to the turning curve and use [Continuation](Continuation.md) to go through the curve. On the resulting oscillatory side one needs an **upper** bound only. The growth does not undo the exponential separation.
* [Switch](Switch.md) cancels the transition errors for (1) with a symmetric change to the angular inverse block. The cancellation is exact at all phases. A second change keeps the volume fixed. No modified density or potential remains in (1). The same section proves (2) by a different correction.
* [Interior](Interior.md) closes (1) on the disc with arbitrarily small smooth changes of metric by using finitely many ordinary elliptic modes and a localized positive eigenfunction of a last angular mode. [Geometry](Geometry.md) verifies the claims about the metrics and the rotation algebra and gives the angular bounds.
* [Checks](Checks.md) records comparisons and the scope of the Lean and exact arithmetic checks.

The [annular construction on flat spacetime](../SharpFace/README.md) explains the choice of scales. During each pair of transitions one of the modes passes its turning curve. An estimate that assumes both modes stay strictly evanescent throughout the overlap does not apply. Neither example establishes failure of vacuum continuation, or of scalar continuation on the original metric with zero potential. Both distinguish a smooth geometric problem from estimates that only use small coefficients or smallness relative to the solution at a timelike interface.
