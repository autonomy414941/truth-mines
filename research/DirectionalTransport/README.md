# Directional transport for compact failures of symmetry

## Result

Consider smooth stationary vacuum metrics in five spacetime dimensions, in the setting of [mean stress](../MeanStress/README.md). Thus $t$ is temporal, $T=\partial_t$ is Killing, the reference $g_0$ has a spatial torus of isometries, and the stationary and torus span is pointwise timelike on the compact domain. Use the domain, topology and fixed invariant compact $K$ there. Each metric $g$ has the same torus symmetry off $K$, with no requirement to agree with the reference there.

**Theorem.** Suppose the metrics tend to $g_0$ in $C^0$ with their first derivatives converging in bounded mean oscillation (BMO) as in [First derivatives](First.md). In particular $C^1$ convergence suffices, with no bounds on second derivatives. If the torus fails to extend for every metric of the sequence, the nonzero conserved measure $S$ of mean stress can be taken to be a moment of a **transported** positive measure $\mu$ on null directions.

More precisely, work over the spatial domain, identify covectors there with spacetime covectors annihilating $T$ and put
$$
                  p(x,\xi)=g_0^{ab}(x)\xi_a\xi_b .
$$
Represent rays by unit covectors in a fixed smooth invariant positive norm. The measure $\mu$ is finite, even under reversal of covectors, torus invariant, nonzero, compactly supported in the interior and carried by $p=0$. For any smooth spatially compactly supported symbol $b$ homogeneous of degree one in $\xi\ne0$ and any smooth contravariant test $A$,
$$
        \int \{p,b\}\,d\mu=0,\qquad
        \int A^{ab}S_{ab}\,dV_0
                    =\int A^{ab}\xi_a\xi_b\,d\mu .              \tag{1}
$$
Here $dV_0$ is the reference spacetime density per unit $t$. The bracket uses spatial cotangent coordinates, $\{p,b\}=\partial_\xi p\cdot\partial_x b-\partial_x p\cdot\partial_\xi b$. Both integrands on the right or in the transport equation have degree two. Changing the auxiliary unit section amounts to reweighting the measure.

In particular the torus extends for all sufficiently close metrics if **no** complete unparametrized zero-stationary-energy null ray of the reference stays in the domain, modulo time. More generally the angular period constraints of [mean stress](../MeanStress/Applications.md) need only be tested on transported measures. In the two-dimensional base case the zero trace period test now forces a null geodesic with constant base position, excluding cancellation between the forces on two different vertical null lines. See [Applications](Applications.md).

**Physical ring.** For the [closed trapped rectangle](../TurningPocket/Region.md) at $\nu=1/9,\lambda=667/1000$, write $F_\phi,F_\psi$ with the sign in [boundary spin](../BoundarySpin/README.md). If a sequence as above fails to continue both rotations, eventually $F_\phi<0<F_\psi$, and all limit points of
$$
                      -F_\psi/F_\phi
$$
lie in the interval $[a_*,a^*]$, with certified endpoints
$$
\begin{split}
    1.63201085309950 &<a_*<1.63201085309951 ,\\
    1.63339283067011 &<a^*<1.63339283067012 .
\end{split}
$$
The endpoints are sharp for trapping in the closed rectangle. This does not assert attainability by metric defects. A nonpositive trace period forces the **single** limiting ratio $a_*$ and a specified rank-one nilpotent limit for the normalized current matrix. There is also a two-sided comparison of the limiting displacement from $a_*$ with normalized base pressure. See [the proof](Ring.md) and [rational checks](ring.py).

## Proof and scope

* [First derivatives](First.md) reduces the hypothesis to an integrated cubic bound for the difference from a smooth invariant comparison. This accounts for possible much larger changes of the invariant part.
* [Commutator](Commutator.md) tests the actual Einstein equation against a skew first-order operator using its variational form. There is no derivative estimate on the coefficients of a linearized equation at the actual mean.
* [Transport](Transport.md) passes to a measure, using all principal constraints to reduce the matrix symbol to the null Hamiltonian. [Applications](Applications.md) and [Ring](Ring.md) compute the consequences.
* [Tests](Tests.md) discusses related work and what is checked.

This is a conditional paper result. The ring contains genuine trapped zero-energy null rays, including a constant-base ray at $a_*$. Transport alone does not eliminate their measures.
