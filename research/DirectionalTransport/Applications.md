# Consequences of the directional equation

Use (1) of [the theorem](README.md). A normalized measure has the support property in [Transport §3](Transport.md#3-support-along-rays), so a test involving a symbol on that support need only be checked on rays trapped in the specified compact. We record two examples.

## 1. Angular momentum

For a fixed torus generator $X$, the flux $F_X$ in the convention of [boundary spin](../BoundarySpin/README.md) satisfies
$$
            \lim E^{-2}F_X=2\int N_0^{-1}\xi(n_0)\xi(X)\,d\mu
                          =-2\int \xi^t \xi(X)\,d\mu .           \tag{15}
$$
This follows from the moment identity and $g_0^{-1}(dt)=-n_0/N_0$. A symbol $\{p,b\}$ can be added to the integrand at will. Thus if the resulting integrand is strictly positive on every stationary null ray trapped in $\overline D$, a nonpositive sign of $F_X$ ensures extension for all sufficiently close metrics. This covers the case where $X+\alpha T$ is timelike only on that trapping and not over the whole domain. It also allows positivity just on the measured directions there.

## 2. Orbit-volume period

In the product disc case with orthogonal reference of [mean stress](../MeanStress/Applications.md#2-a-matrix-of-periods) use $C$ for the same matrix of raised Killing periods. Its column index is a generator, and the upper row index refers to a coordinate one-form. One obtains
$$
    \lim E^{-2} C^B{}_A=-2\int \xi^B \xi_A\,d\mu,\qquad
    \lim E^{-2}\operatorname{tr} C=2\int \sigma^{ij}\xi_i\xi_j\,d\mu.
                                                                    \tag{16}
$$
Here $i,j$ are base indices and $\sigma$ is the Riemannian base metric of the reference. The first column of $C$ vanishes exactly. For orthogonally transitive collar data the trace is proportional to the period in (14) of mean stress.

If the normalized trace has nonpositive limit, both base momenta vanish on the entire support. These momenta stay zero under the flow, so for each remaining angular covector
$$
                Q(x,\xi_A)=0,\quad d_x Q(x,\xi_A)=0,\qquad
                         Q(x,\xi_A)=G^{AB}\xi_A\xi_B              \tag{17}
$$
by Hamilton's equations at $\xi_i=0$. The derivative keeps the angular covector fixed. In particular the two null lines at a base point cannot balance nonzero forces as in (15) of mean stress. If there are no constant-base stationary null orbits then $\operatorname{tr} C\le0$ ensures extension at sufficiently small distance, even if other trapping is present. If there is a single such base point and projective covector there, the limiting matrix in (16) is a nonzero rank-one matrix whose square is zero. Indeed it is a negative multiple of $(G^{-1}\xi)\otimes\xi$ at that point and the contraction is zero. Its $t$ row cannot vanish because $dt$ is temporal. These assertions only concern the normalized limiting matrix. A real nilpotent matrix need not itself vanish.
