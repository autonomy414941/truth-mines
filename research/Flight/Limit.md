# Summing the visits and taking the stationary limit

Continue under the assumption that the outer cylinder has smaller rank than a maximal one. Use the travel cost $W$ of [Arrival](Arrival.md), the compact spatial core $C$ and the number of sheets counted with the normalized spatial volume of [Volume](Volume.md).

## 1. The sign and the sum

On $E$ away from the marks we have $W\ge0$, the local Lipschitz property,
$$
                      |dW|_g^2\ge0\quad\text{a.e.},\qquad
                      \Box_g W\le C_1
$$
in the weak sense. For $\lambda>0$ and in the open core set
$$
           m_\lambda(p)=\sum_{\pi(q)=p} e^{-\lambda W(q)} .
$$
This defines a stationary locally integrable function. Indeed the [polynomial volume bound](Volume.md) and summation over integer cost intervals give even a finite integral over the entire spatial core. Its definition as a density is the pushforward of $e^{-\lambda W}$ times the pulled back spacetime density.

We claim in the open core that
$$
                         \Box_g m_\lambda\ge-C_1\lambda m_\lambda . \tag{1}
$$
For a smooth convex nonincreasing function $h$ the weak chain rule gives
$$
 \Box_g h(W)=h'(W)\Box_g W+h''(W)|dW|_g^2\ge C_1 h'(W).
$$
Here $\Box_g W$ is a signed Radon measure locally, since its difference from a constant density has a sign. The formula follows by using $h'(W)$ times a smooth test function in the weak divergence identity. A compactly supported Lipschitz test is allowed by uniform smoothing with bounded gradients converging almost everywhere in local charts. Thus the right side makes sense without a twice differentiable arrival time.

First take $h$ equal to a smooth convex nondecreasing approximation of the positive part applied to $e^{-\lambda W}-e^{-\lambda R}$, viewing $h$ as a function of $W$. Use an approximation zero on negative arguments with derivative between zero and one, for instance average translates of the positive part by small positive offsets. Then $h$ is convex nonincreasing in $W$, vanishes for $W\ge R$, and $h'(W)\ge-\lambda e^{-\lambda W}$. For any compact subset of the base the part of this sublevel above it is compact in $E$ by [Arrival §1](Arrival.md#1-attainment-and-timelike-comparison). Thus the identity can be pushed forward by the local isometry, testing with pullbacks and a cutoff one near that compact sublevel over the support of the test. No derivative of this cutoff contributes. Pass to the positive part and then let $R\to\infty$ by dominated convergence on the base using the finite mass just proved. This proves (1) including at points where lifts may cease to exist. Direct termwise differentiation across the ends of inverse charts would require extra justification.

## 2. A nonzero measure limit

On the spatial core put
$$
                M_\lambda=\int_C m_\lambda\,d\nu,\qquad
                \mu_\lambda=M_\lambda^{-1}m_\lambda\,d\nu.
$$
The normalizing factor is bounded below for $0<\lambda\le1$ by a positive constant, since near a maximal mark there is a single sheet and its travel time is bounded on a fixed small collar. Near any smaller mark there are no sheets. These assertions hold uniformly in spatial collars by compactness of the cuts and stationarity.

Take $\lambda\downarrow0$ along a subsequence such that the probability measures on $C$ converge weakly and $M_\lambda^{-1}\to b$ for some $b\ge0$. In a collar of every maximal mark the normalized densities relative to $d\nu$ converge uniformly to $b$. In a collar of every smaller one they vanish. In particular the spatial limit has no measure concentrated on the marked cuts. Continue it to every complementary inner region by that region's constant collar value times $d\nu$, and by zero on the outer side. The marks here cut off separate inner ends and the one outer end. Multiply by $dt$ to obtain a stationary nonnegative Radon measure $\mu$ on $D$, interpreted as a scalar distribution by testing against functions using that measure. Its spatial mass on the core is one. Equation (1) gives
$$
                             \Box_g\mu\ge0
$$
in the open core by passage to the limit. It holds everywhere since the extension has constant density on full neighborhoods of all the marks and beyond them. In particular no derivative bound uniform in $\lambda$ at the marked cylinder is needed.

The nonnegative distribution $\Box_g\mu$ is a measure supported over a spatial compact set. It has to vanish. Take a smooth compactly supported spatial cutoff $\psi$, one on the core, with its derivative supported in the regions of constant density beyond the marks. Test against $\chi(t)\psi(x)$ for arbitrary nonnegative smooth compactly supported $\chi$. In the stationary divergence form with spacetime density $dt\,d\nu$ the terms with time derivatives integrate to zero. The remaining term integrates the spatial divergence
$$
                  \operatorname{div}_{\nu}\big((g^{ij})_{\rm spatial}d\psi\big)
$$
against the spatial measure, times $\int\chi\,dt$. The coefficients are those of the spatial block of the **spacetime inverse**. The vector field inside this divergence has compact support in regions of constant density, so the integral is zero. The test was one spatially on the support of $\Box_g\mu$. This proves
$$
                                \Box_g\mu=0 . \tag{2}
$$

## 3. Nonnegative weak waves cannot stay hidden from the end

A nonnegative measure solving (2) has local continuation of vanishing across every smooth timelike face. This part uses no hypothesis (L). If the measure vanishes on the side $f<0$, choose centered coordinates and $\phi=f+\epsilon|x|^2$ on a small box with $|d\phi|_g^2\ge c>0$. Test against $\zeta e^{-\tau\phi}$ using a nonnegative compactly supported cutoff equal to one near the point. The main term is
$$
 \int\zeta e^{-\tau\phi}\left(\tau^2 |d\phi|_g^2-\tau\Box_g\phi\right)d\mu .
$$
It is bounded below for large $\tau$ by $c\tau^2/2$ times the weighted mass. On the support of cutoff derivatives, $\phi$ is bounded below by some $c_0>0$ on the support of $\mu$. Those terms are $O((1+\tau)e^{-c_0\tau})$. Therefore the measure vanishes on a smaller neighborhood of the point, by considering $\phi<c_0/2$. The direction $\Box_g\mu\ge0$ alone would not have given this inference.

Now $\mu$ vanishes sufficiently far out. By [the end return-curve theorem](../TimelikeTubes/End.md#1-the-time-of-flight-argument), every timelike path from a sufficiently large end cylinder back to itself deforms into the end with endpoints free on that cylinder. The proof uses global hyperbolicity and [Chruściel–Galloway–Solis, Proposition 3.3](https://arxiv.org/abs/0808.3233). Along the reverse deformation vanishing in neighborhoods propagates by the [uniform timelike tube argument](../TimelikeTubes/Deformation.md#2-tube-lemma). Indeed the radius of a tube around a continuing path can be increased to a fixed positive bound for nearby paths. Its end disks lie in the known zero region, and the lateral faces are timelike for that common radius bound by the uniform timelike margin. At a supremum radius below the bound use the local continuation just proved and compactness. This gives the open and closed assertion in the deformation parameter. Piecewise smooth paths are handled by smoothing with uniform timelike margin as in that argument.

Every point is on such a return path by the domain of outer communications property. Hence $\mu=0$, contradicting the unit spatial mass in the core. This proves that a smaller rank at the outer cylinder is impossible.
