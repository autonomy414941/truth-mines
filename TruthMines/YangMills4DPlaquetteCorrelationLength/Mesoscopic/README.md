# Positive spectral weight and slow plaquette decay at weak coupling

The temporal correlation of a centered observable can have a plateau if the transfer
has more than one stationary state. Does the 4D Wilson plaquette still detect
arbitrarily slow dynamics at weak coupling after removing that plateau?

[Nonstationary rate](Decay.lean) answers this question for every $SU(N)$,
$N\ge 2$, and every even-time periodic thermodynamic limit. Its key input is
an [absolute counting law](Theorem.lean) for the spectral measure of this
particular local observable, in bands that exclude the entire stationary space.

## Model and result

Use the probability law proportional to $\exp(-\sum_p B_p)$ against product
Haar measure, with

$$
 B_p=\beta(1-\operatorname{Re}\operatorname{Tr}(U_p)/N),\qquad
 C_{\beta,\mu}(n)=\operatorname{Cov}_{\mu}(B_{0,12},B_{n e_0,12}).
$$

First take an arbitrary subsequential weak limit $\mu$ of growing periodic
tori at fixed $\beta$. Only time periods must be even. The spatial periods
can grow at different rates with arbitrary parity. These are the existing
`IsEvenTimePeriodicLimit` and `plaquetteAxialCorrelator`. Existence at every
coupling follows from `exists_evenTimePeriodicLimit` in
[PeriodicInfiniteVolumeLimit.lean](../PeriodicInfiniteVolumeLimit.lean).

Write $C=C_{\beta,\mu}$. For all sufficiently large $\beta$, uniformly over $\mu$,
[nonstationary_rate](Decay.lean) gives constants $c_N,K_N>0$ and the following
bounds, with [the precise limits](Decay.lean) in `DecayBound`.

$$
 B=K_N\left(\frac{\log\beta}{\beta^{1/48}}\right)^{2/15},
 \qquad 0\le a=\lim_{n\to\infty} C(n)\le B^8,
$$

$$
 C(n)-a \ \ge\ c_N\,\frac{e^{-Bn}}{(1+n)^8}>0 \quad(n\ge 0),
 \qquad 0\le \lim_{n\to\infty} -\frac{1}{n}\log(C(n)-a) \le B.
$$

Here $B$ tends to zero like $\beta^{-1/360}(\log\beta)^{2/15}$.
Time tends to infinity **before** the weak-coupling limit in the definition
of the rate. The pointwise inequality also applies far beyond the window
where a Gaussian approximation could directly resolve the signal.

The full connected correlation in Problem 5.1 is $C$ up to a fixed
normalization at a given coupling in this setting. Our rate uses the
stronger subtraction of $a$. When $a=0$ these rates agree. When $a>0$
the full rate is automatically zero, while the bounds here still control
the part of the observable that decays. We prove neither $a=0$ nor strict
positivity of the rate for a fixed $\beta$.

## Where the slow component comes from

Let $\nu_{\beta,\mu}$ be the scalar transfer measure of the actual
centered magnetic plaquette in the physical Osterwalder–Schrader space.
[`plaquette_moment`](TransferMeasure.lean) identifies its moments with
$C(n)$ for every $n$, including zero. Here $\lambda\in[0,1]$ is a one-step
transfer value and positive finite lattice energy is $-\log\lambda$ for
$0<\lambda<1$. In particular $a=\nu_{\beta,\mu}(\{1\})$.

Take any sequence $\beta\to\infty$, any choice of the above measures
at the corresponding nonnegative couplings and integer $r\to\infty$ with

$$
 r^{15}\delta^2\to0,\qquad \delta=\frac{\log\beta}{\beta^{1/48}}.
$$

[`Scale.power`](Scale.lean) includes $r=\lfloor\beta^c\rfloor$ for
$0<c<1/360$. Put $A_N=(N^2-1)/(2\pi^4)$. The spectral law holds for
every pair of fixed real endpoints $0\le u<v$.

$$
 r^8\,\nu_{\beta,\mu}\bigl([e^{-v/r},e^{-u/r})\bigr)
 \longrightarrow A_N\,\frac{v^8-u^8}{8!}>0.
$$

The right endpoint is open, even when $u=0$. This rules out explaining
the slow decay solely by an invariant component. The separate
[closed-cutoff formula](LowEnergy.lean) gives $r^8 a\to0$ at cutoff zero.
Neither limit asserts that the true spectral edge is of order $1/r$.

## Proof guide

1. **A common coupling.** The [tile construction](../TileEntropyAndGaussianCoupling.lean)
   exposes the existing Wilson and Gaussian samples. On the tile, $VV^*=P$ is
   the orthogonal projection onto box coboundaries and $Q$ is the restricted
   infinite-lattice Maxwell covariance. Since $0\le Q\le I$ and $PQ=Q$,
   $W=\sqrt Q\,V$ has $WW^*=Q$. The [row comparison](GaussianRestriction.lean)
   bounds the extra sum of squared errors by $\operatorname{tr}(P-Q)$,
   a surface term. A [single translation](SlidingCost.lean) works for any
   list of plaquettes, including repetitions and different orientations.
2. **Uniform integrability.** A [chessboard estimate](ExponentialMoment.lean)
   bounds products of $\exp(B_p)$ on even tori. For arbitrary periods a
   [small source](SoftSource.lean) and [gluing sixteen copies](Gluing.lean)
   transfer a one-site bound to all sufficiently large tori at fixed $\beta$.
   The side threshold can be exponential in $\beta$ for odd periods.
   Together with a [Gaussian tail](ColorTail.lean), a logarithmic cutoff
   converts the curvature comparison to a [joint squared energy cost](MeanSquare.lean)
   of at most $C_N\delta^2$ per observation on average.
3. **Test the whole list.** [`joint_limit`](Thermodynamic.lean) works on *any*
   growing periodic limit, without parity restrictions. The list is in an
   origin-anchored box with nonnegative coordinates and sides
   $2b_i\le\lfloor\beta^{1/24}\rfloor$. Its comparator is the field
   $Y_p=\frac12\sum_{j=1}^{N^2-1}G_j(p)^2$ for independent real Maxwell
   colours with covariance $Q$. For a Euclidean contraction $T$ of the list
   into a finite output vector, [`QuadraticTest`](QuadraticTests.lean) $F$,
   and $0<s\le1$, the error for $F\circ T$ is at most

   $$
   s\sum_j(1+\mathbb E[(TY)_j^2]) + C_N\,(\#\text{inputs})\,\delta^2/s.
   $$

   This includes unit Lipschitz tests for the sum metric and the product
   of two coordinates. This is an absolute estimate. The correlation at
   the full box size need not be resolved.
4. **Recover the unsmeared signal.** On two blocks of $m$ distinct
   plaquettes each, subtract the free mean and sum with coefficient $1/\sqrt m$.
   The [free variance](FreeBlock.lean) stays bounded because
   $\sum_q Q_{pq}^2\le Q_{pp}=1/2$. Taking $s=\sqrt m\,\delta\le1$
   shows that [averaging the $m^2$ connected correlations](Connected.lean)
   costs $O_N(\delta/\sqrt m)$ in absolute error. At $m=1$ this compares
   any pair with $(N^2-1)Q_{pq}^2/2$. Use two [time intervals](Axial.lean)
   with lags $d+i+j$, $0\le i,j<m$, taking $d=r$ and $d=r-2m$.
   The [choice](WindowChoice.lean) $m=1+\lfloor r\sqrt{r^{15}\delta^2}\rfloor$
   gives $m=o(r)$ and $r^8\delta/\sqrt m\to0$. Both averages have the
   same leading term by [free Fourier scaling](FreeScaling.lean).
   Time monotonicity squeezes the original correlation between them and yields
   [`axial_limit`](LimitLaw.lean), $r^8 C(r)\to A_N$.
5. **Count positive energies.** Under $\lambda\mapsto\lambda^r$ the finite
   measures $r^8\lambda^r\,d\nu$ converge weakly to $A_N$ times the image
   of a shape-eight, rate-one Gamma law by $E\mapsto e^{-E}$.
   [The moments](SpectralWindow.lean) are $A_N/(n+1)^8$. Upper and lower
   [continuous ramps](BandTests.lean) remove the delay at a fixed rescaled
   cutoff.
6. **Give a lower bound at every time.** For some fixed integer $j\ge1$
   and all sufficiently large $\beta$, each $j\le r\le R$, with
   $R=\lfloor1/(j\delta^{2/15})\rfloor$, has at least
   $A_N/(2\cdot 8!\,r^8)$ mass in energies $(0,1/r]$, and $r^8 a\le1$.
   Otherwise exceptions as $j\to\infty$ would form an admissible scale
   contradicting the limits above. This [uniform argument](Decay.lean)
   avoids applying the limit at a fixed multiple of the endpoint scale.
   Set $B=2j\delta^{2/15}\ge1/R$. Use $r=R$ for the plateau bound and
   the rate of the [restricted moments](RestrictedMoments.lean).
   For any $n$, the band at $r=\min(R,j+n)$ gives
   $C(n)-a\ge A_N e^{-n/r}/(2\cdot 8!\,r^8)$.
   Now $r\le j(n+1)$ and $n/r\le1+nB$ give the stated lower bound.

## External scope and nearby results

The target is the weak-coupling divergence in the second limit of
[Chatterjee, Problem 5.1, p. 9](https://arxiv.org/pdf/1803.01950#page=9),
in the periodic axial real-trace setting. Here $\beta$ is $N$ times the
coupling parameter in the unnormalized trace action. For $SU(2)$ the
trace is real. For $N\ge3$ only its real part occurs here. The question
in the source uses nearest plaquettes, general directions and finite-cube
limits. Those additional quantifiers and the fixed-coupling positivity
problem remain outside this theorem.

| Reference | Relevant comparison |
| --- | --- |
| [Earlier axial bound](https://hexagonmath.org/pdf/2612.05597v1#page=4), Theorems 1.3–1.5, [Lean](../Main.lean) | Pure 4D $SU(N)$, same even-time periodic limits. A one-sided covariance estimate gives $O_N(\beta^{-1/384}(\log\beta)^{35/32})$ for the rate of the full connected correlation. The bound permits a plateau carrying the whole near-unit signal. Here the weight is counted strictly away from transfer value one and the rate bound holds after plateau subtraction. |
| [Rémondière, v1.3](https://doi.org/10.5281/zenodo.24157182), [§12.1](https://zenodo.org/records/24157182/files/gap_vanishes_weak_coupling_v1_3.pdf#page=28) | For $SU(2)$, Proposition 9.4 removes the full $\pm1$ eigenspaces in a global bound. Corollary 9.6 uses a coupling-dependent observable on adjacent plaquettes. Neither gives spectral overlap for the individual elementary plaquette. Theorem 10.1 has a faster global power bound. We make no global rate record claim. |
| [Eriksson](https://doi.org/10.5281/zenodo.25234413) | Weak-coupling estimates for Langevin mixing and large-$N$ behavior involve a different evolution from the physical time transfer here. |
| [Time-axis formalization](https://github.com/adambetka2/solved-conjectures/blob/40c07c9159cd78b54599dd603886c8d86b17aa04/ym/notes/neon-plaquettes.md), §§2–5 | 4D $SU(2)$, anisotropy at strong coupling and an all-coupling axial limit along a prescribed periodic exhaustion. The weak-coupling divergence is left open there. |
| [Faria da Veiga and O'Carroll](https://arxiv.org/pdf/2205.07376#page=11), (32), [Theorem 4](https://arxiv.org/pdf/2205.07376#page=31) | Finite $U(N)$ and $SU(N)$ lattice bounds in dimensions two through four. The generating function involves $\operatorname{Im}\operatorname{Tr}(U_p-1)$. The observable here is the real energy, which is nontrivial even for $SU(2)$. |
| [Chatterjee](https://arxiv.org/abs/1602.01222) and [Brennecke](https://arxiv.org/abs/2511.07297) | Weak-coupling $U(N)$ free energy and its Maxwell contribution. The observable here is a separated connected correlation and its spectral measure. |
| [Gross](https://inspirehep.net/literature/200636) and [Driver](https://mathweb.ucsd.edu/~bdriver/DRIVER/Papers/Drivers_Papers/A1-U%281%29_4-Lattice.pdf#page=1) | Abelian continuum limits for 3D Villain $U(1)$ at fixed coupling and 4D $U(1)$ on the current sector at sufficiently large inverse coupling. |
| [Chatterjee, Theorem 3.2](https://arxiv.org/pdf/2401.10507#page=12) and [Rajasekaran, Yakir and Zhou](https://arxiv.org/abs/2603.24555) | Massive Gaussian limits in gauge–Higgs models. The pure Wilson measure here contains no Higgs field. |

The $r^{-8}$ behavior is a leading-order bare-lattice check relevant to
the short-distance requirement in
[Jaffe and Witten, §4](https://www.claymath.org/wp-content/uploads/2022/06/yangmills.pdf#page=6).
It supplies no running coupling, renormalized local operator or continuum
correlation. A physical mass gap would require control on a different
scale and a construction of the continuum theory.
