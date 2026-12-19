# Scale-Critical $s = 3/2$ Dynamical Vacuum Trapped-Surface Formation and 4D Weak Cosmic Censorship Coexistence

This directory formalizes two pure Lean 4 theorem suites in 4D Lorentzian Einstein vacuum gravity
($\operatorname{Ric}^{(4)}(g^{(4)}) = 0$):

1. **Resolution of Jonathan Luk's ICM Problem 4.6 at the scale-critical regularity $s = 3/2$**
   (*Singularities in general relativity*, corrected ICM survey © 2025, Section 4, Problem 4.6,
   p. 16; see also Jonathan Luk and Georgios Moschidis, *On the non-existence of trapped surfaces
   under low-regularity bounds*, *Pure Appl. Math. Q.* **20** (2024), no. 4, 1463–1504,
   [`arXiv:2204.09855v3`](https://arxiv.org/abs/2204.09855), Section 2, Problems 2.1(2) and 2.2) in
   the asymptotically flat local-$H^{3/2}$ and global homogeneous-plus-Bartnik-weighted regime:
   dynamical formation of smooth compact embedded trapped $2$-surfaces (and finite-proper-time 4D
   Kretschmann curvature blowup $K^{(4)} \to +\infty$) inside the exact 4D vacuum causal future
   domain of dependence $\mathcal{D}^+(B(0, r_{\mathrm{core}}))$ of globally $C^\infty$ smooth,
   asymptotically flat 3D Einstein vacuum initial data $(\mathbb{R}^3, g_0, k_0)$ that contain
   **no** compact embedded $C^2$ trapped $2$-surface of *any* topology, genus, or geometry at
   $t = 0$ (`∀ S : ClosedSurface3, ¬ IsTrappedSurface3 g₀ k₀ S Set.univ`) and have arbitrarily
   small positive ADM mass $0 < m_{\mathrm{ADM}} < \varepsilon$ and arbitrarily small critical
   $s = 3/2$ norms.
2. **4D Lorentzian Einstein vacuum coexistence of Christodoulou future null infinity ($\mathcal{I}^+$)
   completeness, interior trapped $2$-surfaces, Kretschmann curvature-singularity geodesic
   incompleteness, and event-horizon causal censorship** on the horizon-penetrating Cartesian
   Kerr–Schild spacetime of matching positive mass parameter $M = m_{\mathrm{ADM}} > 0$
   (`coexistence_interior_trapping_censorship_and_complete_null_infinity4` and
   `weak_cosmic_censorship_coexistence_and_critical_collapse4`).

## Background and Statement Fidelity

In [`arXiv:2204.09855v3`](https://arxiv.org/abs/2204.09855) (Theorem 1.1), Luk and Moschidis proved
that smallness of $(g - g_0, k - k_0)$ in the critical Besov space
$B^{3/2}_{2,1}(\Omega) \times B^{1/2}_{2,1}(\Omega)$ rules out smooth compact embedded trapped
$2$-surfaces on $\Omega \subseteq \mathbb{R}^3$. Earlier work in
`TruthMines/VacuumTrappedSurfaces` (`PR #832` and `PR #844`) constructed 3D Einstein vacuum initial
data $(g, k)$ on $\mathbb{R}^3$ arbitrarily small at $s = 3/2$ that *already* contain a trapped
round $2$-sphere on the initial slice $t = 0$.

By contrast, **Luk's ICM Problem 4.6** (p. 16) asks specifically for *dynamical* trapped-surface
formation from *initially non-trapped* low-regularity vacuum data:

> "Is it possible to dynamically form a trapped surface with localized initial data that are small
> in $H^s$ for some $s \in [\frac{3}{2}, 2)$?"

Answering this dynamically requires three ingredients beyond static $t = 0$ initial-data
constructions:

1. **Global absence of trapped surfaces of arbitrary topology at $t = 0$**: Because the static
   flat-Kasner seed $(I_3, \operatorname{diag}(-2, -2, 1))$ on $\{\|y\| \le 21/10\}$ already admits
   trapped round spheres of radius $r > 2$ (`trappedRadiusNeck n = (41/20) / \mu_n`), a genuinely
   dynamical construction must depress the core Kasner extrinsic-curvature amplitude to
   $\alpha_0 = 12/25 < 1/2$ (pushing the flat-Kasner trapping threshold out to $r = 25/12 \approx 2.0833$,
   while initiating the nonlinear radial vacuum constraint ODE transition already at $r_0 = 21/10 = 2.1$
   before isotropic round spheres can trap) *and* rule out **non-spherical, off-center, and
   arbitrary-genus** compact embedded $C^2$ closed $2$-surfaces $S \subset \mathbb{R}^3$ across the
   core, all $47$ smooth staircase transitions, all $221$ nonlinear ODE segments, the asymptotic
   exterior, and every logarithmic neck compression $(\Phi_n^* g_{\mathrm{seed}}, \Phi_n^* k_{\mathrm{seed}})$.
   We accomplish this via a globally continuous punctured-domain rational level-set barrier
   $$\Phi(y) = \|y\|^2 \bigl(A(z) + \alpha_1(\|y\|^2) B(z) + \alpha_2(\|y\|^2) D(z)\bigr), \qquad z = \frac{y_2^2}{\|y\|^2} \in [0, 1],$$
   with $\alpha_1(Q) = \frac{2 Q}{2 Q + 9}$ and $\alpha_2(Q) = \frac{Q}{Q + 900}$, satisfying the
   strict elliptic/extrinsic barrier inequality
   $$\operatorname{tr}_{T\Phi} k_{\mathrm{seed}}(y) + H_{g_{\mathrm{seed}}}[\Phi](y) > 0 \qquad (\forall y \in \mathbb{R}^3 \setminus \{0\}),$$
   together with neck-diffeomorphism pullback and homothety invariance of the barrier inequality
   (`no_trapped_surface_gNeck_kNeck_of_punctured_barrier3`) and the second-order tangential maximum
   principle at $\arg\max_{S} (\Phi \circ \Psi_n) > 0$.
2. **Exact 4D Lorentzian Einstein vacuum evolution over the active causal domain of dependence**:
   On the compressed inner core ball $B(0, r_{\mathrm{core}}) = B(0, \frac{126}{125} r_{0,n}) \subset B(0, 1)$
   (where $r_{0,n} = \frac{25/12}{\mu_n}$ and $c_n = \lambda_{\mathrm{core}, n} = \mu_n / \lambda_{\mathrm{neck}, n}$),
   the initial data $(g_0, k_0) = (\mathtt{gNeck}\;n\;g_{\mathrm{seed}}, \mathtt{kNeck}\;n\;k_{\mathrm{seed}})$
   coincide identically with the synchronous `3 + 1` Cauchy data induced at $t = 0$ by the 4D
   axisymmetric Kasner spacetime
   $$g^{(4)} = c_n^2 \Bigl(-dt^2 + u(t)^4 (dx_1^2 + dx_2^2) + u(t)^{-2} dx_3^2\Bigr), \qquad u(t) = \left(1 - \frac{3 t}{r_{0,n}}\right)^{1/3}, \quad t < T_n := \frac{r_{0,n}}{3}.$$
   We prove from coordinate first principles that $\operatorname{Ric}^{(4)}(g^{(4)}) = 0$ on
   $\{t < T_n\}$, establish the sharp 3D anisotropic backward light-cone bound
   $\|\gamma(b)_{\mathrm{spatial}} - \gamma(a)_{\mathrm{spatial}}\| \le r_{0,n}(1 - u(\gamma(b)_0)) < r_{0,n}$
   (`causal_domainOfDependence_kasner_sharp`), and show that the entire inner spacetime cylinder
   $[0, T_n) \times B(0, \delta_n)$ ($\delta_n = \frac{1}{125} r_{0,n}$, since
   $\frac{1}{125} r_{0,n} + r_{0,n} = \frac{126}{125} r_{0,n} = r_{\mathrm{core}}$) lies strictly
   inside the causal future domain of dependence $\mathcal{D}^+(B(0, r_{\mathrm{core}}))$.
3. **Dynamical oblate-ellipsoid trapping prior to curvature blowup**:
   Although round spheres require radius $> r_{0,n}$ at $t = 0$, the anisotropic Kasner contraction
   along $(x_1, x_2)$ vs. expansion along $x_3$ dynamically forms smooth compact embedded trapped
   oblate $2$-ellipsoids
   $$S_t = \left\{x \in \mathbb{R}^3 : u(t)^4 (x_1^2 + x_2^2) + u(t)^{-2} x_3^2 = \bigl(7 (T_n - t)\bigr)^2\right\} \subset B(0, \delta_n)$$
   for every $t \in [t_{\delta, n}, T_n)$ (`dynamical_trapped_surface_emergence_kasner4`), strictly
   inside $\mathcal{D}^+(B(0, r_{\mathrm{core}}))$ and prior to the finite-proper-time 4D
   Kretschmann curvature singularity
   $$K^{(4)}(g^{(4)})(t, x) = \frac{64}{27 c_n^4 (T_n - t)^4} \xrightarrow{t \to T_n^-} +\infty.$$

### Scope Notes on Norms and Global 4D Weak Cosmic Censorship

- **Asymptotically flat norm at $s = 3/2$**: As in `TruthMines/VacuumTrappedSurfaces`, any 3D
  Einstein vacuum initial data on $\mathbb{R}^3$ with positive ADM mass $m_{\mathrm{ADM}} > 0$ in
  asymptotically Schwarzschild coordinates carry the $O(\|x\|^{-1})$ spatial monopole tail
  $(2 m_{\mathrm{ADM}} / \|x\|)(x_i x_j / \|x\|^2) \notin L^2(\mathbb{R}^3)$. Accordingly, Theorem 1
  (`dynamical_vacuum_trapped_surface_formation_critical_s32`) proves simultaneous smallness $< \varepsilon$
  in the local inhomogeneous open-ball norm $H^{3/2}(B(0, 1)) \times H^{1/2}(B(0, 1))$ containing
  the entire collapse region $B(0, r_{\mathrm{core}}) \subset B(0, 1)$ *and* in the global
  asymptotically flat hybrid norm
  $(\dot{H}^1(\mathbb{R}^3) \cap \dot{H}^{3/2}(\mathbb{R}^3) \cap W^{1,2}_{-\tau}(\mathbb{R}^3)) \times H^{1/2}(\mathbb{R}^3)$
  for every Bartnik weight $\tau \in (1/2, 1)$, together with $0 < m_{\mathrm{ADM}} < \varepsilon$.
  Cutting off the $O(\|x\|^{-1})$ monopole tail into compactly supported or unweighted inhomogeneous
  $H^{3/2}(\mathbb{R}^3)$ initial data on all of $\mathbb{R}^3$ would require Corvino–Schoen /
  Carlotto–Schoen exterior vacuum gluing at $s = 3/2$, which is not formalized here.
- **Causal domain of dependence vs. global 4D Weak Cosmic Censorship**: Theorem 1 constructs the
  exact 4D Lorentzian Einstein vacuum development $g^{(4)}$ over the causal future domain of
  dependence $\mathcal{D}^+(B(0, r_{\mathrm{core}}))$ where trapped surfaces and the $K^{(4)} \to +\infty$
  curvature singularity dynamically form (by Choquet-Bruhat local uniqueness, any maximal globally
  hyperbolic vacuum development of $(\mathbb{R}^3, g_0, k_0)$ agrees isometrically with $g^{(4)}$ on
  $\mathcal{D}^+(B(0, r_{\mathrm{core}}))$). Theorem 2 pairs this interior critical-collapse
  development with our first-principles 4D horizon-penetrating Kerr–Schild theorem at the same mass
  parameter $M = m_{\mathrm{ADM}} > 0$, proving in pure Lean 4 that 4D Einstein vacuum gravity
  simultaneously admits Christodoulou-complete future null infinity $\mathcal{I}^+$ in the exterior
  $\{\|x\| > 2 m_{\mathrm{ADM}}\}$ alongside horizon-censored interior trapped $2$-surfaces and
  finite-affine-time $K^{(4)} \to +\infty$ null geodesic incompleteness. The general-data 4D Weak
  Cosmic Censorship Conjecture (proving global $\mathcal{I}^+$ completeness of the maximal globally
  hyperbolic development for generic asymptotically flat vacuum data, or evolutionary gluing of the
  neck transition region of $(g_0, k_0)$ to a single global $\mathcal{I}^+$-complete exterior)
  remains open.

## Module Layout

1. **`Spacetime4D.lean`** — First-principles 4D Lorentzian differential geometry on $\mathbb{R}^{1+3}$:
   `IsLorentzianMetric4`, `christoffel4`, `riemann4`, `ricci4`, `kretschmann4`,
   `SatisfiesEinsteinVacuum4`, causal/timelike/null geodesics, synchronous `3 + 1` Cauchy data
   induction (`InducesSynchronousData3`), Christodoulou future null infinity completeness along
   outgoing null generators (`HasCompleteFutureNullInfinityAlongGenerator4`), and non-vacuity on 4D
   Minkowski spacetime.
2. **`KasnerDomainOfDependence.lean`** — Exact 4D axisymmetric Kasner vacuum spacetime
   `kasnerMetric4 c T` ($\operatorname{Ric}^{(4)} = 0$), exact Kretschmann scalar
   $64 / (27 c^4 (T - t)^4)$, synchronous `3 + 1` initial-data matching, future-incomplete unit
   timelike comoving geodesics, and sharp 3D backward light-cone domain-of-dependence containment
   (`causal_domainOfDependence_kasner_sharp`).
3. **`TrappedSurfaceBarrier.lean`** — Second-order Riemannian tangential maximum principle for
   general compact embedded $C^2$ closed $2$-surfaces `ClosedSurface3` of arbitrary topology/genus
   (`no_trapped_surface_of_barrier_max3`), punctured-domain barrier theorem
   (`no_trapped_surface_of_punctured_barrier3`), dynamical oblate-ellipsoid trapped-surface
   emergence (`dynamical_trapped_surface_emergence_kasner4`), and diffeomorphism-pullback +
   homothety invariance of non-trapping barriers across all logarithmic neck compressions
   (`no_trapped_surface_gNeck_kNeck_of_punctured_barrier3`).
4. **`KerrSchildNullInfinity.lean`** — Horizon-penetrating 4D Cartesian Kerr–Schild spacetime
   $g_{\mu\nu} = \eta_{\mu\nu} + \frac{2 M}{r} \ell_\mu \ell_\nu$ on $\{r > 0\}$: exact 4D vacuum
   Ricci flatness $\operatorname{Ric}^{(4)} = 0$, exact Kretschmann scalar $48 M^2 / r^6$,
   event-horizon causal censorship (`kerrSchild_horizon_causal_censorship4`), sharp constant-$t$
   slice trapping dichotomy (`0 < r < 2 M` trapped round spheres vs. no compact trapped surface of
   any topology in $\{r \ge 2 M\}$), and Christodoulou $\mathcal{I}^+$ completeness of the exterior
   $\{r > 2 M\}$ (`coexistence_interior_trapping_censorship_and_complete_null_infinity4`).
5. **`TrapFreeSeedCert.lean`** — Pure-kernel 221-segment Chebyshev–Sylvester ODE enclosure
   certificate on $t \in [0, 10]$ for the sub-threshold core amplitude $\alpha_0 = 12/25$ with $47$
   smooth $\sigma$-staircase transitions into the asymptotic attractor at $\sigma_\infty = 38/25 \in (3/2, 2)$
   (`checkAllTfSegs_eq_true`, `finalTfState_eq`).
6. **`TrapFreeSeedODE.lean`** — Global $C^\infty$ Picard–Lindelöf solution
   $(\mathtt{tfW}, \mathtt{tfPi}, \mathtt{tfT})$ on $\mathbb{R}$, soundness of the 221-segment
   certificate (`allTfSegs_covers`), asymptotic invariance and positive ADM mass integration on
   $[10, \infty)$ (`tfTail_encloses`, `exists_tfSeed_global_asymptotics`), and 3D/4D asymptotically
   flat vacuum seed instantiation (`trapFreeAfSeed : SeedDecay4`).
7. **`TrapFreeBarrierDefs.lean`, `TrapFreeBarrierBase.lean`, `TrapFreeBarrierPart1.lean`,
   `TrapFreeBarrierPart2.lean`, `TrapFreeBarrierCert.lean`** — Pure-kernel quadratic-Taylor /
   degree-6 Chebyshev rational barrier certificates across the flat-Kasner core $(0, 21/10]$, all
   $47$ smooth transitions, all $221$ ODE segments on $[0, 10]$, and the asymptotic tail $[10, \infty)$
   (`checkCoreBarrier_eq_true`, `checkAllChunkBarriers_eq_some`, `checkTailBarrier_eq_true`).
8. **`TrapFreeRationalBarrier.lean`** — Analytic soundness of the quadratic-Taylor / degree-6
   Chebyshev verifier, exact 3D covariant Hessian and surface-trace identities for the rational
   barrier $\Phi(y)$ on `trapFreeAfSeed`, global non-trapping of `trapFreeAfSeed` and all neck
   compressions `(gNeck n trapFreeAfSeed.gSeed, kNeck n trapFreeAfSeed.kSeed)`
   (`no_trapped_surface_trapFreeNeck3`), and exact inner-core matching to `kasnerMetric4`.
9. **`Main.lean`** — Top-level synthesis theorems
   `dynamical_vacuum_trapped_surface_formation_critical_s32` and
   `weak_cosmic_censorship_coexistence_and_critical_collapse4`.
