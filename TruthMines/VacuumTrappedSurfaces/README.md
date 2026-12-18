# Trapped 2-Spheres in Smooth 3D Einstein Vacuum Initial Data with Arbitrarily Small $H^{3/2}(B(0, 1)) \times H^{1/2}(B(0, 1))$ Norm

This directory formalizes an unconditional negative resolution of the open question posed by
Jonathan Luk and Georgios Moschidis (*On the non-existence of trapped surfaces under
low-regularity bounds*, *Pure Appl. Math. Q.* **20** (2024), no. 4, 1463–1504,
[`arXiv:2204.09855v3`](https://arxiv.org/abs/2204.09855), Section 1, p. 2, immediately after
Propositions 1.3–1.4):

> "In view of Propositions 1.3 and 1.4, it is perhaps of interest to understand whether the
> constraint equations in vacuum together with a smallness assumption of $(g, k) \in H^{3/2} \times H^{1/2}$
> would be sufficient to rule out trapped surfaces in the absence of symmetry."

## Background and Statement Fidelity

In Theorem 1.1 of `arXiv:2204.09855v3`, Luk and Moschidis prove that on any open domain
$\Omega \subseteq \mathbb{R}^3$, smallness of $(g - g_0, k - k_0)$ in the scale-invariant Besov
space $B^{3/2}_{2,1}(\Omega) \times B^{1/2}_{2,1}(\Omega)$ rules out smooth compact embedded
trapped $2$-surfaces in $(\Omega, g, k)$ even without imposing the constraint equations. Moving
from $B^{3/2}_{2,1} \times B^{1/2}_{2,1}$ to the scale-critical $L^2$-Sobolev space
$H^{3/2} \times H^{1/2}$:

- **Proposition 1.2** constructs unconstrained initial data on $\mathbb{R}^3$ containing a trapped
  $2$-sphere with $\|g^{(j)} - e\|_{H^{3/2}(\mathbb{R}^3)} + \|k^{(j)}\|_{H^{1/2}(\mathbb{R}^3)} \le 2^{-j}$.
- **Proposition 1.3** constructs spherically symmetric Einstein–scalar field solutions on
  $B(0, 1) \subset \mathbb{R}^3$ containing a trapped $2$-sphere with
  $\|g^{(j)} - e\|_{H^{3/2}(B(0, 1))} + \|k^{(j)}\|_{H^{1/2}(B(0, 1))} \le 2^{-j}$ (while the
  scalar field norms are not small).
- **Proposition 1.4** proves that in spherical symmetry, smallness of
  $\|k\|_{H^{1/2}(B(0, R))} + \|\psi_0\|_{H^{3/2}(B(0, R))} + \|\psi_1\|_{H^{1/2}(B(0, R))}$
  rules out spherically symmetric trapped surfaces (in particular, in pure vacuum $\psi_0 = \psi_1 = 0$,
  Section 5.3, p. 19 of `arXiv:2204.09855v3` rules out spherically symmetric trapped surfaces on
  $B(0, R)$ under smallness of $\|k\|_{H^{1/2}(B(0, R))}$).

Our headline theorem **`exists_smooth_vacuum_trapped_surface_small_H32_H12`** (`Main.lean`) breaks
spherical symmetry via an axisymmetric Kasner interior core with flat induced metric
$(I_3, \operatorname{diag}(-2, -2, 1))$ on $\{\|y\| \le 21/10\}$ (a flat spatial slice of the
$(2/3, 2/3, -1/3)$ Kasner vacuum spacetime, satisfying $(\operatorname{tr} k)^2 = \|k\|^2 = 9$)
glued through a radial nonlinear vacuum constraint ODE and compressed by a dyadic logarithmic
radial neck diffeomorphism. On the inner ball $\{\|x\| \le r_{1,n}\}$ ($r_{1,n} = 2^{4n} / \mu_n$,
$\mu_n = 2^{5n + 2^n}$), `neckDiffeo3 n` acts as the constant dilation $x \mapsto \mu_n x$; inside
the strictly smaller compressed Kasner core $\{\|x\| \le (21/10) / \mu_n\} \subset \{\|x\| \le r_{1,n}\}$
(mapped onto $\{\|y\| \le 21/10\}$), the pulled-back and homothetically rescaled data equal
$(g_n, k_n) = (\Lambda_n^2 I_3, (\Lambda_n \mu_n)\operatorname{diag}(-2, -2, 1))$ with
$\Lambda_n = 2^{-n}$ (so $\|g_n - e\|_{L^\infty}$ is $O(1)$, while $\Lambda_n$ suppresses the
Cartesian $H^{1/2}$ norm of $k_n$ and the logarithmic neck on $[r_{1,n}, r_{2,n}]$ spreads the
$O(1)$ metric transition back toward $I_3$ across ${\sim}2^n$ dyadic scales via the failure of
$H^{3/2}(\mathbb{R}^3) \hookrightarrow L^\infty(\mathbb{R}^3)$):

$$\forall \varepsilon > 0,\quad \exists (g, k) \in C^\infty(\mathbb{R}^3; S^2 T^*\mathbb{R}^3),\ \exists r \in (0, 1),$$

such that:

1. **Exact global 3D Einstein vacuum constraints (`SatisfiesVacuumConstraints3 g k Set.univ`)**:
   $(g, k)$ is a globally smooth Riemannian metric and symmetric $(0, 2)$-tensor satisfying
   $$R[g] + (\operatorname{tr}_g k)^2 - \|k\|_g^2 = 0, \qquad (\operatorname{div}_g k)_i - \partial_i(\operatorname{tr}_g k) = 0 \qquad \text{everywhere on } \mathbb{R}^3.$$
2. **Explicit smooth connected compact embedded trapped $2$-sphere
   (`IsTrappedSurface3 g k (roundSphere3 r hr) (Metric.ball 0 1)`)**:
   `roundSphere3 r hr` is the explicit $C^\infty$ smooth, connected round Euclidean $2$-sphere
   $S_r = \{x \in \mathbb{R}^3 : \|x\| = r\} \subset B(0, 1)$ (defined by $\|x\|^2 - r^2 = 0$ at
   radius $r = r_{*,n} = \frac{41/20}{\mu_n} < 1$ with $\mu_n = 2^{5n + 2^n}$), on which both null
   mean curvatures are strictly negative (Definition 3.3, Section 3.3, p. 5 of `arXiv:2204.09855v3`):
   $$\operatorname{tr}_{\not g}(k + h_g) < 0, \qquad \operatorname{tr}_{\not g}(k - h_g) < 0 \qquad \text{everywhere on } S_r.$$
3. **Arbitrarily small $H^{3/2}(B(0, 1)) \times H^{1/2}(B(0, 1))$ open-domain restriction norm**:
   $$\|g - e\|_{H^{3/2}(B(0, 1))} + \|k\|_{H^{1/2}(B(0, 1))} < \varepsilon,$$
   where $\|\phi\|_{H^s(\Omega)} = \sum_{i,j=1}^3 \inf\{\|\tilde\phi_{ij}\|_{H^s(\mathbb{R}^3)} : \tilde\phi_{ij}|_\Omega = \phi_{ij}\}$
   follows Definition 3.9 (Section 3.5, p. 7 of `arXiv:2204.09855v3`), with $\|\cdot\|_{H^s(\mathbb{R}^3)}$
   defined via the inhomogeneous Bessel-potential Fourier norm
   $\bigl(\int_{\mathbb{R}^3} (1 + |\xi|^2)^s |\mathcal{F}u(\xi)|^2\,d\xi\bigr)^{1/2}$ under
   Mathlib's $\mathcal{F}u(\xi) = \int_{\mathbb{R}^3} e^{-2\pi i \langle x, \xi\rangle} u(x)\,dx$
   normalization (cf. Section 5, Lemmas 5.3–5.4, p. 17 of `arXiv:2204.09855v3`, equivalent up to
   fixed $s$-dependent constants, including $2\pi$ frequency-scaling factors, to the
   Littlewood–Paley $B^s_{2,2}(\mathbb{R}^3)$ norm of Definition 3.8).

### Scope Note (Local $B(0, 1)$ Restriction Norm vs. Global $H^{3/2}(\mathbb{R}^3)$)

While $(g, k)$ is globally $C^\infty$ and satisfies the vacuum constraint equations on all of
$\mathbb{R}^3$, our exterior decay estimates prove upper bounds
$\partial^m(g - I_3)(x) = O(|x|^{-1/2 - m})$ ($m \le 2$) and
$\partial^m k(x) = O(|x|^{-5/4 - m})$ ($m \le 1$) as $|x| \to \infty$ (slower than standard
$O(|x|^{-1})$ ADM asymptotic flatness). Thus $(g - e, k)|_{B(0, 1)}$
has arbitrarily small $H^{3/2}(B(0, 1)) \times H^{1/2}(B(0, 1))$ restriction norm—matching the
local ball formulation of Propositions 1.3–1.4 and Definition 3.9, and showing that Theorem 1.1's
$B^{3/2}_{2,1}(\Omega) \times B^{1/2}_{2,1}(\Omega)$ threshold cannot be relaxed to
$H^{3/2}(\Omega) \times H^{1/2}(\Omega)$ even for smooth vacuum data—whereas this construction does
not bound the global norm $\|g - e\|_{H^{3/2}(\mathbb{R}^3)} + \|k\|_{H^{1/2}(\mathbb{R}^3)}$ on
all of $\mathbb{R}^3$ (compare Proposition 1.2 and Problems 2.1–2.2 of `arXiv:2204.09855v3`).

## Proof Architecture & Module Layout

1. **`Defs.lean`** — Exact coordinate differential geometry on $\mathbb{R}^3$, nonlinear 3D
   Einstein vacuum constraint equations (`SatisfiesVacuumConstraints3`), compact embedded closed
   $2$-surfaces and trapped-surface condition (`ClosedSurface3`, `IsTrappedSurface3`), Mathlib $L^2$
   Plancherel Fourier transform (`l2Fourier3`), and open-domain restriction norms
   (`sym2H32RestrictNorm3`, `sym2H12RestrictNorm3`).
2. **`DiffeoPullback.lean`** — Kasner interior core $(I_3, \operatorname{diag}(-2, -2, 1))$ with
   flat induced metric on $\{|y| \le 21/10\}$, round trapped spheres (`roundSphere3`,
   `isTrappedSurface3_of_eqOn_scaledKasner`, where on the seed sphere of radius $R = 41/20 < 21/10$
   the tangential trace $\operatorname{tr}_S k = -1 - 3\cos^2\theta \le -1$ strictly dominates
   $|H_e| = 2/R = 40/41 < 1$), homothety invariance (`SatisfiesVacuumConstraints3.constScale`), and
   full $C^3$ diffeomorphism pullback invariance (`SatisfiesVacuumConstraints3.pullback`).
3. **`TraceCompression.lean`** — 4D-to-3D hyperplane Fourier trace inequalities
   (`memH12_3_of_lift4` on $B(0, 15/8) \times (-15/8, 15/8)$ and `memH32_3_of_lift4` on
   $B(0, 7/4) \times (-7/4, 7/4)$) controlling $\|u(\cdot, 0)\|_{H^s(\mathbb{R}^3)}^2$ by explicit
   whole-space $L^2(\mathbb{R}^3 \times \mathbb{R})$ integrals of 4D Cartesian partial derivatives.
4. **`NeckCompression.lean`** — 4D directional derivative calculus (`pderiv4`), dyadic 4D shell
   integration engine (`integral_le_dyadic_rad4_shells`), logarithmic radial neck profile
   `neckScale n`, global $C^\infty$ diffeomorphisms `neckDiffeo3 n`, pulled-back/rescaled vacuum
   family `(gNeck n, kNeck n)` (`satisfiesVacuumConstraints3_gNeck_kNeck`), and compressed trapped
   round spheres `roundSphere3 (trappedRadiusNeck n) (trappedRadiusNeck_pos n)` of radius
   $r_{*,n} = (41/20) / 2^{5n + 2^n} < 1$ (`isTrappedSurface3_gNeck_kNeck`).
5. **`NeckDecay.lean`** — Abstract 4D-lifted vacuum seed interface (`SeedLift4`), homogeneous
   second-order product/chain estimates across the logarithmic neck, dyadic shell bounds yielding
   quantitative $O(2^{-n/2})$ norm decay (`compressed_restrict_norm_bound`, evaluated at $n = 2m$
   via $\sqrt{\Lambda_n} = 2^{-m}$), and the seed-to-counterexample engine
   (`exists_compressed_vacuum_trapped_surface`).
6. **`SeedCert.lean`** — Pure-kernel (`by decide`, depending only on `[propext]`) 67-segment
   degree-7 Pell–Chebyshev and division-free $3 \times 3$ Sylvester SOS certificate
   (`checkAllSeedSegs_eq_true`) enclosing the nonlinear radial vacuum ODE transition on $[0, 11/2]$
   using $2^{40}$ integer fixed-point arithmetic and 13-term Taylor exponential bounds.
7. **`SeedODE.lean`** — Global $C^\infty$ Picard–Lindelöf solution `(seedW, seedPi, seedT)` of
   the regularized radial vacuum ODE, complete soundness proof from `checkAllSeedSegs_eq_true` over
   $[0, 11/2]$ (certifying via `checkSeedTerminal` that $W(11/2) \in [3/4, 4/5]$,
   $\Pi(11/2) \in [1, 11/10]$, $T(11/2) / \sqrt{W(11/2)} \in (63/1000, 19/250)$, and
   $\text{seedQS1Sq}(11/2) < 7$), analytic contraction invariant box on
   $[11/2, \infty)$, strict positivity of the square-root discriminant (`seedRho_bounds`,
   `seedRho_sq`), and global $O(e^{-t/2})$ / $O(e^{-5t/4})$ exponential decay
   (`exists_seed_global_decay`).
8. **`VacuumSeed.lean`** — Global $C^\infty$ 3D radial metric `gSeedField` and 6-basis axisymmetric
   extrinsic curvature `kSeedField` matching the flat-metric Kasner slice on $\{\|y\| \le 21/10\}$, closed-form
   verification of the 3D Hamiltonian and momentum constraints on $\{2 < \|y\|^2\}$ covering
   $\mathbb{R}^3$ (`vac_gSeedField_univ`), smooth 4D radial lifts `(seedG4, seedK4)` with global
   `pderiv4` asymptotic bounds, and the unconditional witness `lukMoschidisVacuumSeed : SeedLift4`.
9. **`Main.lean`** — Combines `exists_compressed_vacuum_trapped_surface` and
   `lukMoschidisVacuumSeed` into `exists_smooth_vacuum_trapped_surface_small_H32_H12`.

## Kernel Certificate Verification (`SeedCert.lean` and `SeedODE.lean`)

`SeedCert.lean` and `SeedODE.lean` verify the radial ODE transition on $[0, 11/2]$ directly inside
the Lean 4 kernel (`by decide`, using only `[propext]` on `checkAllSeedSegs_eq_true`) with no
external trust:

1. **Exact initial state and time partition (`initSeedState`, `checkOneSeedSeg`, `checkSegExtra`)**:
   Starting from the Kasner core boundary value $(W(0), \Pi(0), T(0)) = (1, 4/3, 1)$
   (`initSeedState`, encoded at scale $3 S$ with $S = \text{seedS} = 2^{40}$ as $(3S, 4S, 3S)$),
   $[0, 11/2]$ is partitioned on the integer grid $T_{\mathrm{DEN}} = \text{seedTDen} = 10^{11}$
   into four smooth-transition micro-intervals $[m/4, m/4 + 10^{-11}]$ ($m \in \{0, 1, 2, 3\}$,
   flagged by `hasJump = true` in `checkOneSeedSeg` and bounded via uniform derivative Lipschitz
   caps over width $10^{-11}$) interleaved with 67 plateau segments $[t_{0,k}, t_{1,k}]$ on which
   `seedSigma` is identically constant at $\text{sig16}/16 \in \{5/16, 10/16, 15/16, 20/16\}$
   (verified in the kernel by `seedSegs_extra_ok : (seedSegs.all checkSegExtra) = true` in
   `SeedODE.lean`).
2. **Monomial trajectory polynomials and in-kernel Chebyshev `L¹` bounds (`evalIntPoly`, `polyToChebVec`)**:
   On each plateau segment (rescaled to $u \in [-1, 1]$), the approximate trajectory polynomials
   `pW`, `pPi`, `pT` and auxiliary polynomial fits `ps`, `ps3`, `prho`, `prhoInv`, `pq` (for
   $W^{-1/2}$, $W^{-3/2}$, $\rho$, $\rho^{-1}$, and the coupling factor
   $\text{seedQS1Sq}(t) = (21/10)^2 e^{2t} S_1(t)^2 = \frac{3969}{100} e^{2t - 2\int_0^t \sigma}$,
   where $S_1(t) = -3 e^{-\int_0^t \sigma}$) are stored as integer monomial coefficient lists at
   scale $S = 2^{40}$ (`evalIntPoly`) and converted inside the kernel to Chebyshev expansion
   vectors by `polyToChebVec` (`chebL1`, `polyHiB`, `polyLoB`) to obtain rigorous $L^\infty[-1, 1]$
   ODE residual and algebraic-fit bounds at defect scale $B = \text{seedB} = 2^{32}$.
3. **Symmetrized Jacobian Sylvester bound and weighted Euclidean tube chaining (`quadTruncSB`, `sylvester3_quad_bound`, `gronwall_seedDVec_tube`, `linkSeedSeg`)**:
   `checkOneSeedSeg` forms the exact polynomial symmetrized Jacobian entries along the candidate
   curve, truncates them to quadratic polynomials with certified Chebyshev remainders
   (`quadTruncSB`), verifies the quadratic upper bound $\text{muB} / B$ on $[-1, 1]$ via the
   division-free $3 \times 3$ Sylvester minor positivity checks (`polyPos`,
   `sylvester3_quad_bound`), and adds both the tube mean-value allowance $\text{etaMvtB} / B$ and
   the quadratic-truncation remainder $\text{etaTruncB} / B$ to form the full Grönwall growth rate
   $\text{muTotB} / B = \max(0, \text{muB} + \text{etaMvtB} + \text{etaTruncB}) / B$. Across each
   segment $[t_{0,k}, t_{1,k}]$, `gronwall_seedDVec_tube` (`SeedODE.lean`) bounds the weighted
   Euclidean ($\ell^2$) error norm
   $\|\text{seedDVec}(Y - \hat Y)\| = \sqrt{((W - p_W)/8)^2 + (\Pi - p_\Pi)^2 + (2(T - p_T))^2}$
   by $\text{rCapB} / B$ throughout $[t_{0,k}, t_{1,k}]$ and by $\text{rNextB} / B$
   ($< \text{rCapB} / B$ via `checkSegExtra`) at the right endpoint $t_{1,k}$ (using
   $\|\text{seedDVec}(v)\| \le |v_0|/8 + |v_1| + 2|v_2|$ in `norm_seedDVec_le_l1` to absorb
   inter-segment polynomial endpoint jumps), chained across all 67 segments by `linkSeedSeg` and
   `stepSeedSeg` (`checkAllSeedSegs_eq_true`).
