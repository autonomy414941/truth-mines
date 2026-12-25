# Trapped 2-Spheres in Smooth 3D Einstein Vacuum Initial Data at Scale-Critical $s = 3/2$ Regularity

This directory formalizes two unconditional 3D initial-data theorems on trapped $2$-spheres in
smooth solutions of the nonlinear 3D Einstein vacuum constraint equations at scale-critical Sobolev
regularity $s = 3/2$, motivated by the low-regularity trapped-surface question posed by Jonathan
Luk and Georgios Moschidis (*On the non-existence of trapped surfaces under low-regularity bounds*,
*Pure Appl. Math. Q.* **20** (2024), no. 4, 1463–1504,
[`arXiv:2204.09855v3`](https://arxiv.org/abs/2204.09855), Section 1, p. 2):

> "In view of Propositions 1.3 and 1.4, it is perhaps of interest to understand whether the
> constraint equations in vacuum together with a smallness assumption of $(g, k) \in H^{3/2} \times H^{1/2}$
> would be sufficient to rule out trapped surfaces in the absence of symmetry."

## Background and Statement Fidelity

In Theorem 1.1 of `arXiv:2204.09855v3`, Luk and Moschidis prove that on any open domain
$\Omega \subseteq \mathbb{R}^3$, smallness of $(g - g_0, k - k_0)$ in the scale-invariant Besov
space $B^{3/2}_{2,1}(\Omega) \times B^{1/2}_{2,1}(\Omega)$ rules out smooth compact embedded
trapped $2$-surfaces in $(\Omega, g, k)$ even without imposing the constraint equations. Moving
from $B^{3/2}_{2,1} \times B^{1/2}_{2,1}$ to the scale-critical $L^2$-Sobolev regularity
$s = 3/2$ ($H^{3/2} \times H^{1/2}$):

- **Proposition 1.2** constructs unconstrained pairs $(g^{(j)}, k^{(j)})$ on $\mathbb{R}^3$ (with
  $g^{(j)}$ smooth asymptotically flat and $k^{(j)}$ smooth compactly supported) containing a smooth
  embedded compact trapped $2$-sphere with
  $\|g^{(j)} - e\|_{H^{3/2}(\mathbb{R}^3)} + \|k^{(j)}\|_{H^{1/2}(\mathbb{R}^3)} \le 2^{-j}$.
- **Proposition 1.3** constructs a sequence of initial data sets
  $\{(g^{(j)}, k^{(j)}; \psi_0^{(j)}, \psi_1^{(j)})\}_{j=1}^\infty$ for the 3D Einstein–scalar field
  constraint equations on $B(0, 1) \subset \mathbb{R}^3$ containing a smooth embedded compact trapped
  $2$-sphere with
  $\|g^{(j)} - e\|_{H^{3/2}(B(0, 1))} + \|k^{(j)}\|_{H^{1/2}(B(0, 1))} \le 2^{-j}$ for all
  $j \in \mathbb{N}$ (achieved without smallness of the scalar field data
  $(\psi_0^{(j)}, \psi_1^{(j)})$).
- **Proposition 1.4** proves that on $B(0, R)$ in polar radial gauge $g = d\rho^2 + r(\rho)^2 d\Omega^2$
  with spherically symmetric $(k, \psi_0, \psi_1)$ solving the Einstein–scalar field constraints,
  smallness of
  $\|k\|_{H^{1/2}(B(0, R))} + \|\psi_0\|_{H^{3/2}(B(0, R))} + \|\psi_1\|_{H^{1/2}(B(0, R))}$ rules
  out *spherically symmetric* smooth embedded compact trapped $2$-surfaces (so in pure vacuum
  $\psi_0 = \psi_1 = 0$ in that gauge, smallness of $\|k\|_{H^{1/2}(B(0, R))}$ alone rules out
  spherically symmetric trapped surfaces).
- **Section 2, Problem 2.1(2) (p. 3) and Problem 2.2 (p. 4)** ask whether there exists a sequence of
  initial data sets $\{(\mathbb{R}^3, g_i, k_i)\}_{i=1}^\infty$ to the Einstein vacuum equations
  satisfying $\|(g_i - e, k_i)\|_X \le 2^{-i}$ such that:
  - in **Problem 2.1(2)** (for $s \ge 3/2$, with $X = H^s(\mathbb{R}^3) \times H^{s-1}(\mathbb{R}^3)$,
    or a suitable weighted version or Besov replacement), the corresponding maximal globally
    hyperbolic development is future causally geodesically incomplete; and
  - in **Problem 2.2** (for $s \in [3/2, 2)$, with $X = H^s(\mathbb{R}^3) \times H^{s-1}(\mathbb{R}^3)$,
    or a suitable Besov replacement), the corresponding maximal globally hyperbolic future
    development contains an embedded compact trapped surface.

`Main.lean` establishes two 3D initial-data theorems:

### 1. Local Open-Ball Restriction Theorem (`exists_smooth_vacuum_trapped_surface_small_H32_H12`)

Unconditional negative answer to the Section 1 open-domain restriction question on $B(0, 1)$: for
every $\varepsilon > 0$, there exist globally $C^\infty$ smooth symmetric $(0, 2)$-tensor fields
$(g, k)$ satisfying the exact nonlinear 3D Einstein vacuum constraint equations on all of
$\mathbb{R}^3$ (`SatisfiesVacuumConstraints3 g k Set.univ`) and a radius $0 < r < 1$ such that the
explicit $C^\infty$ smooth connected round $2$-sphere `roundSphere3 r hr`
($\{x \in \mathbb{R}^3 : \|x\| = r\} \subset B(0, 1)$) is trapped in $(B(0, 1), g, k)$ while
$$\|g - I_3\|_{H^{3/2}(B(0, 1))} + \|k\|_{H^{1/2}(B(0, 1))} < \varepsilon.$$

### 2. Globally Asymptotically Flat $\mathbb{R}^3$ Initial-Data Construction (`exists_asymptotically_flat_vacuum_trapped_surface_global_H32_H12`)

Affirmative global $\mathbb{R}^3$ existence construction in the hybrid homogeneous-plus-Bartnik-weighted
norm $(\dot{H}^1(\mathbb{R}^3) \cap \dot{H}^{3/2}(\mathbb{R}^3) \cap W^{1,2}_{-\tau}(\mathbb{R}^3)) \times H^{1/2}(\mathbb{R}^3)$:
for every $\varepsilon > 0$ and every Bartnik asymptotic decay weight $\tau \in (1/2, 1)$, there
exist globally $C^\infty$ smooth 3D Einstein vacuum initial data $(g, k)$ on $\mathbb{R}^3$, a
radius $0 < r < 1$, a strictly positive Schwarzschild monopole / ADM mass coefficient
$0 < m_{\mathrm{ADM}} < \varepsilon$, and a global decay constant $C_{\mathrm{decay}} > 0$ such that
simultaneously:

1. **Exact global 3D Einstein vacuum constraints (`SatisfiesVacuumConstraints3 g k Set.univ`)**:
   $$R[g] + (\operatorname{tr}_g k)^2 - \|k\|_g^2 = 0, \qquad (\operatorname{div}_g k)_i - \partial_i(\operatorname{tr}_g k) = 0 \qquad \text{everywhere on } \mathbb{R}^3.$$
2. **Smooth connected compact embedded trapped $2$-sphere (`IsTrappedSurface3 g k (roundSphere3 r hr) (Metric.ball 0 1)`)**:
   Both outgoing and ingoing null mean curvatures $\operatorname{tr}_{\not g}(k \pm h_g)$ are
   strictly negative everywhere on $S_r = \{x \in \mathbb{R}^3 : \|x\| = r\} \subset B(0, 1)$.
3. **Global unweighted $H^{1/2}(\mathbb{R}^3)$ smallness of extrinsic curvature**:
   $$k_{ij} \in H^{1/2}(\mathbb{R}^3), \qquad \sum_{i,j=1}^3 \|k_{ij}\|_{H^{1/2}(\mathbb{R}^3)} < \varepsilon.$$
4. **Global homogeneous $\dot{H}^1(\mathbb{R}^3) \cap \dot{H}^{3/2}(\mathbb{R}^3)$ smallness of the metric perturbation**:
   $$\partial_d(g - I_3)_{ij} \in H^{1/2}(\mathbb{R}^3), \qquad \sum_{d,i,j=1}^3 \|\partial_d(g - I_3)_{ij}\|_{H^{1/2}(\mathbb{R}^3)} < \varepsilon.$$
5. **Global first-order Bartnik-weighted $W^{1,2}_{-\tau}(\mathbb{R}^3)$ smallness of the metric perturbation**:
   $$\sum_{i,j=1}^3 \left(\int_{\mathbb{R}^3} (1 + \|x\|^2)^{\tau - 3/2} \bigl((g - I_3)(x)_{ij}\bigr)^2\,dx\right)^{1/2} < \varepsilon,$$
   $$\sum_{d,i,j=1}^3 \left(\int_{\mathbb{R}^3} (1 + \|x\|^2)^{\tau - 1/2} \bigl(\partial_d(g - I_3)(x)_{ij}\bigr)^2\,dx\right)^{1/2} < \varepsilon$$
   (note that fractional dyadic-annulus Bartnik norms $H^{3/2}_{-\tau}(\mathbb{R}^3)$ are not
   formalized here).
6. **Simultaneous local open-ball restriction smallness** (strengthening Theorem 1 simultaneously with
   global norm smallness and exterior Schwarzschild decay):
   $$\|g - I_3\|_{H^{3/2}(B(0, 1))} + \|k\|_{H^{1/2}(B(0, 1))} < \varepsilon.$$
7. **Schwarzschild monopole / ADM mass exterior asymptotics (values and first derivatives) and global polynomial decay**:
   $$\left|(g(x) - I_3)_{ij} - \frac{2 m_{\mathrm{ADM}}}{\|x\|} \frac{x_i x_j}{\|x\|^2}\right| \le \varepsilon \|x\|^{-26/25}, \qquad \left|\partial_d\left((g(x) - I_3)_{ij} - \frac{2 m_{\mathrm{ADM}}}{\|x\|} \frac{x_i x_j}{\|x\|^2}\right)\right| \le \varepsilon \|x\|^{-51/25} \qquad (\forall \|x\| \ge 1),$$
   together with $(1 + \|x\|)^{1+m} |\partial^m(g - I_3)(x)| \le C_{\mathrm{decay}}$ ($m \le 2$) and
   $(1 + \|x\|)^{38/25 + m} |\partial^m k(x)| \le C_{\mathrm{decay}}$ ($m \le 1$, pointwise
   asymptotic-flatness decay exponent $38/25 - 1 = 13/25 > 1/2$) across all of
   $\mathbb{R}^3$.

### Scope and Relationship to Section 2 (Problems 2.1(2) and 2.2)

- **3D initial-data scope vs. 4D evolution**: Both theorems in `Main.lean` are 3D initial-slice
  theorems. Problems 2.1(2) and 2.2 in Section 2 of `arXiv:2204.09855v3` are stated for the 4D
  maximal globally hyperbolic future development of $(\mathbb{R}^3, g, k)$, which is not formalized
  in Lean here.
- **Asymptotic tail integrability and norm choice**: In asymptotically Schwarzschild coordinates
  where $(g - I_3)_{ij}$ carries the $O(\|x\|^{-1})$ monopole tail
  $(2 m_{\mathrm{ADM}} / \|x\|)(x_i x_j / \|x\|^2)$ with $m_{\mathrm{ADM}} > 0$ (and $o(\|x\|^{-2})$
  first-derivative remainder, so $m_{\mathrm{ADM}}$ matches the ADM mass coefficient),
  $\int_{\|x\| \ge 1} \|x\|^{-2}\,dx = +\infty$ on $\mathbb{R}^3$. Consequently $g - I_3 \notin L^2(\mathbb{R}^3)$
  and $g - I_3$ does not lie in literal unweighted inhomogeneous $H^{3/2}(\mathbb{R}^3)$ as written
  in Problem 2.2. Instead, $\partial(g - I_3) = O(\|x\|^{-2}) \in L^2(\mathbb{R}^3)$, both
  $(1 + \|x\|^2)^{(\tau - 3/2)/2}(g - I_3)$ and $(1 + \|x\|^2)^{(\tau - 1/2)/2}\partial(g - I_3)$
  are $O(\|x\|^{\tau - 5/2}) \in L^2(\mathbb{R}^3)$ for every $\tau \in (1/2, 1)$, and
  $k = O(\|x\|^{-38/25}) \in H^1(\mathbb{R}^3) \hookrightarrow H^{1/2}(\mathbb{R}^3)$ lies in
  unweighted $H^{1/2}(\mathbb{R}^3)$. Theorem 2 therefore establishes initial-slice trapped-surface
  existence at $s = 3/2$ in the hybrid norm
  $(\dot{H}^1 \cap \dot{H}^{3/2} \cap W^{1,2}_{-\tau})(\mathbb{R}^3) \times H^{1/2}(\mathbb{R}^3)$;
  for the weighted $s = 3/2$ variant of Problem 2.1(2), deducing future causal geodesic
  incompleteness of the maximal globally hyperbolic development from this initial-slice trapped
  $2$-sphere passes externally through Choquet-Bruhat–Geroch existence and Penrose's 1965
  incompleteness theorem.

## Proof Architecture & Module Layout

1. **`Defs.lean`** — Coordinate differential geometry on $\mathbb{R}^3$, nonlinear 3D Einstein
   vacuum constraint equations (`SatisfiesVacuumConstraints3`), compact embedded closed $2$-surfaces
   and trapped-surface condition (`ClosedSurface3`, `IsTrappedSurface3`), Mathlib $L^2$ Plancherel
   Fourier transform (`l2Fourier3`), global norms (`h12Norm3`, `h32Norm3`), and open-domain
   restriction norms (`sym2H32RestrictNorm3`, `sym2H12RestrictNorm3`).
2. **`DiffeoPullback.lean`** — Axisymmetric flat-metric Kasner interior core
   $(I_3, \operatorname{diag}(-2, -2, 1))$ on $\{\|y\| \le 21/10\}$, round trapped spheres
   (`roundSphere3`, `isTrappedSurface3_of_eqOn_scaledKasner`), homothety invariance
   (`SatisfiesVacuumConstraints3.constScale`), and full $C^3$ diffeomorphism pullback invariance
   (`SatisfiesVacuumConstraints3.pullback`).
3. **`TraceCompression.lean`** — 4D-to-3D hyperplane Fourier trace inequalities
   (`memH12_3_of_lift4` and `memH32_3_of_lift4`) bounding $\|u(\cdot, 0)\|_{H^s(\mathbb{R}^3)}^2$ by
   whole-space $L^2(\mathbb{R}^3 \times \mathbb{R})$ integrals of 4D partial derivatives.
4. **`NeckCompression.lean`** — 4D directional derivative calculus (`pderiv4`), dyadic 4D shell
   integration (`integral_le_dyadic_rad4_shells`), logarithmic radial neck profile `neckScale n`
   (identically $1$ on $\{\|x\|^2 > r_{2,n}^2\}$, reducing `neckDiffeo3 n` to pure linear dilation
   $x \mapsto \lambda_{\mathrm{neck},n} x$ outside $B(0, 3/4)$ for all $n \ge 1$), and compressed
   vacuum family `(gNeck n, kNeck n)`.
5. **`NeckDecay.lean`** — Abstract 4D-lifted vacuum seed interface (`SeedLift4`), dyadic shell
   decay across the logarithmic neck (`compressed_restrict_norm_bound`), local open-ball engine
   (`exists_compressed_vacuum_trapped_surface`), and global cutoff local-piece norm bounds
   (`exists_cutoff_neck_local_bounds`, `contDiff_infty_gNeck_entry`, `contDiff_infty_kNeck_entry`).
6. **`SeedCert.lean`** — Pure-kernel (`by decide`, depending only on `[propext]`) 67-segment
   degree-7 Pell–Chebyshev and division-free $3 \times 3$ Sylvester SOS certificate
   (`checkAllSeedSegs_eq_true`) enclosing the nonlinear radial vacuum ODE transition on $[0, 11/2]$.
7. **`SeedODE.lean`** — Global $C^\infty$ Picard–Lindelöf solution `(seedW, seedPi, seedT)` with
   constant terminal decay rate $\sigma = 5/4$ on $[11/2, \infty)$, kernel-certificate soundness
   chaining to $t = 11/2$, and $O(e^{-t/2})$ / $O(e^{-5t/4})$ decay (`exists_seed_global_decay`).
8. **`GlobalSeedODE.lean`** — Asymptotically flat radial vacuum ODE solution `(afW, afPi, afT)`
   matching `(seedW, seedPi, seedT)` identically on `(-∞, 31/4]` and ramping $\sigma(t)$ smoothly
   from $5/4$ to $38/25 \in (3/2, 2)$ over $[31/4, 91/4]$, establishing quadratic moving-tube
   invariance across $[31/4, \infty)$, $O(e^{-38t/25})$ curvature decay, and exact Schwarzschild
   monopole integration $1 - W(t) = c_\infty e^{-t} + O(e^{-26t/25})$ with strictly positive
   monopole constant $c_\infty > 0$ (`exists_afSeed_global_asymptotics`).
9. **`VacuumSeed.lean`** — Unified `RadialSeedProfile` engine lifting radial constraint ODE
   trajectories to globally $C^\infty$ 3D vacuum initial data `(gSeedField, kSeedField)` on
   $\mathbb{R}^3$ and 4D radial extensions `(seedG4, seedK4)`, instantiating both
   `lukMoschidisVacuumSeed : SeedLift4` and `afVacuumSeed : SeedLift4`, and proving 3D Schwarzschild
   monopole / ADM mass asymptotics for both values and first derivatives
   (`exists_afVacuumSeed_asymptotics`).
10. **`GlobalAsymptoticallyFlat.lean`** — Dyadic 3D radial weight integrability
    (`integrable_one_add_norm_sq_rpow3`), Fourier subadditivity and $H^1(\mathbb{R}^3) \hookrightarrow H^{1/2}(\mathbb{R}^3)$
    embedding (`memH12_3_of_contDiff_memLp_pderiv3`), exact exterior linear-dilation reduction on
    $\{\|x\|^2 > 9/16\}$ (`gNeck_kNeck_eq_linear_outside`), and global local-plus-exterior synthesis
    under simultaneous neck compression and monopole / ADM mass rescaling
    $m_{\mathrm{ADM}} = m_{\mathrm{seed}} / \lambda_{\mathrm{neck},n}$
    (`exists_af_compressed_vacuum_trapped_surface`).
11. **`Main.lean`** — Exposes the two headline theorems
    `exists_smooth_vacuum_trapped_surface_small_H32_H12` and
    `exists_asymptotically_flat_vacuum_trapped_surface_global_H32_H12`.

## Local spacetime realization

[Gaussian constraints](GaussianConstraints.lean) and [local vacuum development](LocalVacuumDevelopment.lean) identify the 3D constraints in this package with the normal Einstein equations of a 4D harmonic development. In particular, the smooth constrained data supplied by `exists_smooth_vacuum_trapped_surface_small_H32_H12` are eligible without any new spacetime assumptions. This is existence near each initial point; it does not assert a single globally hyperbolic development of the whole trapped sphere or Penrose incompleteness.

## Whole-slice Cauchy existence foundation

[WholeInitialCauchyDevelopment](WholeInitialCauchyDevelopment.lean) combines
the established local Einstein PDE existence, actual intrinsic initial
constraints, Gaussian normal coordinate theorem, local geometric uniqueness
and neighborhood gluing. The theorem `vacuumInitialData_has_cauchy_development`
constructs a genuine smooth Ricci-flat spacetime neighborhood of the entire
arbitrary smooth initial manifold, with exact original first and signed
second fundamental forms and a Cauchy neighborhood in the existing smooth
timelike-curve sense. This is the classical existence part of
[Sbierski, Theorem 2.6](https://arxiv.org/html/1309.7591v3#S2), not an
additional trapped-surface result or a maximal development theorem.
