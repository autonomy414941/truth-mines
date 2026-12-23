# Future Sobolev Extension Spectra of Non-Special-Holonomy Expanding Polarized $G_2$-Symmetric 4D Pure-Vacuum Metrics in Szekeres Form and Polarized Double-Null Curvature Obstructions ($2 < p < \infty$)

[`Main.lean`](Main.lean) determines exact half-open $[1, p_*)$ ($p_* \in (2, \infty)$) and closed
$[1, p_*]$ ($p_* \in [2, \infty)$, including $[1, 2]$ at $p_* = 2$) future continuous Sobolev
extension spectra for four-dimensional expanding polarized $G_2$-symmetric pure Einstein vacuum
($\operatorname{Ric}(g) = 0$) metrics in local Szekeres double-null coordinate form with trivial
lowered Riemann bivector kernel and zero parallel or curvature-kernel tangent vectors, supported by
a polarized double-null tidal curvature blow-up obstruction to future $C^0 \cap W^{1,p}_{\mathrm{loc}}$
Lorentzian extensions across all $2 < p < \infty$ under dual-exponent $L^{p/(p-1)}$ covariant frame
connection bounds ($p/(p-1) \in (1, 2)$).

## Main Results

1. **Main Theorems 1A & 1B — Non-Special-Holonomy Expanding Polarized $G_2$-Symmetric 4D Pure-Vacuum Metrics in Szekeres Form Realizing $[1, p_*)$ ($p_* > 2$) and $[1, p_*]$ ($p_* \ge 2$, Including $[1, 2]$ at $p_* = 2$) (`nonspecial_holonomy_polarized_szekeres_vacuum_futureSobolevSpectrum4_Ico`, `nonspecial_holonomy_polarized_szekeres_vacuum_futureSobolevSpectrum4_Icc`, [`PolarizedSzekeresKernel.lean`](PolarizedSzekeresKernel.lean), [`PolarizedSzekeresVacuum.lean`](PolarizedSzekeresVacuum.lean)):**
   Using Euler–Poisson–Darboux kernel superpositions
   $\psi(u, v) = a_0 \int_0^1 w(c)(3 + u + c)^{-1/2}(c - v)^{-1/2}\,dc$ on
   `futureHorizonDomain4` $= (-1, \infty)_u \times (-1, 0)_v \times \mathbb{R}^2$, for every
   $p_* \in (2, \infty)$ ($\alpha = 0$, spectrum $[1, p_*)$) and every $p_* \in [2, \infty)$
   ($\alpha = 2/p_*$, spectrum $[1, p_*]$, yielding $[1, 2]$ at $p_* = 2$), the metric
   $g_{p_*, \alpha} = -4 e^{2\eta(u,v)}du\,dv + (3 + u + v)(e^{-2\psi(u,v)}dx^2 + e^{2\psi(u,v)}dy^2)$
   (matching the local Szekeres double-null coordinate matrix `polarizedSzekeresMetric4` via
   `polarizedSzekeresVacuumField_eq_polarizedSzekeresMetric4`):
   - satisfies `LorentzianMetric.IsVacuum` ($\operatorname{Ric}(g) = 0$ intrinsically on
     `futureHorizonDomain4`);
   - has trivial $6 \times 6$ lowered Riemann bivector kernel at `szekeresRefPoint4`
     $= (0, -1/2, 0, 0)$ (`polarizedSzekeresVacuum_riemannBivector_ker_trivial`) and zero
     curvature-kernel tangent vectors $R(\cdot, \cdot)v = 0 \implies v = 0$ at `szekeresRefPoint4`
     (`polarizedSzekeresVacuum_no_curvatureKernel_tangent`), so no nonzero parallel vector field or
     parallel $2$-form exists on any neighborhood of `szekeresRefPoint4`; and
   - has exact future continuous Sobolev extension spectrum
     `futureSobolevSpectrum4` $= [1, p_*)$ (for $\alpha = 0$, $p_* > 2$) or $[1, p_*]$ (for
     $\alpha = 2/p_*$, $p_* \ge 2$).

   **Physical model note:** Although $g_{p_*, \alpha}$ has the local Szekeres double-null line
   element, it is **not** a colliding-plane-wave spacetime: with the future time orientation
   $\partial_u + \partial_v$, the transverse area factor $3 + u + v$ strictly increases to the
   future along both null directions $\partial_u$ and $\partial_v$ on $u \in (-1, \infty)$ (rather
   than decreasing from flat incoming-wave wavefronts to a focusing singularity $a(u) + b(v) = 0$).
   It is an expanding polarized $G_2$-symmetric vacuum region (Gowdy/Einstein–Rosen type) with two
   commuting spatial translation Killing fields $\partial_x, \partial_y$.

2. **Main Theorem 2 — Polarized Double-Null Tidal Curvature Obstruction Across $2 < p < \infty$ Under Dual-Exponent $L^{p/(p-1)}$ Connection Bounds (`polarized_double_null_curvature_obstruction_W1p`, [`DoubleNullCurvatureObstruction.lean`](DoubleNullCurvatureObstruction.lean)):**
   Let $(M, g, T)$ be a smooth four-dimensional time-oriented Lorentzian manifold satisfying:
   - compact causal diamonds (`HasCompactCausalDiamonds4 g T`); and
   - a polarized double-null tidal structure `IntrinsicDoubleNullTidalStructure4 g T (p / (p - 1))`
     for $2 < p < \infty$ (dual exponent $p' = p/(p-1) \in (1, 2)$), consisting of global optical
     functions $V_{\mathrm{opt}} \in (-V_{\max}, 0)$ and $U_{\mathrm{aff}} > 0$ with collinear
     outgoing null $1$-form $w_0 = -\lambda_{\mathrm{lapse}}\,dU_{\mathrm{aff}}$ (`hw₀_collinear`)
     and positive lapse bounded above on $U_{\mathrm{aff}}$-sublevels by a continuous function
     $0 < \lambda_{\mathrm{lapse}}(p) \le \Phi_{\mathrm{lapse}}(U_{\mathrm{aff}}(p))$ (`hlam_pos`,
     `hlam_le`), future completeness along bounded-speed curves away from $\{V_{\mathrm{opt}} = 0\}$
     (`hfuture_complete`, excluding a finite future $u$ boundary face), $L^1(-V_{\max}, 0)$ ray-ODE
     envelopes (`hray_ode_U`, `hray_ode_V`), $U_{\mathrm{aff}}$-band-uniform
     $L^{p/(p-1)}(-V_{\max}, 0)$ covariant coframe connection bounds (`hconn_band`, `hH_conn_lq`),
     and a polarized $8$-term semi-orthonormal lowered Riemann decomposition (`hR_decomp`, with
     traceless incoming tidal block $R_{1212} = -R_{1313}$, vanishing cross-polarization
     $R_{1213} = 0$, $L^1(-V_{\max}, 0)$ non-principal curvature remainder $H_{\mathrm{rem}}$, and a
     continuous nonnegative lower envelope $R_{\mathrm{low}} \ge 0$ satisfying the **one-signed**
     band lower bound $c_{\mathrm{low,band}}\,R_{\mathrm{low}}(V_{\mathrm{opt}}(p)) \le R_{1313}$ on
     each $U_{\mathrm{aff}} \in [U_1, U_2]$ band, so oscillating tidal curvature is not covered).

   If for every $\delta \in (0, V_{\max})$ the truncated incoming tidal integral
   $\sigma \mapsto \int_{-\delta}^{-\sigma} R_{\mathrm{low}}(v)\,dv$ fails to belong to
   $L^p(0, \delta)$, then $(M, g, T)$ admits no future $C^0 \cap W^{1,p}_{\mathrm{loc}}$ extension
   into any connected Hausdorff smooth four-manifold $(M_{\mathrm{ext}}, g_{\mathrm{ext}})$ (with no
   symmetry and no field equation imposed on $(M_{\mathrm{ext}}, g_{\mathrm{ext}})$). In this
   package, `IntrinsicDoubleNullTidalStructure4` is instantiated on `futureHorizonDomain4` through
   `ExpDiagDoubleNullData4.mkTidalStructure` (`DoubleNullDomain.lean`). While Main Theorem 2 permits
   reference connection envelopes $H_{\mathrm{conn}} \in L^{p/(p-1)}(-V_{\max}, 0) \setminus L^2$,
   the polarized Szekeres examples in Main Theorems 1A–1B satisfy $H_{\mathrm{conn}} \in L^2$
   (`memLp_envVSzek_two`), so that extra generality is not exercised by those examples.

## Scope and Comparison with Literature

* **Yangcheng Li, [`hexagon:2612.02652v1`](https://hexagonmath.org/pdf/2612.02652v1) (Dec 15, 2026, Theorem 1.2 & Lemma 2.2, p. 5):**
  Realizes arbitrary downward-closed subsets of $[1, \infty]$ as future Sobolev extension spectra in
  4D vacuum using plane-wave metrics in Rosen form $-2\,du\,dV + \gamma_{ij}(V)\,dx^i\,dx^j$. In
  Li's Lemma 2.2 (p. 5), the obstruction relies on the **parallel null vector field**
  $K = \partial_u$ ($\nabla K = 0$): Li normalizes $K$ by the lapse factor $b$, establishes
  generator-dependent ($u$-line) $L^p$ estimates, selects a positive-measure family of generators on
  which those bounds are uniform, and multiplies by a smooth cutoff in $b$ so the cut-off field
  stays bounded while $\partial_a L_b = \tilde{\Gamma}^k_{ab} L_k$ controls its weak derivatives in
  $L^p_{\mathrm{loc}}$. In our expanding polarized $G_2$-symmetric family
  `polarizedSzekeresVacuumMetric4`, both null derivatives $\partial_u \psi$ and $\partial_v \psi$
  are nonzero, and `polarizedSzekeresVacuum_no_curvatureKernel_tangent` /
  `polarizedSzekeresVacuum_riemannBivector_ker_trivial` prove that **no nonzero parallel vector
  field and no nonzero parallel $2$-form exist even locally**, so no parallel-covector cutoff
  identity is available. Although $\partial_x, \partial_y$ remain commuting spatial translation
  Killing fields, their covariant $v$-derivatives $\nabla_v \partial_x = \tfrac{1}{2}(\partial_v f_1/f_1)\partial_x$
  and $\partial_v f_i$ blow up as $v \uparrow 0$ at rate $O((-v)^{-1/p_*})$ in the half-open
  $\alpha = 0$ branch and at the logarithmically damped rate
  $O((-v)^{-1/p_*}(4 - \log(-v))^{-2/p_*}) = o((-v)^{-1/p_*})$ in the closed $\alpha = 2/p_*$
  branch (which determines endpoint integrability at $p = p_*$ while failing $L^p$-integrability for
  $p > p_*$). Moreover, in an arbitrary low-regularity extension chart the relative screen boost
  $q = (e_{1,0}/\xi_0)^2 + (e_{2,0}/\xi_0)^2$ satisfies only $q \in L^1$ along vertical segments.
  Main Theorem 2 overcomes this without parallel vectors via the spatial gauge projection
  $\hat{e}_A = e_A - (e_{A,0}/\xi_0)\xi$ and $(1 + q)^{-4}$ boost-damped null bivector test tensor
  (`BoostBivectorAlgebra.lean`, `DoubleNullCurvatureObstruction.lean`).
* **Yangcheng Li, [`hexagon:2612.01346v1`](https://hexagonmath.org/pdf/2612.01346v1) (Dec 12, 2026) & [`hexagon:2612.02729v1`](https://hexagonmath.org/pdf/2612.02729v1) (Dec 16, 2026):**
  `2612.01346v1` (Corollary 1.2, Theorem 1.3, Proposition 4.8, Corollary 4.9, Proposition 4.10)
  transfers generatorwise first-order optical shear $p$-energy blow-up for $1 < p \le 2$ (realizing
  exact warped-product spectra with $\beta_{\max} \le 1/2$, i.e. $p_* \in (1, 2]$, in Proposition 4.8
  / Corollary 4.9 and $p_* \in (1, 2)$ in Proposition 4.10). Remark 4.3 (p. 11) explains why
  off-tube $q \in L^1$ prevents extending local first-order shear $p$-energy transfer to $p > 2$,
  and Remark 6.4 (p. 21) notes that `2612.01346v1` does not deduce inextendibility from curvature
  blow-up. `2612.02729v1` excludes $C^0 \cap W^{1,4}_{\mathrm{loc}}$ extensions of non-flat periodic
  $T^2$-symmetric vacuum developments on $T^3$ with nonzero twist via connection concentration. Main
  Theorems 1A–1B and 2 operate directly from tidal curvature blow-up across the super-quadratic
  range $2 < p < \infty$, yielding exact thresholds $p_* \ge 2$ in polarized pure vacuum without
  parallel vectors.
* **Jan Sbierski, [*Invent. Math.* **243** (2026), 961–991 (`arXiv:2409.18838v2`)](https://arxiv.org/pdf/2409.18838), pp. 3–4 & Remark 3.38 (p. 20), and `p = 2` Scope:**
  Sbierski (pp. 3–4) highlights that establishing curvature-driven inextendibility of weak null
  singularities in $C^0 \cap W^{1,p}_{\mathrm{loc}}$ ($1 < p < \infty$, and especially $p = 2$)
  *"remains a challenging open problem"*, and proves Theorem 3.14 establishing $C^{0,1}_{\mathrm{loc}}$
  (Lipschitz) inextendibility of unpolarized weak null singularities. In Remark 3.38 (p. 20),
  Sbierski observes that squaring his Step 3 integrated-curvature estimate and integrating once more
  in $u_k$ *"gives a possible approach"* to $C^0$ metrics with $\partial \tilde{g} \in L^2_{\mathrm{loc}}$,
  and identifies the obstacle as Step 2 (*"the main problem with implementing this idea of proof is
  that the analogue of Step 2 is not known to hold"*): below Lipschitz regularity, the boundary
  chart identification map need not extend as a $C^1$ diffeomorphism to the boundary.

  **The critical $p = 2$ ($C^0 \cap W^{1,2}_{\mathrm{loc}}$) problem remains open and is not solved
  here.** As our own structural observation on Main Theorem 2 (whose Rademacher under-graph collar
  integration by parts avoids $C^1$ boundary chart extensions for $p > 2$), a different obstacle
  arises at $p = 2$: the dual exponent $p/(p-1) = 2$ requires $H_{\mathrm{conn}} \in L^2(-V_{\max}, 0)$,
  under which the diagonal Riccati structure $R_{1313} = dF/dV + F^2 + \dots$ forces
  $\int_{-\delta}^{-\sigma} R_{\mathrm{low}} \in L^2(0, \delta)$. Likewise, all polarized Szekeres
  models in Main Theorems 1A–1B contain $2$ in their spectrum ($[1, p_*)$ with $p_* > 2$ or
  $[1, p_*]$ with $p_* \ge 2$), so all of them **are** future $C^0 \cap W^{1,2}_{\mathrm{loc}}$-extendible
  (and are future $C^0 \cap W^{1,p}_{\mathrm{loc}}$-inextendible for $p > p_*$, or $p \ge p_*$ when
  $\alpha = 0$).
* **Other 2026 Results:**
  - [Jonathan Luk & Jan Sbierski, `arXiv:2604.04877`](https://arxiv.org/abs/2604.04877) and
    [Oscar Gurriaran, `arXiv:2603.17911`](https://arxiv.org/abs/2603.17911) prove formation of
    $C^0$-extendible, $C^{0,1}_{\mathrm{loc}}$ (Lipschitz)-inextendible weak null singularities in
    rotating black hole interiors.
  - [Peter Cameron & Jan Sbierski, `arXiv:2609.05167`](https://arxiv.org/abs/2609.05167) proves
    inextendibility *within the class of spherically symmetric extensions* with continuous metric and
    Christoffel symbols in $L^s_{\mathrm{loc}}$ ($s > 1$).
  - [Preprint `doi:10.83295/42jj-ered` (Sept 23, 2026)](https://doi.org/10.83295/42jj-ered) proves
    that in a weighted smooth neighborhood of a fixed two-ended subextremal rotating Kerr initial
    data set, the data whose maximal globally hyperbolic development admits a future
    $C^0 \cap W^{1,2}_{\mathrm{loc}}$ extension form a Baire-meagre subset.
  - [Sergio L. Cacciatori & Pietro Ursino, `arXiv:2612.31023`](https://arxiv.org/abs/2612.31023)
    proves residual $C^2$ strong cosmic censorship for smooth vacuum Gowdy spacetimes on $S^3$.

## Verification

```sh
lake build TruthMines.StrongCosmicCensorship.Main
python3 -E -B tools/verify_lean.py --compiled --require-compiled TruthMines/StrongCosmicCensorship/*.lean
python3 -E -B -O tools/check_submission.py --diff upstream/main
```
