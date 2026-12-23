# Future Sobolev Extension Spectra of Non-Special-Holonomy 4D Pure-Vacuum Colliding Plane Waves and Polarized Double-Null Curvature Obstructions ($2 < p < \infty$)

[`Main.lean`](Main.lean) determines exact half-open $[1, p_*)$ ($p_* \in (2, \infty)$) and closed
$[1, p_*]$ ($p_* \in [2, \infty)$, including $[1, 2]$) future continuous Sobolev extension spectra
for four-dimensional pure Einstein vacuum ($\operatorname{Ric}(g) = 0$) colliding-plane-wave
spacetimes with trivial lowered Riemann bivector kernel and zero parallel or curvature-kernel
tangent vectors, supported by a polarized double-null tidal curvature blow-up obstruction to future
$C^0 \cap W^{1,p}_{\mathrm{loc}}$ Lorentzian extensions across all $2 < p < \infty$ under
dual-exponent $L^{p/(p-1)}$ covariant frame connection bounds ($p/(p-1) \in (1, 2)$).

## Main Results

1. **Main Theorems 1A & 1B — Non-Special-Holonomy 4D Pure-Vacuum Colliding Plane Waves Realizing $[1, p_*)$ ($p_* > 2$) and $[1, p_*]$ ($p_* \ge 2$, Including $[1, 2]$) (`nonspecial_holonomy_colliding_vacuum_futureSobolevSpectrum4_Ico`, `nonspecial_holonomy_colliding_vacuum_futureSobolevSpectrum4_Icc`, `nonspecial_holonomy_colliding_vacuum_futureSobolevSpectrum4_Icc_two`, [`CollidingWaveKernel.lean`](CollidingWaveKernel.lean), [`CollidingWaveVacuum.lean`](CollidingWaveVacuum.lean)):**
   Using Euler–Poisson–Darboux kernel superpositions
   $\psi(u, v) = a_0 \int_0^1 w(c)(3 + u + c)^{-1/2}(c - v)^{-1/2}\,dc$ on
   `futureHorizonDomain4` $= (-1, \infty)_u \times (-1, 0)_v \times \mathbb{R}^2$, for every
   $p_* \in (2, \infty)$ ($\alpha = 0$, spectrum $[1, p_*)$) and every $p_* \in [2, \infty)$
   ($\alpha = 2/p_*$, spectrum $[1, p_*]$, including $[1, 2]$ at $p_* = 2$), the metric
   $g_{p_*, \alpha} = -4 e^{2\eta(u,v)}du\,dv + (3 + u + v)(e^{-2\psi(u,v)}dx^2 + e^{2\psi(u,v)}dy^2)$
   (matching the Szekeres coordinate matrix `collidingWaveMetric4` via
   `collidingVacuumField_eq_collidingWaveMetric4`):
   - satisfies `LorentzianMetric.IsVacuum` ($\operatorname{Ric}(g) = 0$ intrinsically on
     `futureHorizonDomain4`);
   - has trivial $6 \times 6$ lowered Riemann bivector kernel at `collidingRefPoint4`
     $= (0, -1/2, 0, 0)$ (`collidingVacuum_riemannBivector_ker_trivial`) and zero curvature-kernel
     tangent vectors $R(\cdot, \cdot)v = 0 \implies v = 0$ at `collidingRefPoint4`
     (`collidingVacuum_no_curvatureKernel_tangent`), so no nonzero parallel vector field or parallel
     $2$-form exists on any neighborhood of `collidingRefPoint4`; and
   - has exact future continuous Sobolev extension spectrum
     `futureSobolevSpectrum4` $= [1, p_*)$ (for $\alpha = 0$, $p_* > 2$) or $[1, p_*]$ (for
     $\alpha = 2/p_*$, $p_* \ge 2$).

2. **Main Theorem 2 — Polarized Double-Null Tidal Curvature Obstruction Across $2 < p < \infty$ Under Dual-Exponent $L^{p/(p-1)}$ Connection Bounds (`polarized_double_null_curvature_obstruction_W1p`, [`DoubleNullCurvatureObstruction.lean`](DoubleNullCurvatureObstruction.lean)):**
   Let $(M, g, T)$ be a smooth four-dimensional time-oriented Lorentzian manifold satisfying:
   - compact causal diamonds (`HasCompactCausalDiamonds4 g T`); and
   - a polarized double-null tidal structure `IntrinsicDoubleNullTidalStructure4 g T (p / (p - 1))`
     for $2 < p < \infty$ (dual exponent $p' = p/(p-1) \in (1, 2)$), consisting of global optical
     functions $V_{\mathrm{opt}} \in (-V_{\max}, 0)$ and $U_{\mathrm{aff}} > 0$ with future
     completeness along bounded-speed curves away from $\{V_{\mathrm{opt}} = 0\}$
     (`hfuture_complete`, excluding a finite future $u$ boundary face), $L^1(-V_{\max}, 0)$ ray-ODE
     envelopes (`hray_ode_U`, `hray_ode_V`), $U_{\mathrm{aff}}$-band-uniform
     $L^{p/(p-1)}(-V_{\max}, 0)$ covariant coframe connection bounds (`hconn_band`, `hH_conn_lq`,
     admitting reference connections outside $L^2$ whenever $p > 2$), and a polarized $8$-term
     semi-orthonormal lowered Riemann decomposition (`hR_decomp`, with traceless incoming tidal
     block $R_{1212} = -R_{1313}$, vanishing cross-polarization $R_{1213} = 0$, and
     $L^1(-V_{\max}, 0)$ non-principal curvature remainder $H_{\mathrm{rem}}$).

   If for every $\delta \in (0, V_{\max})$ the truncated incoming tidal integral
   $\sigma \mapsto \int_{-\delta}^{-\sigma} R_{\mathrm{low}}(v)\,dv$ fails to belong to
   $L^p(0, \delta)$, then $(M, g, T)$ admits no future $C^0 \cap W^{1,p}_{\mathrm{loc}}$ extension
   into any connected Hausdorff smooth four-manifold $(M_{\mathrm{ext}}, g_{\mathrm{ext}})$ (with no
   symmetry and no field equation imposed on $(M_{\mathrm{ext}}, g_{\mathrm{ext}})$). In this
   package, `IntrinsicDoubleNullTidalStructure4` is instantiated on `futureHorizonDomain4` through
   `ExpDiagDoubleNullData4.mkTidalStructure` (`DoubleNullDomain.lean`).

## Scope and Comparison with Literature

* **Yangcheng Li, [`hexagon:2612.02652v1`](https://hexagonmath.org/pdf/2612.02652v1) (Dec 15, 2026, Theorem 1.2 & Lemma 2.2):**
  Realizes arbitrary downward-closed subsets of $[1, \infty]$ as future Sobolev extension spectra in
  4D vacuum using plane-wave metrics in Rosen form $-2\,du\,dV + \gamma_{ij}(V)\,dx^i\,dx^j$. That
  obstruction argument (Lemma 2.2) relies directly on the **parallel null vector field**
  $L = \partial_u$ ($\nabla L = 0$): in any extension chart, $\nabla L = 0$ reduces
  $\partial_a L_b = \tilde{\Gamma}^k_{ab} L_k \in L^p_{\mathrm{loc}}$ without relative boost weights.
  In our colliding-plane-wave family `collidingVacuumMetric4`, both waves interact nonlinearly
  ($\partial_u \psi \neq 0$, $\partial_v \psi \neq 0$), and
  `collidingVacuum_no_curvatureKernel_tangent` / `collidingVacuum_riemannBivector_ker_trivial` prove
  that **no nonzero parallel vector field and no nonzero parallel $2$-form exist**. Even though
  $\partial_x, \partial_y$ remain commuting spatial translation Killing fields, their covariant
  $v$-derivatives $\nabla_v \partial_x = (\partial_v f_1)\partial_x$ diverge like $(-v)^{-1/p_*}$ as
  $v \uparrow 0$, and in an unknown low-regularity extension chart the relative screen boost
  $q = (e_{1,0}/\xi_0)^2 + (e_{2,0}/\xi_0)^2$ satisfies only $q \in L^1$ along vertical segments.
  Main Theorem 2 overcomes this without parallel vectors by introducing the spatial gauge projection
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
  Theorems 1A–1B and 2 operate directly from tidal curvature blow-up across the entire super-quadratic
  range $2 < p < \infty$, yielding exact thresholds $p_* \ge 2$ in polarized pure vacuum without
  parallel vectors.
* **Jan Sbierski, [*Invent. Math.* **243** (2026), 961–991 (`arXiv:2409.18838v2`)](https://arxiv.org/pdf/2409.18838), Remark 3.38, and `p = 2` Scope:**
  Sbierski's Theorem 3.14 proves $C^{0,1}_{\mathrm{loc}}$ (Lipschitz) inextendibility of
  unpolarized weak null singularities from curvature blow-up, and Remark 3.38 poses extending Step 3
  to $C^0 \cap W^{1,2}_{\mathrm{loc}}$ ($\partial \tilde{g} \in L^2_{\mathrm{loc}}$) without $L^2$
  reference connection bounds. **That $p = 2$ problem remains open and is not solved here:**
  at $p = 2$, the dual exponent $p/(p-1) = 2$ requires $H_{\mathrm{conn}} \in L^2$, under which the
  diagonal Riccati structure $R_{1313} = dF/dV + F^2 + \dots$ forces
  $\int_{-\delta}^{-\sigma} R_{\mathrm{low}} \in L^2(0, \delta)$; likewise, all colliding-wave
  models in Main Theorems 1A–1B contain $2$ in their spectrum ($[1, p_*)$ with $p_* > 2$ or
  $[1, p_*]$ with $p_* \ge 2$), so all of them **are** future $C^0 \cap W^{1,2}_{\mathrm{loc}}$-extendible
  (and are future $C^0 \cap W^{1,p}_{\mathrm{loc}}$-inextendible for $p > p_*$, or $p \ge p_*$ when
  $\alpha = 0$), and retain two commuting spatial translation symmetries $\partial_x, \partial_y$ on
  the local horizon domain `futureHorizonDomain4`.
* **Other 2026 Results:**
  - [Jonathan Luk & Jan Sbierski, `arXiv:2604.04877`](https://arxiv.org/abs/2604.04877) proves
    formation of $C^0$-extendible, Lipschitz-inextendible weak null singularities in rotating black
    hole interiors.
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
