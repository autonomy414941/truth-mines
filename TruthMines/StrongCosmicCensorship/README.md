# Intrinsic Double-Null Curvature Obstructions to Low-Regularity Lorentzian Extensions and Non-Special-Holonomy 4D Pure-Vacuum Sobolev Spectra

[`Main.lean`](Main.lean) establishes an intrinsic double-null tidal curvature obstruction to future
$C^0 \cap W^{1,p}_{\mathrm{loc}}$ Lorentzian extensions across all $2 \le p < \infty$ without
parallel bivectors or special Lorentz holonomy, and determines exact half-open $[1, p_*)$
($p_* \in (2, \infty)$) and closed $[1, p_*]$ ($p_* \in [2, \infty)$, including critical $[1, 2]$)
future continuous Sobolev extension spectra for four-dimensional pure Einstein vacuum
($\operatorname{Ric}(g) = 0$) colliding-plane-wave spacetimes with full rank-$6$ Riemann bivector
operator.

## Main Results

1. **Main Theorem I — Intrinsic Double-Null Tidal Curvature Obstruction (`intrinsic_double_null_curvature_obstruction_W1p`, [`DoubleNullCurvatureObstruction.lean`](DoubleNullCurvatureObstruction.lean)):**
   On any smooth four-dimensional time-oriented Lorentzian manifold $(M, g, T)$ with compact causal
   diamonds (`HasCompactCausalDiamonds4 g T`) and an `IntrinsicDoubleNullTidalStructure4 g T`
   ($H_{\mathrm{conn}} \in L^2(-V_{\max}, 0)$), if $2 \le p < \infty$ and for every
   $\delta \in (0, V_{\max})$ the truncated incoming tidal integral
   $\sigma \mapsto \int_{-\delta}^{-\sigma} R_{\mathrm{low}}(v)\,dv$ fails to belong to
   $L^p(0, \delta)$, then $(M, g, T)$ admits no future $C^0 \cap W^{1,p}_{\mathrm{loc}}$ extension
   into any connected Hausdorff smooth four-manifold $(M_{\mathrm{ext}}, g_{\mathrm{ext}})$ (with no
   symmetry and no field equation imposed on the extension). This supplies a non-parallel-bivector
   intrinsic curvature criterion addressing [Jan Sbierski, *Invent. Math.* **243** (2026), 961–991, Remark 3.38](https://arxiv.org/pdf/2409.18838).

2. **Main Theorem II — Closed-Form Anisotropic Pure-Vacuum Warped-Product Realization of $[1, p_*)$ (`pure_vacuum_warped_product_futureSobolevSpectrum4_Ico`, [`WarpedProductSpectrum.lean`](WarpedProductSpectrum.lean)):**
   For every $\beta \in (1/2, 1)$ ($p_* = 1 / (1 - \beta) \in (2, \infty)$), the closed-form
   four-dimensional pure Einstein vacuum anisotropic Rosen plane-wave warped product
   $g_\beta = -4\,du\,dv + (2 - (-v)^{2\beta})(e^{-2\psi_{\mathrm{vac}}(v)}dx^2 + e^{2\psi_{\mathrm{vac}}(v)}dy^2)$
   with $\psi_{\mathrm{vac}}(v) = -\frac{\sqrt{2\beta(2\beta-1)}}{\beta}\arcsin((-v)^\beta/\sqrt{2})$
   on `futureHorizonDomain4` satisfies `IsVacuum` and has exact future continuous Sobolev extension
   spectrum $[1, 1/(1-\beta))$. This gives an explicit pure-vacuum anisotropic counterpart to the
   isotropic non-vacuum super-quadratic warped-product family of [Yangcheng Li, `hexagon:2612.01346v1`, Proposition 4.8 and Corollary 4.9](https://hexagonmath.org/pdf/2612.01346v1)
   (cf. [Yangcheng Li, `hexagon:2612.02652v1`, Theorem 1.2](https://hexagonmath.org/pdf/2612.02652v1) for Brinkmann pp-waves).

3. **Main Theorem III — Non-Special-Holonomy 4D Pure-Vacuum Colliding Plane Waves Realizing $[1, p_*)$ and $[1, p_*]$ (`nonspecial_holonomy_colliding_vacuum_futureSobolevSpectrum4_Ico`, `nonspecial_holonomy_colliding_vacuum_futureSobolevSpectrum4_Icc`, `nonspecial_holonomy_colliding_vacuum_futureSobolevSpectrum4_Icc_two`, [`CollidingWaveKernel.lean`](CollidingWaveKernel.lean), [`CollidingWaveVacuum.lean`](CollidingWaveVacuum.lean)):**
   Using Euler–Poisson–Darboux kernel superpositions
   $\psi(u, v) = a_0 \int_0^1 w(c)(3 + u + c)^{-1/2}(c - v)^{-1/2}\,dc$ on
   `futureHorizonDomain4` $= (-1, \infty)_u \times (-1, 0)_v \times \mathbb{R}^2$, for every
   $p_* \in (2, \infty)$ ($\alpha = 0$, spectrum $[1, p_*)$) and every $p_* \in [2, \infty)$
   ($\alpha = 2/p_*$, spectrum $[1, p_*]$, including critical $[1, 2]$ at $p_* = 2$), the metric
   $g_{p_*, \alpha} = -4 e^{2\eta(u,v)}du\,dv + (3 + u + v)(e^{-2\psi(u,v)}dx^2 + e^{2\psi(u,v)}dy^2)$
   satisfies `IsVacuum`, has trivial $6 \times 6$ lowered Riemann bivector kernel at
   `collidingRefPoint4` $= (0, -1/2, 0, 0)$ (hence zero curvature-kernel or parallel tangent
   vectors, strictly excluding all pp-wave and Rosen special-holonomy models), and realizes the
   exact future continuous Sobolev extension spectrum $[1, p_*)$ or $[1, p_*]$.

## Scope and Comparison with Literature

* [OpenAI (Sept 23, 2026), `doi:10.83295/42jj-ered`](https://doi.org/10.83295/42jj-ered) proves
  Baire-meagre non-existence of future $C^0 \cap W^{1,2}_{\mathrm{loc}}$ extensions for smooth
  vacuum Cauchy data near a fixed rotating subextremal Kerr spacetime. By contrast, Main Theorem I
  covers arbitrary exponents $2 \le p < \infty$ via an intrinsic tidal curvature integral criterion,
  and Main Theorem III constructs local pure-vacuum colliding-wave horizon models on
  `futureHorizonDomain4` (not maximal Cauchy developments of asymptotically flat data on
  $\mathbb{R}^3$) realizing prescribed critical thresholds $p_* \ge 2$.
* [Yangcheng Li, `hexagon:2612.01346v1`](https://hexagonmath.org/pdf/2612.01346v1) (Corollary 1.2
  and Theorem 1.3) excludes future $W^{1,s}_{\mathrm{loc}}$ extensions for $s \ge p$ from null
  shear $p$-energy divergence for $1 < p \le 2$ (leaving $p > 2$ transfer open in Remark 4.3), and
  [`hexagon:2612.02652v1`](https://hexagonmath.org/pdf/2612.02652v1) (Theorem 1.2) realizes all
  downward-closed subsets of $[1, \infty]$ by four-dimensional vacuum Brinkmann pp-waves possessing
  a parallel null vector $\nabla \partial_u = 0$ (special $\mathfrak{sim}(2)$ Lorentz holonomy).
  Main Theorem I requires no parallel vector or bivector and handles all $2 \le p < \infty$, enabling
  Main Theorem III in non-special-holonomy pure vacuum where no non-zero parallel or curvature-kernel
  tangent vector exists.

## Verification

```sh
lake build TruthMines.StrongCosmicCensorship.Main
python3 -E -B tools/verify_lean.py --compiled --require-compiled TruthMines/StrongCosmicCensorship/*.lean
```
