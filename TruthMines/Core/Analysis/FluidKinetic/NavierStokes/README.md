# 3D Periodic Incompressible Navier–Stokes: Leray–Hopf Weak Solutions, Local Strong Well-Posedness, and Beale–Kato–Majda Criterion

This directory implements **Track 10, item 2** (`fluid-kinetic-pde`,
`TruthMines/Core/FOUNDATIONS.md`) under `TruthMines.Core.Analysis.FluidKinetic.NavierStokes`.
It establishes the spectral convective form and dual Sobolev estimates, global existence and
uniqueness of finite-dimensional Fourier–Leray Galerkin approximations, global existence of
Leray–Hopf weak solutions with the strong energy inequality, the 3D Biot–Savart and
Beale–Kato–Majda logarithmic Sobolev inequality, the periodic Gagliardo–Nirenberg and
`L^∞` Kato–Ponce / commutator estimates, unconditional local strong `H^m` well-posedness
($m \ge 3$) with weak–strong uniqueness and continuation, and the Beale–Kato–Majda (1984)
blow-up / continuation criterion on the unit three-torus $\mathbb{T}^3 = (\mathbb{R}/\mathbb{Z})^3$.

All proofs are Lean 4 kernel-verified using only the standard axioms
(`propext`, `Classical.choice`, `Quot.sound`), with no `sorry`, `admit`, custom axioms,
`native_decide`, or `maxHeartbeats` overrides.

## Modules

| Module | Role | Key Declarations |
| --- | --- | --- |
| `Convection.lean` | Real-valued & divergence-free predicates on `PeriodicSobolevVec 3 s = H^s(𝕋³)³`, Sobolev inclusions, spectral differential operators, `H¹` gradient seminorm squared, bilinear Leray–convective operator $B(u,v) = \mathbb{P}\operatorname{div}(u \otimes v) : L^2 \times L^2 \to H^{-r}$ ($r > 5/2$), trilinear convective form $b_{\mathrm{div}}$, and physical-space integral bridge. | `IsRealVec`, `IsDivFree`, `isDivFree_iff_lerayProjCLM_eq_self`, `isDivFree_iff_divCLM_eq_zero`, `inclusionVec`, `partialDerivH1`, `partialDerivH3`, `negLaplacianH2`, `negLaplacianH3`, `gradNormSq`, `HasFiniteGradNorm`, `h1Lift`, `lerayConvCLM`, `isRealVec_lerayConvCLM`, `convectiveCoeff_eq_divConvectiveCoeff`, `convectiveTrilinDiv`, `convectiveTrilinDiv_eq_pairing`, `abs_convectiveTrilinDiv_le`, `convectiveTrilinDiv_skew`, `convectiveTrilinDiv_self_eq_zero`, `convectiveTrilinDiv_eq_integral` |
| `Galerkin.lean` | Shared Fourier cube truncation helpers, closed, complete Fourier–Leray Galerkin spaces (`N`-mode truncation; no `FiniteDimensional` instance), `C¹` ODE vector field, global existence on $[0,\infty)$ and uniqueness on $[0, T]$ (and $[0,\infty)$) for any $\nu > 0$ and real-valued $u_0 \in L^2(\mathbb{T}^3)^3$, exact energy equality, uniform $L^\infty_t L^2_x$ / global gradient-seminorm / $H^{-3}$ Lipschitz bounds, and Galerkin weak formulation. | `exists_subset_freqCube`, `tendsto_sum_freqCube_of_summable`, `freqCutoffVec`, `tendsto_freqCutoffVec`, `galerkinProj`, `galerkinLift`, `tendsto_galerkinProj`, `GalerkinSpace`, `instCompleteSpaceGalerkinSpace`, `galerkinStokesCLM`, `galerkinConvCLM`, `galerkinRHS`, `contDiff_galerkinRHS`, `re_inner_galerkinRHS_self`, `galerkin_energy_eq_on`, `galerkin_unique`, `galerkin_unique_Ici`, `GalerkinSolution`, `exists_galerkin_solution`, `galerkin_energy_eq`, `norm_galerkin_le`, `integral_gradNormSq_galerkin_le`, `norm_galerkinRHS_hneg3_le`, `galerkin_lipschitz_hneg3`, `galerkin_weak_eq_boundary`, `galerkin_weak_eq` |
| `LerayHopf.lean` | Global Leray–Hopf weak solutions on $[0,\infty)$ via diagonal Arzelà–Ascoli extraction in $H^{-3}$, Friedrichs-type compactness into strong $L^2([0,T]; L^2(\mathbb{T}^3)^3)$ convergence, passage to the limit in the weak formulation and strong energy inequality (from $s = 0$ and a.e. $s > 0$), measurable $H^1$ lift, convective physical-space integral form, and non-vacuous witnesses. | `IsLerayHopfWeakSolution`, `IsLerayHopfWeakSolution.weak_eq`, `IsLerayHopfWeakSolution.weak_eq_integral`, `IsLerayHopfWeakSolution.aestronglyMeasurable`, `exists_lerayHopf_weak_solution_with_approximation`, `exists_lerayHopf_weak_solution`, `exists_h1_lift_of_lerayHopf`, `singleModeInit`, `singleModeSolution`, `singleModeSolution_energy_eq`, `singleModeSolution_strict_decay`, `isLerayHopfWeakSolution_singleMode`, `crossModeInit`, `isRealVec_crossModeInit`, `isDivFree_crossModeInit`, `lerayConvCLM_crossModeInit_ne_zero`, `crossModeInit_pos_dissipation` |
| `VorticityBKM.lean` | 3D spectral vorticity $\omega = \operatorname{curl} u$, Biot–Savart law, `L^∞` velocity-gradient and vorticity norms (bridged to `eLpNorm ... ⊤`), smooth dyadic Littlewood–Paley partition of unity on $\mathbb{R}^3$, Poisson-summation periodic convolution kernels with uniform $L^1(\mathbb{T}^3)$ bounds, and the unconditional Beale–Kato–Majda logarithmic Sobolev inequality on $\mathbb{T}^3$ ($s > 5/2$). | `curlSymbol`, `curlCLM`, `curlVec`, `isRealVec_curlCLM`, `isDivFree_curlCLM`, `hasDerivAt_curl_liftReal`, `biot_savart_coeff`, `negLaplacianVec_eq_curl_curl`, `norm_curl_sq_eq_gradNormSq`, `biotSavartSymbol`, `grad_coeff_eq_biot_savart`, `toContinuousMapVecCLM`, `linfNormVec`, `linfNormVec_eq_eLpNorm`, `gradInfNorm`, `curlInfNorm`, `curlInfNorm_eq_eLpNorm`, `dyadicCutoff`, `dyadicShell`, `bkmLogSobolevConst`, `bkm_log_sobolev`, `bkm_log_sobolev_with_L2` |
| `Commutator.lean` | Multi-index `H^m` norms and multinomial identity, periodic 3D Gagliardo–Nirenberg interpolation for trigonometric polynomials, genuine `L^∞` Kato–Ponce / commutator estimate for Galerkin approximations, explicit `N`- and `ν`-independent strong lifespan `strongLifespan`, uniform local `H^m` / `L²([0,T₀]; H^{m+1})` Galerkin bounds, higher-order Banach-algebra convective map `lerayConvHm`, and Fourier–Hölder Sobolev interpolation. | `multiOrder`, `multiIdxFinset`, `multiIdxEq`, `multCoeff`, `iterPartialCLM`, `iterPartialHm`, `norm_sq_hm_eq_multinomial`, `gradNormSqHm`, `re_inner_galerkinStokesCLM_hm_self`, `periodic_gagliardo_nirenberg`, `commutatorConst`, `commutator_bound_galerkin`, `localCubicConst`, `strongLifespan`, `strongLifespan_pos`, `galerkin_hm_energy_ineq`, `gronwall_continuous_le`, `galerkin_hm_gronwall`, `galerkin_hm_local_bound`, `lerayConvHm`, `inclusionVec_lerayConvHm`, `norm_inclusionVec_interp` |
| `StrongBKM.lean` | Periodic heat semigroup and smoothing estimate in $H^m$, Duhamel/mild strong solutions in $H^m(\mathbb{T}^3)^3$ ($m \ge 3$), strong `L²` time-derivative identity, exact energy equality, bridge to `IsLerayHopfWeakSolution`, Serrin–Prodi weak–strong uniqueness and strong uniqueness, unconditional local existence with explicit positive lifespan and `H^m` Grönwall estimate, continuation and maximal existence time `maximalStrongTime`, Beale–Kato–Majda continuation and blow-up theorems, and non-vacuous witnesses. | `heatKernel`, `heatSemigroup`, `heatSemigroupSmoothHm`, `IsStrongSolution`, `IsStrongSolutionOnIco`, `IsGlobalStrongSolution`, `IsStrongSolution.hasDerivWithinAt_l2`, `IsStrongSolution.energy_eq`, `IsStrongSolution.weak_eq_boundary`, `IsGlobalStrongSolution.isLerayHopfWeakSolution`, `weak_strong_uniqueness`, `IsStrongSolution.unique`, `exists_strong_solution_with_gronwall`, `exists_strong_solution`, `IsStrongSolution.shift`, `IsStrongSolution.glue`, `IsStrongSolution.hm_gronwall`, `exists_extension_of_bounded`, `maximalStrongTime`, `maximalStrongTime_pos`, `exists_maximal_strong_solution`, `bkm_bound_of_integrable_vorticity`, `bkm_continuation`, `bkm_blowup`, `singleModeInitHm`, `singleModeSolutionHm`, `isGlobalStrongSolution_singleMode`, `maximalStrongTime_singleMode_eq_top`, `crossModeInitHm`, `lerayConvHm_crossModeInitHm_ne_zero`, `exists_strong_solution_crossMode` |

## Theorem Statements and Scope

All statements operate on the unit three-torus $\mathbb{T}^3 = (\mathbb{R}/\mathbb{Z})^3$ with
wavevector frequency `torusFreq k = 2π k` (`k : Fin 3 → ℤ`), Haar probability measure
(`open scoped TruthMines.Core.EuclideanPeriodization`), and unforced viscosity $\nu > 0$.

1. **Convective form and skew-symmetry (`Convection.lean`):**
   - `lerayConvCLM` is a bounded bilinear map `H⁰(𝕋³)³ →L[ℂ] H⁰(𝕋³)³ →L[ℂ] H^{-r}(𝕋³)³` for $5 < 2r$.
   - `convectiveTrilinDiv_skew`: for divergence-free $u \in L^2(\mathbb{T}^3)^3$ and real-valued $v, w \in H^3(\mathbb{T}^3)^3$,
     $$b_{\mathrm{div}}(u, v, w) = -b_{\mathrm{div}}(u, w, v),$$
     yielding energy cancellation `convectiveTrilinDiv_self_eq_zero`: $b_{\mathrm{div}}(u, v, v) = 0$.
   - `convectiveTrilinDiv_eq_integral`: for real-valued $u, v \in L^2(\mathbb{T}^3)^3$ and $w \in H^3(\mathbb{T}^3)^3$,
     $$b_{\mathrm{div}}(u, v, w) = -\int_{\mathbb{T}^3} \sum_{i,j=0}^{2} u_j(x) v_i(x) \partial_j w_i(x)\,dx.$$
   - Note: `convectiveTrilinDiv` is paired against test functions $w \in H^3(\mathbb{T}^3)^3$ (rather than $H^1$), using the $H^2 \hookrightarrow L^\infty$ Sobolev embedding on $\mathbb{T}^3$ (`sobolevEmbedConst 3 2`) in `abs_convectiveTrilinDiv_le`.

2. **Galerkin approximations (`Galerkin.lean`):**
   - `exists_galerkin_solution`: for every $\nu > 0$, truncation order $N \in \mathbb{N}$, and real-valued $u_0 \in L^2(\mathbb{T}^3)^3$, there exists a global trajectory `S : GalerkinSolution ν N u₀` in `GalerkinSpace N` on $[0, \infty)$ with `S.traj 0 = galerkinProj N 0 u₀`.
   - `galerkin_unique`: two `C¹` (`HasDerivWithinAt` on `[0, T]`) solutions in `GalerkinSpace N` on $[0, T]$ with the same initial datum agree on $[0, T]$ (using Mathlib's `ODE_solution_unique_of_mem_Icc_right`); `galerkin_unique_Ici` records the global $[0, \infty)$ corollary.
   - `galerkin_energy_eq`: for every $t \ge 0$,
     $$\frac{1}{2}\|u_N(t)\|_{L^2}^2 + \nu \int_0^t \|\nabla u_N(s)\|_{L^2}^2\,ds = \frac{1}{2}\|P_N u_0\|_{L^2}^2.$$
   - `integral_gradNormSq_galerkin_le`: bounds the gradient seminorm globally ($\int_0^t \|\nabla u_N(s)\|_{L^2}^2\,ds \le \|u_0\|_{L^2}^2/(2\nu)$ for all $t \ge 0$); the full $H^1$ time norm is locally bounded (`L²_loc([0, ∞); H¹(𝕋³)³)`), since a nonzero constant velocity retains its spatial mean forever.
   - `galerkin_lipschitz_hneg3`: for all $s, t \ge 0$,
     $$\|u_N(t) - u_N(s)\|_{H^{-3}} \le \bigl(\nu \|u_0\|_{L^2} + \mathrm{convectiveBound}(3)\,\|u_0\|_{L^2}^2\bigr)|t - s|.$$

3. **Global Leray–Hopf weak solutions (`LerayHopf.lean`):**
   - `exists_lerayHopf_weak_solution_with_approximation` and `exists_lerayHopf_weak_solution`: for every $\nu > 0$ and real-valued divergence-free $u_0 \in L^2(\mathbb{T}^3)^3$, there exist a global solution $u : \mathbb{R} \to L^2(\mathbb{T}^3)^3$ and a strictly increasing subsequence $\varphi : \mathbb{N} \to \mathbb{N}$ of Galerkin solutions such that:
     - $u(t)$ is real-valued and divergence-free for all $t \ge 0$, with $u(0) = u_0$;
     - $t \mapsto \operatorname{Re}\langle u(t), w\rangle_{L^2}$ is continuous on $[0, \infty)$ for every $w \in L^2(\mathbb{T}^3)^3$;
     - $\mathrm{gradNormSq}(u(\cdot))$ is integrable on $[0, t]$ and `HasFiniteGradNorm (u s)` holds a.e. on $[0, t]$ for every $t \ge 0$;
     - **Strong energy inequality** holds both from $s = 0$ (`energy_ineq`, with `init_eq`) and from Lebesgue-a.e. $s \in [0, \infty)$ (equivalently a.e. $s > 0$, `ae_energy_ineq`), for *every* $t \ge s$:
       $$\frac{1}{2}\|u(t)\|_{L^2}^2 + \nu \int_s^t \|\nabla u(\tau)\|_{L^2}^2\,d\tau \le \frac{1}{2}\|u(s)\|_{L^2}^2;$$
     - the weak momentum identity holds on $[0, T]$ for every $T \ge 0$ and every real-valued divergence-free test function $\varphi \in C^1([0, T]; H^3(\mathbb{T}^3)^3)$ (`weak_eq_boundary`, `weak_eq`, and `weak_eq_integral`, where only the convective term is rewritten as a physical-space integral over $\mathbb{T}^3$ while the time-derivative, viscous, and initial-data terms remain $H^0$ inner products);
     - $u_{\varphi(n)} \to u$ uniformly on $[0, T]$ in $H^{-3}(\mathbb{T}^3)^3$, strongly in $L^2([0, T]; L^2(\mathbb{T}^3)^3)$, and weakly in $L^2(\mathbb{T}^3)^3$ at every $t \ge 0$.
   - `exists_h1_lift_of_lerayHopf`: produces an `AEStronglyMeasurable` lift $v : \mathbb{R} \to H^1(\mathbb{T}^3)^3$ matching $u$ a.e. on $[0, t]$, with $\|v(\cdot)\|_{H^1}^2 \in L^1([0, t])$ and the energy inequality expressed via `partialDerivH1`.
   - Non-vacuous witnesses:
     - `isLerayHopfWeakSolution_singleMode`, `singleModeSolution_energy_eq`, `singleModeSolution_strict_decay`: explicit single-mode solution $e^{-\nu(2\pi)^2 t} u_0$ satisfying exact energy equality and strict decay for $\nu, t > 0$.
     - `lerayConvCLM_crossModeInit_ne_zero` and `crossModeInit_pos_dissipation`: explicit two-mode real divergence-free initial datum on which the Leray–convective nonlinearity is provably nonzero at mode $(1, 1, 0)$ (component $2$ equals $2\pi i$) and every Leray–Hopf weak solution exhibits strictly positive viscous dissipation on every $[0, t]$ with $t > 0$.

4. **3D vorticity, Biot–Savart, and BKM logarithmic Sobolev inequality (`VorticityBKM.lean`):**
   - `curlCLM` defines $\omega = \operatorname{curl} u : H^{s+1}(\mathbb{T}^3)^3 \to H^s(\mathbb{T}^3)^3$ (and `curlVec : H^s \to H^{s-1}`), preserving real-valuedness (`isRealVec_curlCLM`) and divergence-freeness (`isDivFree_curlCLM`), matching the physical-space derivative (`hasDerivAt_curl_liftReal`), and satisfying the spectral Biot–Savart law (`biot_savart_coeff`, `grad_coeff_eq_biot_savart`, `negLaplacianVec_eq_curl_curl`, `norm_curl_sq_eq_gradNormSq`).
   - `gradInfNorm hs u` defines $\sum_{m,\ell=0}^2 \|\partial_m u_\ell\|_{L^\infty}$ for $5 < 2s$, and `curlInfNorm hs u` defines $\|\operatorname{curl} u\|_{L^\infty}$ agreeing with `eLpNorm ... ⊤ volume` (`curlInfNorm_eq_eLpNorm`).
   - `bkm_log_sobolev` (Beale–Kato–Majda 1984): proved unconditionally via a smooth dyadic Littlewood–Paley split and Poisson-summation periodic convolution kernels with uniform $L^1(\mathbb{T}^3)$ bounds. For every $s > 5/2$ and divergence-free $u \in H^s(\mathbb{T}^3)^3$,
     $$\|\nabla u\|_{L^\infty} \le C_{\mathrm{BKM}}(s)\Bigl(1 + \|\operatorname{curl} u\|_{L^\infty}\bigl(1 + \log(1 + \|u\|_{H^s})\bigr)\Bigr).$$
   - `bkm_log_sobolev_with_L2` states the corollary with $\log^+(1 + \|u\|_{H^s})$ and the additional $\|\operatorname{curl} u\|_{L^2}$ term.

5. **Periodic Gagliardo–Nirenberg and `L^∞` commutator estimates (`Commutator.lean`):**
   - `periodic_gagliardo_nirenberg`: for $r \ge 2$, $1 \le a \le r - 1$, $|\mu| = a$, and any real-valued trigonometric polynomial $h$,
     $$\|\partial^\mu h\|_{L^{2r/a}} \le (2r - 1)^{a(r-a)/2} \|h\|_{L^\infty}^{1 - a/r} \Bigl(\max_{|\nu|=r}\|\partial^\nu h\|_{L^2}\Bigr)^{a/r}.$$
   - `commutator_bound_galerkin`: for every integer $m \ge 3$, $N \in \mathbb{N}$, and $u \in \mathrm{GalerkinSpace}\,N$ lifted to $v \in H^m(\mathbb{T}^3)^3$,
     $$\bigl|\operatorname{Re}\langle B_N(u, u), v\rangle_{H^m}\bigr| \le C_m \|\nabla v\|_{L^\infty} \|v\|_{H^m}^2.$$
   - `galerkin_hm_local_bound`: for every $\nu > 0$, $m \ge 3$, and real $u_0 \in H^m(\mathbb{T}^3)^3$, on $[0, T_0]$ with the explicit $N$- and $\nu$-independent lifespan $T_0 = \mathrm{strongLifespan}\,m\,\|u_0\|_{H^m} = \bigl(2\,\mathrm{localCubicConst}\,m\,\sqrt{1 + \|u_0\|_{H^m}^2}\bigr)^{-1} > 0$,
     $$\|v_N(t)\|_{H^m}^2 \le 4(1 + \|u_0\|_{H^m}^2) \quad\text{and}\quad \nu \int_0^{T_0} \mathrm{gradNormSqHm}\,m\,(v_N(t))\,dt \le 5(1 + \|u_0\|_{H^m}^2).$$
   - `lerayConvHm` defines the bounded bilinear operator $H^m \times H^m \to H^{m-1}$ ($m \ge 3$) compatible with `lerayConvCLM` (`inclusionVec_lerayConvHm`), and `norm_inclusionVec_interp` establishes Fourier–Hölder interpolation $\|u\|_{H^r} \le \|u\|_{H^0}^{1-r/m}\|u\|_{H^m}^{r/m}$ for $0 \le r \le m$.

6. **Local strong well-posedness, continuation, and Beale–Kato–Majda criterion (`StrongBKM.lean`):**
   - `IsStrongSolution ν u₀ hm T u` formalizes real-valued, divergence-free continuous Duhamel solutions $u \in C([0, T]; H^m(\mathbb{T}^3)^3)$ ($m \ge 3$, $\nu > 0$) satisfying
     $$u(t) = e^{\nu t \Delta} u_0 - \int_0^t e^{\nu (t-s) \Delta} B(u(s), u(s))\,ds.$$
   - `IsStrongSolution.hasDerivWithinAt_l2` proves the strong $L^2$ differential equation, `IsStrongSolution.energy_eq` proves exact `L²` energy equality on $[0, T]$, `IsStrongSolution.weak_eq_boundary` establishes the weak formulation, and `IsGlobalStrongSolution.isLerayHopfWeakSolution` connects global strong solutions directly to `IsLerayHopfWeakSolution`.
   - `weak_strong_uniqueness` (Serrin–Prodi): any Leray–Hopf weak solution with the same initial datum coincides with any strong $H^m$ solution ($m \ge 3$) on $[0, T]$; `IsStrongSolution.unique` proves uniqueness among strong solutions on $[0, T]$.
   - `exists_strong_solution` and `exists_strong_solution_with_gronwall`: unconditional local existence on $[0, \mathrm{strongLifespan}\,m\,\|u_0\|_{H^m}]$ for every $\nu > 0$, $m \ge 3$, and real divergence-free $u_0 \in H^m(\mathbb{T}^3)^3$, together with the `H^m` Grönwall inequality `IsStrongSolution.hm_gronwall`:
     $$\|u(t)\|_{H^m}^2 \le \|u_0\|_{H^m}^2 \exp\!\left(2 C_m \int_0^t \|\nabla u(s)\|_{L^\infty}\,ds\right).$$
   - `exists_extension_of_bounded` and `exists_maximal_strong_solution`: if $\|u(t)\|_{H^m}$ stays bounded on $[0, T)$ ($T > 0$), $u$ extends strongly past $T$; the unique maximal strong solution on $[0, T^*)$ (`Tstar = maximalStrongTime ν u₀ hm > 0`) blows up in $H^m$ as $t \uparrow T^*$ whenever $T^* < \infty$.
   - `bkm_bound_of_integrable_vorticity`, `bkm_continuation`, and `bkm_blowup` (**Beale–Kato–Majda 1984**): if a strong $H^m$ solution ($m \ge 3$) on $[0, T)$ ($T > 0$) satisfies $\int_0^T \|\operatorname{curl} u(t)\|_{L^\infty}\,dt < \infty$ (`IntegrableOn`), then $\|u(t)\|_{H^m}$ is uniformly bounded on $[0, T)$ and $u$ extends strongly past $T$; contrapositively, if $T^* < \infty$, then $\|\operatorname{curl} u(\cdot)\|_{L^\infty}$ is not integrable on $[0, T^*)$ and $\int_{[0,T^*)}^- \|\operatorname{curl} u(t)\|_{L^\infty}\,dt = \infty$.
   - Non-vacuous witnesses:
     - `isGlobalStrongSolution_singleMode` and `maximalStrongTime_singleMode_eq_top`: exact shear-mode solution $e^{-\nu(2\pi)^2 t}\,(2\cos(2\pi x_1)\,e_2)$ in $H^m(\mathbb{T}^3)^3$ with $T^* = \infty$.
     - `lerayConvHm_crossModeInitHm_ne_zero` and `exists_strong_solution_crossMode`: two-mode real divergence-free initial datum in $H^m(\mathbb{T}^3)^3$ with provably nonzero initial convective nonlinearity and an instantiated local strong solution.

Note: The weak formulation is stated for test functions in $C^1([0, T]; H^3(\mathbb{T}^3)^3)$ (sufficient for smooth divergence-free test functions and aligned with the $H^{-3}$ duality bound). The strong energy inequality holds from $s = 0$ and Lebesgue-a.e. $s > 0$ for all $t \ge s$ (Robinson–Rodrigo–Sadowski Theorem 4.6), obtained by extracting a further a.e.-pointwise-convergent subsequence from the strong $L^2([0, T]; L^2(\mathbb{T}^3)^3)$ convergence. Strong solutions are constructed for integer Sobolev exponents $m \ge 3$ (matching the `Convection`/`LerayHopf` $H^3$ pairing and multinomial `H^m` commutator identity), while `bkm_log_sobolev` holds for all real $s > 5/2$.

## Integration with Existing Modules

- **`TruthMines.Core.Analysis.FluidKinetic.PeriodicSobolev.*`:** Reuses `PeriodicSobolevVec`, `torusFreq`, `sobolevWeight`, `lerayProjCLM`, `leraySymbol`, `divCLM`, `partialDerivCLM`, `negLaplacianCLM`, `sobolevEmbedConst`, `sobolevAlgebraConst`, `mulCLM`, `toL2VecEquiv`, `freqCutoffCLM`, and `EuclideanPeriodization`'s `MeasureSpace UnitAddCircle`.
- **Mathlib ODE infrastructure:** `Galerkin.lean` uses Mathlib's `Mathlib.Analysis.ODE.PicardLindelof` (`IsPicardLindelof`, `ODE.FunSpace.exists_isFixedPt_next`, `ODE.hasDerivWithinAt_picard_Icc`) and `Mathlib.Analysis.ODE.ExistUnique` (`ODE_solution_unique_of_mem_Icc_right`) directly rather than `TruthMines.Core.Analysis.ODE.LocalFlow`, since the finite-dimensional autonomous ODE is constructed on the closed real Banach subspace `GalerkinSpace N` via uniform energy-ball step sizes.
- **Existing Navier–Stokes packages on `main`:** `TruthMines/NavierStokes3DOrbitAndAPosteriori/` and `TruthMines/NavierStokesLeiLinRadius/` are left unmodified. `NavierStokes3DOrbitAndAPosteriori` uses unscaled integer wavevectors (`Wavevector := Fin 3 → ℤ`, `waveNormSq`) and scalar Grönwall estimates, while `NavierStokesLeiLinRadius` zeroes out the $k = 0$ mode for specialized Wiener/mild-solution estimates; by contrast, `PeriodicSobolev` and this directory use the unit-torus frequency `torusFreq k = 2π k` and retain the mean mode $k = 0$.

## References

* J. T. Beale, T. Kato, and A. Majda, *Remarks on the breakdown of smooth solutions for the 3-D Euler equations*, Comm. Math. Phys. **94** (1984), 61–66.
* T. Kato and G. Ponce, *Commutator estimates and the Euler and Navier–Stokes equations*, Comm. Pure Appl. Math. **41** (1988), 891–907.
* A. J. Majda and A. L. Bertozzi, *Vorticity and Incompressible Flow*, Ch. 3 (Theorems 3.6 and 3.9).
* R. Temam, *Navier–Stokes Equations: Theory and Numerical Analysis*, Ch. II §1 & Ch. III §3 (Theorem 3.1).
* J. C. Robinson, J. L. Rodrigo, and W. Sadowski, *The Three-Dimensional Navier–Stokes Equations: Classical Theory*, Ch. 3–4 (Theorems 4.4 and 4.6) and Ch. 6–8 (local strong well-posedness, weak–strong uniqueness, and Beale–Kato–Majda criterion).
