# 3D Periodic Incompressible Navier–Stokes: Galerkin Approximations and Leray–Hopf Weak Solutions

This directory implements **Track 10, item 2** (`fluid-kinetic-pde`,
`TruthMines/Core/FOUNDATIONS.md`) under `TruthMines.Core.Analysis.FluidKinetic.NavierStokes`.
It establishes the spectral convective form and dual Sobolev estimates, global existence and
uniqueness of finite-dimensional Fourier–Leray Galerkin approximations, and global existence of
Leray–Hopf weak solutions with the strong energy inequality on the unit three-torus
$\mathbb{T}^3 = (\mathbb{R}/\mathbb{Z})^3$.

All proofs are Lean 4 kernel-verified using only the standard axioms
(`propext`, `Classical.choice`, `Quot.sound`), with no `sorry`, `admit`, custom axioms,
`native_decide`, or `maxHeartbeats` overrides.

## Modules

| Module | Role | Key Declarations |
| --- | --- | --- |
| `Convection.lean` | Real-valued & divergence-free predicates on `PeriodicSobolevVec 3 s = H^s(𝕋³)³`, Sobolev inclusions, spectral differential operators, `H¹` gradient seminorm squared, bilinear Leray–convective operator $B(u,v) = \mathbb{P}\operatorname{div}(u \otimes v) : L^2 \times L^2 \to H^{-r}$ ($r > 5/2$), trilinear convective form $b_{\mathrm{div}}$, and physical-space integral bridge. | `IsRealVec`, `IsDivFree`, `isDivFree_iff_lerayProjCLM_eq_self`, `isDivFree_iff_divCLM_eq_zero`, `inclusionVec`, `partialDerivH1`, `partialDerivH3`, `negLaplacianH2`, `negLaplacianH3`, `gradNormSq`, `HasFiniteGradNorm`, `h1Lift`, `lerayConvCLM`, `isRealVec_lerayConvCLM`, `convectiveCoeff_eq_divConvectiveCoeff`, `convectiveTrilinDiv`, `convectiveTrilinDiv_eq_pairing`, `abs_convectiveTrilinDiv_le`, `convectiveTrilinDiv_skew`, `convectiveTrilinDiv_self_eq_zero`, `convectiveTrilinDiv_eq_integral` |
| `Galerkin.lean` | Shared Fourier cube truncation helpers, closed, complete Fourier–Leray Galerkin spaces (`N`-mode truncation; no `FiniteDimensional` instance), `C¹` ODE vector field, global existence on $[0,\infty)$ and uniqueness on $[0, T]$ (and $[0,\infty)$) for any $\nu > 0$ and real-valued $u_0 \in L^2(\mathbb{T}^3)^3$, exact energy equality, uniform $L^\infty_t L^2_x$ / global gradient-seminorm / $H^{-3}$ Lipschitz bounds, and Galerkin weak formulation. | `exists_subset_freqCube`, `tendsto_sum_freqCube_of_summable`, `freqCutoffVec`, `tendsto_freqCutoffVec`, `galerkinProj`, `galerkinLift`, `tendsto_galerkinProj`, `GalerkinSpace`, `instCompleteSpaceGalerkinSpace`, `galerkinStokesCLM`, `galerkinConvCLM`, `galerkinRHS`, `contDiff_galerkinRHS`, `re_inner_galerkinRHS_self`, `galerkin_energy_eq_on`, `galerkin_unique`, `galerkin_unique_Ici`, `GalerkinSolution`, `exists_galerkin_solution`, `galerkin_energy_eq`, `norm_galerkin_le`, `integral_gradNormSq_galerkin_le`, `norm_galerkinRHS_hneg3_le`, `galerkin_lipschitz_hneg3`, `galerkin_weak_eq_boundary`, `galerkin_weak_eq` |
| `LerayHopf.lean` | Global Leray–Hopf weak solutions on $[0,\infty)$ via diagonal Arzelà–Ascoli extraction in $H^{-3}$, Friedrichs-type compactness into strong $L^2([0,T]; L^2(\mathbb{T}^3)^3)$ convergence, passage to the limit in the weak formulation and strong energy inequality (from $s = 0$ and a.e. $s > 0$), measurable $H^1$ lift, convective physical-space integral form, and non-vacuous witnesses. | `IsLerayHopfWeakSolution`, `IsLerayHopfWeakSolution.weak_eq`, `IsLerayHopfWeakSolution.weak_eq_integral`, `IsLerayHopfWeakSolution.aestronglyMeasurable`, `exists_lerayHopf_weak_solution_with_approximation`, `exists_lerayHopf_weak_solution`, `exists_h1_lift_of_lerayHopf`, `singleModeInit`, `singleModeSolution`, `singleModeSolution_energy_eq`, `singleModeSolution_strict_decay`, `isLerayHopfWeakSolution_singleMode`, `crossModeInit`, `isRealVec_crossModeInit`, `isDivFree_crossModeInit`, `lerayConvCLM_crossModeInit_ne_zero`, `crossModeInit_pos_dissipation` |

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

Note: The weak formulation is stated for test functions in $C^1([0, T]; H^3(\mathbb{T}^3)^3)$ (sufficient for smooth divergence-free test functions and aligned with the $H^{-3}$ duality bound). The strong energy inequality holds from $s = 0$ and Lebesgue-a.e. $s > 0$ for all $t \ge s$ (Robinson–Rodrigo–Sadowski Theorem 4.6), obtained by extracting a further a.e.-pointwise-convergent subsequence from the strong $L^2([0, T]; L^2(\mathbb{T}^3)^3)$ convergence.

## Integration with Existing Modules

- **`TruthMines.Core.Analysis.FluidKinetic.PeriodicSobolev.*`:** Reuses `PeriodicSobolevVec`, `torusFreq`, `sobolevWeight`, `lerayProjCLM`, `leraySymbol`, `divCLM`, `partialDerivCLM`, `negLaplacianCLM`, `sobolevEmbedConst`, `toL2VecEquiv`, `freqCutoffCLM`, and `EuclideanPeriodization`'s `MeasureSpace UnitAddCircle`.
- **Mathlib ODE infrastructure:** `Galerkin.lean` uses Mathlib's `Mathlib.Analysis.ODE.PicardLindelof` (`IsPicardLindelof`, `ODE.FunSpace.exists_isFixedPt_next`, `ODE.hasDerivWithinAt_picard_Icc`) and `Mathlib.Analysis.ODE.ExistUnique` (`ODE_solution_unique_of_mem_Icc_right`) directly rather than `TruthMines.Core.Analysis.ODE.LocalFlow`, since the finite-dimensional autonomous ODE is constructed on the closed real Banach subspace `GalerkinSpace N` via uniform energy-ball step sizes.
- **Existing Navier–Stokes packages on `main`:** `TruthMines/NavierStokes3DOrbitAndAPosteriori/` and `TruthMines/NavierStokesLeiLinRadius/` are left unmodified. `NavierStokes3DOrbitAndAPosteriori` uses unscaled integer wavevectors (`Wavevector := Fin 3 → ℤ`, `waveNormSq`) and scalar Grönwall estimates, while `NavierStokesLeiLinRadius` zeroes out the $k = 0$ mode for specialized Wiener/mild-solution estimates; by contrast, `PeriodicSobolev` and this directory use the unit-torus frequency `torusFreq k = 2π k` and retain the mean mode $k = 0$.

## References

* R. Temam, *Navier–Stokes Equations: Theory and Numerical Analysis*, Ch. II §1 & Ch. III §3 (Theorem 3.1).
* J. C. Robinson, J. L. Rodrigo, and W. Sadowski, *The Three-Dimensional Navier–Stokes Equations: Classical Theory*, Ch. 3–4 (Theorems 4.4 and 4.6).
