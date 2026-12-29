# 3D Periodic Incompressible Euler: Local Strong Well-Posedness, Energy Conservation, and Beale–Kato–Majda Criterion

This directory implements **Track 10, item 2** (`fluid-kinetic-pde`,
`TruthMines/Core/README.md`, formerly `FOUNDATIONS.md`) under `TruthMines.Core.Analysis.FluidKinetic.Euler`.
It proves unconditional local strong `H^m` (`m ≥ 3`) well-posedness, exact kinetic-energy
conservation, maximal-interval continuation, and the original **Beale–Kato–Majda (1984)**
blow-up / continuation criterion for the 3D unforced periodic incompressible Euler equations
(`ν = 0`) on the unit three-torus `𝕋³ = (ℝ/ℤ)³`.

All proofs are Lean 4 kernel-verified using only the standard axioms
(`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`, `admit`, custom axioms,
`native_decide`, or `maxHeartbeats` overrides.

## Modules

| Module | Role | Key Declarations |
| --- | --- | --- |
| `InviscidGalerkin.lean` | Inviscid (`ν = 0`) Fourier–Leray Galerkin global ODE existence and exact kinetic-energy conservation, `H^m` energy / Grönwall / uniform `N`-independent local bounds on `[0, strongLifespan m ‖u₀‖]`, bounded `L²` convective operator `lerayConvH2`, pointwise gradient-supremum trilinear estimate, quantitative `L²` Cauchy estimate, inviscid Galerkin limit passage (`IsEulerBoundedSolution`), and `L²` uniqueness. | `abs_convectiveTrilinDiv_self_gradInfNorm_le`, `lerayConvH2`, `exists_euler_galerkin_solution`, `euler_galerkin_energy_eq`, `euler_galerkin_hm_energy_ineq`, `euler_galerkin_hm_gronwall`, `euler_galerkin_hm_local_bound`, `IsEulerBoundedSolution`, `euler_bounded_unique`, `exists_euler_bounded_solution_with_gronwall` |
| `StrongBKM.lean` | Strong `C([0, T]; H^m) ∩ C¹([0, T]; H^{m-1})` 3D Euler solutions, advection equivalence `ℙ div(u ⊗ u) = ℙ((u · ∇) u)`, exact kinetic-energy conservation, weak formulation, uniqueness, unconditional local strong well-posedness (via right-continuity from Grönwall, time-shifting, and Euler time-reversibility `v(t) = -u(t₀ - t)`), global `H^m` Grönwall, continuation, maximal strong solution on `[0, T*)` with `H^m` blow-up, original Beale–Kato–Majda (1984) continuation and blow-up criterion, and non-vacuous witnesses (steady shear flow, helical Beltrami flow with `curl u = 2π u`, and non-stationary nonlinear flow). | `IsEulerStrongSolution`, `IsEulerStrongSolutionOnIco`, `IsGlobalEulerStrongSolution`, `euler_conv_eq_advection`, `IsEulerStrongSolution.hasDerivWithinAt_hm1`, `IsEulerStrongSolution.energy_eq`, `IsEulerStrongSolution.weak_eq_boundary`, `IsEulerStrongSolution.unique`, `exists_euler_strong_solution_with_gronwall`, `exists_euler_strong_solution`, `IsEulerStrongSolution.hm_gronwall`, `exists_euler_extension_of_bounded`, `maximalEulerTime`, `maximalEulerTime_pos`, `exists_maximal_euler_solution`, `euler_bkm_bound_of_integrable_vorticity`, `euler_bkm_continuation`, `euler_bkm_blowup`, `isGlobalEulerStrongSolution_singleMode`, `maximalEulerTime_singleMode_eq_top`, `curlInfNorm_singleModeInitHm_pos`, `beltramiInitHm`, `curlVec_beltramiInitHm_eq`, `isGlobalEulerStrongSolution_beltrami`, `maximalEulerTime_beltrami_eq_top`, `exists_euler_strong_solution_crossMode` |

## Integration with Existing Modules

- Reuses `TruthMines.Core.Analysis.FluidKinetic.PeriodicSobolev.*` (`PeriodicSobolevVec`,
  `torusFreq`, `freqCube`, `lerayProjCLM`, `leraySymbol`, `partialDerivCLM`,
  `sobolevEmbedConst`, `sobolevAlgebraConst`, `mulCLM`).
- Reuses `TruthMines.Core.Analysis.FluidKinetic.NavierStokes.{Convection,Galerkin,VorticityBKM,Commutator,StrongBKM}`
  directly without modifying any file under `NavierStokes/`:
  - `GalerkinSpace`, `galerkinRHS 0 N`, `GalerkinSolution 0 N`, `galerkin_energy_eq_on`,
    `galerkin_unique`, `tendsto_galerkinProj`, `tendsto_freqCutoffVec`.
  - `commutatorConst`, `commutator_bound_galerkin`, `localCubicConst`, `strongLifespan`,
    `gronwall_continuous_le`, `lerayConvHm`, `inclusionVec_lerayConvHm`,
    `norm_inclusionVec_interp`.
  - `bkmLogSobolevConst`, `bkm_log_sobolev`, `gradInfNorm`, `curlInfNorm`, `curlVec`,
    `convectiveTrilinDiv`, `convectiveTrilinDiv_skew`, `convectiveTrilinDiv_self_eq_zero`,
    `convectiveTrilinDiv_eq_integral`.
  - Concrete initial data `singleModeInitHm` and `crossModeInitHm`.

## References

* J. T. Beale, T. Kato, and A. Majda, *Remarks on the breakdown of smooth solutions for the
  3-D Euler equations*, Comm. Math. Phys. **94** (1984), 61–66.
* A. J. Majda and A. L. Bertozzi, *Vorticity and Incompressible Flow*, Ch. 3 (Theorems 3.4,
  3.6, and 3.9).
* T. Kato, *Nonstationary flows of viscous and ideal fluids in ℝ³*, J. Funct. Anal. **9**
  (1972), 296–305.
* J. C. Robinson, J. L. Rodrigo, and W. Sadowski, *The Three-Dimensional Navier–Stokes
  Equations: Classical Theory*, Ch. 6–8.
