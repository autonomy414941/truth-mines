# Viscous Obukhov Dynamics and 3D Anisotropic `L³` Rigidity (`TruthMines.NavierStokesObukhovDynamicsAndAnisotropicRigidity`)

Pure-kernel Lean 4 formalization of the solution-level double-exponential phase transition (`b < α / 2` infinite-shell blow-up vs. `b > α / 2` unconditional arbitrary-sign global regularity) for the forced viscous Obukhov shell cascade of 3D Navier–Stokes, together with the genuine 3D spatial Lebesgue (`MeasureTheory.volume` on `Vec3 = Fin 3 → ℝ`) `L²(ℝ³)` / `L³(ℝ³)` anisotropic trichotomy for the divergence-free Newton–Gibbon–Sreenivasan swirl velocity field and lacunary 3D Fourier-triad classification.

All proofs compile under `Lean v4.35.0` using only the standard axioms `{propext, Classical.choice, Quot.sound}` (`0 sorry`, `0 native_decide`, `0` custom axioms, and `0` broad `import Mathlib`).

## Relationship to Existing Modules

This package is strictly disjoint from `TruthMines.NavierStokes3DOrbitAndAPosteriori` (which formalizes Kiriukhin's octahedral Fourier-lattice orbit stretching matrices, Brunk–Giesselmann–Tscherpel Condition (42) multi-window restarting, and 1-parameter isotropic parabolic `U_s(x) = s U(s x)` ancient `L²` profiles):

- No viscous Obukhov shell ODE, double-exponential scale sequence `N_k = N₀^(b^k)`, Nagumo backward trapping barrier, or countable-product Arzelà–Ascoli infinite-shell (`K = ∞`) ODE construction appears in `TruthMines.NavierStokes3DOrbitAndAPosteriori`.
- No 2-parameter anisotropic `(τ^(1/2), τ^(1/2), τ^(1/2 - h))` Jacobian on `Vec3 = Fin 3 → ℝ`, explicit divergence-free 3D Cartesian Gaussian swirl velocity field `ngsSwirlField`, or spatial `L³(ℝ³)` Lebesgue integral trichotomy across `h > 0`, `h = 0`, and `h < 0` appears in `TruthMines.NavierStokes3DOrbitAndAPosteriori`.

## Module Structure and Main Verified Theorems

### 1. `Defs.lean`
- **3D Euclidean vector calculus and physical scale symmetries**: `Vec3 = Fin 3 → ℝ`, `IsCartesianDivergenceFree`, `navierStokesVelocityScale_divergenceFree` (`u_λ(t, x) = λ u(λ² t, λ x)` preserves `∇ · u = 0`), and `axisymmetricCirculation_scale_invariant` (`Γ = r u_θ` invariant under Navier–Stokes scaling).
- **Viscous Obukhov shell systems (`K < ∞` and `K = ∞`)**:
  - `ScaleSequence` and `doubleExpScale N₀ b` (`N_k = N₀^(b^k)` for `N₀ > 1, b > 1`);
  - `shellBesovTerm`, `InShellBesov`, `InShellSmooth`, `shellEnergy`, `HasInfiniteShellEnergyBound`, and `shellSobolevEnergy`;
  - Finite-Galerkin physical and rescaled vector fields (`obukhovPhysicalRHS`, `obukhovRescaledRHS`) and full infinite-shell (`K = ∞`) physical and rescaled vector fields (`obukhovInfinitePhysicalRHS`, `obukhovInfiniteRescaledRHS`), together with the exact viscous-deactivation rescaling equivalences `obukhovPhysicalRHS_eq_deactivated_rescaled` and `obukhovInfinitePhysicalRHS_eq_deactivated_rescaled`.

### 2. `SuperLacunaryGlobalRegularityAndThreshold.lean`
- **Exact `L²` and weighted `H^s` Galerkin energy identities**:
  - `galerkinObukhov_shellEnergy_hasDerivAt`: telescoping cancellation of convective energy transfer `∑_{k=0}^K X_k B_K(X, X)_k = 0`;
  - `forced_galerkinObukhov_a_priori_energy_bound`: derives the uniform trajectory kinetic-energy bound `e_K(X(t)) ≤ e_K(X(0)) + (T / (ν N₀²)) F_en` **a priori** from the forced ODE without assuming an external energy ceiling;
  - `galerkinObukhov_shellSobolevEnergy_hasDerivAt`: exact adjacent-shell commutator identity for `(d/dt) ℰ_{s,K}(X(t))`.
- **Asymptotic high-shell viscous dominance vs. low-shell counterexample (`b > α / 2`)**:
  - `low_shell_stretching_exceeds_damping_witness`: explicit verified finite witness (`K = 1, ν = 1, N₀ = 2, b = 2, α = 3, s = 1, X = (4, 1), f = (24, -16)`) where low-shell stretching (`32`) strictly exceeds viscous `H^s` dissipation (`16`), showing that uniform damping does **not** hold on every shell without an asymptotic shell threshold `k_*` or an additive lower-shell constant `Λ_*`;
  - `high_shell_asymptotic_viscous_dominance_of_b_gt_half_alpha`: proves that for `b > α / 2`, viscous damping strictly dominates nonlinear stretching on all sufficiently high shells `j ≥ k_*`;
  - `unconditional_doubleExp_sobolev_global_regularity_of_b_gt_half_alpha`: proves a cutoff-independent (`K`-uniform) and `s`-uniform exponential global `H^s` and `𝒞^s` bound for **arbitrary-sign** (`X_k(t) ∈ ℝ`) solutions whenever `b > α / 2`.

### 3. `AnisotropicL3RigidityAndTriads.lean`
- **Lacunary 3D Fourier-triad classification**:
  - `lacunary_surviving_fourier_triad_classification` and `lacunary_three_distinct_shells_fourier_triad_impossible`: proves on `Vec3 = Fin 3 → ℝ` that under `2 c₂ N_n < c₁ N_{n+1}`, no three pairwise distinct frequency shells can form a resonant triad `η + ζ = ξ`, leaving only intra-shell and nearest-high interactions.
- **Exact 3D anisotropic Haar/Lebesgue Jacobian and spatial `L²(ℝ³)` / `L³(ℝ³)` integrals**:
  - `integral_vec3_anisotropic_div`: proves `∫_{ℝ³} g(x₀ / a₀, x₁ / a₁, x₂ / a₂) dx = (a₀ a₁ a₂) ∫_{ℝ³} g(y) dy` over `MeasureTheory.volume` on `Vec3`;
  - `ngsSwirlField_isCartesianDivergenceFree`: proves `∇ · u = 0` pointwise on `ℝ³` for the Newton–Gibbon–Sreenivasan Gaussian swirl field `ngsSwirlField τ h` (`arXiv:2612.09131v1`, §5.4);
  - `ngsSpatialKineticEnergy_eq` and `ngsSpatialKineticEnergy_tendsto_zero_of_lt_one_sixth`: evaluates the exact 3D spatial kinetic-energy integral `(1 / 2) ∫_{ℝ³} ‖u(τ, h, x)‖² dx` and proves its vanishing as `τ → 0⁺` across all `h < 1 / 6`;
  - `ngsSpatialL3Integral_trichotomy`: establishes the complete three-regime spatial Lebesgue `L³(ℝ³)` trichotomy for `∫_{ℝ³} ‖u(τ, h, x)‖³ dx`:
    1. `h > 0`: `∫_{ℝ³} ‖u‖³ dx ≥ C_{3,swirl} τ^(-4 h) → +∞` as `τ → 0⁺` (including the energy-vanishing window `0 < h < 1 / 6`);
    2. `h = 0`: `∫_{ℝ³} ‖u‖³ dx = C_{3,tot} > 0` for all `τ > 0`;
    3. `h < 0` (including the oblate exponent `h = -1 / 4`): `C_{3,pol} τ^(-h) ≤ ∫_{ℝ³} ‖u‖³ dx ≤ C_{3,tot} τ^(-h)` on `(0, 1]`, so `∫_{ℝ³} ‖u‖³ dx → 0` as `τ → 0⁺` even when `-1 / 2 < h < 0` (where the pointwise origin velocity `τ^(-1/2 - h)` diverges).

### 4. `InfiniteShellDynamicalObukhovBlowup.lean`
- **Full solution-level infinite-shell (`K = ∞`) dynamical blow-up (`1 < b < α / 2`)**:
  - `backward_trapping_rectangle_invariance` and `galerkin_rescaled_obukhov_trapped_solution_of_barriers`: combines clamped global Picard–Lindelöf existence (`IsPicardLindelof.exists_eq_forall_mem_Icc_hasDerivWithinAt₀`) on `Fin (K + 1) → ℝ` with backward Nagumo boundary invariance to build trapped `C¹` Galerkin trajectories terminating at `x^{(K)}(0) = x_term`;
  - `infinite_shell_rescaled_obukhov_solution_of_barriers`: embeds the trapped Galerkin solutions into the countable Tychonoff product `∀ k : ℕ, C(Icc (-T₀) 0, ℝ)_b`, extracts a convergent diagonal subsequence via `BoundedContinuousFunction.arzela_ascoli₂` and `CompactSpace.tendsto_subseq`, passes to the limit in the interval-integral equation, and upgrades the limit via the Fundamental Theorem of Calculus to an exact two-sided `HasDerivAt` solution of the `K = ∞` ODE on `[-T₀, 0]`;
  - `doubleExp_infinite_shell_dynamical_blowup_of_b_lt_half_alpha`: instantiates the `C¹` viscous cutoff spline barriers for `1 < b < α / 2` (Stan Palasek, `arXiv:2605.13827v1`, Theorems 1.3 & 1.8 and Propositions 3.3 & 3.4), proving smooth `𝒞^∞` pre-blowup regularity on `[-T₀, 0)`, uniform finite kinetic energy on `[-T₀, 0]`, per-mode unforced neighborhoods `f_k ≡ 0` near `t = 0`, uniform Besov decay `‖f(t)‖_{𝒞^σ} → 0` as `t → 0⁻` for all `σ > 0`, and terminal `𝒞^s` / `H^s` blow-up at `t = 0`.

### 5. `Questions.lean`
- Registers the four settled `#frontier` propositions (`DoubleExpInfiniteShellDynamicalBlowupSubHalfAlpha`, `UnconditionalDoubleExpSobolevGlobalRegularitySuperHalfAlpha`, `NgsSwirlSpatialL3AnisotropicTrichotomy`, `Lacunary3DFourierTriadClassification`) and two open follow-up `#frontier` questions (`UnforcedViscousDoubleExpObukhovBlowupQuestion`, `CriticalHalfAlphaDoubleExpObukhovGlobalRegularityQuestion`).

## References
- Stan Palasek, *Finite-time blow-up in an elementary model of the 3D Navier–Stokes equations*, `arXiv:2605.13827v1` (May 2026) and `arXiv:2610.29012` (October 2026).
- Paul K. Newton, John D. Gibbon, and Katepalli R. Sreenivasan, `arXiv:2612.09131v1` (December 2026, §5.4).
