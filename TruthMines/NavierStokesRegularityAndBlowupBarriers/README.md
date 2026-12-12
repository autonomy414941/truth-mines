# Navier–Stokes Regularity Criteria, Breakthrough Phase Boundaries, and Non-Weakened Blow-Up Reductions

Pure-kernel Lean 4 formalization (`0 sorry`, `0 native_decide`, standard axioms only) advancing
beyond passive barrier cataloging to establish **new analytical regularity breakthroughs** and
**essential non-weakened (`↔`) reductions** for the three-dimensional incompressible Navier–Stokes
equations (complementing and disjoint from `TruthMines.NavierStokes3DOrbitAndAPosteriori`).

## Key Breakthroughs and Non-Weakened Reductions

1. **Sharp Super-Lacunary Forced Regularity Phase Transition (`b > α / 2` & `b = α / 2`) vs.
   Double-Exponential Viscous Blow-Up (`1 < b < α / 2`)**
   (`LacunaryObukhovShellBlowupAndBarriers.lean`, building on Stan Palasek,
   `arXiv:2605.13827v1`, May 2026):
   - Proves that on double-exponential frequency shells $N_k = N_0^{b^k}$ ($N_0 > 1$), for **every**
     exponent $b > \alpha / 2$ (and at the critical boundary $b = \alpha / 2$ under the sharp small-energy
     threshold $2 E_{\max} \le \nu^2$), viscous dissipation $-\nu N_k^2$ uniformly dominates convective
     stretching $N_{k-1}^\alpha X_{k-1}(t)$ across all shells $k \ge 1$ and all Galerkin cutoffs $K$,
     forcing **unconditional uniform $\mathcal{C}^\infty$ regularity under arbitrary smooth forcing $f$**
     and isolating Palasek's viscous forced blow-up ($1 < b < \alpha / 2$) to a bounded super-exponential
     island $(1, \alpha / 2)$.
   - Formalizes exact `HasDerivAt` Galerkin energy conservation/dissipation, sharp $\alpha \le 2$ global
     Besov $\mathcal{C}^s$ persistence, Looi–Palasek quantitative $\alpha < 3$ unforced persistence,
     backward Nagumo–Grönwall trapping invariance via $g(s) = (\max(0, y(s)))^2$, and double-exponential
     $\mathcal{C}^s$ blow-up with pre-blowup $\mathcal{C}^\infty$ smoothness and vanishing deactivation
     force.

2. **Three-Norm $(L^1, L^2, L^\infty)$ Core-Decoupled Axisymmetric Swirl Regularity: Lowering
   Palasek's Remark 1.4 Exponent ($k = 3 / 4 \to k = 1 / 2$) and Reaching Zero Pointwise Decay
   ($k_{\text{pointwise}} = 0$)**
   (`AxisymmetricLogarithmicSwirlAndHardyBarrier.lean`, advancing beyond Stan Palasek,
   `arXiv:2610.29012v1`, October 2026):
   - Proves genuine `intervalIntegral` radial logarithmic Cauchy–Schwarz, truncated axisymmetric Hardy,
     and cylindrical-trace swirl inequalities while decoupling the inner core truncation parameter
     $\delta_{\text{core}} = \ell_0^{-4}$ ($\rho = \min(\delta_{\text{core}} / \lambda, r_1)$) from the
     pointwise circulation ceiling $M = \|\Gamma_0\|_{L^\infty}$.
   - Combines coupled $(J, \Omega)$ dissipation cancellation and $(2 / 3, 1 / 3)$ far-field interpolation
     with a connected-interval `IsClosed.csInf_mem` + `intermediate_value_Icc` bootstrap theorem to
     establish the unified sparse-annulus phase boundary
     $\alpha \ge \max\left\{\frac{5 - 3\sigma}{4}, \frac{2 - \sigma}{2}, 0\right\}$:
     * $\sigma = 0$: recovers Palasek's uniform logarithmic criterion $k = 5 / 4$ (Theorem 1.1);
     * $\sigma = 1$ (unit logarithmic octave width): strictly improves Palasek's Remark 1.4 exponent
       from $k = 3 / 4$ down to $k = 1 / 2$, witnessed by swirl profiles where
       $\ell^{3/4} \Gamma^\sharp(e^{-\ell}) \to +\infty$;
     * $\sigma = 2$ (annular measure $O(\ell^{-1})$ per octave): reaches $\alpha = 0$ (**zero pointwise
       axis decay**), permitting full non-decaying critical spikes $|\Gamma| = M$ arbitrarily close to
       $r = 0$, alongside genuine `intervalIntegral` lower-bound proofs of both the uniform $k = 1$
       $(\varepsilon L)$ Hardy wall and the $k = 5 / 4$ $(\Sigma L)$ octave scaling.

3. **Non-Weakened Three-Way Full 3D Navier–Stokes Finite-Horizon Equivalence (`↔`), Exact 3D
   Lacunary Fourier-Triad Vanishing, and Anisotropic Concentrating Swirl Calculus**
   (`NonWeakenedNavierStokesEquivalenceAndTriadReduction.lean`; Leray 1934, Prodi–Serrin–Ladyzhenskaya,
   Beale–Kato–Majda 1984, Constantin–Fefferman 1993, Newton–Gibbon–Sreenivasan
   `arXiv:2612.09131v1`, December 2026):
   - Proves via genuine `HasDerivAt` and `intervalIntegral` calculus that under the exact 3D
     Navier–Stokes enstrophy identity $\frac{1}{2} W'(t) + \nu D(t) = S_{\text{stretch}}(t)$ and
     sharp $\frac{27}{256}$ Ladyzhenskaya–Gagliardo–Nirenberg absorption, uniform $H^1$ regularity
     $\sup_{t \in [0, T_*)} \|\omega(t)\|_2^2 < \infty$ holds **if and only if** the logarithmic
     supercritical positive stretching surplus
     $\mathcal{D}_+(t) = \frac{\max(0, S_{\text{stretch}}(t) - \nu D(t))}{1 + W(t)}$ is integrable on
     $[0, T_*)$, **if and only if** $\omega \in L^4_t([0, T_*); L^2_x)$ — and proves the non-oscillatory
     Leray minimum blow-up rate $W(t) \ge (4 K_3 (T_* - t))^{-1/2}$, sharp $1 / \sqrt{6}$ intermediate
     trace-free strain eigenvalue depletion, Constantin–Fefferman $(1 + W)^{-1/2}$ alignment closure,
     Prodi–Serrin ($2 / p + 3 / q = 1$), and Beale–Kato–Majda closures.
   - Proves on $\mathbb{R}^3$ / $\mathbb{T}^3$ that whenever shells obey $2 c_2 N_n < c_1 N_{n+1}$,
     every low-low-high forward-cascade triad and every three-distinct-shell triad vanishes identically,
     and distant low-shell strain is doubly-exponentially suppressed on $N_k = N_0^{b^k}$.
   - Verifies exact pointwise 3D Cartesian `HasDerivAt` incompressibility $\nabla \cdot u = 0$, origin
     blow-up $\tau^{-1/2 - h}$, closed-form radial Gaussian energy moments, kinetic-energy vanishing
     $E(\tau) \to 0$ across $0 < h < 1 / 6$, and critical $L^3(\mathbb{R}^3)$ divergence across all
     $h \ne 0$ for the Newton–Gibbon–Sreenivasan anisotropic Gaussian swirl field.

## Module Architecture

| File | Description |
| --- | --- |
| `Defs.lean` | 3D Cartesian `HasDerivAt` incompressibility, parabolic scaling, scale invariance of $\Gamma = r u^\theta$, Prodi–Serrin pairs, lacunary Obukhov shell systems, nonlinear flux cancellation, and Palasek Hardy–trace parameters |
| `LacunaryObukhovShellBlowupAndBarriers.lean` | Galerkin energy/dissipation `HasDerivAt` identities, $b > \alpha / 2$ & $b = \alpha / 2$ super-lacunary forced regularity phase transition, $\alpha \le 2$ & $\alpha < 3$ unforced persistence, Nagumo–Grönwall trapping invariance, and double-exponential blow-up |
| `AxisymmetricLogarithmicSwirlAndHardyBarrier.lean` | `intervalIntegral` radial logarithmic Cauchy–Schwarz, core-decoupled Hardy & trace swirl bounds, coupled $(J, \Omega)$ dissipation absorption, IVT continuity bootstrap, $k = 1 / 2$ ($\sigma = 1$) & $k_{\text{pointwise}} = 0$ ($\sigma = 2$) breakthroughs, and uniform $k = 1$ / $k = 5 / 4$ sharpness |
| `NonWeakenedNavierStokesEquivalenceAndTriadReduction.lean` | Three-way non-weakened (`↔`) 3D Navier–Stokes enstrophy / stretching-surplus equivalence, Leray blow-up rate, strain alignment & Prodi–Serrin / BKM closures, 3D lacunary Fourier-triad vanishing, and Newton–Gibbon–Sreenivasan swirl calculus |
| `Questions.lean` | `#frontier` registrations (`@[open_question, search_keys ...]`) pairing proved milestone theorems with exact non-weakened open Navier–Stokes frontier formulations |
