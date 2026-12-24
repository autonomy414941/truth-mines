# One-Sided Unpolarized Cauchy-Horizon Curvature Obstructions in $C^0 \cap W^{1,s}_{\mathrm{loc}}$ ($1 < s < \infty$, Including $s = 2$) and Future Sobolev Extension Spectra in Non-Special-Holonomy 4D Pure Vacuum

[`Main.lean`](Main.lean) establishes two complementary curvature-driven future continuous Sobolev
inextendibility results in four-dimensional Lorentzian geometry, each paired with kernel-verified
non-special-holonomy four-dimensional pure Einstein vacuum (`LorentzianMetric.IsVacuum`,
$\operatorname{Ric}(g) = 0$) realizations:

1. **One-Sided Unpolarized Cauchy-Horizon Curvature-Driven $C^0 \cap W^{1,s}_{\mathrm{loc}}$ ($1 < s < \infty$, Specifically $s = 2$) Inextendibility Without $L^2$ Reference Connection Bounds (`cauchyHorizonFutureBoundary4_empty_of_curvatureBlowUp`, `not_isFutureC0W1pLocExtendible4_of_globalOneSidedCauchyHorizon`, `one_sided_cauchy_horizon_futureBoundary_empty_of_curvatureBlowUp`, `one_sided_cauchy_horizon_curvature_inextendibility_W1s`, [`UnpolarizedTidalPropagation.lean`](UnpolarizedTidalPropagation.lean), [`CauchyHorizonScreenCurrentBase.lean`](CauchyHorizonScreenCurrentBase.lean), [`CauchyHorizonScreenCurrentLift.lean`](CauchyHorizonScreenCurrentLift.lean), [`CauchyHorizonScreenCurrentFlux.lean`](CauchyHorizonScreenCurrentFlux.lean), [`CauchyHorizonScreenCurrent.lean`](CauchyHorizonScreenCurrent.lean)) & Non-Special-Holonomy 4D Pure-Vacuum $\{1\}$ Witness (`nonspecial_holonomy_vacuum_oneSidedCauchyHorizon_witness`, [`OneSidedCauchyHorizonVacuumKernel.lean`](OneSidedCauchyHorizonVacuumKernel.lean), [`OneSidedCauchyHorizonVacuum.lean`](OneSidedCauchyHorizonVacuum.lean)):**
   Resolves the curvature-driven $C^0 \cap W^{1,s}_{\mathrm{loc}}$ ($1 < s < \infty$, including
   $s = 2$, $C^0 \cap W^{1,2}_{\mathrm{loc}}$) future inextendibility problem posed by Jan Sbierski
   (*Invent. Math.* **243** (2026), 961–991, pp. 3–4 & Remark 3.38, p. 20) in the setting of
   **one-sided unpolarized redshifted Cauchy horizons**—requiring **no** $L^q$ ($q > 1$) or $L^2$
   reference connection bounds, **no** second singular incoming null face (unlike Yangcheng Li's
   bifurcate characteristic two-sided initial shear-divergence theorems in
   [`hexagon:2612.01346v1`](https://hexagonmath.org/pdf/2612.01346v1)), and **no** polarization or
   Killing symmetry on either $(M, g)$ or $(M_{\mathrm{ext}}, g_{\mathrm{ext}})$—and verifies
   non-vacuity and sharpness of the $s > 1$ threshold inside the Lean 4 kernel on an explicit
   non-special-holonomy 4D pure Einstein vacuum spacetime with `futureSobolevSpectrum4` $= \{1\}$.

2. **Super-Quadratic ($2 < p < \infty$) Polarized Double-Null Tidal Curvature Obstruction Under Dual-Exponent $L^{p/(p-1)}$ Connection Bounds and Exact $[1, p_*)$ / $[1, p_*]$ Future Sobolev Extension Spectra in Non-Special-Holonomy Expanding Polarized $G_2$-Symmetric 4D Pure Vacuum (`nonspecial_holonomy_polarized_szekeres_vacuum_futureSobolevSpectrum4_Ico`, `nonspecial_holonomy_polarized_szekeres_vacuum_futureSobolevSpectrum4_Icc`, `polarized_double_null_curvature_obstruction_W1p`, [`DoubleNullCurvatureObstruction.lean`](DoubleNullCurvatureObstruction.lean), [`PolarizedSzekeresKernel.lean`](PolarizedSzekeresKernel.lean), [`PolarizedSzekeresVacuum.lean`](PolarizedSzekeresVacuum.lean)):**
   Determines exact half-open $[1, p_*)$ ($p_* \in (2, \infty)$) and closed $[1, p_*]$
   ($p_* \in [2, \infty)$, including $[1, 2]$ at $p_* = 2$) future continuous Sobolev extension
   spectra for four-dimensional expanding polarized $G_2$-symmetric pure Einstein vacuum metrics in
   local Szekeres double-null coordinate form without parallel vector fields, supported by a
   polarized double-null tidal curvature blow-up obstruction across $2 < p < \infty$.

## Main Results

### Part I: One-Sided Unpolarized Cauchy-Horizon Curvature Obstruction Across $1 < s < \infty$ (Including $s = 2$) and 4D Pure-Vacuum $\{1\}$ Witness

1. **Local Horizon-Face & Global Future $C^0 \cap W^{1,s}_{\mathrm{loc}}$ ($1 < s < \infty$, Including $s = 2$) Inextendibility (`cauchyHorizonFutureBoundary4_empty_of_curvatureBlowUp`, `not_isFutureC0W1pLocExtendible4_of_globalOneSidedCauchyHorizon`, [`CauchyHorizonScreenCurrent.lean`](CauchyHorizonScreenCurrent.lean)):**
   Let $(M, g, T)$ be a smooth four-dimensional time-oriented Lorentzian manifold satisfying
   `HasCompactCausalDiamonds4 g T` and carrying a one-sided unpolarized Cauchy-horizon collar
   `H : OneSidedCauchyHorizonCollar4 g T`:
   - a smooth chart `c_ch` with open target $I_u \times (-V_0, 0)_V \times W_{\mathrm{ang}}$ in
     which $g$ takes the regular one-sided double-null form
     $$g = -4\,\Omega_{\mathrm{ch}}(u, V, \theta)^2\,du\,dV + \gamma_{ab}(u, V, \theta)(dx^a + b^a(u, V, \theta)\,du)(dx^b + b^b(u, V, \theta)\,du)$$
     with nondegenerate lapse $0 < \Omega_{\mathrm{lo}} \le \Omega_{\mathrm{ch}} \le \Omega_{\mathrm{hi}}$,
     uniformly elliptic $2 \times 2$ screen metric
     $0 < \gamma_{\mathrm{lo}}|\xi|^2 \le \gamma_{ab}\xi^a\xi^b \le \gamma_{\mathrm{hi}}|\xi|^2$,
     bounded tangential derivatives on each compact sub-strip $K_u \times (-V_0, 0) \times K_{\mathrm{ang}}$,
     cross-transport control
     $|\partial_u \partial_V \gamma + b^a \partial_a \partial_V \gamma| \le C_K(1 + |\partial_V \gamma|)$,
     and transverse $V$-derivative envelope $M_V \in C^0(-V_0, 0) \cap L^1(-V_0, 0)$ satisfying only
     the finite first-moment condition $\int_{-V_0}^0 (-V)\,M_V(V)^2\,dV < \infty$ and
     $\sup_{V \in (-V_0, 0)} (-V) M_V(V) < \infty$ (permitting $M_V \notin L^q(-V_0, 0)$ for every
     $q > 1$, including $M_V \notin L^2(-V_0, 0)$), together with a smooth screen-orthonormal frame
     $(E_1, E_2)$; and
   - **exponentially redshifted polynomial-tail tidal curvature blow-up**
     `HasRedshiftCurvatureTailBlowUp4 H`: for the incoming null generator
     $e_{4,\mathrm{aff}} = \Omega_{\mathrm{ch}}^{-2}\partial_V$ and Eddington–Finkelstein
     retarded coordinate $V(\underline{u}) = -(2\kappa_-)^{-1} e^{-2\kappa_- \underline{u}}$
     ($\kappa_- > 0$, $\underline{u} \ge \underline{u}_0 \ge 1$), the complexified trace-free
     incoming tidal curvature
     $$f_{\mathrm{LS}}(u_0, \underline{u}, \theta) = \Omega_{\mathrm{ch}}^2 e^{-4\kappa_- \underline{u}} \cdot \tfrac{1}{2}\bigl(R(e_{4,\mathrm{aff}}, E_1, e_{4,\mathrm{aff}}, E_1) - R(e_{4,\mathrm{aff}}, E_2, e_{4,\mathrm{aff}}, E_2) + i\bigl(R(e_{4,\mathrm{aff}}, E_1, e_{4,\mathrm{aff}}, E_2) + R(e_{4,\mathrm{aff}}, E_2, e_{4,\mathrm{aff}}, E_1)\bigr)\bigr)$$
     has bounded $C^1_{\underline{u}}$ amplitude and spin-connection coefficient along
     $\underline{u} \mapsto (u_0, V(\underline{u}), \theta)$ while failing weighted
     $L^2$-integrability against some polynomial weight $q_{\mathrm{pow}} \ge 0$:
     $$\int_{\underline{u}_0}^{\infty} \underline{u}^{q_{\mathrm{pow}}}\,\|f_{\mathrm{LS}}(u_0, \underline{u}, \theta)\|^2\,d\underline{u} = \infty$$
     for every $u_0 \in I_u$ and Lebesgue-a.e. $\theta \in W_{\mathrm{ang}}$.

   Then:
   - **Local Horizon-Face Obstruction (`cauchyHorizonFutureBoundary4_empty_of_curvatureBlowUp`):**
     For **every** $1 < s < \infty$ (specifically $s = 2$, $C^0 \cap W^{1,2}_{\mathrm{loc}}$) and
     every proper $C^0 \cap W^{1,s}_{\mathrm{loc}}$ Lorentzian extension
     $\iota : (M, g) \hookrightarrow (M_{\mathrm{ext}}, g_{\mathrm{ext}})$ into any connected
     Hausdorff smooth four-manifold (with **no** field equation and **no** symmetry imposed on
     either $(M, g)$ or $(M_{\mathrm{ext}}, g_{\mathrm{ext}})$), the Cauchy-horizon future boundary
     is empty: `cauchyHorizonFutureBoundary4 g T H g_ext ι = ∅`.
   - **Global Future Inextendibility (`not_isFutureC0W1pLocExtendible4_of_globalOneSidedCauchyHorizon`):**
     If in addition `H` is globally outgoing-complete (`IsGlobalOneSidedCauchyHorizon4 H`, with
     `c_ch.source = Set.univ`, $I_u = (u_{\min}, \infty)$, $W_{\mathrm{ang}} = \mathbb{R}^2$, and a
     $C^2$ outgoing optical profile $U_{\mathrm{aff}}(u) \to \infty$ as $u \to \infty$), then
     $(M, g, T)$ admits **no** future $C^0 \cap W^{1,s}_{\mathrm{loc}}$ Lorentzian extension for
     any $1 < s < \infty$ (in particular `¬ IsFutureC0W1pLocExtendible4 g T 2`).

   **Proof mechanism (bypassing both Sbierski's Step 2 diffeomorphism obstacle and two-sided
   bifurcate characteristic data):**
   By exponent monotonicity (`HasWeakChartDerivativesInLpLoc4.mono_exponent`), any
   $C^0 \cap W^{1,s}_{\mathrm{loc}}$ extension ($s > 1$) restricts to $p = \min(s, 2) \in (1, 2]$.
   First, integrating the intrinsic unpolarized null tidal propagation identity
   $\nabla_{e_4}\Theta_{AB} = -\alpha_{AB} - (\Theta^2)_{AB} + \rho_{\mathrm{lap}}\Theta_{AB} + [\omega_{\mathrm{spin}}, \Theta]_{AB}$
   (`unpolarized_tidal_propagation_along_e4`, [`UnpolarizedTidalPropagation.lean`](UnpolarizedTidalPropagation.lean))
   by parts in $V$ against $(-V)(-\log(-V))^{-\beta}$ ($\beta = (q_{\mathrm{pow}} + 1)/p$) using
   the finite first moment $\int (-V) M_V(V)^2\,dV < \infty$ converts polynomial-tail blow-up of
   $f_{\mathrm{LS}}$ directly into $\int_{-V_1}^0 \|\partial_V \gamma(u_0, V, \theta)\|^p\,dV = \infty$
   along the **single** Cauchy-horizon collar (`not_integrableOn_screenDeriv_pow_of_redshiftCurvatureTailBlowUp4`,
   [`CauchyHorizonScreenCurrentBase.lean`](CauchyHorizonScreenCurrentBase.lean)). Second, on a
   first-exit future graph chart $t = f_{\mathrm{graph}}(\bar{x})$ around any hypothetical horizon
   boundary point, we construct a **one-sided** orthogonal-screen lift of the outgoing generator
   $K = \partial_u - b^a \partial_a$ and screen fields $X_a = \partial_a$ against the unit chart
   vertical $T_{\mathrm{unit}}$ (`S_a = X_a + Z_a K`, $Z_a = g(X_a, T_{\mathrm{unit}})/b$,
   [`CauchyHorizonScreenCurrentLift.lean`](CauchyHorizonScreenCurrentLift.lean)), prove a weighted
   ray-flux bound controlling the off-tube relative boost $q = \gamma^{ab} Z_a Z_b$ in
   $L^1(D_{b,\mathrm{win}})$ via only $M_V \in L^1(-V_0, 0)$ (so $(1 + \sqrt{q})^p \le 2^{p-1}(1 + q) \in L^1$
   holds across $1 < p \le 2$, [`CauchyHorizonScreenCurrentFlux.lean`](CauchyHorizonScreenCurrentFlux.lean)),
   and integrate the distributional divergence of the arctan-truncated screen current
   $\Phi_{\mathrm{win}}(b)\,\chi_u(u)\,\psi_V(V)\,\arctan(Z_a)\,S_c$ against the weak
   $W^{1,p}_{\mathrm{loc}}$ metric derivatives of $g_{\mathrm{ext}}$ to force finite $L^p_V$-energy
   of $\partial_V \gamma$ on a positive-measure slice, contradicting curvature-driven shear
   $L^p$-blow-up ([`CauchyHorizonScreenCurrent.lean`](CauchyHorizonScreenCurrent.lean)).

2. **Non-Special-Holonomy 4D Pure-Vacuum Non-Vacuity & Sharp $s = 1$ Endpoint Witness (`nonspecial_holonomy_vacuum_oneSidedCauchyHorizon_witness`, [`OneSidedCauchyHorizonVacuumKernel.lean`](OneSidedCauchyHorizonVacuumKernel.lean), [`OneSidedCauchyHorizonVacuum.lean`](OneSidedCauchyHorizonVacuum.lean)):**
   Constructs an explicit four-dimensional pure Einstein vacuum (`IsVacuum`) spacetime
   `(futureHorizonDomain4, redshiftSzekeresVacuumMetric4, redshiftSzekeresVacuumTimeOrient4)` on
   $(-1, \infty)_u \times (-1, 0)_v \times \mathbb{R}^2$ from the $w(c) = c^{-1/6}$
   Euler–Poisson–Darboux kernel superposition with Cauchy-horizon redshift area factor
   $3 + u - v > 2$:
   - solves $\operatorname{Ric}(g) = 0$ everywhere on `futureHorizonDomain4`, with trivial $6 \times 6$
     lowered Riemann bivector kernel and zero curvature-kernel / parallel tangent vectors at
     `szekeresRefPoint4` $= (0, -1/2, 0, 0)$;
   - under the regular horizon-crossing reparametrization
     $V(v) = -\bigl(\int_v^0 \exp(2\eta(0, r))\,dr\bigr) / V_{\mathrm{raw}} \in (-1, 0)$ (which
     cancels the singular redshift integral of $2\eta(u, v)$ identically so that
     $\Omega_{\mathrm{ch}}(u, V) = \sqrt{V_{\mathrm{raw}}}\exp(\eta(u, v) - \eta(0, v))$ is smooth
     and bounded above and below by positive constants up to $\{V = 0\}$, while Laplace asymptotics
     give $M_V(V) = 1 + (-V)^{-1}(4 - \log(-V))^{-2} \in L^1(-1, 0)$ with
     $\int_{-1}^0 (-V) M_V(V)^2\,dV < \infty$ and $|f_{\mathrm{LS}}(u_0, \underline{u})| \asymp \underline{u}^{-2}$,
     so $\int_1^\infty \underline{u}^3 \|f_{\mathrm{LS}}\|^2\,d\underline{u} = \infty$ at
     $q_{\mathrm{pow}} = 3$), directly inhabits `OneSidedCauchyHorizonCollar4`,
     `IsGlobalOneSidedCauchyHorizon4`, and `HasRedshiftCurvatureTailBlowUp4`, yielding
     `¬ IsFutureC0W1pLocExtendible4 ... s` for every $s > 1$ (specifically $s = 2$) via
     `not_isFutureC0W1pLocExtendible4_of_globalOneSidedCauchyHorizon`; and
   - admits an explicit even-reflection future $C^0 \cap W^{1,1}_{\mathrm{loc}}$ Lorentzian
     extension (`isFutureC0W1pLocExtendible4_redshiftSzekeresVacuum_one`), establishing
     `futureSobolevSpectrum4` $= \{1\}$ and proving both non-vacuity in non-special-holonomy 4D pure
     vacuum and sharpness of the $s > 1$ exponent threshold.

   **Scope note on black-hole interiors:** While the regular collar assumptions in
   `OneSidedCauchyHorizonCollar4` and polynomial-tail condition $\int \underline{u}^{q_{\mathrm{pow}}} \|f_{\mathrm{LS}}\|^2\,d\underline{u} = \infty$
   ($q_{\mathrm{pow}} = 2p_{\mathrm{tail}} - 1$ for $|f_{\mathrm{LS}}| \gtrsim \underline{u}^{-p_{\mathrm{tail}}}$)
   are modeled on the local outgoing Cauchy-horizon $\mathcal{CH}_i^+$ collar geometry and Luk–Sbierski
   [`arXiv:2604.04877v1`](https://arxiv.org/pdf/2604.04877) Theorem 4.10 / Proposition 4.11
   renormalized tidal asymptotics, this package **does not formalize** external Kerr exterior/interior
   nonlinear characteristic evolution PDEs; the only PDE-verified vacuum instantiation claimed in
   this repository is the explicit non-special-holonomy 4D pure-vacuum witness
   `redshiftSzekeresVacuumMetric4` above.

### Part II: Super-Quadratic ($2 < p < \infty$) Polarized Double-Null Obstruction and $[1, p_*)$ / $[1, p_*]$ Pure-Vacuum Spectra

3. **Non-Special-Holonomy Expanding Polarized $G_2$-Symmetric 4D Pure-Vacuum Metrics in Szekeres Form Realizing $[1, p_*)$ ($p_* > 2$) and $[1, p_*]$ ($p_* \ge 2$, Including $[1, 2]$ at $p_* = 2$) (`nonspecial_holonomy_polarized_szekeres_vacuum_futureSobolevSpectrum4_Ico`, `nonspecial_holonomy_polarized_szekeres_vacuum_futureSobolevSpectrum4_Icc`, [`PolarizedSzekeresKernel.lean`](PolarizedSzekeresKernel.lean), [`PolarizedSzekeresVacuum.lean`](PolarizedSzekeresVacuum.lean)):**
   Using Euler–Poisson–Darboux kernel superpositions
   $\psi(u, v) = a_0 \int_0^1 w(c)(3 + u + c)^{-1/2}(c - v)^{-1/2}\,dc$ on
   `futureHorizonDomain4` $= (-1, \infty)_u \times (-1, 0)_v \times \mathbb{R}^2$, for every
   $p_* \in (2, \infty)$ ($\alpha = 0$, spectrum $[1, p_*)$) and every $p_* \in [2, \infty)$
   ($\alpha = 2/p_*$, spectrum $[1, p_*]$, yielding $[1, 2]$ at $p_* = 2$), the metric
   $g_{p_*, \alpha} = -4 e^{2\eta(u,v)}du\,dv + (3 + u + v)(e^{-2\psi(u,v)}dx^2 + e^{2\psi(u,v)}dy^2)$
   satisfies `IsVacuum`, has trivial $6 \times 6$ lowered Riemann bivector kernel and zero
   curvature-kernel tangent vectors at `szekeresRefPoint4`, and has exact future continuous Sobolev
   extension spectrum $[1, p_*)$ (respectively $[1, p_*]$). With the future time orientation
   $\partial_u + \partial_v$, the area factor $3 + u + v$ increases strictly to the future in both
   null directions on $u \in (-1, \infty)$, so these are expanding polarized $G_2$-symmetric vacuum
   regions (polarized Gowdy-type), not focusing colliding-plane-wave spacetimes.

4. **Polarized Double-Null Tidal Curvature Obstruction Across $2 < p < \infty$ Under Dual-Exponent $L^{p/(p-1)}$ Connection Bounds (`polarized_double_null_curvature_obstruction_W1p`, [`DoubleNullCurvatureObstruction.lean`](DoubleNullCurvatureObstruction.lean)):**
   Under `HasCompactCausalDiamonds4 g T` and `IntrinsicDoubleNullTidalStructure4 g T (p / (p - 1))`
   ($2 < p < \infty$, dual exponent $p/(p-1) \in (1, 2)$), if for every $\delta \in (0, V_{\max})$
   the truncated one-signed incoming tidal integral $\sigma \mapsto \int_{-\delta}^{-\sigma} R_{\mathrm{low}}(v)\,dv$
   fails to lie in $L^p(0, \delta)$, then $(M, g, T)$ admits no future $C^0 \cap W^{1,p}_{\mathrm{loc}}$
   Lorentzian extension.

## Comparison with Closest Prior Art

* **Jan Sbierski, [*Invent. Math.* **243** (2026), 961–991 (`arXiv:2409.18838v2`)](https://arxiv.org/pdf/2409.18838), pp. 3–4 & Remark 3.38 (p. 20):**
  Sbierski poses *"an inextendibility statement in $C^0 \cap W^{1,p}_{\mathrm{loc}}$, $1 < p < \infty$"*
  as *"a challenging open problem"* (pp. 3–4), proves $C^{0,1}_{\mathrm{loc}}$ (Lipschitz)
  inextendibility from curvature blow-up (Theorem 3.14), and in Remark 3.38 (p. 20) notes that his
  integrated-curvature method for $C^0 \cap W^{1,2}_{\mathrm{loc}}$ is blocked at Step 2 because the
  boundary chart identification map need not extend as a $C^1$ diffeomorphism below Lipschitz
  regularity. While `polarized_double_null_curvature_obstruction_W1p` addresses the super-quadratic
  range $2 < p < \infty$ under dual-exponent $L^{p/(p-1)}$ ($p/(p-1) > 1$) connection bounds (and
  would require $H_{\mathrm{conn}} \in L^2$ at $p = 2$), Theorems
  `cauchyHorizonFutureBoundary4_empty_of_curvatureBlowUp` and
  `not_isFutureC0W1pLocExtendible4_of_globalOneSidedCauchyHorizon` resolve curvature-driven
  $C^0 \cap W^{1,s}_{\mathrm{loc}}$ inextendibility across the full range $1 < s < \infty$
  (specifically $s = 2$, $C^0 \cap W^{1,2}_{\mathrm{loc}}$) on one-sided unpolarized redshifted
  Cauchy horizons using only $M_V \in L^1(-V_0, 0)$ with $\int (-V) M_V(V)^2\,dV < \infty$.
* **Yangcheng Li, [`hexagon:2612.01346v1`](https://hexagonmath.org/pdf/2612.01346v1) (Dec 12, 2026), [`hexagon:2612.02652v1`](https://hexagonmath.org/pdf/2612.02652v1) (Dec 15, 2026) & [`hexagon:2612.02729v1`](https://hexagonmath.org/pdf/2612.02729v1) (Dec 16, 2026):**
  In `2612.01346v1`, Theorems 1.1 and 1.3 exclude future $C^0 \cap W^{1,s}_{\mathrm{loc}}$
  extensions ($s \ge p$, $1 < p \le 2$) on Luk's **bifurcate** 4D vacuum characteristic product
  $(0, U_*) \times (0, V_*) \times S^2$ when **both** initial null faces $\{u = 0\}$ and $\{v = 0\}$
  carry a.e. infinite initial shear $p$-energy, and Remark 6.4 (p. 21) explicitly notes that
  `2612.01346v1` does not deduce inextendibility from curvature blow-up alone. By contrast, on a
  **one-sided** Cauchy horizon (where the outgoing direction is regular and only the transverse
  direction $V \uparrow 0$ is singular), no second singular null face exists to rule out boundary
  points via an outgoing shear contradiction. Theorems
  `cauchyHorizonFutureBoundary4_empty_of_curvatureBlowUp` and
  `not_isFutureC0W1pLocExtendible4_of_globalOneSidedCauchyHorizon` establish one-sided
  curvature-driven $C^0 \cap W^{1,s}_{\mathrm{loc}}$ ($1 < s < \infty$) inextendibility directly
  from redshifted tidal curvature blow-up `HasRedshiftCurvatureTailBlowUp4` on a single horizon
  collar without imposing Einstein's vacuum equations or two-sided singular characteristic data, and
  `nonspecial_holonomy_vacuum_oneSidedCauchyHorizon_witness` verifies that a single one-sided
  redshifted 4D pure-vacuum horizon without parallel vectors already forces exact spectrum $\{1\}$.
* **Jonathan Luk & Jan Sbierski (`arXiv:2604.04877v1`), Peter Cameron & Jan Sbierski (`arXiv:2609.05167`), Sebastian Gurriaran (`arXiv:2603.17911`), and OpenAI (`doi:10.83295/42jj-ered`):**
  Luk–Sbierski [`arXiv:2604.04877`](https://arxiv.org/abs/2604.04877) and Gurriaran
  [`arXiv:2603.17911`](https://arxiv.org/abs/2603.17911) prove $C^{0,1}_{\mathrm{loc}}$ (Lipschitz)
  inextendibility of weak null singularities from polynomial-tail renormalized tidal blow-up;
  Cameron–Sbierski [`arXiv:2609.05167`](https://arxiv.org/abs/2609.05167) proves $C^0 \cap W^{1,s}_{\mathrm{loc}}$
  ($s > 1$) inextendibility *within the class of spherically symmetric extensions*; and OpenAI
  [`doi:10.83295/42jj-ered`](https://doi.org/10.83295/42jj-ered) proves Baire-generic
  $C^0 \cap W^{1,2}_{\mathrm{loc}}$ inextendibility in a tenth-seminorm smooth neighborhood of a
  fixed two-ended subextremal Kerr bridge by transferring localized wavepackets from a two-ended
  exterior rather than proving a deterministic curvature-to-$W^{1,s}_{\mathrm{loc}}$ theorem on a
  given one-sided Cauchy horizon.

## Verification

```sh
lake build TruthMines.StrongCosmicCensorship.Main
python3 -E -B tools/verify_lean.py --compiled --require-compiled TruthMines/StrongCosmicCensorship/*.lean
python3 -E -B -O tools/check_submission.py --diff upstream/main
```
