# One-Sided Unpolarized Cauchy-Horizon Curvature Obstructions in $C^0 \cap W^{1,s}_{\mathrm{loc}}$ ($1 < s < \infty$, Including $s = 2$) and Future Sobolev Extension Spectra in Non-Special-Holonomy 4D Pure Vacuum

[`Main.lean`](Main.lean) establishes two curvature-driven future continuous Sobolev inextendibility
results in four-dimensional Lorentzian geometry, each paired with kernel-verified
non-special-holonomy four-dimensional pure Einstein vacuum (`LorentzianMetric.IsVacuum`,
$\operatorname{Ric}(g) = 0$) realizations:

1. **One-Sided Unpolarized Cauchy-Horizon Curvature-Driven $C^0 \cap W^{1,s}_{\mathrm{loc}}$ ($1 < s < \infty$, Including $s = 2$) Obstructions Without $L^q$ ($q > 1$) Transverse Shear/Lapse Envelope Bounds (`cauchyHorizonFutureBoundary4_empty_of_curvatureBlowUp`, `not_isFutureC0W1pLocExtendible4_of_globalOneSidedCauchyHorizon`, `one_sided_cauchy_horizon_futureBoundary_empty_of_curvatureBlowUp`, `one_sided_cauchy_horizon_curvature_inextendibility_W1s`, [`UnpolarizedTidalPropagation.lean`](UnpolarizedTidalPropagation.lean), [`CauchyHorizonScreenCurrentBase.lean`](CauchyHorizonScreenCurrentBase.lean), [`CauchyHorizonScreenCurrentLift.lean`](CauchyHorizonScreenCurrentLift.lean), [`CauchyHorizonScreenCurrentFlux.lean`](CauchyHorizonScreenCurrentFlux.lean), [`CauchyHorizonScreenCurrent.lean`](CauchyHorizonScreenCurrent.lean)) & One-Sided Non-Special-Holonomy 4D Pure-Vacuum $\{1\}$ Witness (`nonspecial_holonomy_vacuum_oneSidedCauchyHorizon_witness`, [`OneSidedCauchyHorizonVacuumKernel.lean`](OneSidedCauchyHorizonVacuumKernel.lean), [`OneSidedCauchyHorizonVacuum.lean`](OneSidedCauchyHorizonVacuum.lean)):**
   Establishes curvature-driven future $C^0 \cap W^{1,s}_{\mathrm{loc}}$ ($1 < s < \infty$,
   specifically $s = 2$, $C^0 \cap W^{1,2}_{\mathrm{loc}}$) boundary and single-chart planar-screen
   global inextendibility across **one-sided unpolarized redshifted Cauchy horizons** from
   exponentially redshifted polynomial-tail tidal curvature blow-up
   (`HasRedshiftCurvatureTailBlowUp4`, assuming bounded redshifted spin rotation and bounded
   $C^1_{\underline{u}}$ tidal amplitude) under $M_V \in C^0(-V_0, 0) \cap L^1(-V_0, 0)$ with
   $M_V \ge 1$, $\int_{-V_0}^0 (-V) M_V(V)^2\,dV < \infty$, and
   $\sup_{(-V_0, 0)} (-V) M_V(V) < \infty$ controlling $\partial_V\Omega_{\mathrm{ch}}$,
   $\partial_V\gamma$, and $\partial_\theta\partial_V\gamma$ (requiring no $L^q$, $q > 1$,
   integrability bound on the singular transverse shear/lapse envelope $M_V$ and no polarization or
   Killing symmetry, while assuming uniform $L^\infty$ bounded torsion $|\partial_V b^A| \le C_K$
   and tangential strip bounds), by combining a coordinate-free 4D unpolarized null tidal
   curvature-to-shear $L^p_V$ bridge with an adaptation of Yangcheng Li's local one-face optical
   energy transfer ([`hexagon:2612.01346v1`](https://hexagonmath.org/pdf/2612.01346v1), Theorem 4.2
   & Corollary 4.4) and single-chart planar-screen outgoing vertical-ray confinement, together with
   a formalized one-sided non-special-holonomy 4D pure-vacuum non-vacuity and $s = 1$ sharpness
   witness realizing `futureSobolevSpectrum4` $= \{1\}$ without parallel vector fields.

2. **Super-Quadratic ($2 < p < \infty$) Polarized Double-Null Tidal Curvature Obstruction Under Dual-Exponent $L^{p/(p-1)}$ Connection Bounds and Exact $[1, p_*)$ / $[1, p_*]$ Future Sobolev Extension Spectra in Non-Special-Holonomy Expanding Polarized $G_2$-Symmetric 4D Pure Vacuum (`nonspecial_holonomy_polarized_szekeres_vacuum_futureSobolevSpectrum4_Ico`, `nonspecial_holonomy_polarized_szekeres_vacuum_futureSobolevSpectrum4_Icc`, `polarized_double_null_curvature_obstruction_W1p`, [`DoubleNullCurvatureObstruction.lean`](DoubleNullCurvatureObstruction.lean), [`PolarizedSzekeresKernel.lean`](PolarizedSzekeresKernel.lean), [`PolarizedSzekeresVacuum.lean`](PolarizedSzekeresVacuum.lean)):**
   Determines exact half-open $[1, p_*)$ ($p_* \in (2, \infty)$) and closed $[1, p_*]$
   ($p_* \in [2, \infty)$, including $[1, 2]$ at $p_* = 2$) future continuous Sobolev extension
   spectra for four-dimensional expanding polarized $G_2$-symmetric pure Einstein vacuum metrics in
   local Szekeres double-null coordinate form without parallel vector fields, supported by a
   polarized double-null tidal curvature blow-up obstruction across $2 < p < \infty$.

## Main Results

### Part I: One-Sided Unpolarized Cauchy-Horizon Curvature Obstructions Across $1 < s < \infty$ (Including $s = 2$) and One-Sided 4D Pure-Vacuum $\{1\}$ Witness

1. **Neighborhood-Confined Local Collar Obstruction & Single-Chart Planar-Screen Global Future $C^0 \cap W^{1,s}_{\mathrm{loc}}$ ($1 < s < \infty$, Including $s = 2$) Inextendibility (`cauchyHorizonFutureBoundary4_empty_of_curvatureBlowUp`, `not_isFutureC0W1pLocExtendible4_of_globalOneSidedCauchyHorizon`, [`CauchyHorizonScreenCurrent.lean`](CauchyHorizonScreenCurrent.lean)):**
   Let $(M, g, T)$ be a smooth four-dimensional time-oriented Lorentzian manifold satisfying
   `HasCompactCausalDiamonds4 g T` and carrying a one-sided unpolarized Cauchy-horizon collar
   `H : OneSidedCauchyHorizonCollar4 g T`:
   - a smooth chart `c_ch` with open target $I_u \times (-V_0, 0)_V \times W_{\mathrm{ang}}$ in
     which $g$ takes the regular one-sided double-null form (`oneSidedDoubleNullMetricMat4`)
     $$g = -4\,\Omega_{\mathrm{ch}}(u, V, \theta)^2\,du\,dV + \gamma_{AB}(u, V, \theta)\bigl(d\theta^A - b^A(u, V, \theta)\,du\bigr)\bigl(d\theta^B - b^B(u, V, \theta)\,du\bigr)$$
     with outgoing null generator $P = \partial_u + b^A\partial_{\theta^A}$ (`dnNullP4`), a smooth
     screen-orthonormal frame $(E_1, E_2)$, a transverse $V$-derivative envelope
     $M_V \in C^0(-V_0, 0) \cap L^1(-V_0, 0)$ satisfying $M_V \ge 1$, the finite first-moment
     condition $\int_{-V_0}^0 (-V)\,M_V(V)^2\,dV < \infty$, and the pointwise weighted bound
     $\sup_{V \in (-V_0, 0)} (-V) M_V(V) < \infty$ (permitting $M_V \notin L^q(-V_0, 0)$ for every
     $q > 1$, including $M_V \notin L^2(-V_0, 0)$), and on every compact sub-strip
     $K_u \times (-V_0, 0) \times K_{\mathrm{ang}}$ (`hstrip_bounds`):
     - nondegenerate lapse $0 < \Omega_{\mathrm{lo}} \le \Omega_{\mathrm{ch}} \le \Omega_{\mathrm{hi}}$
       and uniformly elliptic $2 \times 2$ screen metric
       $0 < \gamma_{\mathrm{lo}}|\xi|^2 \le \gamma_{AB}\xi^A\xi^B \le \gamma_{\mathrm{hi}}|\xi|^2$;
     - bounded shift $|b^0| + |b^1| \le C_K$ and bounded tangential derivatives
       $|\partial_u\Omega_{\mathrm{ch}}| + |\partial_{\theta^1}\Omega_{\mathrm{ch}}| + |\partial_{\theta^2}\Omega_{\mathrm{ch}}| \le C_K$
       and $|\partial_u\gamma| + |\partial_{\theta^1}\gamma| + |\partial_{\theta^2}\gamma| \le C_K$;
     - **uniform $L^\infty$ bounded torsion and angular shift derivatives**
       $\sum_{A=0}^1 (|\partial_V b^A| + |\partial_{\theta^1} b^A| + |\partial_{\theta^2} b^A|) \le C_K$
       (used in `exists_clamped_shiftField_box2` for the $V$-Lipschitz null-shift flow);
     - **singular transverse shear/lapse and angular-transverse shear envelope bounds**
       $|\partial_V\Omega_{\mathrm{ch}}| + |\partial_V\gamma| + |\partial_{\theta^1}\partial_V\gamma| + |\partial_{\theta^2}\partial_V\gamma| \le C_K M_V(V)$
       (so no $L^q$, $q > 1$, bound is assumed on $\partial_V\Omega_{\mathrm{ch}}$,
       $\partial_V\gamma$, or $\partial_\theta\partial_V\gamma$, whereas $\partial_V b^A$ is
       uniformly bounded); and
     - **longitudinal cross-transport control**
       $|(\partial_u + b^A\partial_{\theta^A})(\partial_V \gamma)| \le C_K(1 + |\partial_V \gamma|)$;
   - **exponentially redshifted polynomial-tail tidal curvature blow-up**
     `HasRedshiftCurvatureTailBlowUp4 H`: for the incoming null generator
     $e_{4,\mathrm{aff}} = \Omega_{\mathrm{ch}}^{-2}\partial_V$ and Eddington–Finkelstein
     retarded coordinate $V(\underline{u}) = -(2\kappa_-)^{-1} e^{-2\kappa_- \underline{u}}$
     ($\kappa_- > 0$, $\underline{u} \ge \underline{u}_0 \ge 1$), along
     $\underline{u} \mapsto (u_0, V(\underline{u}), \theta)$ for every $u_0 \in I_u$ and
     Lebesgue-a.e. $\theta \in W_{\mathrm{ang}}$, the Eddington–Finkelstein spin-rotation
     coefficient is uniformly bounded
     ($|\Omega_{\mathrm{ch}}^2 e^{-2\kappa_-\underline{u}}\omega_{\mathrm{spin}}| \le C_\omega$) and
     the complexified trace-free incoming tidal curvature
     $$f_{\mathrm{LS}}(u_0, \underline{u}, \theta) = \Omega_{\mathrm{ch}}^2 e^{-4\kappa_- \underline{u}} \cdot \tfrac{1}{2}\bigl(R(e_{4,\mathrm{aff}}, E_1, e_{4,\mathrm{aff}}, E_1) - R(e_{4,\mathrm{aff}}, E_2, e_{4,\mathrm{aff}}, E_2) + i\bigl(R(e_{4,\mathrm{aff}}, E_1, e_{4,\mathrm{aff}}, E_2) + R(e_{4,\mathrm{aff}}, E_2, e_{4,\mathrm{aff}}, E_1)\bigr)\bigr)$$
     has bounded $C^1_{\underline{u}}$ amplitude ($\|f_{\mathrm{LS}}\| \le C_f$,
     $\|\partial_{\underline{u}} f_{\mathrm{LS}}\| \le C_{df}$) while failing weighted
     $L^2$-integrability against some polynomial weight $q_{\mathrm{pow}} \ge 0$:
     $$\int_{\underline{u}_0}^{\infty} \underline{u}^{q_{\mathrm{pow}}}\,\|f_{\mathrm{LS}}(u_0, \underline{u}, \theta)\|^2\,d\underline{u} = \infty.$$

   Then:
   - **Theorem 1A — Neighborhood-Confined Local Collar Boundary Obstruction (`cauchyHorizonFutureBoundary4_empty_of_curvatureBlowUp`):**
     For **every** $1 < s < \infty$ (specifically $s = 2$, $C^0 \cap W^{1,2}_{\mathrm{loc}}$) and
     every proper $C^0 \cap W^{1,s}_{\mathrm{loc}}$ Lorentzian extension
     $\iota : (M, g) \hookrightarrow (M_{\mathrm{ext}}, g_{\mathrm{ext}})$ into any connected
     Hausdorff smooth four-manifold (with **no** field equation and **no** symmetry imposed on
     either $(M, g)$ or $(M_{\mathrm{ext}}, g_{\mathrm{ext}})$),
     `cauchyHorizonFutureBoundary4 g T H g_ext ι = ∅`, where `cauchyHorizonFutureBoundary4` denotes
     the set of future timelike boundary points $p_{\mathrm{ext}} \in \mathrm{futureBoundary4}\;g\;T\;g_{\mathrm{ext}}\;\iota$
     that admit an open ambient neighborhood $U_{\mathrm{ext}} \ni p_{\mathrm{ext}}$ whose **entire**
     pullback $\iota^{-1}(U_{\mathrm{ext}})$ lies in `H.c_ch.source` within a compact
     longitudinal-angular sub-strip $K_u \times (-V_0, 0) \times K_{\mathrm{ang}} \Subset I_u \times (-V_0, 0) \times W_{\mathrm{ang}}$.
     (Boundary points reached by a single curve tending to an interior face label without such an
     ambient neighborhood confinement are not excluded by Theorem 1A alone; Theorem 1B supplies the
     observer-confinement step under global single-chart bounds.)
   - **Theorem 1B — Single-Chart Planar-Screen Global Future Inextendibility (`not_isFutureC0W1pLocExtendible4_of_globalOneSidedCauchyHorizon`):**
     Assume in addition `IsGlobalOneSidedCauchyHorizon4 H`, consisting of:
     (i) a **single global collar chart** (`c_ch.source = Set.univ`) with $I_u = (u_{\min}, \infty)$
     and **planar screen** $W_{\mathrm{ang}} = \mathbb{R}^2$ (so Theorem 1B covers single-chart
     planar-screen spacetimes and does not cover compact $S^2$ or $\mathbb{T}^2$ horizon sections); and
     (ii) a $C^2$ outgoing optical profile $U_{\mathrm{aff}} : (u_{\min}, \infty) \to (0, \infty)$
     with $U_{\mathrm{aff}}' > 0$ and $U_{\mathrm{aff}}(u) \to \infty$ as $u \to \infty$, together
     with the global uniform bounds (`hglobal_ray`) on `c_ch.target`:
     $|U_{\mathrm{aff}}'' - 2((\partial_u \Omega_{\mathrm{ch}} + b^A\partial_{\theta^A}\Omega_{\mathrm{ch}})/\Omega_{\mathrm{ch}})U_{\mathrm{aff}}'| / (U_{\mathrm{aff}}')^2 \le C_{\mathrm{global}} / U_{\mathrm{aff}}^2$,
     $U_{\mathrm{aff}}' \le C_{\mathrm{global}}$,
     $(|\partial_\theta \Omega_{\mathrm{ch}}|\Omega_{\mathrm{ch}} + |\gamma_{\mathrm{ch}}||\partial_V b|) \le C_{\mathrm{global}}\Omega_{\mathrm{ch}}^2 U_{\mathrm{aff}}' / U_{\mathrm{aff}}$,
     $|b| \le C_{\mathrm{global}}$, $|\xi|^2 \le C_{\mathrm{global}}\,\xi^\top \gamma_{\mathrm{ch}}\xi$,
     $\Omega_{\mathrm{ch}} \le C_{\mathrm{global}}$,
     $|\partial_V\Omega_{\mathrm{ch}}|/\Omega_{\mathrm{ch}} \le C_{\mathrm{global}} M_V(V)$, and
     $|\xi^\top(\partial_V \gamma_{\mathrm{ch}})\xi| \le C_{\mathrm{global}} M_V(V)\,\xi^\top \gamma_{\mathrm{ch}}\xi$.
     Then $(M, g, T)$ admits **no** future $C^0 \cap W^{1,s}_{\mathrm{loc}}$ Lorentzian extension
     for any $1 < s < \infty$ (in particular `¬ IsFutureC0W1pLocExtendible4 g T 2`).

   **Formalized proof mechanism:**
   By exponent monotonicity (`HasWeakChartDerivativesInLpLoc4.mono_exponent`), any
   $C^0 \cap W^{1,s}_{\mathrm{loc}}$ extension ($1 < s < \infty$) restricts to
   $p = \min(s, 2) \in (1, 2]$.
   - *Step 1 — Unpolarized null tidal curvature-to-shear $L^p_V$ bridge ([`UnpolarizedTidalPropagation.lean`](UnpolarizedTidalPropagation.lean), [`CauchyHorizonScreenCurrentBase.lean`](CauchyHorizonScreenCurrentBase.lean)):*
     `unpolarized_tidal_shear_propagation4` derives the coordinate-free 4D unpolarized null tidal
     shear ODE $e_{4,\mathrm{aff}}(\Psi_\chi) + (\operatorname{tr}\chi + 2i\omega_{\mathrm{spin}})\Psi_\chi = \Psi_{\alpha,\mathrm{tf}}$
     along each incoming generator. In Eddington–Finkelstein time $\underline{u} \ge \underline{u}_0$,
     using $M_V \in L^1(-V_0, 0)$, $\sup_{(-V_0, 0)} (-V) M_V(V) < \infty$, and the bounded
     redshifted spin-rotation hypothesis to obtain $\tau \in L^1 \cap L^\infty$ and
     $\omega \in L^\infty$, `redshift_curvature_to_shear_Lp_blowup` conjugates by the bounded
     integrating factor $M(\underline{u}) = \exp(\int_{\underline{u}_0}^{\underline{u}} (\tau + 2i\omega))$
     and integrates by parts against the conjugated polynomial-exponential test weight
     $W(\underline{u}) = \underline{u}^{q_{\mathrm{pow}}} e^{-2\kappa_- \underline{u}} M(\underline{u})^{-1}\overline{f_{\mathrm{LS}}(\underline{u})}$
     ($q_{\mathrm{pow}} \ge 0$), applying $(p, p/(p-1))$-Hölder duality to convert
     $\int_{\underline{u}_0}^\infty \underline{u}^{q_{\mathrm{pow}}}\|f_{\mathrm{LS}}\|^2\,d\underline{u} = \infty$
     into $\int_{\underline{u}_0}^\infty \|\Psi_\chi\|^p e^{-2\kappa_-\underline{u}}\,d\underline{u} = \infty$
     for every $1 < p < \infty$ (advancing Lemma 8.55 of Luk–Sbierski `arXiv:2604.04877v1`, p. 126).
     Combining this with $\int_{-V_0}^0 (-V) M_V(V)^2\,dV < \infty$ and $\sup (-V) M_V(V) < \infty$,
     `collar_shear_Lp_blowup_of_curvatureBlowUp` deduces generatorwise transverse shear divergence
     $\int_{-V_0}^0 \|\partial_V \gamma(u_0, V, \theta)\|^p\,dV = \infty$ for Lebesgue-a.e.
     $\theta \in W_{\mathrm{ang}}$.
   - *Step 2 — Local one-face screen-current transfer ([`CauchyHorizonScreenCurrentBase.lean`](CauchyHorizonScreenCurrentBase.lean), [`CauchyHorizonScreenCurrentLift.lean`](CauchyHorizonScreenCurrentLift.lean), [`CauchyHorizonScreenCurrentFlux.lean`](CauchyHorizonScreenCurrentFlux.lean), [`CauchyHorizonScreenCurrent.lean`](CauchyHorizonScreenCurrent.lean)):*
     On a first-exit future graph chart (`exists_firstExitGraphChart4`) around any hypothetical
     boundary point, we adapt Y. Li's local one-face optical energy transfer
     ([`hexagon:2612.01346v1`](https://hexagonmath.org/pdf/2612.01346v1), Lemma 3.2 eqs. `(3.1)` &
     `(3.3)`, eq. `(4.5)`, Theorem 4.2, and Corollary 4.4): we form the rest-space screen lift
     $\tilde{S}_A = \partial_{\theta^A} + Z_A P$ (`dnScreenLift4`, with $P = \partial_u + b^A\partial_{\theta^A}$,
     $Z_A = g(\partial_{\theta^A}, v)/b_T$, and $q = \gamma^{AB} Z_A Z_B$), renormalized shear
     endomorphism $(Q_0)^A_C = -(\gamma^{AB} C_{BC})/\sqrt{1 + |C|^2}$ (`dnEndoQ04`,
     $C_{AB} = (4\Omega_{\mathrm{ch}}^2)^{-1}\partial_V \gamma_{AB}$), boost-damped tilt
     $R^C = (\gamma^{CD} Z_D)/\sqrt{1 + q}$ (`dnBoostR4`), and unweighted screen current
     $U = \sum_{A,C} (Q_0)^A_C R^C \tilde{S}_A$ (`dnCurrentU4`, matching Li eq. `(4.5)` with
     $U^V \equiv 0$). Pairing the off-tube $L^1$ boost integral (giving $(1 + \sqrt{q})^p \in L^1$
     for $1 < p \le 2$) with slicewise Rademacher integration by parts
     (`slice_rademacher_ibp_null_cancel3`) against the pullback of `screenWeightAp p`
     ($A_p(t) = t/(1 + t)^{2-p}$, Li eq. `(3.3)`) composed with the Lipschitz angular density cone
     `angularCone2` (Li eq. `(3.1)`) along the Volterra null-shift flow
     (`exists_volterra_nullShiftFlow_box2`) forces finite $L^p_V$-energy of $\partial_V \gamma$ on
     a positive-measure generator set, contradicting `collar_shear_Lp_blowup_of_curvatureBlowUp`
     (`no_localized_crossing_family_of_curvatureBlowUp4`). Under `IsGlobalOneSidedCauchyHorizon4`,
     `hglobal_ray` confines a positive-measure subfamily of extension-chart vertical observer rays
     with finite weak metric-derivative integral to a compact $(u, \theta)$ sub-strip
     $K_u \times K_{\mathrm{ang}}$, eliminating Theorem 1A's neighborhood-confinement hypothesis.

2. **One-Sided Non-Special-Holonomy 4D Pure-Vacuum Non-Vacuity & Sharp $s = 1$ Endpoint Witness (`nonspecial_holonomy_vacuum_oneSidedCauchyHorizon_witness`, [`OneSidedCauchyHorizonVacuumKernel.lean`](OneSidedCauchyHorizonVacuumKernel.lean), [`OneSidedCauchyHorizonVacuum.lean`](OneSidedCauchyHorizonVacuum.lean)):**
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
     $\Omega_{\mathrm{ch}}(u, V) = \sqrt{V_{\mathrm{raw}}}\exp(\eta(u, v(V)) - \eta(0, v(V)))$ is
     $C^\infty$ on the open collar (`contDiffOn_omegaChRedshift`), extends continuously through the
     endpoint $V = 0$ (`continuousOn_deltaEtaRedshift`), and satisfies positive two-sided bounds on
     compact $u$-strips uniformly in $V \in (-1, 0)$, while Laplace asymptotics give
     $M_V(V) = 1 + (-V)^{-1}(4 - \log(-V))^{-2} \in L^1(-1, 0)$ with
     $\int_{-1}^0 (-V) M_V(V)^2\,dV < \infty$ and $\sup_{(-1, 0)} (-V) M_V(V) \le 2$, uniform
     $C^1_{\underline{u}}$ bounds on $f_{\mathrm{LS}}(u_0, \underline{u})$ on $[1, \infty)$
     (`fLSRealRedshift_c1_bounds`) with zero spin rotation, and the eventual inverse-square lower
     bound $|f_{\mathrm{LS}}(u_0, \underline{u})| \ge c_{\mathrm{tail}}\underline{u}^{-2}$ for
     $\underline{u} \ge U_*$, so $c_{\mathrm{tail}}^2 / \underline{u} \le \underline{u}^3 \|f_{\mathrm{LS}}\|^2$
     and $\int_1^\infty \underline{u}^3 \|f_{\mathrm{LS}}\|^2\,d\underline{u} = \infty$ at
     $q_{\mathrm{pow}} = 3$), directly inhabits `OneSidedCauchyHorizonCollar4`,
     `IsGlobalOneSidedCauchyHorizon4`, and `HasRedshiftCurvatureTailBlowUp4`, yielding
     `¬ IsFutureC0W1pLocExtendible4 ... s` for every $1 < s < \infty$ (specifically $s = 2$) via
     `not_isFutureC0W1pLocExtendible4_of_globalOneSidedCauchyHorizon`; and
   - admits an explicit even-reflection future $C^0 \cap W^{1,1}_{\mathrm{loc}}$ Lorentzian
     extension (`isFutureC0W1pLocExtendible4_redshiftSzekeresVacuum_one`), establishing
     `futureSobolevSpectrum4` $= \{1\}$ as a formalized non-vacuity and $s = 1$ endpoint-sharpness
     instance in the one-sided, no-parallel-vector 4D pure-vacuum setting.

   **Scope note on black-hole interiors:** While the regular collar assumptions in
   `OneSidedCauchyHorizonCollar4` and polynomial-tail condition
   $\int \underline{u}^{q_{\mathrm{pow}}} \|f_{\mathrm{LS}}\|^2\,d\underline{u} = \infty$
   are modeled on the local Cauchy-horizon $\mathcal{CH}^+$ coordinate geometry and polynomial-weighted
   renormalized tidal asymptotics of Luk–Sbierski [`arXiv:2604.04877v1`](https://arxiv.org/pdf/2604.04877)
   (Theorem 4.35, p. 40; Theorem 4.38 & Proposition 4.40, p. 41; Theorem 8.47 / Remark 8.49 eq. `(8.50)`,
   p. 124), Luk–Sbierski's eq. `(8.50)` is integrated over $u$ and an angular subset and is **not**
   shown here to imply the generatorwise predicate `HasRedshiftCurvatureTailBlowUp4` (which requires
   divergence for every $u_0 \in I_u$ and Lebesgue-a.e. $\theta \in W_{\mathrm{ang}}$), Theorem 1B
   is restricted to single-chart planar-screen spacetimes ($W_{\mathrm{ang}} = \mathbb{R}^2$,
   excluding compact $S^2$ sections), and this package **does not formalize** external Kerr
   exterior/interior nonlinear evolution PDEs; the PDE-verified vacuum instantiation claimed in this
   repository is the explicit non-special-holonomy 4D pure-vacuum witness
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
   ($2 < p < \infty$, dual exponent $p/(p-1) \in (1, 2)$)—comprising global optical functions
   $V_{\mathrm{opt}} \in (-V_{\max}, 0)$ and $U_{\mathrm{aff}} > 0$ with collinear outgoing null
   $1$-form $w_0 = -\lambda_{\mathrm{lapse}}\,dU_{\mathrm{aff}}$, future completeness away from
   $\{V_{\mathrm{opt}} = 0\}$, ray-ODE bounds controlled by $H_{\mathrm{opt}} \in L^1(-V_{\max}, 0)$,
   $U_{\mathrm{aff}}$-band-uniform $L^{p/(p-1)}(-V_{\max}, 0)$ covariant coframe connection bounds,
   and a polarized $8$-term semi-orthonormal lowered Riemann decomposition with $L^1(-V_{\max}, 0)$
   non-principal curvature remainder $H_{\mathrm{rem}}$ and **one-signed** band lower envelope
   $R_{\mathrm{low}} \ge 0$ (so oscillating tidal curvature is not covered)—if for every
   $\delta \in (0, V_{\max})$ the truncated incoming tidal integral
   $\sigma \mapsto \int_{-\delta}^{-\sigma} R_{\mathrm{low}}(v)\,dv$ fails to lie in $L^p(0, \delta)$,
   then $(M, g, T)$ admits no future $C^0 \cap W^{1,p}_{\mathrm{loc}}$ Lorentzian extension.

## Comparison with Closest Prior Art

* **Yangcheng Li, [`hexagon:2612.01346v1`](https://hexagonmath.org/pdf/2612.01346v1) (Dec 12, 2026), [`hexagon:2612.02652v1`](https://hexagonmath.org/pdf/2612.02652v1) (Dec 15, 2026) & [`hexagon:2612.02729v1`](https://hexagonmath.org/pdf/2612.02729v1) (Dec 16, 2026):**
  - **Closest local one-face result & two-face general geometric theorem (`2612.01346v1`, hypotheses `(4.1)`, p. 7; current `(4.5)`, p. 8; Theorem 4.2 & Corollary 4.4, pp. 10–12; Theorem 4.6, p. 12):**
    Li's Theorem 4.2 and Corollary 4.4 establish a **local one-face, field-equation-free** optical
    energy transfer theorem for $1 < p \le 2$ under hypotheses `(4.1)` (p. 7): uniform bounds
    $|B| + |\tau| + |\theta| \le c$ (including bounded torsion $|\tau| \le c$, matching our
    $|\partial_V b^A| \le C_K$), $|D_K C| \le c(1 + |C|)$, $\int |D_H C|\,d\mu_g < \infty$,
    comparison-profile bounds $F_0(V, Y) \le c(1 + |C|)$, $F_0(V, \cdot) \le c M(V)$, and
    $\operatorname{Lip}_y F_0(V, \cdot) \le c M(V)$, together with $\int^{V_*} M(V)\,dV < \infty$
    and $\int^{V_*} (V_* - V) M(V)^2\,dV < \infty$ (requiring no $L^q$, $q > 1$, bound on the
    transverse shear envelope $M$ and no second singular face at the local level). Our local
    screen-current modules (`CauchyHorizonScreenCurrentBase.lean`–`CauchyHorizonScreenCurrent.lean`)
    formalize and adapt Li's `(3.1)`, `(3.3)`, `(4.5)`, and Theorem 4.2 / Corollary 4.4. At the
    global product level, Li's **Theorem 4.6** (p. 12) is a **field-equation-free general geometric
    theorem** on $(0, U_*) \times (0, V_*) \times \mathcal{F}$ for **any compact boundaryless
    $m$-manifold screen $\mathcal{F}$ in any finite dimension**, excluding future
    $C^0 \cap W^{1,s}_{\mathrm{loc}}$ ($p \le s \le \infty$, $1 < p \le 2$) extensions when two-sided
    incoming optical-amplitude $L^p$-divergence holds a.e. on **both** faces ($\int^{V_*} F_V^p\,dV = \infty$
    and $\int^{U_*} F_u^p\,du = \infty$); Li's **Theorems 1.1 & 1.3** then instantiate Theorem 4.6
    on 4D pure-vacuum bifurcate characteristic developments over $S^2$ via Luk's weak-null-singularity
    estimates, and **Remark 6.4** (p. 21) notes explicitly that `2612.01346v1` neither excludes
    extensions of a one-sided product without a second singular face nor infers inextendibility from
    curvature blow-up alone.
  - **Prior $\{1\}$ vacuum spectra and prior one-sided results (`2612.01346v1` Corollary 6.2 & Proposition 6.3, pp. 19–21; `2612.02652v1` Theorems 1.1–1.4, pp. 2–3; `2612.02729v1` Theorem 1.1):**
    Li's `2612.01346v1` Corollary 6.2 and Proposition 6.3 realize the exact future Sobolev extension
    spectrum $\{1\}$ in 4D pure vacuum on bifurcate characteristic developments over $S^2$. In
    `2612.02652v1`, Li analyzes single-face ($V \uparrow 0$) Rosen plane-wave products with parallel
    null generator ($\nabla K = 0$): **Theorems 1.1–1.2** (p. 2) treat the full longitudinal product
    $\mathbb{R}_u \times (-\epsilon, 0)_V \times \mathbb{R}^d$ for $g = -2\,du\,dV + \gamma_{ij}(V)\,dx^i\,dx^j$
    and realize every downward-closed subset of $[1, \infty]$ (including $\{1\}$) in 4D Ricci-flat
    vacuum; **Theorem 1.3** (p. 2) works on the half-infinite one-sided domain
    $(-\infty, u_+) \times (-\infty, 0) \times \mathbb{T}^2$ ($u_+ < \infty$, with full past and
    compact torus screen $\mathbb{T}^2$), proving for every $1 \le p \le \infty$ the equivalence
    between existence of a future $C^0 \cap W^{1,p}_{\mathrm{loc}}$ extension with a causal endpoint
    at $V \to 0,\ u \to u_* < u_+$ and $\gamma' \in L^p(-\epsilon, 0)$; and **Theorem 1.4** (p. 3)
    contrasts full-past accessibility with restriction to a **fixed bounded 4D vacuum collar**
    (where restricting the past changes global causal accessibility), characterizing interior-face
    causal endpoints ($V \to 0,\ u \to u_* \in (-1, 1)$) in Orlicz regularity
    $\partial\tilde{g} \in L^\Phi_{\mathrm{loc}}$ ($\Phi(t) \ge c_0 t^{p_0}$, $p_0 > 4$) via
    $J_\Phi = \int_{t_0}^\infty (\log \Phi(t))\,t^{-2}\,dt < \infty$. Finally, `2612.02729v1`
    Theorem 1.1 excludes $C^0 \cap W^{1,4}_{\mathrm{loc}}$ extensions of non-flat periodic
    $T^2$-symmetric vacuum developments on $T^3$ with nonzero twist.
  - **Mathematical delta of Part I against these corrected statements:** (i) the coordinate-free 4D
    unpolarized null tidal propagation curvature-to-shear $L^p_V$ bridge
    (`unpolarized_tidal_shear_propagation4`, `redshift_curvature_to_shear_Lp_blowup`,
    `collar_shear_Lp_blowup_of_curvatureBlowUp`), deducing shear $L^p_V$-divergence directly from
    redshifted tidal curvature blow-up `HasRedshiftCurvatureTailBlowUp4` (under $\sup (-V) M_V < \infty$
    and bounded redshifted spin rotation, rather than assuming shear $L^p_V$-divergence or
    $\nabla K = 0$); (ii) single-chart planar-screen one-sided global vertical-ray confinement
    (`IsGlobalOneSidedCauchyHorizon4`,
    `not_isFutureC0W1pLocExtendible4_of_globalOneSidedCauchyHorizon`) without a second singular
    incoming face or $\nabla K = 0$ (noting conversely that Theorem 1B requires planar screens
    $W_{\mathrm{ang}} = \mathbb{R}^2$, whereas Li's Theorem 4.6 covers arbitrary compact screens on
    two-face products and Li's `2612.02652v1` Theorem 1.3 covers compact $\mathbb{T}^2$ screens on
    full-past parallel-wave products); and (iii) the formalized non-vacuity / $s = 1$
    endpoint-sharpness witness `nonspecial_holonomy_vacuum_oneSidedCauchyHorizon_witness` in a
    one-sided 4D pure-vacuum spacetime with trivial Riemann bivector kernel and zero parallel vector
    fields.
* **Jan Sbierski, [*Invent. Math.* **243** (2026), 961–991 (`arXiv:2409.18838v2`)](https://arxiv.org/pdf/2409.18838), pp. 3–4 & Remark 3.38 (p. 20):**
  Sbierski (pp. 3–4) poses *"the problem of how to capture geometrically the 'rate of the blow up'
  of the connection, i.e., an inextendibility statement in $C^0 \cap W^{1,p}_{\mathrm{loc}}$,
  $1 < p < \infty$"* as *"a challenging open problem"*, proves $C^{0,1}_{\mathrm{loc}}$ (Lipschitz)
  inextendibility from curvature blow-up (Theorem 3.14), and in Remark 3.38 (p. 20) discusses a
  possible $p = 2$ ($\partial \tilde{g} \in L^2_{\mathrm{loc}}$) approach via a doubly integrated
  squared-curvature hypothesis—different from `HasRedshiftCurvatureTailBlowUp4`—whose implementation
  is blocked at Step 2 because the boundary chart identification map need not extend as a $C^1$
  diffeomorphism below Lipschitz regularity. Restricting Sbierski's general $1 < p < \infty$ problem
  to curvature-driven obstructions is this package's specialization: Part II addresses
  $2 < p < \infty$ under dual-exponent $L^{p/(p-1)}$ connection bounds (where every polarized
  Szekeres model in Part II satisfies $H_{\mathrm{conn}} \in L^2$ and is
  $C^0 \cap W^{1,2}_{\mathrm{loc}}$-extendible), whereas Part I establishes curvature-driven
  $C^0 \cap W^{1,s}_{\mathrm{loc}}$ ($1 < s < \infty$, including $s = 2$) boundary and single-chart
  planar-screen global obstructions under `HasRedshiftCurvatureTailBlowUp4`, uniform $L^\infty$
  bounded torsion $|\partial_V b^A| \le C_K$ and tangential strip bounds, and transverse shear/lapse
  envelope control $M_V \in L^1(-V_0, 0)$ with $\int (-V) M_V(V)^2\,dV < \infty$ and
  $\sup (-V) M_V(V) < \infty$.
* **Other 2026 Results:**
  - [Jonathan Luk & Jan Sbierski, `arXiv:2604.04877v1`](https://arxiv.org/abs/2604.04877) (for
    characteristic event-horizon data with suitable decay and $\ell = 2$ Teukolsky lower bounds) and
    [Sebastian Gurriaran, `arXiv:2603.17911v1`](https://arxiv.org/abs/2603.17911) (near timelike
    infinity $i_+$ under an interior nonlinear Price's-law assumption) prove formation of
    $C^0$-extendible, $C^{0,1}_{\mathrm{loc}}$ (Lipschitz)-inextendible weak null singularities in
    rotating black hole interiors. In `arXiv:2604.04877v1`, Lemma 8.55 (p. 126; Remark 8.56)
    converts—under the coefficient condition $\operatorname{Re}(a) - |b| \gtrsim 1$ and regularity
    $f, \partial_u f \in L^2_u L^\infty_y$ (or $L^\infty_{u,y}$)—an $e^{-\kappa u}$-weighted square
    integral ($p = 2$) of a compactly $y$-averaged primitive into polynomial-weighted
    square-integrability of $f$; our `redshift_curvature_to_shear_Lp_blowup` advances that transfer
    to a generatorwise damped/spin-rotated null-shear ODE across every finite exponent
    $1 < p < \infty$.
  - [Peter Cameron & Jan Sbierski, `arXiv:2609.05167`](https://arxiv.org/abs/2609.05167) proves
    inextendibility *within the class of spherically symmetric extensions* with continuous metric and
    Christoffel symbols in $L^s_{\mathrm{loc}}$ ($s > 1$).
  - [OpenAI, *"Generic Future Inextendibility with Square-Integrable Connection Near a Fixed Kerr Spacetime"*, `doi:10.83295/42jj-ered` (Sept 23, 2026)](https://doi.org/10.83295/42jj-ered)
    proves that in a tenth-seminorm weighted smooth neighborhood of a fixed two-ended subextremal
    rotating Kerr bridge, the data whose maximal globally hyperbolic development admits a future
    $C^0 \cap W^{1,2}_{\mathrm{loc}}$ extension form a Baire-meagre subset via localized exterior
    wavepacket perturbations.
  - [Sergio L. Cacciatori & Pietro Ursino, `arXiv:2612.31023`](https://arxiv.org/abs/2612.31023)
    proves residual $C^2$ strong cosmic censorship for smooth vacuum Gowdy spacetimes on $S^3$.

## Verification

```sh
lake build TruthMines.Results.StrongCosmicCensorship.Main
python3 -E -B tools/verify_lean.py --compiled --require-compiled TruthMines/Results/StrongCosmicCensorship/*.lean
python3 -E -B -O tools/check_submission.py --diff upstream/main
```
