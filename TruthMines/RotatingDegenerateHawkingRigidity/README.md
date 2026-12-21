# Smooth (`C^∞`) Hawking Local Rigidity at a Rotating Mean-Degenerate Horizon in 4D Vacuum

This directory formalizes smooth (`C^∞`, non-analytic) Hawking local rigidity at a rotating
mean-degenerate (`⟨κ⟩ = 0`) horizon component in four-dimensional pure-vacuum (`Ric(g) = 0`,
`Λ = 0`) general relativity (`TruthMines.RotatingDegenerateHawkingRigidity`).

## Problem Context and Closest Known Literature

Removing the unphysical real-analyticity hypothesis from Hawking's 1972 black hole rigidity theorem
is a central open problem in mathematical general relativity:

- **Non-degenerate (`κ > 0` / bifurcate) smooth local rigidity**:
  - S. Alexakis, A. D. Ionescu, and S. Klainerman (*Geom. Funct. Anal.* **20** (2010), 845–869,
    [`arXiv:0902.1173`](https://arxiv.org/abs/0902.1173)) proved smooth local Hawking rigidity in a
    neighborhood of a **smooth bifurcation `2`-sphere** (`κ > 0`).
  - O. Lindblad Petersen (*Anal. PDE* **14** (2021), 2363–2408,
    [`arXiv:1802.10057`](https://arxiv.org/abs/1802.10057), Counterexample 2.6; *Adv. Math.*
    **391** (2021), 107953) and O. Petersen and I. Rácz
    ([`arXiv:1809.02580`](https://arxiv.org/abs/1809.02580)) proved smooth existence and extension
    of Killing vector fields across compact Cauchy horizons **only when surface gravity can be
    normalized to a non-zero constant (`κ ≠ 0`)**, showing by explicit counterexample (`e^{-1/t}` on
    `2 dt dx + t⁴ dx²`) that general scalar wave uniqueness fails at `κ = 0` on `S¹`-invariant
    modes.
- **Degenerate (`κ = 0`) rotating horizons**:
  - S. Hollands and A. Ishibashi (*Commun. Math. Phys.* **291** (2009), 443–471,
    [`arXiv:0809.2659`](https://arxiv.org/abs/0809.2659), §2) proved that at a smooth stationary
    degenerate rotating horizon with periodic generator orbits (`N = 1`, automatic on `S²` in 4D),
    all transverse Taylor derivatives of `ℒ_Z g` vanish along `H`, then invoked **real analyticity**
    to extend `Z` off `H`.
  - P. T. Chruściel ([`arXiv:2305.07329`](https://arxiv.org/abs/2305.07329), May 2023, §3, p. 4 fn.
    1, Proposition 3.1, and Theorem 3.2) formulated the coordinate-invariant **zero mean surface
    gravity** condition (`⟨κ⟩ = 0`) without assuming a second Killing vector field, obtaining the
    extremal Kerrian **near-horizon limit** (via M. Dunajski and J. Lucietti,
    [`arXiv:2306.17512`](https://arxiv.org/abs/2306.17512), Theorem 1.2) while noting that smooth
    spacetime extension of the rotational Killing symmetry off `H` was established only for
    `κ ≠ 0`.
  - Y. Zhou ([`arXiv:2611.11495v2`](https://arxiv.org/abs/2611.11495), Dec 2026, *Finite
    Determination of Einstein Metrics near Degenerate Killing Horizons*, §1–2, pp. 2 and 5,
    Theorems 1.1–1.2, and Proposition 3.5) proves finite jet determination and torus-symmetry
    extension under **two hypotheses disjoint from the 4D pure-vacuum (`Λ = 0`) Hawking rigidity
    problem**:
    1. Zhou assumes **at entry** that `K` already generates a **degenerate Killing horizon**
       (`ℒ_K g = 0` on a two-sided collar, `K|_H ≠ 0`, `∇_K K|_H = 0`), whereas in Hawking's
       rigidity problem for a rotating black hole only the stationary Killing field `T` (not null on
       `H`) and zero mean surface gravity `⟨κ⟩ = 0` are given at entry;
    2. Zhou imposes the **spacelike-graph condition** `F - |h + dψ|²_γ > 0` on `S` (eq. (2.3),
       `A > 0` in Lemma 2.1), which strictly forces **`Λ > 0`** (p. 5: *"Thus `Λ > 0`. In particular
       our setting is disjoint from the asymptotically flat static problem... selects the
       cosmological branch in the extremal Kerr–de Sitter family"*) so that `t = -log|r| + ψ` is a
       **timelike** function (`g⁻¹(dt, dt) < 0`, eq. (2.4)) admitting hyperbolic backward energy
       estimates (Proposition 3.5). By contrast, in **4D pure vacuum (`Λ = 0`)** (and on black hole
       event horizons), Dunajski–Lucietti normalization gives `A < 0`, i.e.
       `Γ_DL g⁻¹(dr, dr) = +r² + O(|r|³) > 0` (`dr` is **spacelike** on both sides of `H`), so
       hyperbolic energy estimates in `-log|r|` fail and our singular radial Carleman weight
       `ψ(t) = t - e^{t/2}` with rotational `τ^{13/5}` gain plus `S¹`-average curvature cancellation
       `Π(ℒ_Z Riem) = 0` is required.
  - Y. Huang, J. Li, J. Li, and X.-P. Zhu ([`arXiv:2611.16853v1`](https://arxiv.org/abs/2611.16853),
    Nov 2026, §1.3, p. 5) and A. F. Radu ([`arXiv:2609.23872v1`](https://arxiv.org/abs/2609.23872),
    [`arXiv:2610.09729v1`](https://arxiv.org/abs/2610.09729), Oct 2026) treat connected
    non-degenerate (`κ > 0`) bifurcate black holes and leave smooth (`C^∞`) degenerate (`κ = 0`)
    rotating black holes without analyticity open.

## Main Theorem and Calibration (`Main.lean`)

1. **`smooth_hawking_rigidity_rotating_mean_degenerate_horizon`**:
   For any smooth (`C^∞`) 4D pure-vacuum (`Ric(g) = 0`) spacetime `(Ω, g)` admitting a complete
   stationary Killing flow `(T, ΦT)` and a smooth `T`-invariant regular non-expanding null horizon
   `H ⊆ Ω` globally sliced by a compact spacelike `S²` cross-section `Σ₀ = ι '' unitSphere2 ⊆ H`
   with nonzero induced rotation (`T` not everywhere tangent to the null generators of `H`) and zero
   mean surface gravity (`∫_{Σ₀} α dμ_γ = 0`), there exist a `T`-invariant open collar `U ⊆ Ω`
   containing `H`, a smooth effective `2π`-periodic `S¹` Killing flow `(Z, ΦZ)` on `U` commuting
   with `(T, ΦT)`, and a nonzero constant `Ω_rot ≠ 0` such that `K = T - Ω_rot • Z` makes `H` a
   degenerate (`κ = 0`) Killing horizon with affinely geodesic null generators (`∇_K K|_H = 0`).
   (*Immediate application*: `smooth_hawking_rigidity_asymptotically_flat_horizon` specializes this
   directly to a rotating mean-degenerate horizon component inside an asymptotically flat 4D
   stationary pure-vacuum spacetime.)
2. **`kerrSchildExtremalKerr_rotating_mean_degenerate_witness`** and
   **`kerrSchildExtremalKerr_hawking_rigidity_conclusion_witness`** (`0 sorry` end-to-end):
   Complete entry **and** exit non-vacuity and model-fidelity calibration on the global pole-free 4D
   Kerr–Schild extremal Kerr spacetime (`M = a > 0`) on `{x ∈ ℝ⁴ | a / 2 < r_KS(x)}`, including the
   exact 4D vacuum Einstein equation `Ric(g_KS) = 0`, vanishing null second fundamental form
   `B_{AB} = 0`, `(r_KS - a)²` Killing-norm factorization (`∇_K K|_H = 0`), pole-free zero surface
   gravity `α ≡ 0` across all of `unitSphere2` (including both poles), asymptotic flatness,
   `IsEffectivePeriodicKillingFlow4`, and `IsDegenerateKillingHorizon4` for
   `T - (-1 / (2 * a)) • Z`.

## Proof Architecture and Module Layout

- `Defs.lean` (`0 sorry`) — 4D Lorentzian pure-vacuum differential geometry on `ℝ⁴`, degenerate
  Killing horizons, effective `2π`-periodic `S¹` Killing flows, pole-free intrinsic `S²` section
  geometry (`sectionGramMat3`, `sectionAreaDensity3`, `sectionGeneratorVec4`,
  `sectionGeneratorAccel4`, `sectionSurfaceGravity3`, `totalSurfaceGravityIntegral4`), entry data
  `RotatingMeanDegenerateHorizonData4` (with `MapsTo ι unitSphere2 H`), and exact Kerr–Schild
  extremal Kerr definitions.
- `SectionCalibration.lean` (`0 sorry`) — Pole-free positivity of `det(sectionGramMat3)` across all
  of `unitSphere2` (including both poles), `g`-orthogonality and non-vanishing of
  `sectionGeneratorVec4`, global continuity of `sphereChart2`, and exact equivalence with the
  `(y, φ)` spherical-chart area determinant and generator on `(-1, 1) × ℝ`.
- `GaussianNullJets.lean` — Step 1: Raychaudhuri zero-shear upgrade
  (`raychaudhuri_zero_shear_of_non_expanding`, `0 sorry`), stationary-to-intrinsic horizon shift
  decomposition and intrinsic `S²` shift Killing theorem from vanishing second fundamental form
  (`stationary_orthog_horizon_null_normal`, `horizon_null_normal_properties_on_section`,
  `sectionGeneratorVec4_collinear_with_lorentzGrad4_and_null`,
  `intrinsic_section_shift_killing_of_zero_second_fundamental_form`,
  `stationary_collinear_with_lorentzGrad4_along_flow`, and
  `exists_nonzero_sectionShiftVec4_of_rotating`, `0 sorry`), zero orbit-mean
  surface gravity from `totalSurfaceGravityIntegral4 = 0`
  (`zero_orbit_mean_of_total_surface_gravity_zero`, `0 sorry`), Hollands–Ishibashi periodic
  reslicing ODE and pointwise `α̃ ≡ 0` elimination (`hollands_ishibashi_periodic_reslicing_ode` and
  `hollands_ishibashi_resliced_surface_gravity_zero`, `0 sorry`), exact `4 × 4` boosted Gaussian
  null matrix inverse and pure-vacuum (`Λ = 0`) Dunajski–Lucietti spacelike `dr_fn` identity
  (`boostedGncMat4_inv_eq` and `boostedGncMat4_dunajski_lucietti_spacelike_r`, `0 sorry`),
  Hollands–Ishibashi smooth `C^∞` all-order axial jet vanishing induction
  (`all_order_axial_jet_vanishing_induction`, `0 sorry`), and two-sided all-order Taylor flatness
  bridge along calibrated transverse null geodesics (`all_order_flat_taylor_power_bound` and
  `boosted_collar_jet_flatness_along_geodesic`, `0 sorry`), reducing Step 1 to the manifold-chart
  instantiation `exists_equivariant_boosted_collar_with_flat_axial_jets`.
- `SingularRadialCarleman.lean` (`0 sorry`) — Steps 2–3: singular radial Carleman weight
  `ψ(t) = t - e^{t/2}` (`q ≥ 1/2`, `q' < 0`), quantitative monotonicity gap
  `ψ(t₁) - ψ(t₂) ≥ (t₁ - t₂) / 2`, exact 5-term AM-GM rotational gain
  `τ Ω² s⁻² + τ³ s^{1/2} ≥ 5 · 4^{-4/5} |Ω|^{2/5} τ^{13/5}`, Wirtinger `S¹`-zero-mean Poincaré
  inequality, two-sided weighted singular wave Carleman inequality
  (`weighted_two_sided_singular_wave_carleman_3d`), pole-free `S²` `C²` belt-exhaustion singular
  wave Carleman inequality (`clampBeltC2` and `weighted_two_sided_sphere_singular_wave_carleman_3d`,
  eliminating north/south pole coordinate singularities via `O(√ε)` meridian boundary flux), and
  weighted radial transport ODE Carleman inequality.
- `KillingWaveTransport.lean` — Step 4: exact 4D tensorial Yano–Palatini Christoffel and Riemann
  curvature Lie-derivative identities (`lieDerivChristoffel4_eq_palatini` and
  `lieDerivRiemann4_eq_covDeriv_lieDerivChristoffel4`, `0 sorry`), exact 4D differential second
  Bianchi identity and algebraic pair-symmetry hierarchy (`riemann4_second_bianchi` and
  `riemann4_algebraic_symmetries`, `0 sorry`), exact 4D pure-vacuum curvature divergence vanishing
  and Penrose–Eddington geometric curvature wave equation `□_g Riem = Riem * Riem`
  (`riemann4_divergence_eq_zero_of_einsteinVacuum`, `covDeriv2_13_ricci_comm`, and
  `penrose_einstein_vacuum_riemann_wave_equation`, `0 sorry`), exact 4D linearized pure-vacuum
  Einstein / Lichnerowicz equation, linearized Riemann divergence, linearized Penrose curvature wave
  equation for `ℒ_Z Riem`, Ionescu–Klainerman modified curvature deformation-curl Palatini
  cancellation `(ℒ_Z Γ)^σ_{αb} - (∇_α B_IK)^σ_b = (1/2) P_IK^σ_{bα}`, closed derivative-loss-free
  modified curvature wave equation `□_g W_IK = M(B_IK, ∇B_IK, P_IK, ∇P_IK, W_IK)`, closed geodesic
  transport system for `(B_IK, Ḃ_IK, P_IK)` along `L₀`, Killing recovery `B_IK = 0 ⟹ ℒ_Z g = 0`,
  adapted `S¹`-orbit reduction `∫ W_IK = ∫ (B_IK ⊙ Riem)`, and all-order horizon jet propagation
  to `(A_aux, B_IK, ∇B_IK, Ḃ_IK, ∇Ḃ_IK, P_IK, ∇P_IK, W_IK, ∂W_IK)`
  (`linearized_einstein_vacuum_of_ricci_zero`, `linearized_riemann4_divergence_of_einsteinVacuum`,
  `linearized_penrose_wave_equation_lieDerivRiemann4`, `ionescu_klainerman_palatini_cancellation`,
  `lieDerivMetric4_eq_symm_ikDeformB4`, `isKillingField4_of_ikDeformB4_eq_zero`,
  `covDeriv12_palatini_cancellation`, `ionescu_klainerman_modified_curvature_wave_equation`,
  `ionescu_klainerman_transport_equations`, `adapted_orbit_integral_ikModifiedCurvature4`, and
  `all_transverse_jets_ikSystem_of_metric_jets`, `0 sorry`), exact auxiliary two-form gauge
  propagation `A_aux_{ντ} = -A_aux_{τν}`, `L₀^τ A_aux_{ντ} = 0`, `L₀^b B_IK^σ_b = 0` along every
  `L₀`-geodesic and full 6-component first-derivative geodesic transport closure for
  `(B_IK, ∇B_IK, Ḃ_IK, ∇Ḃ_IK, P_IK, ∇P_IK)` against `(W_IK, ∇W_IK)`
  (`ikAuxTwoForm_antisymm_and_transverse_along_geodesic`, `covDeriv2_12_ricci_comm`,
  `transverse_transport_covDeriv11`, `transverse_transport_covDeriv12`, and
  `ionescu_klainerman_first_deriv_transport_equations`, `0 sorry`), exact 4D transverse
  null-geodesic transport ODE system for `π = ℒ_Z g`, `b^σ_ν = L₀^ρ (ℒ_Z Γ)^σ_{νρ}`, and full `(ℒ_Z Γ)^σ_{αb}`
  (`transverse_geodesic_transport_lieDerivMetric4`,
  `transverse_geodesic_transport_lieDerivChristoffel4`, and
  `transverse_geodesic_transport_full_lieDerivChristoffel4`, `0 sorry`), all-order transverse-to-full
  partial-derivative jet propagation from `(D_{L₀})^m (ℒ_Z g)|_H = 0` to `∇(ℒ_Z g)`, `ℒ_Z Γ`,
  `∇(ℒ_Z Γ)`, `ℒ_Z Riem`, and `∂_α(ℒ_Z Riem)` (`pderiv4_eq_zero_on_levelSet_of_transverse_zero`,
  `all_transverse_jets_pderiv4_eq_zero`, and
  `all_transverse_jets_christoffel_and_riemann_of_metric_jets`, `0 sorry`), 4D `S¹`-orbit
  curvature-deformation cancellation (`circle_average_deriv_periodic_eq_zero`,
  `orbit_integral_directional_deriv_periodic_flow_eq_zero`,
  `adapted_orbit_integral_covDeriv_lieDerivChristoffel4_eq_zero`, and
  `circle_invariant_weyl_mode_l2_bound`, `0 sorry`), variable-coefficient `S¹`-projection commutator
  bound (`circle_projection_variable_coeff_commutator_l2`, `0 sorry`), coupled 3D singular
  wave-transport Carleman absorption, two-sided quintic Hermite `C²` radial Carleman cutoff
  `τ`-free conjugation, and full un-cutoff 3D coupled singular wave-transport unique continuation
  from all-order horizon flatness (`coupled_wave_transport_carleman_estimate_3d`,
  `carleman_unique_continuation_from_all_order_flatness`, `hermiteStepC2`,
  `twoSidedRadialCutoffC2`, `mkWeightedCutoffTransportProfile3D_conj_eq`,
  `mkWeightedCutoffWaveProfile3D_conj_eq`, and `coupled_wave_transport_unique_continuation_3d`,
  `0 sorry`), pole-free `S²` harmonic chain-rule Laplacian, `Vec3` `C¹`/`C²` collar profile lifting,
  and global `S²` coupled singular wave-transport unique continuation across both poles `y = ±1`
  (`sphereChart2_harmonic_vec_eq`, `mkUncutoffTransportProfile_of_C1Vec3`,
  `mkUncutoffSphereWaveProfile_of_C2Vec3`, `coupled_sphere_wave_transport_carleman_estimate_3d`,
  `coupled_sphere_wave_transport_unique_continuation_3d`, and
  `coupled_sphere_wave_transport_unique_continuation_sq_3d`, `0 sorry`), universal 4D Killing-norm
  gradient / affine geodesic horizon identity `∂_α(g(K, K)) = -2 g_{ασ} (∇_K K)^σ`
  (`killing_norm_grad_eq_neg_two_covDeriv_of_lorentzian`, `0 sorry`), flow-isometry ODE integration
  and degenerate Killing horizon assembly (`pullbackSym2_4_eq_of_isKillingField4`,
  `periodicFlow_and_degenerateHorizon_of_subcollar_killing`,
  `subcollar_open_and_equivariant_of_boosted_collar`, and
  `boosted_collar_spacelike_gradNormSq_bounds`, `0 sorry`), reducing Step 4 to the tensorial Bianchi
  instantiation `exists_killing_radius_of_equivariant_boosted_collar`.
- `ExtremalKerrWitness.lean` (`0 sorry`) — Complete global pole-free 4D Kerr–Schild extremal Kerr
  witness (`M = a > 0`): exact Kerr–Schild algebraic inverse, `det = -1`, `(-, +, +, +)` Lorentzian
  signature, Xanthopoulos geodesic null Kerr–Schild decomposition and Newman–Janis harmonicity
  proving `Ric(g_KS) = 0` (`kerrSchildExtremalKerr_ricci_zero`), all 23 fields of
  `RotatingMeanDegenerateHorizonData4` (`kerrSchildExtremalKerr_horizonData`),
  `HasAsymptoticallyFlatStationaryEnd4` (`kerrSchildExtremalKerr_asymptoticallyFlatEnd`), and the
  full exit conclusion (`kerrSchildExtremalKerr_hawking_rigidity_conclusion`).
- `Main.lean` (`0 sorry` glue) — Public headline theorem, asymptotically flat application, and
  complete entry + exit Kerr–Schild extremal Kerr witnesses.
