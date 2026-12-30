# Smooth (`C^∞`) Hawking Local Rigidity at a Rotating Mean-Degenerate Horizon in 4D Vacuum

This directory formalizes smooth (`C^∞`, non-analytic) Hawking local rigidity at a rotating
mean-degenerate (`⟨κ⟩ = 0`) horizon component in four-dimensional pure-vacuum (`Ric(g) = 0`,
`Λ = 0`) general relativity (`TruthMines.Results.RotatingDegenerateHawkingRigidity`).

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
    extremal Kerrian **near-horizon limit** (citing P. Hájíček and J. Lewandowski–T. Pawłowski,
    refs. `[15, 25]`; see also M. Dunajski and J. Lucietti,
    [`arXiv:2306.17512`](https://arxiv.org/abs/2306.17512), June 2023, Theorem 1.2, for the
    independent intrinsic 4D vacuum extremal horizon classification) while noting that smooth
    spacetime extension of the rotational Killing symmetry off `H` was established only for
    `κ ≠ 0`.
  - Y. Zhou ([`arXiv:2611.11495v2`](https://arxiv.org/abs/2611.11495), Dec 2026, *Finite
    Determination of Einstein Metrics near Degenerate Killing Horizons*, §1–2, pp. 2 and 5,
    Theorems 1.1–1.2, and Lemma 2.1) proves finite jet determination and torus-symmetry extension
    under **two hypotheses disjoint from the 4D pure-vacuum (`Λ = 0`) Hawking rigidity problem**:
    1. Zhou assumes **at entry** that `K` already generates a **degenerate Killing horizon**
       (`ℒ_K g = 0` on a two-sided collar, `K|_H ≠ 0`, `∇_K K|_H = 0`), whereas in Hawking's
       rigidity problem for a rotating black hole only the stationary Killing field `T` (not null on
       `H`) and zero mean surface gravity `⟨κ⟩ = 0` are given at entry;
    2. Zhou imposes the **spacelike-graph condition** `F - |h + dψ|²_γ > 0` on `S` (eq. (2.3),
       `A > 0` in Lemma 2.1), which selects the cosmological branch in the extremal Kerr–de Sitter
       family (p. 2) and strictly forces **`Λ > 0`** (p. 5: *"Thus `Λ > 0`. In particular our
       setting is disjoint from the asymptotically flat static problem"*) so that
       `t = -log|r| + ψ` is a **timelike** function (`g⁻¹(dt, dt) < 0`, eq. (2.4)) admitting
       hyperbolic backward energy estimates. By contrast, in **4D pure vacuum (`Λ = 0`)** (and on
       black hole event horizons), Dunajski–Lucietti normalization gives `A < 0`, i.e.
       `Γ_DL g⁻¹(dr, dr) = +r² + O(|r|³) > 0` (`dr` is **spacelike** on both sides of `H`), so
       hyperbolic energy estimates in `-log|r|` fail and our singular radial Carleman weight
       `ψ(t) = t - e^{t/2}` with rotational `τ^{13/5}` gain plus boosted regular-frame `S¹`-average
       curvature cancellation is required.
  - Y. Huang, J. Li, J. Li, and X.-P. Zhu ([`arXiv:2611.16853v1`](https://arxiv.org/abs/2611.16853),
    Nov 2026, §1.3, p. 5) note that smooth (`C^∞`) degenerate (`κ = 0`) rotating black holes
    without analyticity remain of interest, while A. F. Radu
    ([`arXiv:2609.23872v3`](https://arxiv.org/abs/2609.23872),
    [`arXiv:2610.09729v1`](https://arxiv.org/abs/2610.09729), Oct 2026) and S. Alexakis
    ([`arXiv:2612.32747v1`](https://arxiv.org/abs/2612.32747), Dec 2026) assume non-degenerate
    (`κ > 0`) bifurcate horizons and do not treat the smooth degenerate (`κ = 0`) case.

## Scope of `fH_stationary` and Local `4`-Manifold Embedding on `Ω ⊆ ℝ⁴`

In `RotatingMeanDegenerateHorizonData4`, the horizon `H = {x ∈ Ω | f_H x = 0}` is cut out by a
smooth **`ΦT`-invariant defining function** `f_H` on `Ω` (`fH_stationary : ∀ s, ∀ x ∈ Ω,
f_H (ΦT s x) = f_H x`). Preservation of the zero set `ΦT_s(H) = H` and transversality of `T` to a
spatial shell `S ≅ S² × (-ε, ε)` alone give local flow coordinates near `S`, whereas global
`ΦT`-invariance throughout a two-sided open neighborhood `Ω` of `H` is an additional global collar
hypothesis (by contrast, Chruściel–Costa *Astérisque* **321** (2008), Theorem 4.5, establishes a
global stationary product only on the one-sided exterior domain of outer communications and its
future horizon boundary). A global two-sided stationary product decomposition
`Ω ≅ ℝ × S² × (-ε, ε)` is a **sufficient** condition for `fH_stationary` on `Ω` (as in two-sided
stationary Gaussian null / Kerr–Schild horizon collars; cf. Hollands–Ishibashi `arXiv:0809.2659`,
§2, and our global Kerr–Schild witness `kerrSchildHorizonDefFn4`), and because `S² × (-ε, ε)`
embeds smoothly as an open spherical shell `{x ∈ ℝ³ | 2 - ε < ‖x‖ < 2 + ε} ⊂ ℝ³ \ {0}`, any such
product collar embeds smoothly as an open subset `Ω ⊆ ℝ × ℝ³ = ℝ⁴` (`Vec4`) without coordinate
singularities at the poles of `S²`. Conversely, `fH_stationary` on `Ω` does not require the
unshrunk open set `Ω` itself to be globally `ℝ × S² × (-ε, ε)` (`RotatingMeanDegenerateHorizonData4`
requires stationary-slicing injectivity only on `H`), and `exists_stationary_gnc_collar` in
`HorizonCollarConstruction.lean` proves a smooth injective stationary product decomposition after
shrinking `Ω` to a smaller `ΦT`-invariant open collar around `H`.

## Main Theorem and Calibration (`Solution.lean`)

1. **`smooth_hawking_rigidity_rotating_mean_degenerate_horizon`**:
   For any smooth (`C^∞`) 4D pure-vacuum (`Ric(g) = 0`) spacetime `(Ω, g)` admitting a complete
   stationary Killing flow `(T, ΦT)` and a smooth regular non-expanding null horizon
   `H = {x ∈ Ω | f_H x = 0}` cut out by a smooth `ΦT`-invariant defining function `f_H` on `Ω`
   (`f_H ∘ ΦT_s = f_H`) and globally sliced by a compact spacelike `S²` cross-section
   `Σ₀ = ι '' unitSphere2 ⊆ H` with nonzero induced rotation (`T` not everywhere tangent to the null
   generators of `H`) and zero mean surface gravity (`∫_{Σ₀} α dμ_γ = 0`), there exist a
   `T`-invariant open collar `U ⊆ Ω` containing `H`, a smooth effective `2π`-periodic `S¹` Killing
   flow `(Z, ΦZ)` on `U` commuting with `(T, ΦT)`, and a nonzero constant `Ω_rot ≠ 0` such that
   `K = T - Ω_rot • Z` makes `H` a degenerate (`κ = 0`) Killing horizon with affinely geodesic null
   generators (`∇_K K|_H = 0`).
2. **`kerrSchildExtremalKerr_rotating_mean_degenerate_witness`** and
   **`kerrSchildExtremalKerr_hawking_rigidity_conclusion_witness`**:
   Complete entry **and** explicit non-existential exit calibration on the global pole-free 4D
   Kerr–Schild extremal Kerr spacetime (`M = a > 0`) on `U = kerrSchildDomain4 a = {x ∈ ℝ⁴ |
   a / 2 < r_KS(x)}`, including the exact 4D vacuum Einstein equation `Ric(g_KS) = 0`,
   `ΦT`-invariance of `kerrSchildHorizonDefFn4`, vanishing null second fundamental form
   `B_{AB} = 0`, `(r_KS - a)²` Killing-norm factorization (`∇_K K|_H = 0`), pole-free zero surface
   gravity `α ≡ 0` across all of `unitSphere2` (including both poles), and the explicit exit tuple
   `(Z, ΦZ, Ω_rot) = (kerrSchildAxialVec4, kerrSchildAxialFlow4, -1 / (2 * a))` satisfying
   `IsEffectivePeriodicKillingFlow4` and `IsDegenerateKillingHorizon4`.

## Proof Architecture and Module Layout

- `Statement.lean` — 4D Lorentzian pure-vacuum differential geometry on `ℝ⁴`, degenerate Killing
  horizons, effective `2π`-periodic `S¹` Killing flows, pole-free intrinsic `S²` section geometry
  (`sectionGramMat3`, `sectionAreaDensity3`, `sectionGeneratorVec4`, `sectionGeneratorAccel4`,
  `sectionSurfaceGravity3`, `totalSurfaceGravityIntegral4`), entry data `RotatingMeanDegenerateHorizonData4`, and `Claim.smooth_hawking_rigidity_rotating_mean_degenerate_horizon`.
  The coordinate formulas for the Levi-Civita connection, curvature, Ricci contraction and
  vector derivative specialize `TruthMines.Core.Geometry.Lorentzian.CoordinateCurvature`
  to `pderiv4` on Euclidean space.
- `SectionCalibration.lean` — Pole-free positivity of `det(sectionGramMat3)` across all of
  `unitSphere2` (including both poles), `g`-orthogonality and non-vanishing of
  `sectionGeneratorVec4`, and global continuity and coordinate derivative identities of
  `sphereChart2`.
- `GaussianNullJets.lean` — Algebraic and horizon-kinematic helpers consumed by Steps 1 and 4:
  closed-form `4 × 4` boosted Gaussian null matrix inverse (`boostedGncMat4_inv_eq`), smoothness of
  iterated directional Lie derivatives, periodic constant-rate vanishing, `g`-orthogonality of `T`
  to `∇f_H`, collinearity of `sectionGeneratorVec4` with `lorentzGrad4 g f_H`, and existence of a
  nonzero shift point on rotating horizons (`exists_nonzero_sectionShiftVec4_of_rotating`).
- `SingularRadialCarleman.lean` — Steps 2–3 analytic Carleman core: singular radial Carleman weight
  `ψ(t) = t - e^{t/2}`, quantitative monotonicity gap `ψ(t₁) - ψ(t₂) ≥ (t₁ - t₂) / 2`, 5-term AM-GM
  rotational gain `τ^{13/5}`, Wirtinger `S¹`-zero-mean Poincaré inequality, and the 4D
  variable-coefficient sphere-phase singular wave Carleman inequality
  (`weighted_two_sided_varcoeff_sphere_phase_carleman_4d`) across both poles `y = ±1` of `S²`.
- `KillingDeformation.lean` — Step 4 differential identities, circle projection, flow isometry,
  horizon assembly (`periodicFlow_and_degenerateHorizon_of_subcollar_killing`), Yano–Palatini
  identities, second Bianchi identity and transverse jet propagation.
- `CurvatureWave.lean` — Pure-vacuum Penrose–Eddington curvature wave equation
  `□_g Riem = Riem * Riem`, Ionescu–Klainerman modified curvature and the closed transport
  equations for `(B_IK, ∇B_IK, Ḃ_IK, ∇Ḃ_IK, P_IK, ∇P_IK, W_IK)`.
- `KillingWaveTransport.lean` — Radial cutoffs, sphere profiles, transport ODE Carleman inequality
  (`weighted_radial_ode_carleman_4d`) and coupled unique continuation
  (`coupled_varcoeff_sphere_phase_wave_transport_unique_continuation_4d`).
- `BoostedCollarBase.lean`, `BoostedCollarFrame.lean`, `BoostedCollarMetric.lean`,
  `BoostedCollarQuotients.lean`, `BoostedCollarWaveCoeffs.lean`, `BoostedCollarGeometry.lean`,
  `BoostedCollarProfiles.lean`, `BoostedCollarClosure.lean`, `BoostedCollarTransport.lean`,
  `BoostedCollarWaveFrame.lean`, `BoostedCollarWaveClosure.lean` —
  Step 4 boosted regular-frame collar lift and unique-continuation closure:
  `StationaryGaussianNullCollar4`, unit-determinant Lorentz boost frame `boostFrameMat4` with
  `SO(2)` equivariance, Hadamard radial and polar quotients across `r = 0` and `q = (0, 0, ±1)`,
  regular contravariant `S¹`-averaged metric and meridian adapter factorization, boosted-frame
  `S¹`-average Weyl cancellation (`phaseFrame_weyl_circleAvg_eq_and_l2_bound`), `480`-component
  radial transport hierarchy `L²` bounds, `256`-component modified Weyl wave `L²` bounds, and
  subcollar Killing closure (`collar_killing_extension_of_stationary_gnc_collar`).
- `HorizonFoundation.lean`, `HorizonSectionIsometry.lean`, `HorizonMeridianAxisymmetry.lean`,
  `HorizonIntrinsicAxisymmetry.lean`, `HorizonNhekCalibration.lean`, `HorizonSphereDiffeo.lean`,
  `HorizonModelShell.lean`, `HorizonModelCollar.lean`, `HorizonRainichCalibration.lean`,
  `HorizonCollarConstruction.lean` —
  Step 1 geometric Gaussian null collar construction: shared Core `InvariantFlow` smooth compact/invariant ODE flows,
  pure-vacuum horizon Raychaudhuri zero-shear (`horizon_second_fundamental_form_zero`) and intrinsic
  `2π`-periodic `S¹` section isometry flow, pole-to-pole meridian geodesic shooting, zero orbit-mean
  surface gravity (`orbit_integral_sectionSurfaceGravity3_eq_zero`) and intrinsic Hollands–Ishibashi
  `α̃ ≡ 0` cross-section reslicing (`exists_hollands_ishibashi_resliced_section`), near-horizon
  extremal Kerr (NHEK) ODE calibration, all-order transverse axial jet vanishing
  (`affineGnc_all_order_axial_jets`), global pole-free `C^∞` `S²` diffeomorphism, `4D` model
  spherical shell collar pullback Killing symmetry, `4 × 4` Papapetrou–Rainich–Maxwell projector
  transition bound, global collar injectivity, smooth inverse diffeomorphism, and pushforward
  construction (`exists_stationary_gnc_collar`).
- `ExtremalKerrWitness.lean` — Global pole-free 4D Kerr–Schild extremal Kerr witness (`M = a > 0`):
  closed-form inverse, `det = -1`, Lorentzian signature, Xanthopoulos–Newman–Janis proof of
  `Ric(g_KS) = 0`, all 23 fields of `RotatingMeanDegenerateHorizonData4`, and full exit conclusion
  (`kerrSchildExtremalKerr_hawking_rigidity_conclusion`).
- `Solution.lean` — Public headline theorem (`smooth_hawking_rigidity_rotating_mean_degenerate_horizon`)
  and complete entry + explicit exit Kerr–Schild extremal Kerr calibration theorems.
