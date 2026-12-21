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
2. **`kerrSchildExtremalKerr_rotating_mean_degenerate_witness`**:
   Non-vacuity and model-fidelity calibration on the global pole-free 4D Kerr–Schild extremal Kerr
   spacetime (`M = a > 0`) on `{x ∈ ℝ⁴ | a / 2 < r_KS(x)}`.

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
- `GaussianNullJets.lean` — Step 1: Raychaudhuri zero-shear upgrade, automatic `N = 1` `2π`-periodic
  intrinsic rotation on `S²`, Hollands–Ishibashi periodic reslicing to `α̃ ≡ 0`, calibrated affine
  transverse null geodesic `dr_aff(L₀) = 1` (`L₀ ≠ 0` everywhere on `U`), Dunajski–Lucietti boosted
  normalization `Γ_DL |∇r_fn|_g² = r_fn² + O(|r_fn|³)` (`b|_{r=0} ≡ +1`), and smooth all-order
  transverse jet induction `(D_{L₀})^m (ℒ_Z g)|_H = 0`.
- `SingularRadialCarleman.lean` (`0 sorry`) — Steps 2–3: singular radial Carleman weight
  `ψ(t) = t - e^{t/2}` (`q ≥ 1/2`, `q' < 0`), quantitative monotonicity gap
  `ψ(t₁) - ψ(t₂) ≥ (t₁ - t₂) / 2`, exact 5-term AM-GM rotational gain
  `τ Ω² s⁻² + τ³ s^{1/2} ≥ 5 · 4^{-4/5} |Ω|^{2/5} τ^{13/5}`, Wirtinger `S¹`-zero-mean Poincaré
  inequality, two-sided weighted singular wave Carleman inequality, and weighted radial transport
  ODE Carleman inequality.
- `KillingWaveTransport.lean` — Step 4: exact `S¹`-average Lie-derivative cancellation
  `Π(ℒ_Z Riem) = 0 ⟹ Π W = -Π(B₀ ⊙ Riem)` (`circle_average_deriv_periodic_eq_zero`, `0 sorry`),
  universal 4D Killing-norm gradient / affine geodesic horizon identity
  `∂_α(g(K, K)) = -2 g_{ασ} (∇_K K)^σ` (`killing_norm_grad_eq_neg_two_covDeriv` and
  `killing_norm_grad_eq_neg_two_covDeriv_of_lorentzian`, `0 sorry`), and scaled regular-frame
  Ionescu–Klainerman Weyl-deformation wave-transport unique continuation.
- `ExtremalKerrWitness.lean` — Exact closed-form Kerr–Schild algebraic inverse, `det = -1`,
  `(-, +, +, +)` Lorentzian signature, oblate spheroidal polynomial identity, Minkowski-nullity and
  unit component bound of `kerrSchildNullCov4`, global Lorentzian metricity on
  `kerrSchildDomain4 a`, ellipsoidal `S²` horizon identity `r_KS(ι_KS(a, q)) = a`, and asymptotic
  flatness (`kerrSchildExtremalKerr_asymptoticallyFlatEnd`, all `0 sorry`), plus full horizon
  witness verification (`kerrSchildExtremalKerr_horizonData`).
- `Main.lean` (`0 sorry` glue) — Public headline theorem, asymptotically flat application, and
  Kerr–Schild extremal Kerr witness.
