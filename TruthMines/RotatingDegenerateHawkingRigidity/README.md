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
  - Y. Huang, J. Li, J. Li, and X.-P. Zhu ([`arXiv:2611.16853v1`](https://arxiv.org/abs/2611.16853),
    Nov 2026, §1.3, p. 5) and A. F. Radu ([`arXiv:2609.23872v1`](https://arxiv.org/abs/2609.23872),
    [`arXiv:2610.09729v1`](https://arxiv.org/abs/2610.09729), Oct 2026) treat connected
    non-degenerate (`κ > 0`) bifurcate black holes and leave smooth (`C^∞`) degenerate (`κ = 0`)
    rotating black holes without analyticity open.

## Main Theorems (`Main.lean`)

1. **`smooth_hawking_rigidity_rotating_mean_degenerate_horizon`**:
   For any smooth (`C^∞`) 4D pure-vacuum (`Ric(g) = 0`) spacetime `(Ω, g)` admitting a complete
   stationary Killing flow `(T, ΦT)` and a smooth `T`-invariant regular non-expanding null horizon
   `H ⊆ Ω` globally sliced by a compact spacelike `S²` cross-section `Σ₀ = ι '' unitSphere2` with
   nonzero induced rotation (`T` not everywhere tangent to the null generators of `H`) and zero
   mean surface gravity (`∫_{Σ₀} α dμ_γ = 0`), there exist a `T`-invariant open collar `U ⊆ Ω`
   containing `H`, a smooth effective `2π`-periodic `S¹` Killing flow `(Z, ΦZ)` on `U` commuting
   with `(T, ΦT)`, and a nonzero constant `Ω_rot ≠ 0` such that `K = T - Ω_rot • Z` makes `H` a
   degenerate (`κ = 0`) Killing horizon with affinely geodesic null generators (`∇_K K|_H = 0`).
2. **`smooth_hawking_rigidity_asymptotically_flat_horizon`**:
   Direct specialization to a rotating mean-degenerate horizon component in an asymptotically flat
   4D stationary pure-vacuum spacetime (`HasAsymptoticallyFlatStationaryEnd4`).
3. **`kerrSchildExtremalKerr_rotating_mean_degenerate_witness`**:
   Non-vacuity and model-fidelity calibration on the global pole-free 4D Kerr–Schild extremal Kerr
   spacetime (`M = a > 0`) on `{x ∈ ℝ⁴ | a / 2 < r_KS(x)}`.

## Proof Architecture and Module Layout

- `Defs.lean` — 4D Lorentzian pure-vacuum differential geometry on `ℝ⁴`, degenerate Killing
  horizons, effective `2π`-periodic `S¹` Killing flows, coordinate-free entry data
  `RotatingMeanDegenerateHorizonData4`, and exact Kerr–Schild extremal Kerr definitions.
- `GaussianNullJets.lean` — Step 1: Raychaudhuri zero-shear upgrade, automatic `N = 1` `2π`-periodic
  intrinsic rotation on `S²`, Hollands–Ishibashi periodic reslicing to `α̃ ≡ 0`, Dunajski–Lucietti
  NHEK horizon normalization (`b|_{r=0} ≡ 1`, `h^♯|_{r=0} = k Z`), and smooth all-order transverse
  jet induction `∂_r^m (ℒ_Z g)|_{r=0} = 0`.
- `SingularRadialCarleman.lean` — Steps 2–3: singular radial Carleman weight
  `ψ(t) = t - e^{t/2}` (`q ≥ 1/2`, `q' < 0`), quantitative monotonicity gap
  `ψ(t₁) - ψ(t₂) ≥ (t₁ - t₂) / 2`, exact 5-term AM-GM rotational gain
  `τ Ω² s⁻² + τ³ s^{1/2} ≥ 5 · 4^{-4/5} |Ω|^{2/5} τ^{13/5}`, and weighted radial transport ODE
  Carleman inequality `(τ² / 4) ∫ u² ≤ ∫ (u' + τ q u)²` (`0 sorry`).
- `KillingWaveTransport.lean` — Step 4: exact `S¹`-average Lie-derivative cancellation
  `Π(ℒ_Z Riem) = 0 ⟹ Π W = -Π(B₀ ⊙ Riem)` (`circle_average_deriv_periodic_eq_zero`, `0 sorry`),
  universal 4D Killing-norm gradient / affine geodesic horizon identity
  `∂_α(g(K, K)) = -2 g_{ασ} (∇_K K)^σ` (`killing_norm_grad_eq_neg_two_covDeriv` and
  `covDerivVec4_self_eq_zero_of_killing_norm_grad_zero`, `0 sorry`), and scaled regular-frame
  Ionescu–Klainerman Weyl-deformation wave-transport unique continuation.
- `ExtremalKerrWitness.lean` — Exact closed-form Kerr–Schild algebraic inverse, `det = -1`,
  `(-, +, +, +)` Lorentzian signature, oblate spheroidal polynomial identity, Minkowski-nullity and
  unit component bound of `kerrSchildNullCov4`, global Lorentzian metricity on
  `kerrSchildDomain4 a`, ellipsoidal `S²` horizon identity `r_KS(ι_KS(a, q)) = a`, and asymptotic
  flatness (`kerrSchildExtremalKerr_asymptoticallyFlatEnd`, all `0 sorry`), plus full horizon
  witness verification (`kerrSchildExtremalKerr_horizonData`).
- `Main.lean` — Public headline theorems (`0 sorry` glue).
