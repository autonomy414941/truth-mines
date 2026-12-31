# Perturbative Global Smooth Collar-to-Exterior Rigidity of Doubly-Spinning Black Rings

Formal specification (`Statement.lean`) of perturbative global smooth (`C^∞`, non-analytic)
horizon-collar-to-exterior pure-vacuum (`Ric(g) = 0`) rigidity across the certified doubly-spinning
Pomeransky–Sen'kov `S¹ × S²` black-ring parameter strip `1/10 ≤ s ≤ 9/10`
(`ν = s² ∈ [1/100, 81/100]`), `2 s < l ≤ 2 s + (1 - s)² / 2`.

## Scope and Unified Claim

`Claim.hausdorffZeroGlobalCollarRigidity` is a single unified theorem establishing:
1. **Model fidelity & global Cartesian exterior (`PomeranskySenkovExteriorWellPosed s l`)**: The
   pole-free global Cartesian metric `pomeranskySenkov s l` on `exterior s l = {x ∈ ℝ⁵ | 1 < rho s l x}`
   coincides identically on the dense open toroidal belt `toroidalBelt s l` (`0 < u₁ ∧ 0 < u₂`) with
   the canonical Pomeransky–Sen'kov / Durkee ring C-metric `pomeranskySenkovBeltMetric s l`
   (`https://arxiv.org/abs/hep-th/0612005`, eq. (2); `https://arxiv.org/abs/0812.0235`, eq. (1)),
   extends smoothly across both polar (`u₁ = 0`) and ring (`u₂ = 0`) rotation axes, the double-axis
   spatial center `x_sp = 0`, and all ergosurfaces, and is exact pure-vacuum (`Ric = 0`),
   `𝕋²`-isometric, and `O(|x_sp|⁻²)`-asymptotic to 5D Minkowski space.
2. **Interval disconnected interior timelike island (`HasDisconnectedTimelikeIsland (1/2) l`)**:
   Across the entire sub-interval `s = 1/2`, `l ∈ (1, 9/8]`, `pomeranskySenkov (1/2) l` has a
   bounded interior timelike region containing `0 : E` (`g₀₀(0) = -(4 l - 5)² / (4 l + 5)² < 0`)
   separated inside `exterior (1/2) l` from both the asymptotically flat timelike end and a strictly
   spacelike horizon collar (`H(η_+, ξ) = -(η_+² - 1) Q_hor(η_+, ξ) / (64 η_+²) < 0`) by the
   exterior unit-sphere ergoregion barrier `{x ∈ exterior (1/2) l | spatialNormSq x = 1}`
   (`H(η, 0) ≤ (l - 1)² - 1/16 ≤ -3/64 < 0`).
3. **Hausdorff-dimension-zero global `C^∞` collar-to-exterior rigidity**: For every
   `s ∈ [1/10, 9/10]`, outside an exceptional resonant parameter set `E_exc ⊆ (2 s, lambdaMax s]`
   of Hausdorff dimension zero (`dimH E_exc = 0`—so `(1, 9/8] \ E_exc` at `s = 1/2` is uncountable
   and exhibits simultaneous disconnected timelike islands and global rigidity), for every
   `l ∉ E_exc` and every one-sided horizon collar `horizonCollar s l ρ₁`, there exist `M₀ ∈ ℕ` and
   `δ > 0` such that every smooth stationary pure-vacuum metric `g` agreeing with
   `pomeranskySenkov s l` on `horizonCollar s l ρ₁` (assuming neither real-analyticity nor outer
   pocket-rim symmetry) and satisfying `WeightedCloseMetric s l M₀ g (pomeranskySenkov s l) δ` is
   globally isometric to `pomeranskySenkov s l` via a smooth `T`-commuting diffeomorphism `Φ` fixing
   an inner horizon collar `horizonCollar s l ρ₀` (`1 < ρ₀ < ρ₁`).

Unlike `TruthMines.Results.MyersPerryRigidity` (`#1928`, collar-free perturbative subextremal
Myers–Perry rigidity where no zero-energy null trapping occurs), doubly-spinning Pomeransky–Sen'kov
exteriors contain permanently trapped zero-energy null geodesics (`https://arxiv.org/abs/0812.0235`)
and disconnected interior timelike islands (`https://arxiv.org/abs/0911.0802`), defeating global
strictly `T`-null-convex Carleman sweeps (`https://arxiv.org/abs/1501.01587`). Here exact
pointwise agreement on an arbitrarily thin one-sided horizon collar and weighted `C^{M₀}_{-2}`
closeness (embedding continuously into `H^{M₀}_{3/2}`) are explicitly assumed.

## Quantitative Proof Blueprint (`Solution.lean`)

1. **Dense-Chart C-Metric Pullback & Interval Island (`PSExteriorWitness.lean`)**:
   - Prove `pomeranskySenkov s l x = pomeranskySenkovBeltMetric s l x` on `toroidalBelt s l` via
     `1 - ξ² = 4 u₁ / σ₀²`, `η² - 1 = 4 u₂ / σ₀²`, `ξ - η = 2 / σ₀`, and deduce `Ric = 0` globally
     across all axes via `Coordinate.ricci_eq_zero_of_dense_chart_pullback`.
   - Prove `HasDisconnectedTimelikeIsland (1/2) l` for all `l ∈ (1, 9/8]` using
     `g₀₀(0) = -(4 l - 5)² / (4 l + 5)² < 0`, `H(η, 0) = (l - 1)² - 1/16 + 2 l (η + 1) ≤ -3/64 < 0`,
     and concavity of `Q_hor(η_+, ξ)` in `ξ ∈ [-1, 1]` with endpoint values `(η_+ ∓ 4)² (η_+² + 4) > 0`.
2. **Weighted Korn Decomposition & Whole-Space Localized End Inverse (`WeightedKornEnd.lean`)**:
   - Include the `11`-dimensional stationary flat Minkowski Killing space
     `𝔢 = {c^t ∂_t + ∑_{i=1}^4 (c^i + B^i_j x_j) ∂_i | Bᵀ = -B}` in the gauge space
     `mathscr{Y}^m_{1/2} = ζ 𝔢 ⊕ H^m_{1/2,0}(S)` (`a = 3/2, b = 1/2`), using `ℒ_κ η = 0` so
     `D_l (ζ κ) = O(|x_sp|⁻²) ∈ H^m_{3/2}`.
   - Use the positive-definite weighted adjoint `A_l = D_l^{*,3/2}` to obtain the `L²_{3/2}`-orthogonal
     projection `u = D_l X + w` (`A_l w = 0`) with strong-ellipticity `+1` derivative gain
     `‖X‖_{mathscr{Y}^{m+1}_{1/2}} + ‖D_l X‖_{m,3/2} + ‖w‖_{m,3/2} ≤ C_m ‖u‖_{m,3/2}`.
   - Avoid exterior harmonic boundary-trace kernels by localizing `θ_R w` to whole-space
     `Δ : H^{m+2}_{1/2}(ℝ⁴) → H^m_{5/2}(ℝ⁴)` (`β(2 - β) = 3/4 > 0`), obtaining
     `‖w‖_{2,3/2; r > 2R} ≤ C (‖L_l w‖_{0,7/2; r > R} + ‖A_l w‖_{1,5/2; r > R} + ‖w‖_{1,3/2; R < r < 2R})`.
3. **44-Box Bernstein Cone-Opening & Fixed-Background Resolvent (`ResonanceExclusion.lean`)**:
   - Certify `∂_l p_l < 0` on `{p_l = 0, ξ ≠ 0}` across `[1/10, 9/10] × (2 s, lambdaMax s]` in `44`
     exact integer Bernstein boxes (`1` for `N₁`, `43` for `N₃`), yielding differentiated densitized
     Einstein-symbol positivity `-2 h² ⟨v, ∂_l ℰ_l v⟩ ≥ c₀ > 0` on localized semiclassical
     quasimodes (including regular Cartesian charts across all rotation axes).
   - Almost-orthogonality and 4D Weyl min-max counting bound `R_k^J` by `O_J(|k|^{10})` intervals of
     length `2 |k|^{-J/2}`, so `dimH(limsup_{|k|→∞} R_k^J) ≤ 34 / J`. Intersecting over `J ≥ 8` and
     taking a countable union over rational collar thresholds `q ∈ ℚ ∩ (1, -etaHorizon s l)` yields
     a single `E_exc` with `dimH E_exc = 0` valid for every `ρ₁ > 1`, giving the **fixed-background**
     all-mode resolvent bound `‖Π u‖_{0,3/2} ≤ C_l ‖L_l u‖_{2 J(l) + 10, 7/2}` for each `l ∉ E_exc`.
4. **Zero-Derivative-Loss Dyadic Pullback Iteration (`DyadicGaugeIteration.lean`)**:
   - No perturbed hyperbolic operator `Ric'_g` is ever inverted (preventing `O(δ |k|²)` principal-symbol
     shifts from moving onto unexcluded resonances): expanding `0 = Ric(g₀ + u_n) = L_l u_n + Q(u_n)`
     places all metric-induced symbol shifts into `Q(u_n)` (`‖Q(u_n)‖_{2J+10,7/2} ≤ C ‖u_n‖_{m,3/2}²`,
     `m = 2 J(l) + 14`), so the fixed-background resolvent gives `‖Π u_n‖_{0,3/2} ≤ C ‖u_n‖_{m,3/2}²`.
   - Along shrinking collar levels `b_n = b_∞ + (b₀ - b_∞) 2^{-n}`, set `Y_n = χ_n X_n ∈ mathscr{Y}^{M₀+1}_{1/2}`
     and `g_{n+1} = exp(-Y_n)^* g_n`. Advective transport energy integration by parts on
     `∂_τ (F_τ^* u_n) = -ℒ_{Y_n} (F_τ^* u_n)` together with `ℒ_κ η = 0` and `+1` elliptic gain in
     `X_n` yields `‖u_{n+1}‖_{M₀,3/2} ≤ C_{M₀} 2^{(M₀+1)n} ‖u_n‖_{M₀,3/2}` with **zero derivative loss**
     at fixed `M₀ > 2 m = 4 J(l) + 28`, while `‖u_{n+1}‖_{0,3/2} ≤ C 2^{2(m+1)n} ‖u_n‖_{m,3/2}²`.
     Interpolating with `θ = m / M₀ < 1/2` (`α = 2(1 - θ) > 1`) gives `‖u_n‖_{0,3/2} ≤ e^{-c α^n} → 0`
     and smooth convergence of `Φ_n = F₀ ∘ ⋯ ∘ F_{n-1}` to `Φ` (`Φ* g = pomeranskySenkov s l`).

## Primary References

- A. A. Pomeransky and R. A. Sen'kov, *Black ring with two angular momenta*, JHEP **05** (2007) 050 (`https://arxiv.org/abs/hep-th/0612005`).
- P. T. Chruściel, J. Cortier, and A. García-Parrado Gómez-Lobo, *On the global structure of the Pomeransky–Sen'kov black holes*, Adv. Theor. Math. Phys. **14** (2010) 1779–1856 (`https://arxiv.org/abs/0911.0802`).
- M. Durkee, *Geodesics and symmetries of doubly-spinning black rings*, Class. Quantum Grav. **26** (2009) 085016 (`https://arxiv.org/abs/0812.0235`).
- S. Hollands, A. Ishibashi, and R. M. Wald, *A higher dimensional stationary rotating black hole must be axisymmetric*, Commun. Math. Phys. **271** (2007) 699–722 (`https://arxiv.org/abs/gr-qc/0605106`).
- A. D. Ionescu and S. Klainerman, *Rigidity results in general relativity: a review*, Surveys in Differential Geometry **20** (2015) 123–156 (`https://arxiv.org/abs/1501.01587`).
