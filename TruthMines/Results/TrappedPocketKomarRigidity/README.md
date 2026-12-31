# Unrestricted Smooth Komar-Period Rigidity Across Trapped 5D Black-Ring Pockets

Formal specification (`Statement.lean`) of **unrestricted smooth (`C^∞`)**, **zero-exceptional-set**
perturbative pure-vacuum (`Ric(g) = 0`) metric and Killing-symmetry rigidity across
zero-energy-trapped toroidal pockets `P ≅ D² × 𝕋²` of doubly-spinning five-dimensional
Pomeransky–Sen'kov black rings across the entire regular parameter triangle `0 < v < u < 1`
(`ν = u v`, `λ = u + v`), including near-extremal **Regime C** pockets where no constant rotational
Killing vector `a Φ + b Ψ` spans a Lorentzian 2-plane with `T` across the pocket.

## Headline Claims and Mathematical Significance

1. **`Claim.unrestrictedExactCollarPocketRigidity`**: For **every** doubly-spinning
   Pomeransky–Sen'kov black ring `0 < v < u < 1` (excluding no resonant subset `E_exc`) and **every**
   smooth nested `L⁴`-super-elliptical pocket `R : KomarPocketDomain` inside `(-1, 1) × (-1/u, -1)`
   on which `dψ` is stationary-timelike (`g₀⁻¹(dψ, dψ) < 0`), there exists `ε₀ > 0` such that every
   smooth (`C^∞`, requiring only `C^{64}`-smallness with **no** Denjoy–Carleman / log-factorial
   `p ≤ 3/2` curvature-growth bound) stationary pure-vacuum metric `g` agreeing with
   `pomeranskySenkovToroidal u v` on the outer pocket collar `R.collarDomain` is isometric to
   `pomeranskySenkovToroidal u v` across `R.outerDomain` via a smooth stationary diffeomorphism `Φ`
   fixing `R.outerSubcollar`.
2. **`Claim.singleCircleKomarPeriodRigidity`**: Across `0 < v < u < 1` and every `R` with
   `IsValidKomarPocket u v R`, for every coprime winding vector `(a, b) ∈ ℤ²` and sign
   `ε_sgn ∈ {1, -1}` strictly separated from the universal trapped-ray slope interval
   `trappedSlopeInterval u v = [√ν (1 + (1 - ν)/λ), (1 + ν)/(2 √ν)]` (`0 < ε_sgn (a - b σ)`—which
   holds unconditionally for `Φ` alone with `(1, 0), ε_sgn = 1`, for `Ψ` alone with
   `(0, 1), ε_sgn = -1`, and hence for any full-torus collar action), every `C^{64}`-nearby smooth
   stationary pure-vacuum metric `g` carrying a `C^{64}`-nearby `2π`-periodic `T`-commuting collar
   Killing circle `F` satisfies `0 ≤ ε_sgn · komarPeriod R g X_ext dpsiCov` and extends `F` smoothly
   across `R.pocketDomain` **if and only if** `ε_sgn · komarPeriod R g X_ext dpsiCov ≤ 0`
   (equivalently `komarPeriod R g X_ext dpsiCov = 0`).
3. **`Claim.regimeCExceptionalCircleSharpness`**: On the near-extremal Regime C rational pocket
   `regimeCPocket` (`u = 9/10, v = 89999/100000`, `η_+ = -10/9`):
   - `IsValidKomarPocket` holds, **no** nonzero constant rotational combination `c₁ Φ + c₂ Ψ` spans
     a Lorentzian 2-plane with `T` across `regimeCPocket.pocketCore` (`HasNoCommonTimelikeRotation`,
     certified at `p₁ = (-87/100, -11105/10000)` and `p₂ = (-87/100, -107/100)`), and `pocketCore`
     permanently traps zero-energy null geodesics;
   - Because all trapped slopes lie in `(1, 180/179)`, every coprime `(a, b)` with `|b| ≤ 179`
     satisfies single-circle Komar-period rigidity on `regimeCPocket`;
   - Conversely, for the exceptional single circle `Z_bad = 182 Φ + 181 Ψ` (`182/181 ∈ (1, 180/179)`),
     superposing six disjoint-slope irrational-period physical linearized-Einstein Gaussian beams
     produces unit-`H¹` compactly supported zero-`Z_bad`-average disturbances `h` in `pocketCore`
     with `‖h‖_{L²}, ‖D Ric_{g₀} h‖_{L²}, ‖K₀^* h‖_{L²} → 0`, uniformly positive asymmetry
     `‖ℒ_{Z_bad} h‖_{L²}² ≥ c₀ > 0`, and **all three** quadratic Komar bulk forms
     `ℬ_{dt}(h), ℬ_{dφ}(h), ℬ_{dψ}(h) → 0` simultaneously.

## Comparison with Companion Modules and Literature

- **`TruthMines.Results.TrappedPocketNonQuasianalyticRigidity`**: Requires both a globally
  Lorentzian constant pencil `span{T, Z₀}` across the pocket (which **fails** on `regimeCPocket` by
  `HasNoCommonTimelikeRotation`) and a covariant Riemann curvature growth bound (`p ≤ 3/2`), while
  not constraining the collar Komar period `𝒥_ψ(Z)`. Here **both** `lorentzian_span` and `p ≤ 3/2`
  are eliminated in unrestricted `C^∞` (`C^{64}`) via `ε_sgn · 𝒥_ψ(Z) ≤ 0` (automatic on any exact
  reference collar).
- **`TruthMines.Results.DoublySpinningBlackRingRigidity`**: Assumes only a one-sided inner horizon
  collar (crossing the rotation axes where `dψ` has a pole) at the cost of excluding a
  Hausdorff-dimension-zero resonant set `E_exc`. On toroidal pocket domains `D_δ × 𝕋²` away from the
  axes, `dψ` is a smooth closed covector and `Claim.unrestrictedExactCollarPocketRigidity` /
  `Claim.singleCircleKomarPeriodRigidity` hold across **100% of `0 < v < u < 1` with zero excluded
  parameters**.
- **S. Hollands, A. Ishibashi, and R. M. Wald** (`https://arxiv.org/abs/gr-qc/0605106`) and
  **A. D. Ionescu and S. Klainerman** (`https://arxiv.org/abs/1108.3575`,
  `https://arxiv.org/abs/1501.01587`): Assume real-analyticity (`C^ω`) or strict `T`-null-convexity
  (nontrapping), both absent here.

## Lean Formalization Blueprint (`Solution.lean`)

1. **Universal Variable-Slope Positivity & Trapped-Ray Sign (`TrappedSlopePositivity.lean`)**:
   - Using Durkee's separated stationary null Hamiltonian `P = G(ξ) p_ξ² - G(η) p_η² + V(ξ, η; m, n)`
     (`https://arxiv.org/abs/0812.0235`, eqs. (2)–(4)) and the variable slope
     `c(η) = √ν (1 - (1 - ν) η / λ)`, exact polynomial division of
     `-λ² (X G(η) + Y G(ξ))` by `(1 - ν)² (1 + λ η + ν η²)` yields a polynomial whose cleared rational
     substitution over `(-1, 1) × (-1/u, -1) × {0 < v < u < 1}` has `1,337` positive integer terms
     (minimum `1`), proving `V_{c(η)}(ξ, η) > 0` universally.
   - At a minimum-`η` point of any complete trapped trajectory’s compact closure, `p_η = 0` and
     `∂_η V_η ≤ 0` force `m ≠ 0` and `c(η) < σ = -n / m < (1 + ν)/(2 √ν)`. Strict concavity of `V_σ`
     (`dψ_timelike`) gives `∂_σ V_σ < 0`, hence `m ξ^ψ > 0`, `-n ξ^ψ > 0`, and
     `ξ(a Φ + b Ψ) ξ^ψ = (a - b σ) m ξ^ψ` uniformly on all trapped stationary null covectors.
2. **Collar Straightening, `K₀^*`-Elliptic Gauge & Semiclassical Propagation (`KomarDefectMeasure.lean`)**:
   - Straighten the collar symmetry via Haar orbit averaging (`dK ∧ dI ≢ 0` on the 2D base fixes the
     local reference Killing algebra to `span{T, Φ, Ψ}`), solve the strongly elliptic Dirichlet
     system `K₀^* (ĝ - g₀) = 0` (`ĝ = (id + Y)^* g`), and split `ĝ = ḡ + h_⊥` by circle/torus
     averaging (`ḡ = g₀` in the exact-collar case).
   - If `c ‖h_⊥‖_{H¹}² ≤ ε_sgn · 𝒥_ψ(Z)` failed along `g_j → g₀`, analytic continuation of fixed
     Fourier modes from the collar (`K₀ Y_∞ = u_∞`, `Y_∞|_{∂B} = 0`) kills the weak `H¹` limit
     `u_∞ = 0`, producing normalized compactly supported `v_j` (`‖v_j‖_{H¹} → 1`, `‖v_j‖_{L²} → 0`)
     whose semiclassical defect measure `𝒩` on `ker σ(D Ric) ∩ ker σ(K₀)^*` propagates along `H_p`
     (`⟨i [L_j, A] v_j, v_j⟩ → 0`) and is therefore supported on complete trapped null rays in `D̄₀`.
3. **Null-Frame Quadratic Ricci Identity & Komar Contradiction (`QuadraticKomarCoercivity.lean`)**:
   - Contracting the quadratic connection remainder on `b_ξ(h) = 0, p(ξ) = 0` yields
     `Γ^c_{cd} Γ̄^d_{ab} - Γ^c_{bd} Γ̄^d_{ac} = -(1/4) ξ_a ξ_b Q(h)` (`Q(h) = ∑_{A,B=1}^3 |h_{AB}|² > 0`
     on `ker σ(K₀)^*`), giving
     `lim_j (ε_sgn · 𝒥_ψ(Z)) / ‖h_{⊥,j}‖_{H¹}² = (1/4) ∫_𝒯 ε_sgn (a - b σ) m ξ^ψ d𝒩 > 0`, proving
     `Claim.unrestrictedExactCollarPocketRigidity` (`𝒥_ψ(Φ) = 0`) and
     `Claim.singleCircleKomarPeriodRigidity`.
4. **Regime C Arithmetic Range & Six-Beam `182 Φ + 181 Ψ` Cancellation (`RegimeCGaussianBeams.lean`)**:
   - Certify `regimeCPocket` (`∂_η V_η > 0` for `0 < e < 139/125` via `35` positive integer terms,
     giving `ℛ ⊂ (1, 180/179)` and `|b| ≤ 179`), coprime square-free degree-`6` discriminants of the
     separated quartics at `σ_* = 182/181` (dense irrational period ratios and `S_4` Abel-inversion
     linear independence of `⟨(ξ^t, ξ^φ, ξ^ψ)⟩`), and superpose six disjoint-slope physical
     linearized-Einstein Gaussian beams around `182/181` whose convex-hull weights `∑_{i=1}^6 θ_i J_i = 0`
     cancel all three quadratic Komar forms `(dt, dφ, dψ)` simultaneously.
