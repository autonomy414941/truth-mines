# Plan: finite-time blowup from smooth data on the plane

Working plan for the missing half of this package. `CascadeCriterion.lean` proves that a cascade of
stages gives blowup. This file describes how to build the stages. Unless a step is marked **Lean** or
**computation**, it is an argument that has not been checked by a machine.

The overall strategy (nested waves, each corrected with both time endpoints prescribed) is that of
X. Chen, H. Hou, H. Xiang (torus, Hexagon 2611.00792v1) and F. Shao, D. Wei, Z. Zhang
(axisymmetric Euler, arXiv:2612.10322v1). What differs here is the *tunable tilt* (section 2), which
leaves one fast phase per stage, and the function spaces (section 4), which need no Gevrey calculus.

## 1. Notation

Labels `a ∈ ℝ²`, flow `X(t,a)`, `F = DX`, `det F = 1`, `x^⊥ = (-x₂, x₁)`.
Equation: `X_tt + cof(F) DP = ϑ e₂` with `ϑ` constant in time and `X(0) = id`.
All data are odd, so the centre `a = 0` does not move. At the centre write `M = F_t F⁻¹`,
`g = F^{-T} Dϑ`; then `g' = -Mᵀ g`.

Wave with label covector `n` and frequency `N`: `k = F^{-T} n`, `k' = -Mᵀ k`, `β = -g · k^⊥`
(constant in time),

    A' = k₁ B,   B' = β A / |k|²,   r = A/B:  r' = k₁ - β r² / |k|².

It adds `N⁻¹ B ψ(N n·a)` to `ϑ` in the Eulerian sense, `A k^⊥ ⊗ k/|k|² ψ'` to `M`, and
`q ψ' k ⊗ k` to the pressure Hessian, `q|k|² = Q = B k₂ - 2A (k · M k^⊥)/|k|²`.

## 2. One stage at the centre (tunable tilt)

At time `T` the flow has a layer `g = -G p`, `p(T) = (δ, √(1-δ²))`, no shear from that layer, and a
background `M̄` with `Ω = M̄₂₁ > 0`. Put `γ = δ √G (t - T)` and `κ = Ω/(δ² √G)`. As `δ → 0`:

- the tilt is `δ (1 - κγ)`; with `K = γ²/2 - κγ³/6` the new wave (`k(T) = e₁`) has
  `k = e₁ - (K/δ) p` and `k₁ = 1 - K K''`;
- `w = δ√G r / K` solves `K w' = k₁ - K' w - w²`, `w(0) = 1`. For `κ = 0`: `w = 1 - γ/2`;
- let `γ₂(κ)` be the second zero of `k₁`. Then `w(γ₂) < 0` for `κ = 0.19` and `w(γ₂) > 0` for
  `κ = 0.23` (computation: `-0.095` and `+0.089`). So for some `κ` between them the velocity
  amplitude vanishes exactly when the new layer has any prescribed small tilt `δ' ≪ δ`;
- the gain is `e^{c/√δ}` (computation: `c ≈ 2.5`), and `Q ≤ 0` once `γ ≥ √δ` (computation);
- the new background has `Ω' = Ω (1 - K'/(κ K²))` at `γ₂`, which lies in `[0.4 Ω, 0.8 Ω]` for
  `κ ∈ [0.19, 0.23]` (computation).

`κ` is set through `G`, the size of the current layer, so `G ≈ (Ω/κ)² δ⁻⁴`.

## 3. Parameters

`N_{j+1} = N_j^{c_j}` with `c_j → ∞` slowly, `δ_{j+1} = N_j^{-1/4}`. Consequences:

- centre quantities of stage `j` are bounded by powers of `1/δ_{j-1}`, hence `≪ 1/δ_j`;
- all bounds `𝒫_j` on the exact solution `X_j` are powers of `N_j`, so `𝒫_j^C ≤ N_{j+1}^{o(1)}`;
- `log N_{j+1} ≪ δ_j^{-1/2}`, so the wave added at stage `j+1` is initially smaller than every power
  of `1/N_{j+1}`;
- stage times are `4.6 κ δ_j/Ω_j`, summable, so everything happens before a finite time.

## 4. Function spaces: Taylor coefficients instead of Gevrey norms

`Λ = ℝ² × 𝕋` (labels and one fast phase `z`), `D = ∇_a + N n ∂_z`. For a space `E` of functions on `Λ`
use sequences `f = (f_α)`, `α ∈ ℕ³`, standing for `∂^α f/α!`, with norm `Σ ‖f_α‖ ρ^{|α|}`.

- Products are Cauchy products, so the norm is submultiplicative. No commutators.
- A derivative costs `1/(ρ - ρ')`.
- The part with `α ≠ 0` has norm at most `ρ'/ρ` times the norm at radius `ρ`. Hence an operator series
  `Σ T_α ζ^α` with `T_0` invertible is invertible at a smaller radius, by recursion on `|α|`.
- Everything is real; no complexification.
- Pointwise in `a` the same sequences form a Banach algebra of scalars, which gives estimates relative
  to a position-dependent growth factor.

## 5. Exact solutions with both endpoints prescribed

Linear problem: `Y_tt + Π̂ Y + cof(F) Q = f`, `Y = F w/J`, `w ∈ L²_σ(Λ)`, `Q ⟂ L²_σ(Λ)`,
`Y(0) = Y(τ) = 0`, `J = det F`, `Π̂ = J (DĜ)F⁻¹` symmetric.

- **Coercivity without pointwise traces.** If `φ ∈ C¹([0,τ]; L^∞)` satisfies `φ_t + φ² + λ ≤ -c` and
  `Π̂ ≤ λ`, then `∫|Z_t|² - Z·Π̂Z ≥ ∫|Z_t - φZ|² + c∫|Z|²` for `Z(0) = Z(τ) = 0`.
  Such a `φ` survives adding to `λ` a term with small time integral.
- **Existence** by continuation from `Y_tt + Q = f`: multiply by `(F/J)ᵀ`, pair with `w`.
- **Newton step.** For `(X, Ĝ)` with `FᵀĜ` a gradient, errors `ê = X_tt + Ĝ - ϑe₂` and
  `det F - 1 = D·r`. After solving, `r₊ = ½ cof(DY)ᵀY` and
  `ê₊ = cof(DY) Q + cof(DY)(DĜ)ᵀ Y - (D·r₊)(Ĝ₊ - Ĝ)`. Each term is quadratic with **one** factor `N`.
- **Start.** `Y₀ = F D^⊥(N⁻² c Ψ(z))` and pressure increment `Y₀·Ĝ + ½ Y₀·ΠY₀ + N⁻² q Ψ` leave
  `ê = O(N⁻²)`, so the iteration converges once `N ≥ 𝒫^C`.

## 6. Smooth data

`X_{j+1,t}(0) - X_{j,t}(0)` splits into its `z`-mean and the rest.
- The mean is `O(𝒫^C N⁻²)` with a radius that does not see `N`, so it is summable in every `C^k`.
- The rest satisfies, at each fixed `a`, a scalar two-point problem whose solutions decay backwards in
  time like the wave, up to terms with a factor `𝒫^C/(Nσ)` and a loss `σ` of radius. Iterating
  about `δ_j^{-1/2}` times gives `e^{-c/√δ_j}`, smaller than every power of `1/N_{j+1}`.

## 7. Other ingredients

- Envelopes are Gaussians `e^{-|a|²/ℓ²}`, `ℓ = 𝒫^{-C}`: analytic, and they beat the growth away from the
  centre. No cutoffs.
- Profile with `ψ'(0) = 1`, `ψ' ≥ -1/m`: `ψ' = (P_s - 1)/(P_s(0) - 1)` with `P_s` the Poisson kernel.
- Base flow: a radial vortex with `Ω > 0` at the centre and `θ = 0`. The first layer is put into the
  data at full strength.

## 8. Order of work

1. Barriers for the limit equation of section 2. 2. Sequence spaces of section 4. 3. Linear problem.
4. Newton step. 5. Starting wave. 6. Finite `δ` in section 2. 7. Smooth data. 8. Return to Eulerian
variables. 9. Induction and `cascade_blowup`.
