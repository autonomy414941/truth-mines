# Plan: finite-time blowup from smooth data on the plane

Working plan for this package. Parts marked **Lean** are proved in the files named there. Everything
else is an argument that has not been checked by a machine, or a **computation**.

The overall strategy (nested waves, each corrected with both time endpoints prescribed) is that of
X. Chen, H. Hou, H. Xiang (torus, Hexagon 2611.00792v1) and F. Shao, D. Wei, Z. Zhang
(axisymmetric Euler, arXiv:2612.10322v1). What differs here is the *tunable tilt* (section 2), which
leaves one fast phase per stage, and the analysis in label variables (sections 4 to 6).

## 1. Notation

Labels `a ∈ ℝ²`, flow `X = a + ξ(t,a)`, `F = DX`, `det F = 1`, `x^⊥ = (-x₂, x₁)`, `X(0) = id`.
Equation: `curl (Fᵀ G) = 0` with `G = ϑ e₂ - ξ''` and `ϑ = θ₀` constant in time.
All data are odd, so the centre `a = 0` does not move.
A wave has a unit label covector `n`, a frequency `N`, a phase `z = N n·a`. Put `T = F n^⊥`,
`K = cof(F) n = -T^⊥`, `β = -∂_{n^⊥} ϑ`. Its displacement is `N⁻¹ c(t,a) ψ(z) T` to leading order, with

    (|T|² c')' = β T₂ c.                                                             (amplitude)

With `A = |K|² c'`, `B = β c`: `A' = K₁ B`, `B' = β A/|K|²`. The wave changes the pressure Hessian
`Π = DG F⁻¹` by `ψ'(z) (Q/|K|²) K ⊗ K`, `Q = β c K₂ - 2 c' K·T'`.

## 2. One stage at the centre (tunable tilt)

At time `T_j` the flow has a layer with density gradient `-G p̂`, `p̂ = (δ, √(1-δ²))`, no shear from that
layer, and a background with `Ω = ∂₁u₂ > 0`. Put `γ = δ √G (t - T_j)` and `κ = Ω/(δ² √G)`. As `δ → 0`:

- the tilt is `δ (1 - κγ)`; with `𝒦 = γ²/2 - κγ³/6` the next wave (`K(T_j) ∥ e₁`) has
  `K = e₁ - (𝒦/δ) p` and `K₁ = 1 - 𝒦 𝒦''`; `R = δ√G A/B` solves `R' = K₁ - R²/𝒦²`;
- for `κ = 0.19` the amplitude `A` is negative at `γ = 91/20`; for `κ = 0.23` it stays positive on
  `[1, 23/5]` (**Lean**, `TiltBarrier`, `TiltInner`, `TiltReturn`). So for every small `ε > 0` some `κ` in
  between gives `min R = -ε`. The last zero of `R` before this minimum is the time `T_{j+1}`. There `K₁`
  is about `-√ε`, so the new layer has a small positive tilt `δ' ≈ √ε δ/𝒦`;
- on `γ ∈ [δ, √δ]` one has `R ≥ δ/2`, so the wave grows by at least `e^{0.3/√δ}`;
- `Q ≤ 0` for `γ ≥ √δ/10`, because `K₂ < 0` and `K` turns clockwise;
- the new rotation is `Ω' = Ω (1 - 𝒦'/(κ𝒦²))`, between `Ω/4` and `Ω`.

`κ` is set through `G`, the size of the current layer, so `G ≈ (Ω/κ)² δ⁻⁴`.

## 3. Parameters

`N_{j+1}` is a slowly growing power of `N_j`; `ε_{j+1} = N_j^{-1/2}`, hence `δ_{j+1}` is between `N_j^{-1/3}`
and `N_j^{-1/4}`. Stage times are about `δ_j/Ω_j`, so everything happens before time 1.
Three sizes: centre quantities of stage `j` are bounded by powers of `1/δ_j`, hence `≪ 1/δ_{j+1}`; all
bounds on the exact flow of stage `j` are at most `𝒫_j = N_j^C`; and `N_{j+1}^m ≤ e^{0.3/√δ_j}` for larger and
larger `m`.

All waves after the first layer have no density of their own, so `ϑ` is the same for all stages.

## 4. Fields (**Lean**)

Functions of `(a, z) ∈ ℝ² × 𝕋` that are bounded, continuous and in `L²` (`LabelSpace`), with
`D = ∇_a + N n ∂_z`. The analytic norm is the norm of the Taylor series of the orbit `v ↦ f(· + v)` at `0`
(`OrbitNorm`, `Shift`). Products are bounded by products, a derivative costs a radius, and the inverse of an
analytic family of operators is analytic (`OrbitInverse`). Smooth vectors of `L²` are fields (`Sobolev`).

## 5. Exact flows near approximate ones (**Lean**)

- Linear two-point problem `P(Fᵀ (F w)'' + B w) = g`, `w(0) = w(τ) = 0`, with `P` a projection. It is
  solvable when `B ≤ μ FᵀF` with `τ ∫ μ ≤ 1/2` (`TwoPoint*`, `SmoothSolver`, `FieldSolver`).
- Newton iteration in which only the *errors* are written in label form (`Newton*`): state `(ξ, g, r)`,
  `curl (Fᵀ G + g) = 0`, `det F - 1 = D·r`. The errors are quadratic with one factor `N`, so a starting error
  `O(𝒫^C N⁻²)` is enough (`exists_exact`). The force in `G = f - ξ''` may be any field `f(t, a, z)`. We use
  this to switch a wave off after the time that matters: the wave and the correction then vanish at both
  ends of a slightly longer interval, and the flow is exact before the artificial force starts.

## 6. What is left

1. **Inverse at the starting state.** Connect `CoerciveProblem.exists_equiv` with `opOf` for a flow with
   `Π ≤ μ` and `μ ≤ 1/4` constant, `τ ≤ 1`.
2. **Wave.** The amplitude equation is the same linear problem with `D` replaced by `(∂₁, 0)`: then `P` is
   the projection to the second component. So its solution `c(t,a)` exists with all analytic bounds.
   Displacement `Y₀ = F D^⊥(N⁻² c Ψ(z))`. The error is `O(N⁻²)` after subtracting `D` of
   `N⁻²(q Ψ - ½ q₂ ψ²)`.
3. **Restriction** `f(a, z) ↦ f(a, N n·a)`, which makes a finished stage the base of the next.
4. **Smooth data.** For `𝒳(t,a,z)`, `Z = ∂_z 𝒳`, `T = ∂_{n^⊥} 𝒳`:

       (T·Z' - T'·Z)' = β Z₂ + (artificial force) - ∂_{n^⊥} π,   N T^⊥·Z = det ∇_a 𝒳 - 1,

   where `∂_{n^⊥} π` is `O(1/N)` relative to `Z`, with one derivative lost. For fixed `(a, z)` this is a scalar
   two-point problem. In terms of `y = T·Z/|T|` its potential is `|e'|² - e·Πe ≥ -μ` with `e = T/|T|`, and
   near the centre it is at least `G/3` for `γ ∈ [0, √δ]`. Hence `Z` is smaller than every power of `1/N` at
   times before `T_j`: by barriers, and by induction on the power. Far from the centre the
   artificial force is Gaussian-small. The `z`-mean of the change of the data is `O(𝒫^C N⁻²)` in every `C^k`.
5. **Ray analysis** for small `δ`: the statements of section 2 for the exact flow. The value of `κ` comes from
   an intermediate value argument on an explicit model, then from error bounds.
6. **Energy estimate in labels.** For a regular solution `(v, φ)` compare `X_t` with `v ∘ X` and `ϑ` with
   `φ ∘ X`. No inverse map is needed.
7. **Induction** over the stages. First stage: the plane at rest, with a wave that makes the rotation `Ω₀`.
   Second stage: the first layer, in the data at full strength.
