# Plan: finite-time blowup from smooth data on the plane

Working plan for this package. Parts marked **Lean** are proved in the files named there. Everything
else is an argument that has not been checked by a machine, or a **computation**. The package does not prove blowup
yet: section 7 lists what is missing.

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

## 6. The parts of one stage (**Lean**)

- **Adding a wave.** `exists_wave_flow` (`WaveFlow`): an exact flow plus an explicit wave is corrected to an exact
  flow in the variables `(a, z)`, once `N ≥ 𝒫^C`. The Hessian bound grows from `μ` to `μ + 2ν + 𝒫^C/N`, where `ν`
  bounds the wave's own coefficient `Q`. The profile is of Fejér type (`Fejer`), so its second derivative is at
  least `-1/(m-1)`.
- **Amplitude.** `exists_amplitude` (`Amplitude`): the amplitude equation with zero values at both ends has a
  solution with the same analytic bounds.
- **Restriction** `f(a, z) ↦ f(a, N n·a)` (`Restriction`, `RestrictionTime`), which makes a finished stage the base
  of the next one.
- **Smooth data.** `improve_oscillation` (`ImproveMain`): under the hypotheses `ImproveData`, the oscillating part
  of the initial velocity is at most `𝒫^C N^{-m}` times an integrable weight, with all derivatives up to order `k`.
- **Ray analysis.** `exists_ray` (`RayReturn`): the statements of section 2 for a path of matrices that is close to
  the model, for `ε ≥ exp(-1/(10√δ))`.
- **The wave near the centre** (`StepScalar`, `StepBase`, `StepPressure`, `StepReal`, `StepCompare`). The centre
  amplitude `c₁` is prescribed (`CentreAmp` in `CentreData`). The force is `σ = E(a) (b e₂ + s(t) T(t, 0))` with the
  envelope `E = 1/(cosh(a₁/ℓ) cosh(a₂/ℓ))`, where `s` is the residual of `c₁` in the free equation divided by `|T|²`
  (`cutS`), so `s = 0` as long as `c₁` solves it. `StepBase.stepBounds` bounds all coefficients at a label, and their
  difference to the centre by `M^8 |a|`. With it, `StepBounds.residual` and `step_two_point` compare `c(t, a)` with
  `E(a) c₁(t)`, and `StepBounds.pressure` compares `Q`.
- **Limit.** `blowup_of_exactFlows` (`LimitBlowup`): a sequence of exact flows with the same `ϑ`, whose initial
  velocities converge fast enough and whose density gradients at the centre become unbounded, gives data in
  `H^∞(ℝ²)` without a regular solution on `[0, 1]`.

## 7. What is left (arguments, unless marked)

### 7.1 The step at the centre

Statements: `ready_step`, `ready_start` and `ReadyCentre.growth_rate` in section 8. Proved so far (**Lean**,
`CentreRel`): the algebra of `F(T+u) F(T)⁻¹`, how it changes when a wave is added (`relMat_waved` and its two time
derivatives), the covector of the next layer in these terms, and bounds. By hand count `C = 1000` is enough.

Notation: `T = stretch n (F t)`, `β = buoyAt g n`, `T⋆ = T₀ + s`, `W = w(T⋆)`, `ℓ = |T(T⋆)|`, `k` the covector of `ReadyCentre.ret`.
By `align₀`, `align₁` one has `T 1 = lam k₁` and `T 0 = -lam k₂`.

- **Growth rate.** Multiply `ret.convex` by `lam²`. The times fit because `1/(√δ√G) ≤ 3/(δ√G) ≤ s ≤ (91/20)/(δ√G)`.
- **The next wave exists** on every `CentreFlow` with `τ ≤ 1`. Solve forward with `exists_second_order`. The function
  `P = |T|²ψ - T·T'` with `ψ = 1/(1+t) - t/4` is a subsolution of the Riccati equation, because `ψ' + ψ² ≤ -3/16` and the
  potential is at least `-|T|²/8`. This gives `w_pos` and `w_mono`.
- **`ready_step`, choices in this order.** `δ₁ = -k₁/|k|` at `s`; `Ω₁` from `ret.rotation`; `σ₀ = β/ℓ`,
  `β₀ = g₀ F(T⋆)₀₁ - g₁ F(T⋆)₀₀`; a `Ray.Stage` with constant `Λ³` for `F(T⋆+u) F(T⋆)⁻¹`; `G₁` from `exists_ray` with the
  target `ε₁`; `τ₁ = T⋆ + (23/5)/(δ₁√G₁)` and `τ₂ = (T⋆+τ)/2`; amplitude `c = A w χ` with `A = G₁/(βℓW)`.
- **Cutoff.** `χ = (χ_e - q)/(1 - q)` with `χ_e = exp(-a (t-τ₂)₊³/h²)`, `h = τ - τ₂`, `a = √G/(80δ)`, `q = exp(-ah)`. Then
  `|χ'| ≤ 3aχ + 3aq/(1-q)`, and `q ≤ exp(-1/(5√δ))`.
- **Pressure term** `lam² [(β/lam) c k₂ + 2c'(k₁k₂' - k₂k₁')]`. Up to `T₀ + θ` with `θ = 1/(10√δ√G)` it is small because `w`
  and `w'` are at most `Λ^6 exp(-1/(5√δ)) W` up to a constant. From there to `T⋆` it is `≤ 0` by `ret.pressure`. After `T⋆` it is at
  most a multiple of `|χ'| - 3aχ` by `ret.angular` and `ret.k₂_large`, hence a multiple of `q`.
- **New centre.** `n₁` is the first row of `H(T⋆)` divided by its length, `lam₁` the inverse of the length. The
  buoyancy divided by `lam₁` is `√(1-δ₁²) G₁ + β₀` up to `2Λη`. `exists_ray` returns the time `s₁`.
- **`ready_start`.** The same with `T⋆ = 0`, `ℓ = 1`, `σ₀ = β₀ = 0` and `c(0) = 0`. Take the amplitude from
  `Ray.exists_amplitude` on `[0, τ]` and cut it off polynomially between `τ₂ = (3/2)τ₁` and `2τ₁`. `IsAmplitude` does not
  say that the second derivative is continuous; get this from the explicit formula. The pressure term is at most
  `-G/3 + 16Λ²|c'| ≤ 0`.

### 7.2 The wave with prescribed centre amplitude

Work with a family of flows of size `𝒫`. To choose the frequency afterwards, apply `exists_wave_flow` to the index
set of pairs (flow, `N`).

1. **Force.** Define `σ` by `cutForce` and `tens`. Continuity in `t` follows from `CentreAmp` and `continuous_line`.
   With `ℓ = 𝒫^{-L}` the force has polynomial analytic bounds by `envF_analytic`. Flatness of `envF` is not stated yet.
2. **Amplitude.** Take `c` from `exists_amplitude` for a wave with `N = 1` and `c = 0`; `amp_iff` turns its equation
   into the one in `WaveData.Good`. The exponent of this bound may depend on `L`.
3. **Comparison at each label**, with an exponent that does *not* depend on `L`. For `y = c(t, a) - E(a) c₁(t)` the
   residual is at most `32 A⁵ d E` with `A = M⁸`, `d = M⁸|a|` (`StepBounds.residual`). `step_two_point` bounds `y`,
   `y'`, `y''` by `A^{40}` times that. Since `|a| E(a) ≤ 2ℓ` (`envAt_mul_offset_le`), all differences are `O(ℓ 𝒫^C)`. At
   the centre `d = 0`, so `c(t, 0) = c₁(t)` exactly. `step_two_point` needs an `ImproveCurve` for `T` at a label: use
   `isPath_gradAt`, `StepBase.low` and `pot_of_form`.
4. **Pressure.** `Q ≤ ν + O(ℓ 𝒫^C)` by `q_mul_Tsq` and `StepBounds.pressure`.
5. **Profile.** `|q| |T|² ≤ 𝒫^E`; the degree `m ≈ 𝒫^{E+k}` gives the hypothesis `hB` of `exists_wave_flow`.
6. **Restriction** to `z = N n·a`: `lift3L m (lab i) = waveDir N n i` turns derivatives `D` into label derivatives.
   Transfer the area condition, the curl equation, `FormLe`, the size bound `N^C` and
   `ϑ₊ = ϑ + N⁻¹ b E(a) ψ(N n·a)`.
7. **New centre.** By `grad_ξ'` and `fejer₂ = 1` at `z = 0`, the gradient at label `0` is `F (1 + c₁ n^⊥ ⊗ n)` up to
   `𝒫^C/N`. This is `NearWaved` with `η = 𝒫^C/N`.
8. **Shorter interval.** Restrict to `[0, τ₁]`. The force `s` vanishes there, so the flow is an `ExactFlow` driven by
   `ϑ₊` alone. The map from fields on `[0, τ]` to fields on `[0, τ₁]` is not written yet.

### 7.3 The change of the data

Statement: `IncrementData.velocity` in section 8. Proved so far (**Lean**): all derivatives of a layer
`A p(z) ⊗ g(t) E(a)` are bounded by its envelope (`IncrementEnvelope`, `abs_ev_dirs_layer_le`); the envelope is at most
the square of an envelope of twice the width, which is an `ImproveMajorant` and is exponentially small away from the
centre (`IncrementMajorant`). What remains is to verify `ImproveData` for `ξ̂ = ξ' + η` and to conclude.

1. **Bounds.** A tame `f` satisfies `‖dirs w f‖ ≤ 𝒫^{(C+k)k + C}` for words of length at most `k` (`anorm_dirs_le`). Write
   `ξ̂ = ξ + N⁻¹ Δ` with `Δ` tame. This gives `bound_ξ`, `bound_ϑ`, `bound_f` and `bound_Z`.
2. **Force.** `g k = 2c · incEnv ℓ` with `c` from `abs_ev_dirs_layer_le` gives `majorant`, `force_le`, `force_far`.
3. **`low`.** `flowGe_of_jac` with a bound `R` for the gradient gives `1 ≤ L|T̂|²`, `L = 16R²`.
4. **`pot`.** `FormLe` with `1/9` in the direction `n^⊥` gives the constant `1/8` once `144 L 𝒫^c/N ≤ 1`.
5. **`pot_near`.** The potential and `|T|²` change by at most `7M𝒫^c/N` and `6M𝒫^c/N`, where `M` bounds `T`, `T''` and
   `β`. The factor `2` in `IncrementData.near` absorbs this once `19 M L 𝒫^c/N ≤ 1`.
6. **Restriction.** If all derivatives of `o` of order at most `|w|` are at most `X` at the label, for every phase,
   then `dirs w (rest m o)` is at most `(1+N)^{|w|} X` there.
7. **Velocity.** Split `d1 ξ̂` into its mean over the phase and the rest. The rest is bounded by
   `improve_oscillation` and `norm_le_of_majorant`. The mean differs from `d1 ξ` by `N⁻²` times a tame field, because the
   term of order `N⁻¹` is a derivative in the phase.

Points to watch: `exists_wave_flow` gives `η` only for `N ≥ 𝒫^C`, so apply this to the corresponding subtype. The base
flow needs a margin below `1/9`. For `near`, use `growth_rate` with `s² ≈ G/8` and a Lipschitz bound in the label. That
gives a radius `ℓ₁ = 𝒫^{-C}`, so choose `ℓ = 𝒫^{-L}` with `L ≥ C + 1`. Do not open the namespace `Improve`, because its
names `d1_add` and others clash with `WaveStart`.

### 7.4 Induction

- **State.** An `ExactFlow` on `[0, τ_j]` of size `𝒫_j = N_j^{C₀}`, with `FormLe` for some `μ_j ≤ 1/9` and small
  increments, and a `ReadyCentre` with centre bound `Λ_j ≤ 𝒫_{j-1}^C`, `ε_j = N_j^{-1/2}` and `N_j ≥ 𝒫_{j-1}^{C₂}`.
- **Step.** The centre step with `ε₁ = N_{j+1}^{-1/2}`, then 7.2 with `N_{j+1} = 𝒫_j^{C'(k_j)}`. The constraint is
  `k_j log N_{j+1} ≪ δ_j^{-1/2}`, and `δ_j ≤ 6 √ε_{j-1} δ_{j-1} ≤ N_{j-1}^{-1/4}`.
- **Constants.** `C'` depends on the number `k` of controlled derivatives. Prove one step in the form
  `∃ C' : ℕ → ℕ, ∀ state, ∀ k, C' k ≤ log N → a next state exists`, and let `k_j → ∞` slowly.
- **First stage.** From rest (`ξ = 0`, `ϑ = 0`), covector `e₁`, `c₁ = Ω₀ t χ(t)`, `b = 0`. Then `Q = 0`.
- **Second stage.** The first layer, with `b = G`, covector `(-δ, -√(1-δ²))` and `ϑ = N⁻¹ b E ψ`. Choose `δ` small after
  the first frequency, and use `max(N_0^C, 1/δ)` as the size. From then on `ϑ` is fixed and `b = 0`.
- **Density gradient** for `blowup_of_exactFlows`: at `t = T₀` with `h = n^⊥` one has `|F(T₀) n^⊥| = lam`, and
  `buoyAt g n ≥ (G/2) lam` with `lam ≥ 1/Λ` and `G ≥ 1/δ²`. The first ready centre has `T₀ = 0`, so the sequence
  starts one stage later.
- **Summability**: from 7.3 with `m` about `k + 3`. Finitely many stages at the start only need to be smooth.

## 8. Planned statements (**not proved**)

They typecheck with the definitions in `CentreData`, `StageData`, `WaveTame` and `Envelope`, inside the namespace
`TruthMines.BoussinesqPlaneBlowup` with `Set` and `Ray` open.

```lean
theorem ready_step : ∃ C : ℕ, ∀ {Λ τ T₀ lam δ Ω G ε s : ℝ} {g n : Fin 2 → ℝ} {F F' F'' : MatPath}
    {w w' : ℝ → ℝ}, ReadyCentre Λ τ T₀ lam δ Ω G ε s g n F F' F'' w w' → Λ ^ C * √ε ≤ 1 →
    ∀ ε₁, Real.exp (-(1 / (10 * √(6 * √ε * δ)))) ≤ ε₁ → ε₁ ≤ 1 / 10 ^ 10 →
    ∃ (δ₁ Ω₁ G₁ τ₁ τ₂ : ℝ) (c c' c'' : ℝ → ℝ), δ₁ ∈ Icc (√ε * δ / 40) (6 * √ε * δ) ∧
      Ω₁ ∈ Icc (Ω / 4) Ω ∧ τ₁ = T₀ + s + 23 / 5 / (δ₁ * √G₁) ∧ T₀ + s < τ₁ ∧ τ₁ < τ₂ ∧ τ₂ < τ ∧
      CentreAmp τ τ₂ ((Λ / ε) ^ C) ((Λ / ε) ^ C * Real.exp (-(1 / (5 * √δ)))) 0 g n F F' c c' c'' ∧
      ∀ (Λ₁ η : ℝ) (H H' H'' : MatPath), (Λ / ε) ^ C ≤ Λ₁ → (Λ / ε) ^ C * η ≤ ε₁ →
        NearWaved η τ₁ n F F' F'' c c' c'' H H' H'' → CentreFlow Λ₁ τ₁ g H H' H'' →
        ∃ lam₁ s₁ n₁ w₁ w₁', ReadyCentre Λ₁ τ₁ (T₀ + s) lam₁ δ₁ Ω₁ G₁ ε₁ s₁ g n₁ H H' H'' w₁ w₁'

theorem ready_start : ∃ C : ℕ, ∀ {Λ τ Ω : ℝ} {F F' F'' : MatPath}, CentreFlow Λ τ 0 F F' F'' → 2 ≤ Λ →
    τ ≤ 1 → 1 / Λ ≤ τ → 1 / Λ ≤ Ω → F' 0 1 0 = Ω → (∀ t ∈ Icc 0 τ, 1 / 2 ≤ F t 0 0) →
    ∀ δ, 0 < δ → Λ ^ C * δ ≤ 1 → ∀ ε, Real.exp (-(1 / (10 * √δ))) ≤ ε → ε ≤ 1 / 10 ^ 10 →
    ∃ (G τ₁ τ₂ : ℝ) (c c' c'' : ℝ → ℝ), τ₁ = 23 / 5 / (δ * √G) ∧ 0 < τ₁ ∧ τ₁ < τ₂ ∧ τ₂ < τ ∧ 0 < G ∧
      G ≤ (Λ / δ) ^ C ∧
      CentreAmp τ τ₂ ((Λ / δ) ^ C) 0 G 0 ![-δ, -√(1 - δ ^ 2)] F F' c c' c'' ∧
      ∀ (Λ₁ η : ℝ) (H H' H'' : MatPath), (Λ / (δ * ε)) ^ C ≤ Λ₁ → (Λ / δ) ^ C * η ≤ ε →
        NearWaved η τ₁ ![-δ, -√(1 - δ ^ 2)] F F' F'' c c' c'' H H' H'' →
        CentreFlow Λ₁ τ₁ (fun i => G * ![-δ, -√(1 - δ ^ 2)] i) H H' H'' →
        ∃ s w w', ReadyCentre Λ₁ τ₁ 0 1 δ Ω G ε s (fun i => G * ![-δ, -√(1 - δ ^ 2)] i) ![1, 0]
          H H' H'' w w'

theorem ReadyCentre.growth_rate {Λ τ T₀ lam δ Ω G ε s : ℝ} {g n : Fin 2 → ℝ} {F F' F'' : MatPath}
    {w w' : ℝ → ℝ} (h : ReadyCentre Λ τ T₀ lam δ Ω G ε s g n F F' F'' w w') :
    T₀ + 1 / (√δ * √G) ≤ T₀ + s ∧ T₀ + s < τ ∧ ∀ t ∈ Icc T₀ (T₀ + 1 / (√δ * √G)),
      G / 3 * (stretch n (F t) 0 ^ 2 + stretch n (F t) 1 ^ 2) ≤ stretch n (F t) 0 * stretch n (F'' t) 0 +
        stretch n (F t) 1 * stretch n (F'' t) 1 + buoyAt g n * stretch n (F t) 1

/-- The flows of `exists_wave_flow` for a force that starts after the wave has grown. -/
structure IncrementData {I : Type*} (P : Scale I) {τ : I → ℝ} (hτ : ∀ i, 0 < τ i)
    (W : ∀ i, WaveData (τ i)) (ϑ : I → WaveField) {ℓ : I → ℝ} (hℓ : ∀ i, 0 < ℓ i)
    (σ₁ : ∀ i, Fin 2 → C(Time (τ i), ℝ)) (s ℓ₁ t₀ t₁ t₂ : I → ℝ) (η : ∀ i, Fin 2 → Jet (τ i)) : Prop where
  time_le : ∀ i, τ i ≤ 1
  good : ∀ i, (W i).Good (hτ i)
  tame : TameWave P W
  smooth_ϑ : ∀ i, IsSmooth (ϑ i)
  flat_ϑ : ∀ i, Flat (ϑ i)
  force : ∀ i, (W i).f = buoy (τ i) (ϑ i)
  layer : ∀ i k, (W i).σ k = tens (σ₁ i k) (envF (hℓ i))
  ℓ_le : ∀ i, ℓ i ≤ 1
  ℓ_inv : Poly P fun i => (ℓ i)⁻¹
  σ₁_le : ∀ k, Poly P fun i => ‖σ₁ i k‖
  σ₁_zero : ∀ i k (t : Time (τ i)), (t : ℝ) ≤ t₂ i → σ₁ i k t = 0
  t₀_nonneg : ∀ i, 0 ≤ t₀ i
  t₀_le : ∀ i, t₀ i ≤ t₁ i
  t₁_le : ∀ i, t₁ i ≤ t₂ i
  t₂_le : ∀ i, t₂ i ≤ τ i
  one_le_s : ∀ i, 1 ≤ s i
  s_le : Poly P s
  near : ∀ i (t : Time (τ i)) (x : Lab), |x.1| ≤ ℓ₁ i → |x.2.1| ≤ ℓ₁ i → t₀ i ≤ t → (t : ℝ) ≤ t₁ i →
    2 * s i ^ 2 * (W i).Tsq t x ≤
      ((W i).pn 0 + ev (d0 ((W i).t 0)) t x) * ev (d2 ((W i).t 0)) t x +
      ((W i).pn 1 + ev (d0 ((W i).t 1)) t x) * ev (d2 ((W i).t 1)) t x +
      -((W i).pn 0 * WaveField.bc (dir (lab 0) (ϑ i)) x + (W i).pn 1 * WaveField.bc (dir (lab 1) (ϑ i)) x) *
        ((W i).pn 1 + ev (d0 ((W i).t 1)) t x)
  smooth_η : ∀ i k, IsSmooth (η i k)
  null_η : ∀ i k, η i k ∈ nullJets (hτ i)
  small : ∃ C₁ : ℕ, ∀ i k, anorm (P i ^ C₁)⁻¹ (η i k) ≤ ENNReal.ofReal ((W i).A ^ 2 * (P i : ℝ) ^ C₁)
  jac : ∀ i, jacE (W i).D ((W i).ξ' + η i) = 0
  curl : ∀ i, curlT (W i).D (presE (W i).D (W i).f' ((W i).ξ' + η i) 0) = 0
  form : ∀ i, FormLe (W i).D (W i).f' ((W i).ξ' + η i) (1 / 9)

theorem IncrementData.velocity {I : Type*} {P : Scale I} {τ : I → ℝ} {hτ : ∀ i, 0 < τ i}
    {W : ∀ i, WaveData (τ i)} {ϑ : I → WaveField} {ℓ : I → ℝ} {hℓ : ∀ i, 0 < ℓ i}
    {σ₁ : ∀ i, Fin 2 → C(Time (τ i), ℝ)} {s ℓ₁ t₀ t₁ t₂ : I → ℝ} {η : ∀ i, Fin 2 → Jet (τ i)}
    (h : IncrementData P hτ W ϑ hℓ σ₁ s ℓ₁ t₀ t₁ t₂ η) (m k : ℕ) : ∃ C : ℕ, ∀ i, (P i : ℝ) ^ C ≤ (W i).N →
    Real.exp (-(s i * (t₁ i - t₀ i))) ≤ ((W i).N ^ m)⁻¹ →
    Real.exp (-(ℓ₁ i / (4 * ℓ i))) ≤ ((W i).N ^ m)⁻¹ →
    ∀ w : List (Fin 3), w.length ≤ k → ∀ j : Fin 2,
      ‖dirs w (vel (hτ i) (restJ (fun l => (W i).N * (W i).n l) (((W i).ξ' + η i) j)) -
          vel (hτ i) ((W i).ξ j))‖ ≤
        (P i : ℝ) ^ C * (((W i).N ^ 2)⁻¹ + (W i).N ^ (k + 1) * ((W i).N ^ m)⁻¹)
```
