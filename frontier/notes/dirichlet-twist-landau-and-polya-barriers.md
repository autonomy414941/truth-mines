---
status: active
related: [riemann-hypothesis-grh]
summary: Pure-kernel Lean 4 formalization of primitive Gauss-sum norm sqrt(N), unit root numbers, sharp constant-1 Polya-Vinogradov inequality, 5-way Dirichlet GRH equivalences, Bochner/Pringsheim-Landau quadratic-twist zero-exclusion engine, and critical-line x^(-1/2) central-zero and Artin pole-constant barriers.
---

# Dirichlet Character Sums, Quadratic-Twist Landau Criteria, and Critical-Line Barriers

Checked on 2026-12-10 against Mathlib `v4.35.0`, Levent Alpöge's 7 December 2026
41-statement Lean release (`ExtendedRiemannHypothesis.lean`,
`ArtinHolomorphy.lean`), William D. Banks's 5 December 2026 exposition
(*The Alpöge–Claude Proof of the Riemann Hypothesis*, `arXiv:2612.09198v1`,
§§3, 8, 9.2, 10.1), and the Waterloo Detective Note
(`forty-one-statements-detective.pdf` §12 eq. (25) & §15 Q8). Prior-art checks
via `tools/check_prior_art.py` confirmed zero competing Lean formalizations of
the sharp Schur–Pólya–Vinogradov inequality, the five-way GRH equivalence bridge
to `AlpogeExtendedRiemannHypothesisForm`, or the critical-line barriers.

## Settled unconditional reductions and theorems (`TruthMines/DirichletTwistLandauAndPolyaBarriers/`)

- **Primitive Gauss-sum modulus `√N`, unit root numbers, and sharp constant-`1`
  Schur–Pólya–Vinogradov inequality (`PolyaVinogradovAndGaussSumNorm.lean`).**
  Discrete Fourier inversion on `ZMod N` yields
  `τ(χ) τ(χ⁻¹) = χ(-1) N`, `‖gaussSum χ stdAddChar‖ = √N`, and
  `‖rootNumber χ‖ = 1` (`rootNumber χ ≠ 0`) for every primitive
  `χ : DirichletCharacter ℂ N`. Bounding `∑_{a=1}^{N-1} 1 / sin(π a / N) ≤ N log N`
  via `Real.sin_ge_sub_cube` on `[0, π / 3]` and monotonicity on `[π / 3, π / 2]`
  gives `‖∑_{k < L} χ(M + k)‖ ≤ √N log N` for every `N ≥ 2` and primitive `χ`,
  together with the general non-principal extension
  `2 ^ #(extraPrimes χ) * √(χ.conductor) * log(χ.conductor)`.
- **Five-way non-weakening equivalence of Dirichlet GRH and coprime twist
  entireness (`DirichletGrhEquivalencesAndTwistNonprincipality.lean`).**
  Proves critical-strip zero symmetry `LFunction χ s = 0 ↔ LFunction χ⁻¹ (1 - s) = 0`
  for primitive `χ`, complete classification `riemannZeta s = 0 ↔ ∃ n, s = -2(n + 1)`
  on `Re s ≤ 0`, global identity-principle uniqueness of entire continuations,
  mutual equivalence for any fixed base modulus `M₀ ≥ 1` of
  `DirichletGRHMultipleHalfPlane M₀` (`M₀ ∣ q`, covering `18480` and `1680`),
  `DirichletGRHHalfPlane`, `DirichletGRHPrimitiveStrip`, `DirichletGRHAllStrip`,
  and `AlpogeExtendedRiemannHypothesisForm` (each implying Mathlib's
  `RiemannHypothesis`), and non-principality plus global entireness of every
  coprime twist `ψ.mul χ_d` (`Nat.Coprime q₀ d`, `χ_d ≠ 1`).
- **One-sided Bochner/Pringsheim–Landau zero-exclusion engine
  (`OneSidedLandauTwistAndCriticalLineBarriers.lean`).**
  Proves Bochner-integral half-plane strip domination for one-sided remainder
  tails `R(v) ≤ A e^{(β - 1)v}` (`v ≥ v₀ ≥ 0`, `σ ≤ s.re`), Pringsheim–Landau
  abscissa extension for nonnegative discrete Laplace series via
  `ENNReal.tsum_comm`, two-stage elimination of real poles (`n(σ₀) ≤ ñ(σ₀)` on
  `(β, 1)` without Siegel's theorem) and off-axis complex poles (`n(ρ) = ñ(ρ)`),
  arithmetic admissibility of `d₀ = q₀ / 2 - 1` whenever `16 ∣ q₀`
  (`φ(18480) = 3840`, `φ(1680) = 384`), and end-to-end deduction of all five GRH
  forms and `RiemannHypothesis` from admissible quadratic-twist witnesses.

## Verified methodological obstructions

- **Imprimitive character-sum amplification and `Re s = 0` zero-lattice barriers
  (`imprimitive_character_sum_unbounded_growth_barrier`,
  `imprimitive_LFunction_imaginary_axis_zeros_barrier`).**
  Conductor-only Pólya–Vinogradov bounds fail across imprimitive lifts (lifts of
  `chiModThree` of fixed conductor `3` attain interval sum `r + 1` for arbitrary
  `r ∈ ℕ`), and extra prime factors `p ∣ N` with `χ(p) = 1` generate an infinite
  vertical zero progression `s_k = (2 π k / log p) i` along `Re s = 0`, blocking
  extension of arbitrary-level critical-strip GRH from `0 < Re s < 1` to
  `0 ≤ Re s ≤ 1`.
- **Banks §9.2 `x^(-1/2)` central-zero conspiracy barrier
  (`landau_critical_line_constant_lower_bound`,
  `critical_line_sqrt_central_zero_barrier`).**
  On `Re s = 1 / 2`, Landau's `β = 1 / 2` inequality forces
  `r_{1/2} + |r_{1/2 + iγ}| ≤ A` (`γ ≠ 0`). Consequently, two-sided `o(x^(-1/2))`
  remainder bounds are unconditionally impossible whenever `n(ρ) ≠ ñ(ρ)`, and
  any one-sided `o(x^(-1/2))` upper bound forces a central twist zero excess
  `ñ(1/2) > n(1/2)` (`ñ(1/2) ≥ 1`, so some twist `L(1/2, ψ χ_d) = 0`) satisfying
  `|n(ρ) - ñ(ρ)| ≤ 4 (1/4 + γ^2) (ñ(1/2) - n(1/2))`.
- **Detective Note §12 critical-line Artin pole-constant threshold barrier
  (`artin_critical_line_pole_constant_barrier`).**
  Excluding integer poles `m ≤ -1` from `-(m : ℝ) / (1/4 + t₀^2) ≤ A` holds iff
  `A < 1 / (1/4 + t₀^2)` at fixed height `t₀` (`A < 4` at `t₀ = 0`) and iff
  `A ≤ 0` uniformly across `t₀ ∈ ℝ` (any `A > 0` fails at `t₀ = 1 / √A`), whereas
  Alpöge's 3-step `√x` lift constant `φ(q₀) L^6 / 2` is at least `2 ^ 42` for
  `φ(q₀) ≥ 2, L ≥ 128` (`15 * 2 ^ 49` at `q₀ = 18480, L = 128`), remaining
  compatible with simple poles `m = -1` at every height `t₀ ∈ ℝ`. Excluding
  critical-line poles in `ArtinHolomorphy.lean` therefore requires genuine
  `o(x^(-1/2))` or positive-density `log log x` divergence rather than
  constant-insensitive half-plane Landau extrapolation.
