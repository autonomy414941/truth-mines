# Ratio of the first two eigenvalues of the buckling problem and of the clamped plate (`BucklingPlateRatio`)

For a bounded open set of `ℝⁿ`, `n ≥ 2`, the experiment
[`experiments/buckling-plate-ratio-all-dimensions`](../../experiments/buckling-plate-ratio-all-dimensions/README.md)
proves

```text
Λ₂/Λ₁ ≤ 1 + 4(n + 4)² / ((n + 2)(√(n(n + 2)) + 2√2)²)      (buckling problem)
Γ₂/Γ₁ ≤ 1 + 64(n + 2) / (8n² + 12n − 1)                     (clamped plate)
```

and that both are below the bounds of Hile and Yeh (1984) for every `n ≥ 2`.

This directory checks the algebraic half of those proofs. It does not formalize Sobolev spaces or
eigenvalues. The theorems are about real numbers, and their hypotheses are the facts that the
README of the experiment proves for a first eigenfunction `u`:

- the integral of `(a u + b Δu + c x·∇u)²` and of `|a ∇u + b x u + c x Δu|²` is not negative,
  written as a quadratic form in `a, b, c` whose coefficients are integrals of `u`;
- `∫ (x·∇u)² ≤ ∫ |x|² |∇u|²`;
- the Rayleigh–Ritz inequality for the trial functions `xᵢ u`, summed over `i`.

## Module

`TruthMines/BucklingPlateRatio/AllDimensions.lean` (Lean `v4.35.0`, Mathlib, `autoImplicit false`,
no `sorry`, axioms `propext`, `Classical.choice`, `Quot.sound`):

| Theorem | Statement |
| :--- | :--- |
| `buckling_ratio_bound` | From the hypotheses above, `Λ₂ ≤ Λ (1 + bucklingExcess n)`. |
| `bucklingExcess_eq`, `bucklingExcess_two` | `bucklingExcess n` with one square root; it is `9/8` for `n = 2`, so the bound on the ratio is `17/8`. |
| `bucklingExcess_lt_hileYeh` | `bucklingExcess n < 4 (n + 4) / (n + 2)²` for `n > 0`. |
| `plate_ratio_bound_of_disc` | `Γ₂ ≤ Γ (1 + (2n + 4)/Y)` for every `Y` with `n²/4 < Y < n(n + 2)/4` and `PlateTest n Y`. |
| `plateTest_rational`, `plate_ratio_bound` | `Y = (8n² + 12n − 1)/32` passes for `n ≥ 2`, which gives the bound above. |
| `plateBound_lt_hileYeh` | The plate bound is below every `H > 1` with `(H − 1)³ = 512 H / (n² (n + 2))`. |
| `bucklingExcess_three_lt`, `plateBound_three` | `bucklingExcess 3 < 873/1000`, and `1 + 64·5/(8·3² + 12·3 − 1) = 427/107 < 3991/1000`. So in dimension three the bounds on the ratios are below `1.873` and `3.991`. |
| `cubic_pos`, `quadratic_form_nonneg`, `plate_scalar_gram`, `plate_vector_gram`, `plate_algebra` | The steps of the plate proof. |

Build: `lake build TruthMines.BucklingPlateRatio.AllDimensions`.

Prior work: see `literature-notes.md` and `prior-work.md` in the experiment directory. The bounds
are not peer reviewed.
