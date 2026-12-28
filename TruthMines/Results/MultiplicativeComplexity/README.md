# Multiplicative Complexity Separation on Six Inputs

Self-contained Lean 4.35 `module` formalization of Yuki Obuchi's counterexample
`Qmap : 𝔽₂⁶ → 𝔽₂⁵` separating unrestricted multiplicative complexity (`MC`) from quadratic
(AND-depth-one) multiplicative complexity (`qMC`):

- `MC(Qmap) = 6`
- `qMC(Qmap) = 7`

This answers the question of Mirwald–Schnorr (1992, §5) and Boyar–Find (2014/2018, §4) on whether
nonlinear intermediate Boolean computations can strictly reduce the AND-gate count for computing a
system of quadratic forms over `𝔽₂`. It also formalizes that every proper output projection of
`Qmap` (i.e., `Qmap` modulo any nonzero direction `n ∈ 𝔽₂⁵`) admits a six-gate quadratic circuit.

## Provenance & Licensing

The map `Qmap`, its 6-gate unrestricted circuit, its 7-gate quadratic circuit, and the exterior-algebra
and ANF lower-bound arguments are due to Yuki Obuchi (2026,
[`ObuchiYuki/quadratic-mc-gap`](https://github.com/ObuchiYuki/quadratic-mc-gap/tree/ec22ac162020a7700d32292a7115a87e0177fcd1),
pinned at `ec22ac162020a7700d32292a7115a87e0177fcd1`; mathematical proof note:
[`PROOF.md`](https://github.com/ObuchiYuki/quadratic-mc-gap/blob/ec22ac162020a7700d32292a7115a87e0177fcd1/PROOF.md),
CC BY 4.0).

This package provides an original, self-contained Lean 4.35 `module` proof depending only on
Mathlib, replacing the repository's earlier dependency on the external non-`module` `six-vs-seven`
Lake package. The circuit definitions and `Qmap` in [`Statement.lean`](Statement.lean) are adapted
from upstream
[`lean/SixVsSeven/Defs.lean`](https://github.com/ObuchiYuki/quadratic-mc-gap/blob/ec22ac162020a7700d32292a7115a87e0177fcd1/lean/SixVsSeven/Defs.lean).
Upstream's README License section lists `verify.py` and the CI configuration under the MIT License
([`LICENSE`](https://github.com/ObuchiYuki/quadratic-mc-gap/blob/ec22ac162020a7700d32292a7115a87e0177fcd1/LICENSE))
and `README.md`, `PROOF.md`, and `paper/` under CC BY 4.0
([`LICENSE-docs`](https://github.com/ObuchiYuki/quadratic-mc-gap/blob/ec22ac162020a7700d32292a7115a87e0177fcd1/LICENSE-docs)),
without explicitly listing `lean/`. For the adapted definitions, the upstream MIT notice is included
below:

> MIT License
>
> Copyright (c) 2026 Yuki Obuchi
>
> Permission is hereby granted, free of charge, to any person obtaining a copy of this software and
> associated documentation files (the "Software"), to deal in the Software without restriction,
> including without limitation the rights to use, copy, modify, merge, publish, distribute,
> sublicense, and/or sell copies of the Software, and to permit persons to whom the Software is
> furnished to do so, subject to the following conditions:
>
> The above copyright notice and this permission notice shall be included in all copies or
> substantial portions of the Software.
>
> THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR IMPLIED, INCLUDING BUT
> NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY, FITNESS FOR A PARTICULAR PURPOSE AND
> NONINFRINGEMENT. IN NO EVENT SHALL THE AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM,
> DAMAGES OR OTHER LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
> OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE SOFTWARE.

## Claims

All three closed `Claim.*` propositions are declared in [`Statement.lean`](Statement.lean) and
proved in [`Solution.lean`](Solution.lean):

- `Claim.six_vs_seven`: `MC(Qmap) = 6` and `qMC(Qmap) = 7`.
- `Claim.separates_Qmap`: `Separates Qmap`.
- `Claim.qmcLe_six_modulo_direction`: for every nonzero `n : Fin 5 → F`, there exists
  `e : (Fin 6 → F) → F` such that `QMCLe (fun x a => Qmap x a + n a * e x) 6`.

## Module Structure

- [`Statement.lean`](Statement.lean): circuit model (`F`, `Affine`, `Circuit`, `Affine.evalBelow`,
  `Circuit.gateVal`, `Circuit.outVal`, `Circuit.IsQuadratic`), `Qmap`, `Computes`, `MCLe`, `QMCLe`,
  `Separates`, and `Claim.*`.
- [`CircuitEval.lean`](CircuitEval.lean): basic `𝔽₂` identities and non-recursive unfolding lemmas.
- [`UpperBounds.lean`](UpperBounds.lean): explicit 6-gate unrestricted circuit and 7-gate quadratic
  circuit computing `Qmap`.
- [`ANF.lean`](ANF.lean): Möbius linear/quadratic ANF coefficients and the exact product formula
  `quadCoef_mul` (valid for arbitrary Boolean degree).
- [`LowerBounds.lean`](LowerBounds.lean): proofs of `MC(Qmap) ≥ 6` and `qMC(Qmap) ≥ 7`.
- [`OutputProjections.lean`](OutputProjections.lean): 31 explicit 6-gate quadratic circuits proving
  `qmcLe_six_modulo_direction` via 21-coefficient quadratic ANF verification.
- [`FewGateSeparations.lean`](FewGateSeparations.lean): six unproved open-question `Prop`
  definitions about minimal separations.
- [`Solution.lean`](Solution.lean): public theorems discharging every `Claim.*`.
