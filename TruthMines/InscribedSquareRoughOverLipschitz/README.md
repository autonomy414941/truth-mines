# Semigraphical (Rough-Over-Lipschitz) Inscribed Square and Rectangular Peg Theorems

Pure-kernel Lean 4 formalization establishing new partial solutions to **Toeplitz's Inscribed Square Problem** and the **Rectangular Peg Problem** for two-graph Jordan curves with asymmetric regularity: a Lipschitz lower branch (`L < √(1 + κ²) - κ`, i.e., `L < √2 - 1` for squares) and an **arbitrary `C⁰` continuous** upper branch, with zero Lipschitz, rectifiability, bounded-variation, or Liouville-regularity assumptions on the upper branch.

## Modules

- `RectangleHomeomorphismAndEpigraph.lean`: Constructs the globally bi-Lipschitz corner-transport homeomorphism `cornerTransportHomeomorph` on `ℝ × ℝ` via contraction-mapping inversion of `sourceCornerMap` and `targetCornerMap`, proves openness and connectedness of the bounded subgraph region `Ω°`, and establishes interiority of inscribed `κ`-rectangles from transport matches.
- `SymplecticMeasurePreservationAndMainTheorem.lean`: Proves exact 2D Lebesgue measure preservation `volume (𝒯 '' E) = volume E` via Rademacher's theorem and Mathlib's Jacobian change-of-variables formula, derives the ambient connectedness + finite-volume dichotomy on `Ω°`, and proves:
  - `rough_over_lipschitz_inscribes_aspect_rectangle` (arbitrary aspect ratio `κ > 0`, `L < √(1 + κ²) - κ`)
  - `rough_over_lipschitz_inscribes_square` (`κ = 1`, `L < √2 - 1`)
  - `chord_closed_continuous_curve_inscribes_all_rectangles` & `arbitrary_chord_closed_curve_inscribes_all_rectangles` (`f = 0` over any chord `[A, B]`, inscribing all `κ > 0` simultaneously)
- `SharpThresholdsAndNonLipschitzWitness.lean`: Proves that `cuspUpperBranch f x = f x + √x (1 - x)` is never `M`-Lipschitz on `[0, 1]` yet always inscribes a square when `f ≥ 0` is `L`-Lipschitz (`L < √2 - 1`), and proves exact breakdown of global injectivity of `sourceCornerMap` at `L = √(1 + κ²) - κ` via `criticalTwoPeakTent` alongside a three-vertex square witness on `y = (1 + √2)|x|`.
- `Questions.lean`: Registers the five flagship theorems with `@[open_question, search_keys ...]`.

## Literature Separation

Prior inscribed-square and rectangular-peg results for graph-bounded or rough curves require either symmetric Lipschitz bounds on both branches (Tao 2017, *Forum Math. Sigma* 5, e30; Greene–Lobb 2026, *Comment. Math. Helv.*, `arXiv:2407.07798v1`), rectifiable / Liouville-regular curves (Asano–Ike `arXiv:2412.21057`, `arXiv:2609.11598v3`), or certify only a positive-measure set of aspect angles without pinning `κ = 1` (Greene–Lobb `arXiv:2604.17116v1`). Here, full `C⁰` roughness is permitted on the upper branch while preserving exact `κ`-rectangle and square inscription.
