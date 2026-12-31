module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Topology.MetricSpace.HausdorffDimension
public import TruthMines.Core.Geometry.Lorentzian.CoordinateCalculus

/-!
# Perturbative Global Smooth Collar-to-Exterior Rigidity of Doubly-Spinning Black Rings

This file specifies perturbative global smooth (`C^∞`, non-analytic) horizon-collar-to-exterior
pure-vacuum (`Ric(g) = 0`) rigidity across the certified doubly-spinning Pomeransky–Sen'kov
`S¹ × S²` black-ring parameter strip `1/10 ≤ s ≤ 9/10` (`ν = s² ∈ [1/100, 81/100]`),
`2 s < l ≤ 2 s + (1 - s)² / 2`:

`Claim.hausdorffZeroGlobalCollarRigidity` establishes:
1. **Model fidelity & global Cartesian exterior (`PomeranskySenkovExteriorWellPosed`)**: On
   `exterior s l = {x ∈ ℝ⁵ | 1 < rho s l x}`, the pole-free global Cartesian metric
   `pomeranskySenkov s l` coincides on the dense open toroidal belt `toroidalBelt s l`
   (`0 < u₁ ∧ 0 < u₂`) with the canonical Pomeransky–Sen'kov / Durkee ring C-metric
   `pomeranskySenkovBeltMetric s l` (`https://arxiv.org/abs/hep-th/0612005`, eq. (2);
   `https://arxiv.org/abs/0812.0235`, eq. (1)), extends smoothly across all polar (`u₁ = 0`) and
   ring (`u₂ = 0`) rotation axes, the double-axis spatial center `x_sp = 0`, and all ergosurfaces,
   and is exact pure-vacuum (`Ric = 0`), `𝕋²`-isometric, and `O(|x_sp|⁻²)`-asymptotic to Minkowski
   space.
2. **Interval disconnected interior timelike island (`HasDisconnectedTimelikeIsland`)**: Across the
   entire parameter sub-interval `s = 1/2`, `l ∈ (1, 9/8]` (`lambdaMax (1/2) = 9/8`),
   `pomeranskySenkov (1/2) l` exhibits a bounded interior timelike region containing `0 : E`
   (`g₀₀(0) < 0`) separated throughout `exterior (1/2) l` from both the asymptotically flat
   timelike end (`1 < spatialNormSq x_inf`, `g₀₀(x_inf) < 0`) and a strictly spacelike horizon
   collar by the exterior unit-sphere ergoregion barrier `{x ∈ exterior (1/2) l | spatialNormSq x = 1}`
   (`0 < g₀₀(x)`).
3. **Hausdorff-dimension-zero global `C^∞` collar-to-exterior rigidity**: For each `s ∈ [1/10, 9/10]`,
   outside an exceptional resonant set `E_exc ⊆ (2 s, lambdaMax s]` of Hausdorff dimension zero
   (`dimH E_exc = 0`, so in particular `(1, 9/8] \ E_exc` at `s = 1/2` is uncountable and exhibits
   simultaneous disconnected timelike islands and global rigidity), every smooth stationary
   pure-vacuum metric `g` on `exterior s l` agreeing with `pomeranskySenkov s l` on an arbitrarily
   thin one-sided horizon collar `horizonCollar s l ρ₁` (with no outer pocket-rim symmetry or
   real-analyticity assumed) and `WeightedCloseMetric`-close in `C^{M₀}_{-2}` is globally
   isometric to `pomeranskySenkov s l` via a smooth `T`-commuting diffeomorphism `Φ` fixing an
   inner horizon collar (`Φ* g = pomeranskySenkov s l`).
-/

@[expose] public section
noncomputable section

open Set Matrix TruthMines.Core.Geometry.Lorentzian
open scoped ContDiff

namespace TruthMines.Results.DoublySpinningBlackRingRigidity

abbrev I := Fin 5
abbrev E := I → ℝ
abbrev MetricField := E → Matrix I I ℝ

/-- Standard basis vector `e_i` on `ℝ⁵` (`i = 0` is stationary time `t`; `1..4` are `ℝ⁴` space). -/
def e (i : I) : E := Pi.single i 1

/-- Stationary time translation `(t, x_sp) ↦ (t + τ, x_sp)`. -/
def shift (τ : ℝ) (x : E) : E := x + τ • e 0

/-- Partial derivative along the `i`-th Cartesian coordinate. -/
def D (i : I) (f : E → ℝ) (x : E) : ℝ := Coordinate.partialAlong e i f x

/-- Iterated Cartesian partial derivative along a list of coordinate indices. -/
def iterPartial : List I → (E → ℝ) → E → ℝ
  | [], f => f
  | k :: ks, f => D k (iterPartial ks f)

/-- Bilinear quadratic form evaluation `uᵀ m v` on `ℝ⁵`. -/
def form (m : Matrix I I ℝ) (u v : E) : ℝ := ∑ i, ∑ j, m i j * u i * v j

/-- Squared Euclidean radius `x₁² + x₂²` in the `(x₁, x₂)` rotation plane (`ψ`-plane). -/
def u1 (x : E) : ℝ := x 1 ^ 2 + x 2 ^ 2

/-- Squared Euclidean radius `x₃² + x₄²` in the `(x₃, x₄)` rotation plane (`φ`-plane). -/
def u2 (x : E) : ℝ := x 3 ^ 2 + x 4 ^ 2

/-- Squared spatial Euclidean norm `|x_sp|² = x₁² + x₂² + x₃² + x₄²`. -/
def spatialNormSq (x : E) : ℝ := u1 x + u2 x

/-- Ring-coordinate radical `√((u₁ + u₂ - 1)² + 4 u₁)`, strictly positive throughout `exterior s l`. -/
def sigma0 (x : E) : ℝ := Real.sqrt ((u1 x + u2 x - 1) ^ 2 + 4 * u1 x)

/-- Standard `2π`-periodic orthogonal `𝕋²` action on `ℝ_t × ℝ²_{x₁,x₂} × ℝ²_{x₃,x₄}`. -/
def torusFlow (θ₁ θ₂ : ℝ) (x : E) : E := fun k =>
  if k = 0 then x 0
  else if k = 1 then Real.cos θ₁ * x 1 - Real.sin θ₁ * x 2
  else if k = 2 then Real.sin θ₁ * x 1 + Real.cos θ₁ * x 2
  else if k = 3 then Real.cos θ₂ * x 3 - Real.sin θ₂ * x 4
  else Real.sin θ₂ * x 3 + Real.cos θ₂ * x 4

/-- Five-dimensional Minkowski metric `diag(-1, 1, 1, 1, 1)`. -/
def minkowski : Matrix I I ℝ :=
  Matrix.diagonal fun i => if i = 0 then (-1 : ℝ) else 1

/-- Upper certified parameter bound `λ_max(s) = 2 s + (1 - s)² / 2 < 1 + s²` (`ν = s²`). -/
def lambdaMax (s : ℝ) : ℝ := 2 * s + (1 - s) ^ 2 / 2

/-- Outer Killing-horizon C-metric coordinate `η_+(s, l) = (-l + √(l² - 4 s²)) / (2 s²) < -1`. -/
def etaHorizon (s l : ℝ) : ℝ := (-l + Real.sqrt (l ^ 2 - 4 * s ^ 2)) / (2 * s ^ 2)

/-- Everywhere-continuous horizon-normalized level function `(-η_+(s, l)) · σ₀(x) / (u₁ + u₂ + 1)`,
smooth (`C^∞`) on `{x ∈ ℝ⁵ | sigma0 x ≠ 0}` (in particular throughout `exterior s l`).
Its denominator `u₁ + u₂ + 1 ≥ 1` never vanishes on `ℝ⁵`, `rho s l x = 0 < 1` on the inner ring
focus `σ₀(x) = 0`, `rho s l x = 1` at the outer `S¹ × S²` event horizon, and `1 < rho s l x`
throughout the domain of outer communications (approaching `-η_+(s, l) > 1` at spatial infinity). -/
def rho (s l : ℝ) (x : E) : ℝ := (-etaHorizon s l) * sigma0 x / (u1 x + u2 x + 1)

/-- Global domain of outer communications `{x ∈ ℝ⁵ | 1 < rho s l x}` of the doubly-spinning ring. -/
def exterior (s l : ℝ) : Set E := {x : E | 1 < rho s l x}

/-- Open one-sided horizon collar `{x ∈ ℝ⁵ | 1 < rho s l x < ρ₁}` (`1 < ρ₁ < -etaHorizon s l`). -/
def horizonCollar (s l ρ₁ : ℝ) : Set E := {x : E | 1 < rho s l x ∧ rho s l x < ρ₁}

/-- Pomeransky–Sen'kov denominator polynomial `H(u, v)` (`ν = s²`). -/
def psHPoly (s l u v : ℝ) : ℝ :=
  let n_q : ℝ := s ^ 2
  1 + l ^ 2 - n_q ^ 2 + 2 * l * n_q * (1 - u ^ 2) * v +
    2 * u * l * (1 - v ^ 2 * n_q ^ 2) + u ^ 2 * v ^ 2 * n_q * (1 - l ^ 2 - n_q ^ 2)

/-- Pole-cancelled numerator polynomial for the `(x₁, x₂)` plane warp factor `bx`. -/
def psPolyBx (s l ξ η : ℝ) : ℝ :=
  let a4 : ℝ := (s ^ 4 * (s - 1) * (s + 1) * (l ^ 2 + s ^ 4 - 1)) * ξ ^ 2 +
    (l * s ^ 4 * (l ^ 2 + 3 * s ^ 4 - 2 * s ^ 2 - 1)) * ξ + (2 * l ^ 2 * s ^ 6)
  let a3 : ℝ := (l * s ^ 2 * (-l + s ^ 2 - 1) * (l + s ^ 2 - 1)) * ξ ^ 2 +
    (-l * s ^ 2 * (-l + s ^ 2 - 1) * (l + s ^ 2 - 1))
  let a2 : ℝ := (s ^ 2 * (l ^ 2 * s ^ 2 - 3 * l ^ 2 + s ^ 6 - s ^ 4 - s ^ 2 + 1)) * ξ ^ 2 +
    (2 * l * s ^ 2 * (-l + s ^ 2 - 1) * (l + s ^ 2 - 1)) * ξ +
    (s ^ 2 * (-3 * l ^ 2 * s ^ 2 + l ^ 2 + s ^ 6 - s ^ 4 - s ^ 2 + 1))
  let a1 : ℝ := (-l * s ^ 2 * (-l + s ^ 2 - 1) * (l + s ^ 2 - 1)) * ξ ^ 2 +
    (l * s ^ 2 * (-l + s ^ 2 - 1) * (l + s ^ 2 - 1))
  let a0 : ℝ := (2 * l ^ 2) * ξ ^ 2 + (-l * (-l ^ 2 + s ^ 4 + 2 * s ^ 2 - 3)) * ξ +
    ((s - 1) * (s + 1) * (-l ^ 2 + s ^ 4 - 1))
  a4 * η ^ 4 + a3 * η ^ 3 + a2 * η ^ 2 + a1 * η + a0

/-- Cubic-in-`η` coefficient of `psPolyBy`. -/
def psPolyBy3 (s l ξ : ℝ) : ℝ :=
  (-s ^ 4 * (s - 1) * (s + 1) * (-l + s ^ 2 + 1) * (l ^ 2 + s ^ 4 - 1)) * ξ ^ 4 +
  (-l * s ^ 2 * (-l + s ^ 2 + 1) * (-l ^ 2 + 4 * s ^ 6 - 7 * s ^ 4 + 2 * s ^ 2 + 1)) * ξ ^ 3 +
  (-s ^ 2 * (2 * l ^ 3 * s ^ 4 - l ^ 3 * s ^ 2 + l ^ 3 + 6 * l ^ 2 * s ^ 6 -
    17 * l ^ 2 * s ^ 4 + 8 * l ^ 2 * s ^ 2 - l ^ 2 - l * s ^ 6 + l * s ^ 4 +
    l * s ^ 2 - l + s ^ 8 - 2 * s ^ 4 + 1)) * ξ ^ 2 +
  (-l * s ^ 2 * (-l ^ 3 + l ^ 2 * s ^ 2 + l ^ 2 + 5 * l * s ^ 4 - 10 * l * s ^ 2 +
    5 * l + 3 * s ^ 6 - 3 * s ^ 4 - 3 * s ^ 2 + 3)) * ξ +
  (-2 * l ^ 2 * s ^ 4 * (-l + s ^ 2 + 1))

/-- Quadratic-in-`η` coefficient of `psPolyBy`. -/
def psPolyBy2 (s l ξ : ℝ) : ℝ :=
  (s ^ 4 * (-l + s ^ 2 + 1) * (-l ^ 3 + l ^ 2 * s ^ 2 - l ^ 2 + l * s ^ 4 -
    6 * l * s ^ 2 + 5 * l + s ^ 6 - s ^ 4 - s ^ 2 + 1)) * ξ ^ 4 +
  (l * s ^ 2 * (l ^ 3 + 8 * l ^ 2 * s ^ 4 - 9 * l ^ 2 * s ^ 2 - l ^ 2 + 4 * l * s ^ 6 -
    25 * l * s ^ 4 + 22 * l * s ^ 2 - l + 4 * s ^ 8 - 3 * s ^ 6 - 5 * s ^ 4 + 3 * s ^ 2 + 1)) * ξ ^ 3 +
  (s ^ 2 * (-2 * l ^ 4 - 2 * l ^ 3 * s ^ 4 + 9 * l ^ 3 * s ^ 2 - l ^ 3 +
    2 * l ^ 2 * s ^ 6 + 5 * l ^ 2 * s ^ 4 - 24 * l ^ 2 * s ^ 2 + 13 * l ^ 2 +
    5 * l * s ^ 6 - 5 * l * s ^ 4 - 5 * l * s ^ 2 + 5 * l + s ^ 8 - 2 * s ^ 4 + 1)) * ξ ^ 2 +
  (l * s ^ 2 * (-l ^ 3 - 7 * l ^ 2 * s ^ 2 + 9 * l ^ 2 + 13 * l * s ^ 4 -
    10 * l * s ^ 2 - 3 * l + 3 * s ^ 6 - 3 * s ^ 4 - 3 * s ^ 2 + 3)) * ξ +
  (-l * (-l ^ 3 - 2 * l ^ 2 * s ^ 4 + 9 * l ^ 2 * s ^ 2 - 3 * l ^ 2 + 2 * l * s ^ 6 -
    9 * l * s ^ 4 + 6 * l * s ^ 2 - 3 * l - 5 * s ^ 6 + s ^ 4 + 5 * s ^ 2 - 1))

/-- Linear-in-`η` coefficient of `psPolyBy`. -/
def psPolyBy1 (s l ξ : ℝ) : ℝ :=
  (-l * s ^ 2 * (l ^ 3 * s ^ 2 + 3 * l ^ 2 * s ^ 4 - 9 * l ^ 2 * s ^ 2 + 2 * l ^ 2 +
    3 * l * s ^ 6 - 6 * l * s ^ 4 + 9 * l * s ^ 2 - 2 * l + s ^ 8 - 5 * s ^ 6 - s ^ 4 + 5 * s ^ 2)) * ξ ^ 4 +
  (-l * s ^ 2 * (-l ^ 3 + 9 * l ^ 2 * s ^ 2 - 7 * l ^ 2 - 3 * l * s ^ 4 -
    10 * l * s ^ 2 + 13 * l + 3 * s ^ 6 - 3 * s ^ 4 - 3 * s ^ 2 + 3)) * ξ ^ 3 +
  (2 * l ^ 4 * s ^ 2 + l ^ 3 * s ^ 4 - 9 * l ^ 3 * s ^ 2 + 2 * l ^ 3 -
    13 * l ^ 2 * s ^ 6 + 24 * l ^ 2 * s ^ 4 - 5 * l ^ 2 * s ^ 2 - 2 * l ^ 2 -
    5 * l * s ^ 8 + 5 * l * s ^ 6 + 5 * l * s ^ 4 - 5 * l * s ^ 2 - s ^ 10 + 2 * s ^ 6 - s ^ 2) * ξ ^ 2 +
  (-l * (l ^ 3 * s ^ 2 - l ^ 2 * s ^ 4 - 9 * l ^ 2 * s ^ 2 + 8 * l ^ 2 - l * s ^ 6 +
    22 * l * s ^ 4 - 25 * l * s ^ 2 + 4 * l + s ^ 8 + 3 * s ^ 6 - 5 * s ^ 4 - 3 * s ^ 2 + 4)) * ξ +
  (-(-l + s ^ 2 + 1) * (-l ^ 3 - l ^ 2 * s ^ 2 + l ^ 2 + 5 * l * s ^ 4 -
    6 * l * s ^ 2 + l + s ^ 6 - s ^ 4 - s ^ 2 + 1))

/-- Constant-in-`η` coefficient of `psPolyBy`. -/
def psPolyBy0 (s l ξ : ℝ) : ℝ :=
  (2 * l ^ 2 * s ^ 2 * (-l + s ^ 2 + 1)) * ξ ^ 4 +
  (l * s ^ 2 * (-l ^ 3 + l ^ 2 * s ^ 2 + l ^ 2 + 5 * l * s ^ 4 - 10 * l * s ^ 2 +
    5 * l + 3 * s ^ 6 - 3 * s ^ 4 - 3 * s ^ 2 + 3)) * ξ ^ 3 +
  (l ^ 3 * s ^ 4 - l ^ 3 * s ^ 2 + 2 * l ^ 3 - l ^ 2 * s ^ 6 + 8 * l ^ 2 * s ^ 4 -
    17 * l ^ 2 * s ^ 2 + 6 * l ^ 2 - l * s ^ 8 + l * s ^ 6 + l * s ^ 4 - l * s ^ 2 +
    s ^ 10 - 2 * s ^ 6 + s ^ 2) * ξ ^ 2 +
  (l * (-l + s ^ 2 + 1) * (-l ^ 2 * s ^ 2 + s ^ 6 + 2 * s ^ 4 - 7 * s ^ 2 + 4)) * ξ +
  ((s - 1) * (s + 1) * (-l + s ^ 2 + 1) * (-l ^ 2 + s ^ 4 - 1))

/-- Pole-cancelled numerator polynomial for the `(x₃, x₄)` plane warp factor `by_`. -/
def psPolyBy (s l ξ η : ℝ) : ℝ :=
  psPolyBy3 s l ξ * η ^ 3 + psPolyBy2 s l ξ * η ^ 2 + psPolyBy1 s l ξ * η + psPolyBy0 s l ξ

/-- Pole-cancelled numerator polynomial for the `dξ²` coefficient `qx`. -/
def psPolyQx (s l ξ η : ℝ) : ℝ :=
  let c4 : ℝ := (-s ^ 4 * (l ^ 2 + s ^ 2 - 1) * (l ^ 2 + s ^ 4 - 1)) * ξ ^ 2 +
    (-l * s ^ 4 * (2 * l ^ 2 * s ^ 2 + l ^ 2 + 3 * s ^ 4 - 2 * s ^ 2 - 1)) * ξ +
    (-2 * l ^ 2 * s ^ 6)
  let c3 : ℝ := (-l * s ^ 4 * (5 * l ^ 2 + 3 * s ^ 4 + 2 * s ^ 2 - 5)) * ξ ^ 2 +
    (-l ^ 2 * s ^ 2 * (l ^ 2 + 7 * s ^ 4 + 2 * s ^ 2 - 1)) * ξ +
    (l * s ^ 2 * (-l + s ^ 2 - 1) * (l + s ^ 2 - 1))
  let c2 : ℝ := (s ^ 4 * (l ^ 2 * s ^ 2 - 7 * l ^ 2 + s ^ 6 - s ^ 4 - s ^ 2 + 1)) * ξ ^ 2 +
    (l * s ^ 2 * (s - 1) * (s + 1) * (-l ^ 2 + 3 * s ^ 4 + 2 * s ^ 2 + 3)) * ξ +
    (-s ^ 2 * (-7 * l ^ 2 * s ^ 2 + l ^ 2 + s ^ 6 - s ^ 4 - s ^ 2 + 1))
  let c1 : ℝ := (-l * s ^ 4 * (-l + s ^ 2 - 1) * (l + s ^ 2 - 1)) * ξ ^ 2 +
    (-l ^ 2 * s ^ 2 * (-l ^ 2 + s ^ 4 - 2 * s ^ 2 - 7)) * ξ +
    (-l * s ^ 2 * (-5 * l ^ 2 + 5 * s ^ 4 - 2 * s ^ 2 - 3))
  let c0 : ℝ := (2 * l ^ 2 * s ^ 2) * ξ ^ 2 +
    (-l * (-l ^ 2 * s ^ 2 - 2 * l ^ 2 + s ^ 6 + 2 * s ^ 4 - 3 * s ^ 2)) * ξ +
    ((-l ^ 2 + s ^ 4 - 1) * (-l ^ 2 + s ^ 4 - s ^ 2))
  c4 * η ^ 4 + c3 * η ^ 3 + c2 * η ^ 2 + c1 * η + c0

/-- Quartic-in-`η` coefficient of `psPolyQy`. -/
def psPolyQy4 (s l ξ : ℝ) : ℝ :=
  (s ^ 4 * (-l + s ^ 2 + 1) * (l ^ 2 + s ^ 2 - 1) * (l ^ 2 + s ^ 4 - 1)) * ξ ^ 4 +
  (l * s ^ 4 * (-l + s ^ 2 + 1) * (4 * l ^ 2 * s ^ 2 + l ^ 2 + 7 * s ^ 4 - 6 * s ^ 2 - 1)) * ξ ^ 3 +
  (-s ^ 4 * (6 * l ^ 3 * s ^ 4 - l ^ 3 * s ^ 2 + l ^ 3 + 2 * l ^ 2 * s ^ 6 -
    21 * l ^ 2 * s ^ 4 + 8 * l ^ 2 * s ^ 2 - l ^ 2 - l * s ^ 6 + l * s ^ 4 +
    l * s ^ 2 - l + s ^ 8 - 2 * s ^ 4 + 1)) * ξ ^ 2 +
  (-l * s ^ 4 * (-l ^ 3 + l ^ 2 * s ^ 2 + l ^ 2 + 5 * l * s ^ 4 - 10 * l * s ^ 2 +
    5 * l + 3 * s ^ 6 - 3 * s ^ 4 - 3 * s ^ 2 + 3)) * ξ +
  (-2 * l ^ 2 * s ^ 6 * (-l + s ^ 2 + 1))

/-- Cubic-in-`η` coefficient of `psPolyQy`. -/
def psPolyQy3 (s l ξ : ℝ) : ℝ :=
  (-s ^ 4 * (-l + s ^ 2 + 1) * (2 * l ^ 4 + 2 * l ^ 3 * s ^ 2 - 5 * l ^ 3 +
    2 * l ^ 2 * s ^ 4 + 2 * l ^ 2 * s ^ 2 - 4 * l ^ 2 + l * s ^ 4 - 6 * l * s ^ 2 +
    5 * l + 2 * s ^ 6 - 2 * s ^ 4 - 2 * s ^ 2 + 2)) * ξ ^ 4 +
  (l * s ^ 2 * (-l ^ 4 + 8 * l ^ 3 * s ^ 4 + 3 * l ^ 3 * s ^ 2 + l ^ 3 +
    4 * l ^ 2 * s ^ 6 - 33 * l ^ 2 * s ^ 4 + l ^ 2 + 4 * l * s ^ 8 - 7 * l * s ^ 6 +
    25 * l * s ^ 4 - 5 * l * s ^ 2 - l - 14 * s ^ 8 - 2 * s ^ 6 + 14 * s ^ 4 + 2 * s ^ 2)) * ξ ^ 3 +
  (s ^ 2 * (-2 * l ^ 4 * s ^ 4 + 3 * l ^ 4 * s ^ 2 - l ^ 4 + 2 * l ^ 3 * s ^ 6 +
    21 * l ^ 3 * s ^ 4 - 12 * l ^ 3 * s ^ 2 + l ^ 3 - 15 * l ^ 2 * s ^ 6 -
    17 * l ^ 2 * s ^ 4 + 7 * l ^ 2 * s ^ 2 + l ^ 2 - l * s ^ 8 - 8 * l * s ^ 6 +
    2 * l * s ^ 4 + 8 * l * s ^ 2 - l + 2 * s ^ 10 - 4 * s ^ 6 + 2 * s ^ 2)) * ξ ^ 2 +
  (l * s ^ 2 * (l ^ 4 - 3 * l ^ 3 * s ^ 2 - l ^ 3 - 3 * l ^ 2 * s ^ 4 +
    20 * l ^ 2 * s ^ 2 - 5 * l ^ 2 + 7 * l * s ^ 6 - 25 * l * s ^ 4 + 5 * l * s ^ 2 -
    3 * l + 6 * s ^ 8 - 6 * s ^ 6 - 6 * s ^ 4 + 6 * s ^ 2)) * ξ +
  (l * s ^ 2 * (2 * l ^ 3 * s ^ 2 + l ^ 3 - 2 * l ^ 2 * s ^ 4 - 11 * l ^ 2 * s ^ 2 +
    3 * l ^ 2 + 11 * l * s ^ 4 - 6 * l * s ^ 2 + 3 * l + 5 * s ^ 6 - s ^ 4 - 5 * s ^ 2 + 1))

/-- Quadratic-in-`η` coefficient of `psPolyQy`. -/
def psPolyQy2 (s l ξ : ℝ) : ℝ :=
  (s ^ 4 * (-l ^ 5 - 3 * l ^ 4 * s ^ 2 + 11 * l ^ 4 - 3 * l ^ 3 * s ^ 4 +
    7 * l ^ 3 * s ^ 2 - 18 * l ^ 3 - l ^ 2 * s ^ 6 + 8 * l ^ 2 * s ^ 4 -
    l ^ 2 * s ^ 2 - 2 * l ^ 2 + l * s ^ 6 - 9 * l * s ^ 4 - l * s ^ 2 + 9 * l + s ^ 8 - 2 * s ^ 4 + 1)) * ξ ^ 4 +
  (l * s ^ 2 * (2 * l ^ 4 - 11 * l ^ 3 * s ^ 2 + l ^ 3 + 7 * l ^ 2 * s ^ 4 +
    26 * l ^ 2 * s ^ 2 - 5 * l ^ 2 + 3 * l * s ^ 6 - 31 * l * s ^ 4 - 3 * l * s ^ 2 -
    l + 7 * s ^ 8 + 4 * s ^ 6 - 10 * s ^ 4 - 4 * s ^ 2 + 3)) * ξ ^ 3 +
  (-s ^ 2 * (s - 1) * (s + 1) * (-2 * l ^ 4 + 13 * l ^ 3 * s ^ 2 + 13 * l ^ 3 +
    3 * l ^ 2 * s ^ 4 - 34 * l ^ 2 * s ^ 2 + 3 * l ^ 2 + l * s ^ 6 - 17 * l * s ^ 4 -
    17 * l * s ^ 2 + l + s ^ 8 - 2 * s ^ 4 + 1)) * ξ ^ 2 +
  (-l * s ^ 2 * (2 * l ^ 4 + l ^ 3 * s ^ 2 - 11 * l ^ 3 - 5 * l ^ 2 * s ^ 4 +
    26 * l ^ 2 * s ^ 2 + 7 * l ^ 2 - l * s ^ 6 - 3 * l * s ^ 4 - 31 * l * s ^ 2 +
    3 * l + 3 * s ^ 8 - 4 * s ^ 6 - 10 * s ^ 4 + 4 * s ^ 2 + 7)) * ξ +
  (l ^ 5 - 11 * l ^ 4 * s ^ 2 + 3 * l ^ 4 + 18 * l ^ 3 * s ^ 4 - 7 * l ^ 3 * s ^ 2 +
    3 * l ^ 3 + 2 * l ^ 2 * s ^ 6 + l ^ 2 * s ^ 4 - 8 * l ^ 2 * s ^ 2 + l ^ 2 -
    9 * l * s ^ 8 + l * s ^ 6 + 9 * l * s ^ 4 - l * s ^ 2 - s ^ 10 + 2 * s ^ 6 - s ^ 2)

/-- Linear-in-`η` coefficient of `psPolyQy`. -/
def psPolyQy1 (s l ξ : ℝ) : ℝ :=
  (-l * s ^ 2 * (l ^ 3 * s ^ 2 + 2 * l ^ 3 + 3 * l ^ 2 * s ^ 4 - 11 * l ^ 2 * s ^ 2 -
    2 * l ^ 2 + 3 * l * s ^ 6 - 6 * l * s ^ 4 + 11 * l * s ^ 2 + s ^ 8 - 5 * s ^ 6 - s ^ 4 + 5 * s ^ 2)) * ξ ^ 4 +
  (l * s ^ 2 * (-l ^ 4 + l ^ 3 * s ^ 2 + 3 * l ^ 3 + 5 * l ^ 2 * s ^ 4 -
    20 * l ^ 2 * s ^ 2 + 3 * l ^ 2 + 3 * l * s ^ 6 - 5 * l * s ^ 4 + 25 * l * s ^ 2 -
    7 * l - 6 * s ^ 6 + 6 * s ^ 4 + 6 * s ^ 2 - 6)) * ξ ^ 3 +
  (l ^ 4 * s ^ 4 - 3 * l ^ 4 * s ^ 2 + 2 * l ^ 4 - l ^ 3 * s ^ 6 + 12 * l ^ 3 * s ^ 4 -
    21 * l ^ 3 * s ^ 2 - 2 * l ^ 3 - l ^ 2 * s ^ 8 - 7 * l ^ 2 * s ^ 6 +
    17 * l ^ 2 * s ^ 4 + 15 * l ^ 2 * s ^ 2 + l * s ^ 10 - 8 * l * s ^ 8 -
    2 * l * s ^ 6 + 8 * l * s ^ 4 + l * s ^ 2 - 2 * s ^ 10 + 4 * s ^ 6 - 2 * s ^ 2) * ξ ^ 2 +
  (l * (l ^ 4 * s ^ 2 - l ^ 3 * s ^ 4 - 3 * l ^ 3 * s ^ 2 - 8 * l ^ 3 -
    l ^ 2 * s ^ 6 + 33 * l ^ 2 * s ^ 2 - 4 * l ^ 2 + l * s ^ 8 + 5 * l * s ^ 6 -
    25 * l * s ^ 4 + 7 * l * s ^ 2 - 4 * l - 2 * s ^ 8 - 14 * s ^ 6 + 2 * s ^ 4 + 14 * s ^ 2)) * ξ +
  ((-l + s ^ 2 + 1) * (2 * l ^ 4 - 5 * l ^ 3 * s ^ 2 + 2 * l ^ 3 - 4 * l ^ 2 * s ^ 4 +
    2 * l ^ 2 * s ^ 2 + 2 * l ^ 2 + 5 * l * s ^ 6 - 6 * l * s ^ 4 + l * s ^ 2 +
    2 * s ^ 8 - 2 * s ^ 6 - 2 * s ^ 4 + 2 * s ^ 2))

/-- Constant-in-`η` coefficient of `psPolyQy`. -/
def psPolyQy0 (s l ξ : ℝ) : ℝ :=
  (2 * l ^ 2 * s ^ 2 * (-l + s ^ 2 + 1)) * ξ ^ 4 +
  (l * s ^ 2 * (-l ^ 3 + l ^ 2 * s ^ 2 + l ^ 2 + 5 * l * s ^ 4 - 10 * l * s ^ 2 +
    5 * l + 3 * s ^ 6 - 3 * s ^ 4 - 3 * s ^ 2 + 3)) * ξ ^ 3 +
  (l ^ 3 * s ^ 4 - l ^ 3 * s ^ 2 + 6 * l ^ 3 - l ^ 2 * s ^ 6 + 8 * l ^ 2 * s ^ 4 -
    21 * l ^ 2 * s ^ 2 + 2 * l ^ 2 - l * s ^ 8 + l * s ^ 6 + l * s ^ 4 - l * s ^ 2 +
    s ^ 10 - 2 * s ^ 6 + s ^ 2) * ξ ^ 2 +
  (l * (-l + s ^ 2 + 1) * (-l ^ 2 * s ^ 2 - 4 * l ^ 2 + s ^ 6 + 6 * s ^ 4 - 7 * s ^ 2)) * ξ +
  (-(-l + s ^ 2 + 1) * (-l ^ 2 + s ^ 4 - 1) * (-l ^ 2 + s ^ 4 - s ^ 2))

/-- Pole-cancelled numerator polynomial for the `dη²` coefficient `qy`. -/
def psPolyQy (s l ξ η : ℝ) : ℝ :=
  psPolyQy4 s l ξ * η ^ 4 + psPolyQy3 s l ξ * η ^ 3 + psPolyQy2 s l ξ * η ^ 2 +
    psPolyQy1 s l ξ * η + psPolyQy0 s l ξ

/-- Pole-free global asymptotically flat Cartesian form of the balanced doubly-spinning 5D
Pomeransky–Sen'kov pure-vacuum `S¹ × S²` black-ring exterior (`ν = s² ∈ (0, 1)`, `2 s < l < 1 + s²`),
smooth across all rotation axes (`u₁ = 0`, `u₂ = 0`), the double-axis spatial center `x_sp = 0`,
and all ergosurfaces, and `O(|x_sp|⁻²)`-asymptotic to `minkowski` as `|x_sp| → ∞`. -/
def pomeranskySenkov (s l : ℝ) : MetricField := fun x i j =>
  let n_q : ℝ := s ^ 2
  let d_q : ℝ := 1 - n_q
  let e_q : ℝ := 1 + n_q - l
  let rad : ℝ := Real.sqrt (2 * d_q * (1 + n_q + l))
  let u₁ : ℝ := u1 x
  let u₂ : ℝ := u2 x
  let s₀ : ℝ := sigma0 x
  let invS₀ : ℝ := 1 / s₀
  let invS₀2 : ℝ := invS₀ ^ 2
  let invS₀3 : ℝ := invS₀ ^ 3
  let ξ : ℝ := -(u₁ + u₂ - 1) * invS₀
  let η : ℝ := -(u₁ + u₂ + 1) * invS₀
  let um : ℝ := u₁ - u₂ + 1
  let dt : I → ℝ := fun k => e 0 k
  let du₁ : I → ℝ := fun k => 2 * x 1 * e 1 k + 2 * x 2 * e 2 k
  let du₂ : I → ℝ := fun k => 2 * x 3 * e 3 k + 2 * x 4 * e 4 k
  let om12 : I → ℝ := fun k => -x 2 * e 1 k + x 1 * e 2 k
  let om34 : I → ℝ := fun k => -x 4 * e 3 k + x 3 * e 4 k
  let dξ : I → ℝ := fun k => -(um * du₁ k + 2 * u₁ * du₂ k) * invS₀2
  let dη : I → ℝ := fun k => -(-2 * u₂ * du₁ k + um * du₂ k) * invS₀2
  let fp : ℝ := psHPoly s l ξ η
  let hp : ℝ := psHPoly s l η ξ
  let pC01 : ℝ := (4 * l * rad * s * (-l + s ^ 2 + 1)) * η
  let pC02 : ℝ :=
    ((4 * l * rad * s ^ 2 * (-l + s ^ 2 + 1) * (l + s ^ 2 - 1)) * ξ ^ 2 +
      (8 * l * rad * s ^ 2 * (-l + s ^ 2 + 1)) * ξ) * η +
    ((-8 * l * rad * s ^ 2 * (-l + s ^ 2 + 1)) * ξ +
      (4 * l * rad * (-l + s ^ 2 - 1) * (-l + s ^ 2 + 1)))
  let pC12 : ℝ :=
    ((-8 * l * s ^ 3 * (l ^ 2 + s ^ 4 - 1)) * ξ + (-16 * l ^ 2 * s ^ 5)) * η ^ 2 +
    ((8 * l * s ^ 3 * (l ^ 2 + 2 * l * s ^ 2 - 4 * l + s ^ 4 - 1)) * ξ +
      (8 * l * s * (-l ^ 2 + 4 * l * s ^ 2 - 2 * l + s ^ 4 - 1))) * η +
    ((16 * l ^ 2 * s) * ξ + (-8 * l * s * (-l ^ 2 + s ^ 4 - 1)))
  let c00 : ℝ := -hp / fp
  let bx : ℝ := psPolyBx s l ξ η / (d_q * e_q * fp)
  let by_ : ℝ := psPolyBy s l ξ η / (d_q * e_q ^ 2 * (1 - η) * fp)
  let qx : ℝ := psPolyQx s l ξ η / (d_q * e_q * (1 + l * ξ + n_q * ξ ^ 2) * fp)
  let qy : ℝ := psPolyQy s l ξ η / (d_q * e_q ^ 2 * (1 - η) ^ 2 * (1 + l * η + n_q * η ^ 2) * fp)
  let c01 : ℝ := pC01 / (e_q * fp)
  let c02 : ℝ := pC02 / (e_q ^ 2 * (1 - η) * fp)
  let c12 : ℝ := pC12 / (d_q * e_q * (1 - η) * fp)
  let e12 : ℝ := um ^ 2 * invS₀2 * (e 1 i * e 1 j + e 2 i * e 2 j) +
    4 * u₂ * invS₀2 * om12 i * om12 j +
    (1 / 2 : ℝ) * um * invS₀2 * (du₁ i * du₂ j + du₁ j * du₂ i) +
    u₁ * invS₀2 * du₂ i * du₂ j
  let e34 : ℝ := um ^ 2 * invS₀2 * (e 3 i * e 3 j + e 4 i * e 4 j) +
    4 * u₁ * invS₀2 * om34 i * om34 j -
    (1 / 2 : ℝ) * um * invS₀2 * (du₁ i * du₂ j + du₁ j * du₂ i) +
    u₂ * invS₀2 * du₁ i * du₁ j
  c00 * dt i * dt j + bx * e12 + by_ * e34 + qx * dξ i * dξ j + qy * dη i * dη j +
    c01 * invS₀2 * (dt i * om12 j + om12 i * dt j) +
    c02 * invS₀2 * (dt i * om34 j + om34 i * dt j) +
    c12 * invS₀3 * (om12 i * om34 j + om34 i * om12 j)

/-- Open dense toroidal C-metric chart belt `{x ∈ exterior s l | 0 < u₁(x) ∧ 0 < u₂(x)}` away from
the `S²`-polar (`u₁ = 0`) and `S¹`-ring (`u₂ = 0`) rotation axes. -/
def toroidalBelt (s l : ℝ) : Set E :=
  {x ∈ exterior s l | 0 < u1 x ∧ 0 < u2 x}

/-- Canonical Pomeransky–Sen'kov / Durkee ring C-metric pullback on `toroidalBelt s l`
(`https://arxiv.org/abs/hep-th/0612005`, eq. (2); `https://arxiv.org/abs/0812.0235`, eq. (1)),
normalized by `K = 2 (1 + s² - l)² (1 + s² + l) / (1 - s²)` with `2π`-periodic Cartesian plane
angles `dφ = (-x₂ dx₁ + x₁ dx₂) / u₁` and `dψ = (-x₄ dx₃ + x₃ dx₄) / u₂`. Coincides identically
with `pomeranskySenkov s l` on `toroidalBelt s l`, making model fidelity transparent and feeding
`Coordinate.ricci_eq_zero_of_dense_chart_pullback`. -/
def pomeranskySenkovBeltMetric (s l : ℝ) : MetricField := fun x i j =>
  let n_q : ℝ := s ^ 2
  let d_q : ℝ := 1 - n_q
  let e_q : ℝ := 1 + n_q - l
  let r_q : ℝ := 2 * e_q * (1 + n_q + l)
  let K_sc : ℝ := 2 * e_q ^ 2 * (1 + n_q + l) / d_q
  let rad : ℝ := Real.sqrt (2 * d_q * (1 + n_q + l))
  let u₁ : ℝ := u1 x
  let u₂ : ℝ := u2 x
  let s₀ : ℝ := sigma0 x
  let invS₀ : ℝ := 1 / s₀
  let invS₀3 : ℝ := invS₀ ^ 3
  let ξ : ℝ := -(u₁ + u₂ - 1) * invS₀
  let η : ℝ := -(u₁ + u₂ + 1) * invS₀
  let um : ℝ := u₁ - u₂ + 1
  let dt : I → ℝ := fun k => e 0 k
  let du₁ : I → ℝ := fun k => 2 * x 1 * e 1 k + 2 * x 2 * e 2 k
  let du₂ : I → ℝ := fun k => 2 * x 3 * e 3 k + 2 * x 4 * e 4 k
  let dφ : I → ℝ := fun k => (-x 2 * e 1 k + x 1 * e 2 k) / u₁
  let dψ : I → ℝ := fun k => (-x 4 * e 3 k + x 3 * e 4 k) / u₂
  let dξ : I → ℝ := fun k => -2 * (um * du₁ k + 2 * u₁ * du₂ k) * invS₀3
  let dη : I → ℝ := fun k => -2 * (-2 * u₂ * du₁ k + um * du₂ k) * invS₀3
  let gPoly : ℝ → ℝ := fun z => (1 - z ^ 2) * (1 + l * z + n_q * z ^ 2)
  let alPoly : ℝ → ℝ := fun z =>
    n_q * (1 - z ^ 2) *
      (-1 - l ^ 2 - n_q * (1 - n_q) + l * z * (2 - 3 * n_q) - (1 - l ^ 2) * z ^ 2)
  let bePoly : ℝ → ℝ := fun z =>
    1 + l ^ 2 + l * z * (1 + (1 - n_q) ^ 2) -
      n_q * z ^ 2 * (2 * l ^ 2 + n_q * (1 - n_q)) -
      l * n_q ^ 2 * z ^ 3 * (3 - 2 * n_q) -
      n_q ^ 2 * z ^ 4 * (1 - l ^ 2 + n_q * (1 - n_q))
  let gaPoly : ℝ → ℝ := fun z =>
    l * s * (1 - z ^ 2) * (l - (1 - n_q ^ 2) * z - l * n_q * z ^ 2)
  let dp2 : ℝ := (ξ - η) ^ 2
  let fp : ℝ := psHPoly s l ξ η
  let hp : ℝ := psHPoly s l η ξ
  let up : ℝ := gPoly ξ
  let vp : ℝ := -gPoly η
  let ap : ℝ := up * alPoly η - vp * bePoly ξ
  let bp : ℝ := up * bePoly η - vp * alPoly ξ
  let jpMix : ℝ := up * gaPoly η + vp * gaPoly ξ
  let mp : ℝ := -l * s * (1 - ξ ^ 2) * η
  let jp : ℝ := -l * (1 + η) *
    (1 + l - n_q + ξ ^ 2 * η * n_q * (1 - l - n_q) + 2 * n_q * ξ * (1 - η)) / e_q
  let c00 : ℝ := -hp / fp
  let c01 : ℝ := -rad * mp / fp
  let c02 : ℝ := -rad * jp / fp
  let den : ℝ := d_q ^ 2 * dp2 * fp * hp * K_sc
  let c11 : ℝ := (r_q * fp * bp - r_q ^ 2 * d_q ^ 2 * dp2 * mp ^ 2) / den
  let c12 : ℝ := (r_q * fp * (-jpMix) - r_q ^ 2 * d_q ^ 2 * dp2 * mp * jp) / den
  let c22 : ℝ := (r_q * fp * (-ap) - r_q ^ 2 * d_q ^ 2 * dp2 * jp ^ 2) / den
  let c33 : ℝ := r_q * fp / (d_q ^ 2 * dp2 * up * K_sc)
  let c44 : ℝ := r_q * fp / (d_q ^ 2 * dp2 * vp * K_sc)
  c00 * dt i * dt j +
    c01 * (dt i * dφ j + dφ i * dt j) +
    c02 * (dt i * dψ j + dψ i * dt j) +
    c11 * dφ i * dφ j +
    c12 * (dφ i * dψ j + dψ i * dφ j) +
    c22 * dψ i * dψ j +
    c33 * dξ i * dξ j +
    c44 * dη i * dη j

/-- Five-dimensional `O(|x_sp|⁻²)` asymptotic flatness toward `minkowski = diag(-1, 1, 1, 1, 1)`. -/
def AsymptoticallyFlatOn (U : Set E) (g : MetricField) : Prop :=
  ∃ C R₀ : ℝ, 0 < C ∧ 0 < R₀ ∧
    ∀ x ∈ U, R₀ ^ 2 ≤ spatialNormSq x →
      ∀ i j : I, |g x i j - minkowski i j| ≤ C / spatialNormSq x

/-- Smooth 5D stationary Lorentzian pure-vacuum (`Ric(g) = 0`) metric on `exterior s l`
(assuming neither real analyticity nor `𝕋²`-axisymmetry). -/
structure StationaryExteriorVacuum (s l : ℝ) (g : MetricField) : Prop where
  stationary : ∀ τ, ∀ x ∈ exterior s l, g (shift τ x) = g x
  smooth : ∀ i j, ContDiffOn ℝ ∞ (fun x => g x i j) (exterior s l)
  symmetric : ∀ x ∈ exterior s l, (g x).IsSymm
  determinant : ∀ x ∈ exterior s l, (g x).det < 0
  spatial : ∀ x ∈ exterior s l, ∀ u : E, u 0 = 0 → u ≠ 0 → 0 < form (g x) u u
  vacuum : ∀ x ∈ exterior s l, ∀ i j,
    Coordinate.ricci (Coordinate.riemann D (Coordinate.christoffel D g)) x i j = 0

/-- Model-fidelity and global exterior regularity of `pomeranskySenkov s l` on `exterior s l`,
including exact agreement with `pomeranskySenkovBeltMetric s l` on the dense open toroidal belt
`toroidalBelt s l`. -/
def PomeranskySenkovExteriorWellPosed (s l : ℝ) : Prop :=
  1 < -etaHorizon s l ∧
  IsOpen (exterior s l) ∧
  (∀ τ : ℝ, MapsTo (shift τ) (exterior s l) (exterior s l)) ∧
  StationaryExteriorVacuum s l (pomeranskySenkov s l) ∧
  AsymptoticallyFlatOn (exterior s l) (pomeranskySenkov s l) ∧
  (∀ x ∈ toroidalBelt s l, pomeranskySenkov s l x = pomeranskySenkovBeltMetric s l x) ∧
  (∀ θ₁ θ₂ : ℝ,
    MapsTo (torusFlow θ₁ θ₂) (exterior s l) (exterior s l) ∧
    ∀ x ∈ exterior s l, ∀ u v : E,
      form (pomeranskySenkov s l (torusFlow θ₁ θ₂ x))
        (fderiv ℝ (torusFlow θ₁ θ₂) x u) (fderiv ℝ (torusFlow θ₁ θ₂) x v) =
        form (pomeranskySenkov s l x) u v)

/-- Presence of a disconnected interior strictly stationary (`g₀₀ < 0`) island containing the
double-axis spatial origin `0 : E` (`spatialNormSq 0 < 1`), separated across `exterior s l` from
both the asymptotically flat timelike end (`1 < spatialNormSq x_inf`, `g₀₀(x_inf) < 0`) and a
strictly spacelike horizon collar by the exterior unit-sphere ergoregion barrier
`{x ∈ exterior s l | spatialNormSq x = 1}` (`0 < g₀₀(x)`). -/
def HasDisconnectedTimelikeIsland (s l : ℝ) : Prop :=
  let g₀ : MetricField := pomeranskySenkov s l
  (0 : E) ∈ exterior s l ∧
  spatialNormSq (0 : E) < 1 ∧
  g₀ (0 : E) 0 0 < 0 ∧
  (∃ x_inf ∈ exterior s l, 1 < spatialNormSq x_inf ∧ g₀ x_inf 0 0 < 0) ∧
  (∀ x ∈ exterior s l, spatialNormSq x = 1 → 0 < g₀ x 0 0) ∧
  (∃ ρ_erg : ℝ, 1 < ρ_erg ∧ ρ_erg < -etaHorizon s l ∧
    ∀ x ∈ horizonCollar s l ρ_erg, 0 < g₀ x 0 0)

/-- Asymptotically flat `C^{M₀}_{-2}` weighted derivative closeness on `exterior s l`:
`|∂^k (g - h)(x)| < δ / (1 + |x_sp|²)^{(2 + k)/2}` for all `|k| ≤ M₀`. -/
def WeightedCloseMetric (s l : ℝ) (M₀ : ℕ) (g h : MetricField) (δ : ℝ) : Prop :=
  ∀ (ks : List I), ks.length ≤ M₀ →
    ∀ x ∈ exterior s l, ∀ i j : I,
      Real.sqrt ((1 + spatialNormSq x) ^ (2 + ks.length)) *
        |iterPartial ks (fun y => g y i j - h y i j) x| < δ

/-- Smooth `T`-commuting global diffeomorphism `Φ` of `exterior s l` onto itself that fixes an
open inner horizon collar `horizonCollar s l ρ₀` pointwise and pulls `g` back identically to `h`
(`Φ* g = h`). -/
def IsCollarStationaryIsometry (s l ρ₀ : ℝ) (g h : MetricField) (Φ : E → E) : Prop :=
  ∃ Ψ : E → E,
    (∀ i : I, ContDiffOn ℝ ∞ (fun x => Φ x i) (exterior s l)) ∧
    (∀ i : I, ContDiffOn ℝ ∞ (fun x => Ψ x i) (exterior s l)) ∧
    MapsTo Φ (exterior s l) (exterior s l) ∧
    MapsTo Ψ (exterior s l) (exterior s l) ∧
    (∀ x ∈ exterior s l, Ψ (Φ x) = x ∧ Φ (Ψ x) = x) ∧
    (∀ τ : ℝ, ∀ x ∈ exterior s l, Φ (shift τ x) = shift τ (Φ x)) ∧
    (∀ x ∈ horizonCollar s l ρ₀, Φ x = x) ∧
    (∀ x ∈ exterior s l, ∀ u v : E,
      form (g (Φ x)) (fderiv ℝ Φ x u) (fderiv ℝ Φ x v) = form (h x) u v)

/-- **Perturbative Global Smooth (`C^∞`) Collar-to-Exterior Rigidity of Doubly-Spinning
Pomeransky–Sen'kov Black Rings**:
Across the certified strip `1/10 ≤ s ≤ 9/10`, `2 s < l ≤ lambdaMax s`, the global pole-free
Cartesian Pomeransky–Sen'kov exterior satisfies `PomeranskySenkovExteriorWellPosed s l`, exhibits
`HasDisconnectedTimelikeIsland (1 / 2) l` throughout the sub-interval `l ∈ (1, 9/8]`, and for
every `s ∈ [1/10, 9/10]` admits an exceptional resonant subset `E_exc ⊆ (2 s, lambdaMax s]` of
Hausdorff dimension zero (`dimH E_exc = 0`, so `(1, 9/8] \ E_exc` at `s = 1/2` is uncountable)
outside which every smooth stationary pure-vacuum metric `g` on `exterior s l` agreeing with
`pomeranskySenkov s l` on `horizonCollar s l ρ₁` (with no outer pocket-rim symmetry or
real-analyticity assumed) and `WeightedCloseMetric`-close in `C^{M₀}_{-2}` is globally isometric
to `pomeranskySenkov s l` via a smooth `T`-commuting diffeomorphism `Φ` fixing an inner horizon
collar `horizonCollar s l ρ₀` (`1 < ρ₀ < ρ₁`). -/
def Claim.hausdorffZeroGlobalCollarRigidity : Prop :=
  (∀ s ∈ Icc (1 / 10 : ℝ) (9 / 10), ∀ l ∈ Ioc (2 * s) (lambdaMax s),
    PomeranskySenkovExteriorWellPosed s l) ∧
  (∀ l ∈ Ioc (1 : ℝ) (9 / 8),
    HasDisconnectedTimelikeIsland (1 / 2) l) ∧
  (∀ s ∈ Icc (1 / 10 : ℝ) (9 / 10),
    ∃ E_exc : Set ℝ,
      E_exc ⊆ Ioc (2 * s) (lambdaMax s) ∧
      dimH E_exc = 0 ∧
      ∀ l ∈ Ioc (2 * s) (lambdaMax s), l ∉ E_exc →
        ∀ ρ₁ : ℝ, 1 < ρ₁ → ρ₁ < -etaHorizon s l →
          ∃ (M₀ : ℕ) (δ : ℝ), 0 < δ ∧
            ∀ g : MetricField,
              StationaryExteriorVacuum s l g →
              (∀ x ∈ horizonCollar s l ρ₁, g x = pomeranskySenkov s l x) →
              WeightedCloseMetric s l M₀ g (pomeranskySenkov s l) δ →
                ∃ (ρ₀ : ℝ) (Φ : E → E),
                  1 < ρ₀ ∧ ρ₀ < ρ₁ ∧
                  IsCollarStationaryIsometry s l ρ₀ g (pomeranskySenkov s l) Φ)

end TruthMines.Results.DoublySpinningBlackRingRigidity
