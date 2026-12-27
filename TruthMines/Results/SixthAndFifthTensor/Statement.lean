/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.Fourfold.Statement
public import TruthMines.Results.MixedTensor.Statement

/-!
# Effective zero-free intervals without Landau–Siegel exceptions for sixth symmetric powers and two-form fifth-power tensor products

Effective logarithmic zero-free intervals near the Euler boundary, without an
exceptional real zero, powered by applying Takeda's twisted symmetric-square
continuation (`Math. Z.` 281 (2015), Theorem 1.1; cited as Theorem 3.5 in
Thorner–Zhao, `arXiv:2601.04189v1`) to Kim's fifth-rank normalized fourth
symmetric power `Dᵢ(4) = Sym⁴(πᵢ) ⊗ ωᵢ⁻² ∈ ℱ₅` (`J. Amer. Math. Soc.` 16
(2003), 139–183) of a non-polyhedral cuspidal `GL₂` automorphic representation
`πᵢ` over an arbitrary number field `F`.

Because `Sym²(Dᵢ(4)) = 1 ⊞ Dᵢ(4) ⊞ Dᵢ(8)` (dimension `15`) while
`Λ²(Dᵢ(4)) = Dᵢ(2) ⊞ Dᵢ(6)` (dimension `10`, matching the unramified trace of
the Corollary 3.6 quotient `H₆(s; πᵢ, χ) = L(s, Dᵢ(2) × (Dᵢ(4) ⊗ χ)) / L(s, Dᵢ(4) ⊗ χ)`),
the global Rankin–Selberg quotient
`𝒬₈(s; πᵢ, χ) = L(s, Dᵢ(4) × (Dᵢ(4) ⊗ χ)) L(s, Dᵢ(4) ⊗ χ) / L(s, Dᵢ(2) × (Dᵢ(4) ⊗ χ))`
is holomorphic on `Re(s) > 2 θ₅ = 12/13` away from at most a simple pole at
`s = 1` when `Dᵢ(4) ⊗ χ = Dᵢ(4)` (and pole-free on `Re(s) > 12/13` whenever
`Dᵢ(4) ⊗ χ ≠ Dᵢ(4)`). Since the radius-`15` disk around `w = 1` in the
`TruthMines.Results.Fourfold` coordinate `w = 200 (s - 1)` lies inside
`Re(s) ≥ 186/200 = 0.93 > 12/13`, Jensen–Poisson transfer to `closedBall 1 12`
furnishes the pole-`1` untwisted companion `eighthQuot` (`1 + Dᵢ(4) + Dᵢ(8)`)
and, when `Dᵢ(4) ⊗ χ ≠ Dᵢ(4)`, the pole-`0` twisted companion
`lam * eighthQuot` without changing the disk normalization.

With arbitrary label type `ι`, arbitrary nonnegative common weights `m`, and
unbounded nonnegative squared two-dimensional traces `xᵢ ≥ 0` (assuming neither
Ramanujan–Petersson temperedness nor regular algebraicity), this module
specifies three explicit `1 / (10^14 * L)` zero-exclusion claims across seven
automorphic configurations:

1. **`Claim.sixthSymmetric` (degrees `7`, `10`, and `15`, explicit constant `1 / (10^14 * L)`)**:
   excludes real zeros on `[-1 / (10^14 * L), 0]` for the direct `Sym⁶` trace
   (`SixthMode.sixth`, degree `7`), the Corollary 3.6 quotient
   `H₆(s; π, χ) = L(s, D(2) × (D(4) ⊗ χ)) / L(s, D(4) ⊗ χ) = L(s, D(2) ⊗ χ) L(s, π, Sym⁶ ⊗ χ ω_π⁻³)`
   (`SixthMode.quotient`, degree `10`, unconditionally holomorphic on
   `Re(s) > 56/65 ⊃ closedBall 1 12`), and the entire same-twist-class product
   `L(s, D(4) × (D(2) ⊗ χ))` (`SixthMode.product`, degree `15`, completing
   Thorner–Zhao, `arXiv:2601.04189v1`, Theorem 1.3(3) across `π ∼ π'`). Because
   `L(s, D(2) ⊗ χ)` is entire (`D(2) ∈ ℱ₃`) and has no exceptional real zero
   (Thorner–Zhao Proposition 1.1(2)), `SixthMode.quotient` and
   `SixthMode.product` unconditionally exclude real zeros and poles of
   `L(s, π, Sym⁶ ⊗ χ ω_π⁻³)` without assuming disk holomorphy of `Sym⁶` itself,
   resolving Thorner–Zhao Remark 13.2 (explicitly noted as open in
   `TruthMines.Results.MixedTensor`);
2. **`Claim.standardFifth` (degrees `12` and `20`, explicit constant `1 / (10^14 * L)`)**:
   excludes real zeros on `[-1 / (10^14 * L), 0]` on `MixedTensor.BaseSystem`
   alone (requiring neither `eighthQuot` nor fourth-power separation) for two
   twist-inequivalent non-polyhedral `GL₂` cusp forms `π₀ ≁ π₁` in both the
   entire degenerated two-form product `L(s, (π₀ boxtimes π₁) × (D₁(4) ⊗ χ))`
   (`FifthMode.product`, degree `20`, where `π₀ boxtimes π₁ ∈ ℱ₄` and
   `D₁(4) ∈ ℱ₅` have unequal ranks) and its `GL₂ × Sym⁵(GL₂)` quotient
   `L(s, π₀ × (π₁, Sym⁵) ⊗ χ ω₁⁻²)` (`FifthMode.quotient`, degree `12`;
   factoring the entire degree-`20` product through the entire degree-`8`
   factor `L(s, π₀ × (D₁(3) ⊗ χ))` of Thorner–Zhao Theorem 1.3(2) excludes
   real zeros and poles of the `Sym⁵` quotient unconditionally); and
3. **`Claim.adjointFifth` (degrees `18` and `30`, explicit constant `1 / (10^14 * L)`)**:
   excludes real zeros on `[-1 / (10^14 * L), 0]` on `TwoFormTakedaBase`
   (where Takeda's `eighthQuot` companion is provably required to push the
   companion pole budget strictly below `1`, without fourth-power separation)
   for two twist-inequivalent non-polyhedral `GL₂` cusp forms `π₀ ≁ π₁` in both
   the entire degenerated two-form product
   `L(s, (D₀(2) boxtimes π₁) × (D₁(4) ⊗ χ))` (`FifthMode.product`, degree `30`,
   where `D₀(2) boxtimes π₁ ∈ ℱ₆` and `D₁(4) ∈ ℱ₅` have unequal ranks by
   Thorner–Zhao Theorem 3.7(3)) and its `Sym²(GL₂) × Sym⁵(GL₂)` quotient
   `L(s, D₀(2) × (π₁, Sym⁵) ⊗ χ ω₁⁻²)` (`FifthMode.quotient`, degree `18`;
   factoring the entire degree-`30` product through the entire degree-`12`
   factor `L(s, D₀(2) × (D₁(3) ⊗ χ))` of Thorner–Zhao Theorem 1.3(1b) excludes
   real zeros and poles of the `Sym² × Sym⁵` quotient unconditionally).
-/

@[expose] public section
noncomputable section

namespace TruthMines.Results.SixthAndFifthTensor

open Fourfold MixedTensor

variable {ι : Type}

/-- Reduced cubic factor `V₃(a) / a = x - 2` in `tr(D(3)) = tr(π) (x - 2)`. -/
def cubicFactor (x : ι → ℝ) (j : ι) : ℝ := x j - 2

/-- Reduced fifth-power factor `V₅(a) / a = x² - 4 x + 3`, satisfying
`cubicFactor x + fifthFactor x = fourth x`. -/
def fifthFactor (x : ι → ℝ) (j : ι) : ℝ := x j ^ 2 - 4 * x j + 3

/-- Normalized sixth symmetric-power trace `V₆(a) = x³ - 5 x² + 6 x - 1`. -/
def sixth (x : ι → ℝ) (j : ι) : ℝ :=
  x j ^ 3 - 5 * x j ^ 2 + 6 * x j - 1

/-- Normalized eighth symmetric-power trace
`V₈(a) = x⁴ - 7 x³ + 15 x² - 10 x + 1`. -/
def eighth (x : ι → ℝ) (j : ι) : ℝ :=
  x j ^ 4 - 7 * x j ^ 3 + 15 * x j ^ 2 - 10 * x j + 1

/-- Unramified trace `(x - 2) (x² - 3 x + 1) = adj x + sixth x` of the
pole-free `Sym²(Sym³ π)` quotient
`H₆(s; π, 1) = L(s, D(2) × D(4)) / L(s, D(4))`
(Thorner–Zhao, `arXiv:2601.04189v1`, Corollary 3.6). -/
def sixthQuot (x : ι → ℝ) (j : ι) : ℝ :=
  (adj x j - 1) * fourth x j

/-- Unramified trace `1 + fourth x + eighth x` of the `Sym²(D(4))` quotient
`𝒬₈(s; π, 1) = L(s, D(4) × D(4)) L(s, D(4)) / L(s, D(2) × D(4))` obtained from
Takeda's symmetric-square transfer on `D(4) ∈ ℱ₅`. -/
def eighthQuot (x : ι → ℝ) (j : ι) : ℝ :=
  1 + fourth x j + eighth x j

/-- Choice among the degree-`7` direct `Sym⁶` trace, the degree-`10`
Corollary 3.6 holomorphic quotient `H₆(s; π, χ) = L(s, D(2) × (D(4) ⊗ χ)) / L(s, D(4) ⊗ χ)`,
and the degree-`15` entire same-twist-class product `L(s, D(4) × (D(2) ⊗ χ))`. -/
inductive SixthMode : Type
  | sixth
  | quotient
  | product
  deriving DecidableEq

/-- Unramified target trace for `SixthMode`. -/
def SixthMode.targetTrace : SixthMode → (ι → ℝ) → (ι → ℝ) → ι → ℝ
  | .sixth, x, lam => lam * SixthAndFifthTensor.sixth x
  | .quotient, x, lam => lam * sixthQuot x
  | .product, x, lam => lam * (adj x * fourth x)

/-- Choice between the `Sym⁵` quotient (`GL₂ × Sym⁵` of degree `12`, or
`Sym² × Sym⁵` of degree `18`) and the entire degenerated three-factor product
(`(π₀ boxtimes π₁) × D₁(4)` of degree `20`, or
`(D₀(2) boxtimes π₁) × D₁(4)` of degree `30`). -/
inductive FifthMode : Type
  | quotient
  | product
  deriving DecidableEq

/-- Unramified target trace for `StandardFifthSystem`. -/
def FifthMode.standardTarget : FifthMode → (Fin 2 → ι → ℝ) → (ι → ℝ) → ι → ℝ
  | .quotient, x, g => fifthFactor (x 1) * g
  | .product, x, g => fourth (x 1) * g

/-- Unramified target trace for `AdjointFifthSystem`. -/
def FifthMode.adjointTarget : FifthMode → (Fin 2 → ι → ℝ) → (ι → ℝ) → ι → ℝ
  | .quotient, x, b => adj (x 0) * fifthFactor (x 1) * b
  | .product, x, b => adj (x 0) * fourth (x 1) * b

/-- Single-form analytic trace system for `L(s, π, Sym⁶ ⊗ χ ω_π⁻³)`,
`H₆(s; π, χ) = L(s, D(2) × (D(4) ⊗ χ)) / L(s, D(4) ⊗ χ)`, and
`L(s, D(4) × (D(2) ⊗ χ))` (`lam = Re(χ) ∈ [-1, 1]`, covering both the untwisted
branch `lam ≡ 1` and any twist `χ ≠ 1` with `D(4) ⊗ χ ≠ D(4)`, where `L(s, χ)`,
`L(s, D(2) ⊗ χ)`, `L(s, D(4) ⊗ χ)`, and `𝒬₈(s; π, χ)` are pole-free at `s = 1`;
when `χ ≠ 1` and `D(4) ⊗ χ = D(4)`, central characters force `χ⁵ = 1` so
`D(2) ⊗ χ` is not `χ`-invariant by `gcd(5, 3) = 1`, and Thorner–Zhao
Theorem 1.7 excludes exceptional zeros of `L(s, D(4) × (D(2) ⊗ χ))` — and hence
of its quotient by the entire product `L(s, D(2) ⊗ χ) L(s, D(4) ⊗ χ)` —
directly). -/
def SixthSystem (mode : SixthMode) (L : ℝ) (m : ℝ → ι → ℝ)
    (x lam : ι → ℝ) (f : ℂ → ℂ) : Prop :=
  (∀ u : ℝ, 0 < u → u ≤ 1 → ∀ j, 0 ≤ m u j) ∧
  (∀ j, 0 ≤ x j) ∧
  (∀ j, |lam j| ≤ 1) ∧
  Companion L m 1 1 ∧
  Companion L m (adj x) 0 ∧
  Companion L m (fourth x) 0 ∧
  Companion L m (sixthQuot x) 0 ∧
  Companion L m (eighthQuot x) 1 ∧
  ((∀ j, lam j = 1) ∨
    (Companion L m lam 0 ∧
     Companion L m (lam * adj x) 0 ∧
     Companion L m (lam * fourth x) 0 ∧
     Companion L m (lam * eighthQuot x) 0)) ∧
  Represents L m (mode.targetTrace x lam) 0 f

/-- Base companion system `MixedTensor.BaseSystem` for two twist-inequivalent
non-polyhedral `GL₂` cusp forms augmented by Takeda's pole-`1` `Sym²(Dᵢ(4))`
companions `eighthQuot (x i)`. -/
def TwoFormTakedaBase (L : ℝ) (m : ℝ → ι → ℝ) (x : Fin 2 → ι → ℝ) : Prop :=
  BaseSystem L m x ∧ ∀ i : Fin 2, Companion L m (eighthQuot (x i)) 1

/-- Two-form analytic trace system on `MixedTensor.BaseSystem` (requiring
neither `eighthQuot` nor fourth-power separation) for
`L(s, π₀ × (π₁, Sym⁵) ⊗ χ ω₁⁻²)` (degree `12`) and the entire product
`L(s, (π₀ boxtimes π₁) × (D₁(4) ⊗ χ))` (degree `20`), where
`g = Re(χ · tr(π₀) · tr(π₁))` satisfies `g² ≤ x₀ x₁` and pairs with the entire
unequal-rank or twist-inequivalent companions `π₀ × π₁`, `D₀(3) × π₁`,
`π₀ × D₁(3)`, and `D₀(4) × (π₀ boxtimes π₁)`. -/
def StandardFifthSystem (mode : FifthMode) (L : ℝ) (m : ℝ → ι → ℝ)
    (x : Fin 2 → ι → ℝ) (g : ι → ℝ) (f : ℂ → ℂ) : Prop :=
  BaseSystem L m x ∧
  (∀ j, g j ^ 2 ≤ x 0 j * x 1 j) ∧
  Companion L m g 0 ∧
  Companion L m (cubicFactor (x 0) * g) 0 ∧
  Companion L m (cubicFactor (x 1) * g) 0 ∧
  Companion L m (fourth (x 0) * g) 0 ∧
  Represents L m (mode.standardTarget x g) 0 f

/-- Two-form analytic trace system on `TwoFormTakedaBase` for
`L(s, D₀(2) × (π₁, Sym⁵) ⊗ χ ω₁⁻²)` (degree `18`) and the entire product
`L(s, (D₀(2) boxtimes π₁) × (D₁(4) ⊗ χ))` (degree `30`), where
`b = Re(χ · tr(π₁))` satisfies `b² ≤ x₁` and pairs with the entire
unequal-rank companions `π₁`, `D₀(2) × π₁`, `D₀(4) × π₁`, `D₁(3)`,
`D₀(2) × D₁(3)`, `D₀(4) × D₁(3)`, `D₁(4) × π₁`, and `D₁(4) × D₁(3)`. -/
def AdjointFifthSystem (mode : FifthMode) (L : ℝ) (m : ℝ → ι → ℝ)
    (x : Fin 2 → ι → ℝ) (b : ι → ℝ) (f : ℂ → ℂ) : Prop :=
  TwoFormTakedaBase L m x ∧
  (∀ j, b j ^ 2 ≤ x 1 j) ∧
  Companion L m b 0 ∧
  Companion L m (adj (x 0) * b) 0 ∧
  Companion L m (fourth (x 0) * b) 0 ∧
  Companion L m (cubicFactor (x 1) * b) 0 ∧
  Companion L m (adj (x 0) * cubicFactor (x 1) * b) 0 ∧
  Companion L m (fourth (x 0) * cubicFactor (x 1) * b) 0 ∧
  Companion L m (fourth (x 1) * b) 0 ∧
  Companion L m (fourth (x 1) * cubicFactor (x 1) * b) 0 ∧
  Represents L m (mode.adjointTarget x b) 0 f

/-- Explicit real-zero exclusion on `[-1 / (10^14 * L), 0]` for the degree-`7`
twisted sixth symmetric power `L(s, π, Sym⁶ ⊗ χ ω_π⁻³)` (Thorner–Zhao,
`arXiv:2601.04189v1`, Remark 13.2), the degree-`10` Corollary 3.6 quotient
`H₆(s; π, χ)`, and the degree-`15` entire same-twist-class product
`L(s, D(4) × (D(2) ⊗ χ))` (completing Thorner–Zhao Theorem 1.3(3)). -/
def Claim.sixthSymmetric : Prop :=
  ∀ (mode : SixthMode) {ι : Type} {L : ℝ} {m : ℝ → ι → ℝ}
    {x lam : ι → ℝ} {f : ℂ → ℂ},
    1 ≤ L → SixthSystem mode L m x lam f →
    ∀ h : ℝ, 0 ≤ h → h ≤ 1 / (10 ^ 14 * L) → f (-(h : ℂ)) ≠ 0

/-- Explicit real-zero exclusion on `[-1 / (10^14 * L), 0]` on
`MixedTensor.BaseSystem` for two-form `GL₂ × Sym⁵(GL₂)` quotients (degree `12`)
and entire `(π₀ boxtimes π₁) × (D₁(4) ⊗ χ)` products (degree `20`) without
fourth-power separation. -/
def Claim.standardFifth : Prop :=
  ∀ (mode : FifthMode) {ι : Type} {L : ℝ} {m : ℝ → ι → ℝ}
    {x : Fin 2 → ι → ℝ} {g : ι → ℝ} {f : ℂ → ℂ},
    1 ≤ L → StandardFifthSystem mode L m x g f →
    ∀ h : ℝ, 0 ≤ h → h ≤ 1 / (10 ^ 14 * L) → f (-(h : ℂ)) ≠ 0

/-- Explicit real-zero exclusion on `[-1 / (10^14 * L), 0]` on
`TwoFormTakedaBase` for two-form `Sym²(GL₂) × Sym⁵(GL₂)` quotients (degree `18`)
and entire `(D₀(2) boxtimes π₁) × (D₁(4) ⊗ χ)` products (degree `30`) without
fourth-power separation. -/
def Claim.adjointFifth : Prop :=
  ∀ (mode : FifthMode) {ι : Type} {L : ℝ} {m : ℝ → ι → ℝ}
    {x : Fin 2 → ι → ℝ} {b : ι → ℝ} {f : ℂ → ℂ},
    1 ≤ L → AdjointFifthSystem mode L m x b f →
    ∀ h : ℝ, 0 ≤ h → h ≤ 1 / (10 ^ 14 * L) → f (-(h : ℂ)) ≠ 0

end TruthMines.Results.SixthAndFifthTensor
