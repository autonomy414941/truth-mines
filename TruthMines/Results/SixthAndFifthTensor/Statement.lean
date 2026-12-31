module

public import TruthMines.Core.NumberTheory.Analytic.DirichletZeros.EulerHalfDisk
public import TruthMines.Core.NumberTheory.Automorphic.RankinSelberg.GL2TracePolynomials
public import TruthMines.Results.MixedTensor.Statement

/-!
# Zero-free intervals without Landau–Siegel exceptions for sixth symmetric-power and two-form fifth-power trace systems

Logarithmic zero-free intervals near the Euler boundary, without an exceptional
real zero, obtained by augmenting `TruthMines.Results.MixedTensor.BaseSystem`
with the unramified trace `eighthQuot` (`1 + Dᵢ(4) + Dᵢ(8)`) of Takeda's
twisted symmetric-square L-function (`Math. Z.` 281 (2015), Theorem 7.1; cited as
Theorem 3.5 in Thorner–Zhao, `arXiv:2601.04189v1`) applied to Kim's fifth-rank
normalized fourth symmetric power `Dᵢ(4) = Sym⁴(πᵢ) ⊗ ωᵢ⁻² ∈ ℱ₅` of a
cuspidal `GL₂` automorphic representation `πᵢ` not of solvable polyhedral
type over a number field `F` (with central characters normalized to be
trivial on the diagonally embedded `ℝ_{>0}`, so that poles of `GL₁`-twists occur only at `s = 1`, i.e.
`w = 0`, never at shifted imaginary points inside `closedBall 1 12`).

In the `TruthMines.Results.Fourfold` disk coordinate `w = 200 (s - 1)` with
disk growth budget `L ≥ 1` (requiring neither Ramanujan–Petersson temperedness
nor regular algebraicity), the systems below model **entire** Rankin–Selberg
products, with the `Regular` and logarithmic-derivative conditions stated explicitly,
yielding explicit `[-1 / (10^14 * L), 0]` real-zero exclusion in `w`:

1. **`Claim.sixthSymmetric` (degree `15`, explicit width `1 / (10^14 * L)`)**:
   excludes real zeros on `[-1 / (10^14 * L), 0]` for the entire same-twist-class
   product `L(s, D(4) × (D(2) ⊗ χ))` across all three exhaustive branches for an
   `ℝ_{>0}`-normalized unitary character `χ ∈ ℱ₁`:
   (a) untwisted `χ = 1` (`lam ≡ 1`, pole budget `2/3`);
   (b) pole-free Takeda twist (`χ ≠ 1` with `D(4) ⊗ χ ≠ D(4)`, covering every
       nontrivial quadratic twist `χ² = 1` as well as `χ⁵ = 1, χ ≠ 1` with
       `D(4) ⊗ χ ≠ D(4)`, pole budget `2/3`); and
   (c) non-quadratic twist `χ² ≠ 1` (`Re(χ²) = 2 lam² - 1`, covering `χ ≠ 1`
       with `D(4) ⊗ χ = D(4)` where central characters force `χ⁵ = 1`, pole
       budget `3/4`).
   This treats the twist-equivalent case excluded by Thorner–Zhao Theorem
   1.3(3). The third branch is included for completeness: the classical
   zero-free conclusion for nonquadratic twists already follows from their
   Proposition 1.1(8). The new application concerns the trivial and quadratic
   twists outside previously known specializations. The exact divisor factorization
   `L(s, D(4) × (D(2) ⊗ χ)) = L(s, D(2) ⊗ χ) L(s, D(4) ⊗ χ) L(s, π, Sym⁶ ⊗ χ ω_π⁻³)`
   (where `L(s, D(2) ⊗ χ)` and `L(s, D(4) ⊗ χ)` are entire and free of
   exceptional real zeros by Thorner–Zhao Proposition 1.1(2) and Theorem 1.5)
   gives the normalized-character application to Thorner–Zhao Remark 13.2
   (see the README for the external analytic inputs and the imaginary shifts);
2. **`Claim.standardFifth` (degree `20`, explicit width `1 / (10^14 * L)`)**:
   excludes real zeros on `[-1 / (10^14 * L), 0]` on `MixedTensor.BaseSystem`
   (`n = 2`, requiring neither `eighthQuot` nor fourth-power separation) for
   two twist-inequivalent `GL₂` cusp forms `π₀ ≁ π₁` not of solvable polyhedral
   type in the entire `GL₄ × GL₅` product `L(s, (π₀ boxtimes π₁) × (D₁(4) ⊗ χ))`
   (escaping `MixedTensor.BaseSystem` at `n = 3`, where `π₂ ∼ π₁` violates
   pole-free `D₁(2) × D₂(2)`). Via
   `L(s, (π₀ boxtimes π₁) × (D₁(4) ⊗ χ)) = L(s, π₀ × (D₁(3) ⊗ χ)) L(s, π₀ × (π₁, Sym⁵) ⊗ χ ω₁⁻²)`
   the first factor is nonvanishing near 1 by Thorner–Zhao Theorem 12.1
   in the unequal normalized-cube case, or by its factorization into the
   adjoint and fourth-power standard functions in the equality case.
   The classical application thus excludes both real zeros and real poles
   of the degree-`12` `GL₂ × Sym⁵(GL₂)` quotient; and
3. **`Claim.adjointFifth` (degree `30`, explicit width `1 / (10^14 * L)`)**:
   excludes real zeros on `[-1 / (10^14 * L), 0]` on `TakedaBase`
   (`n = 2`, without fourth-power separation) for two twist-inequivalent
   `GL₂` cusp forms `π₀ ≁ π₁`, not of solvable polyhedral type, in the entire
   `GL₆ × GL₅` product
   `L(s, (D₀(2) boxtimes π₁) × (D₁(4) ⊗ χ))` (cuspidal of unequal ranks by
   Thorner–Zhao Theorem 3.7(3)). Via the entire `GL₃ × GL₄` divisor
   `L(s, D₀(2) × (D₁(3) ⊗ χ))`, which has no exceptional real zero by
   Thorner–Zhao Theorem 1.3(1b), this unconditionally excludes both real zeros
   and real poles of the degree-`18` `Sym²(GL₂) × Sym⁵(GL₂)` quotient on a
   common conductor-logarithmic interval.
-/

@[expose] public section
noncomputable section

namespace TruthMines.Results.SixthAndFifthTensor

open TruthMines.Core.NumberTheory.Analytic.EulerHalfDisk TruthMines.Core.NumberTheory.Automorphic.RankinSelberg.GL2Trace MixedTensor

variable {ι : Type}

/-- Reduced cubic factor `V₃(a) / a = x - 2` in `tr(D(3)) = tr(π) (x - 2)`
(with `fourth x - cubicFactor x = x² - 4 x + 3 = V₅(a) / a`). -/
def cubicFactor (x : ι → ℝ) (j : ι) : ℝ := x j - 2

/-- Normalized eighth symmetric-power trace
`V₈(a) = x⁴ - 7 x³ + 15 x² - 10 x + 1`. -/
def eighth (x : ι → ℝ) (j : ι) : ℝ :=
  x j ^ 4 - 7 * x j ^ 3 + 15 * x j ^ 2 - 10 * x j + 1

/-- Unramified trace `1 + fourth x + eighth x = fourth x ^ 2 - (adj x - 1) * fourth x`
of the `Sym²(D(4))` quotient
`𝒬₈(s; π, 1) = L(s, D(4) × D(4)) L(s, D(4)) / L(s, D(2) × D(4))` obtained from
Takeda's twisted symmetric-square L-function on `D(4) ∈ ℱ₅`. -/
def eighthQuot (x : ι → ℝ) (j : ι) : ℝ :=
  1 + fourth x j + eighth x j

/-- Base companion system `MixedTensor.BaseSystem` augmented by Takeda's
pole-`1` `Sym²(Dᵢ(4))` companions `eighthQuot (x i)`. -/
def TakedaBase {n : ℕ} (L : ℝ) (m : ℝ → ι → ℝ) (x : Fin n → ι → ℝ) : Prop :=
  BaseSystem L m x ∧ ∀ i : Fin n, Companion L m (eighthQuot (x i)) 1

/-- Single-form analytic trace system on `TakedaBase` (`n = 1`) for the entire
degree-`15` product `L(s, D(4) × (D(2) ⊗ χ))` (`adj x₀ * fourth x₀ =
adj x₀ + fourth x₀ + V₆(x₀)`), with `lam = Re(χ) ∈ [-1, 1]` satisfying one of
three exhaustive branches for an `ℝ_{>0}`-normalized unitary character `χ`:
untwisted `lam ≡ 1`, pole-free Takeda twist (`χ ≠ 1, D(4) ⊗ χ ≠ D(4)`), or
non-quadratic twist (`χ² ≠ 1`, `Re(χ²) = 2 lam² - 1`). -/
def SixthSystem (L : ℝ) (m : ℝ → ι → ℝ)
    (x : Fin 1 → ι → ℝ) (lam : ι → ℝ) (f : ℂ → ℂ) : Prop :=
  TakedaBase L m x ∧
  (∀ j, |lam j| ≤ 1) ∧
  ((∀ j, lam j = 1) ∨
    (Companion L m lam 0 ∧
     Companion L m (lam * adj (x 0)) 0 ∧
     Companion L m (lam * eighthQuot (x 0)) 0) ∨
    (Companion L m (fun j => 2 * lam j ^ 2 - 1) 0 ∧
     Companion L m (fun j => (2 * lam j ^ 2 - 1) * adj (x 0) j) 0 ∧
     Companion L m (fun j => (2 * lam j ^ 2 - 1) * fourth (x 0) j) 0)) ∧
  Represents L m (lam * (adj (x 0) * fourth (x 0))) 0 f

/-- Two-form analytic trace system on `MixedTensor.BaseSystem` (`n = 2`,
requiring neither `eighthQuot` nor fourth-power separation) for the entire
degree-`20` product `L(s, (π₀ boxtimes π₁) × (D₁(4) ⊗ χ))`, where
`g = Re(χ · tr(π₀) · tr(π₁))` satisfies `g² ≤ x₀ x₁` and pairs with the entire
companions `π₀ × (π₁ ⊗ χ)` and `D₀(4) × ((π₀ boxtimes π₁) ⊗ χ)`. -/
def StandardFifthSystem (L : ℝ) (m : ℝ → ι → ℝ)
    (x : Fin 2 → ι → ℝ) (g : ι → ℝ) (f : ℂ → ℂ) : Prop :=
  BaseSystem L m x ∧
  (∀ j, g j ^ 2 ≤ x 0 j * x 1 j) ∧
  Companion L m g 0 ∧
  Companion L m (fourth (x 0) * g) 0 ∧
  Represents L m (fourth (x 1) * g) 0 f

/-- Two-form analytic trace system on `TakedaBase` (`n = 2`, without
fourth-power separation) for the entire degree-`30` product
`L(s, (D₀(2) boxtimes π₁) × (D₁(4) ⊗ χ))`, where `b = Re(χ · tr(π₁))` satisfies
`b² ≤ x₁` and pairs with the entire unequal-rank companions `π₁`, `D₀(2) × π₁`,
`D₀(4) × π₁`, `D₁(3)`, `D₀(2) × D₁(3)`, `D₀(4) × D₁(3)`, and `D₁(4) × π₁`
(all twisted by `χ`). -/
def AdjointFifthSystem (L : ℝ) (m : ℝ → ι → ℝ)
    (x : Fin 2 → ι → ℝ) (b : ι → ℝ) (f : ℂ → ℂ) : Prop :=
  TakedaBase L m x ∧
  (∀ j, b j ^ 2 ≤ x 1 j) ∧
  Companion L m b 0 ∧
  Companion L m (adj (x 0) * b) 0 ∧
  Companion L m (fourth (x 0) * b) 0 ∧
  Companion L m (cubicFactor (x 1) * b) 0 ∧
  Companion L m (adj (x 0) * cubicFactor (x 1) * b) 0 ∧
  Companion L m (fourth (x 0) * cubicFactor (x 1) * b) 0 ∧
  Companion L m (fourth (x 1) * b) 0 ∧
  Represents L m (adj (x 0) * fourth (x 1) * b) 0 f

/-- Explicit real-zero exclusion on `[-1 / (10^14 * L), 0]` for the entire
degree-`15` same-twist-class product `L(s, D(4) × (D(2) ⊗ χ))` across all three
twist branches (the trace implication used for Theorem 1.3(3) and
Remark 13.2 of Thorner–Zhao in the automorphic application). -/
def Claim.sixthSymmetric : Prop :=
  ∀ {ι : Type} {L : ℝ} {m : ℝ → ι → ℝ}
    {x : Fin 1 → ι → ℝ} {lam : ι → ℝ} {f : ℂ → ℂ},
    1 ≤ L → SixthSystem L m x lam f →
    ∀ h : ℝ, 0 ≤ h → h ≤ 1 / (10 ^ 14 * L) → f (-(h : ℂ)) ≠ 0

/-- Explicit real-zero exclusion on `[-1 / (10^14 * L), 0]` on
`MixedTensor.BaseSystem` for the entire degree-`20` two-form product
`L(s, (π₀ boxtimes π₁) × (D₁(4) ⊗ χ))` without fourth-power separation. -/
def Claim.standardFifth : Prop :=
  ∀ {ι : Type} {L : ℝ} {m : ℝ → ι → ℝ}
    {x : Fin 2 → ι → ℝ} {g : ι → ℝ} {f : ℂ → ℂ},
    1 ≤ L → StandardFifthSystem L m x g f →
    ∀ h : ℝ, 0 ≤ h → h ≤ 1 / (10 ^ 14 * L) → f (-(h : ℂ)) ≠ 0

/-- Explicit real-zero exclusion on `[-1 / (10^14 * L), 0]` on `TakedaBase` for
the entire degree-`30` two-form product
`L(s, (D₀(2) boxtimes π₁) × (D₁(4) ⊗ χ))` without fourth-power separation. -/
def Claim.adjointFifth : Prop :=
  ∀ {ι : Type} {L : ℝ} {m : ℝ → ι → ℝ}
    {x : Fin 2 → ι → ℝ} {b : ι → ℝ} {f : ℂ → ℂ},
    1 ≤ L → AdjointFifthSystem L m x b f →
    ∀ h : ℝ, 0 ≤ h → h ≤ 1 / (10 ^ 14 * L) → f (-(h : ℂ)) ≠ 0

end TruthMines.Results.SixthAndFifthTensor
