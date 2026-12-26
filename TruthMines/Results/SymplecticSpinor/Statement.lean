module

public import TruthMines.Results.SymmetricTensor.Statement
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Algebra.Order.Floor.Semiring

/-!
# Zero exclusion for symmetric powers and Maaß adjoints against symplectic spinor lifts

Effective zero-free intervals without exceptional Landau–Siegel zeros for
Rankin–Selberg convolutions against genuine degree-four symplectic parameters
(such as spinor transfers of genus-two Siegel modular cusp forms on
`GSp₄ → GL₄`, whose exterior square splits as `1 ⊞ W₅` by Kim, J. Amer. Math.
Soc. 16 (2003), 139–183, and whose local parameters satisfy `|sᵢ| ≤ 2`
unconditionally by Weissauer, Lecture Notes in Math. 1968 (2009)).

Compare Thorner, IMRN 2025 (arXiv:2404.06482v2), Thorner–Zhao,
arXiv:2601.04189v1, Theorem 1.3 and Proposition 1.1, Zhao,
arXiv:2508.06423v3, and `TruthMines.Results.SymmetricTensor`, where both sides
of every self-dual product are built from `GL₂` symmetric powers or `GL₂ × GL₂`
tensor transfers (`ratio ≤ 2`, where `a⁴` suffices; symplectic spinor parameters
at `M = 2` attain ratio `9/4 > 95/43`, strictly above the `a⁴` ceiling, and
approach ratio `4` at the unitary complementary-series threshold `M = 1 + √2`).

We use the disk coordinate `w = 200 (s - 1)` and pole-cleared representations
from `TruthMines.Results.Fourfold`.

* `Claim.symplecticSpinor` covers all symmetric-power degrees `m ≥ 1`
  (including `m = 1`, the degree-eight `GL₂ × GSp₄` spinor Rankin–Selberg
  L-function) with unbounded real `GL₂` parameters `a` across the full
  sub-threshold symplectic range `0 ≤ M < 1 + √2` (and up to `M ≤ 1 + √2`
  whenever `m ≥ 2`, with fixed moment order `D = 6`).
* `Claim.adjointSpinor` covers the degree-twelve adjoint-by-spinor product
  (`m = 2`) using only `U₁ = V₂(a)` and `U₂ = V₄(a)` (Kim–Shahidi `Sym²` and
  `Sym⁴`, valid for general non-polyhedral `GL₂` Maaß cusp forms over arbitrary
  number fields without higher symmetric powers or the diagonal `Σ × Σ̃` pole).
-/

@[expose] public section
noncomputable section

namespace TruthMines.Results.SymplecticSpinor

open Fourfold SymmetricTensor

variable {ι : Type}

/-- Standard degree-four symplectic spinor trace `s₁ + s₂` of two reciprocal pairs. -/
def spinor (s₁ s₂ : ι → ℝ) (j : ι) : ℝ := s₁ j + s₂ j

/-- Squared degree-four symplectic spinor trace `(s₁ + s₂)²`. -/
def spinorSq (s₁ s₂ : ι → ℝ) (j : ι) : ℝ := (s₁ j + s₂ j) ^ 2

/-- Reduced degree-five exterior-square trace `1 + s₁ s₂` in `Λ²(Σ) = 1 ⊞ W₅`. -/
def exterior (s₁ s₂ : ι → ℝ) (j : ι) : ℝ := 1 + s₁ j * s₂ j

/-- Moment order `D` of the `a²ᴰ` multiplier: fixed at `6` for `m ≥ 2`, and
scaling linearly with `(4 - (max M 2 - (max M 2)⁻¹)²)⁻¹` for `m = 1` as
`M → (1 + √2)⁻`. -/
def degreeOrder (m : ℕ) (M : ℝ) : ℕ :=
  if 2 ≤ m then 6 else ⌈16 / (4 - (max M 2 - (max M 2)⁻¹) ^ 2)⌉₊

/-- Analytic system for `Symᵐ(π) × (Σ ⊗ ξ)` against a degree-four symplectic
parameter pair `(s₁, s₂)` bounded by `M`, with arbitrary real `GL₂` trace `a`. -/
def SpinorSystem (m : ℕ) (M L : ℝ) (μ : ℝ → ι → ℝ)
    (a s₁ s₂ z : ι → ℝ) (f : ℂ → ℂ) : Prop :=
  let D := degreeOrder m M
  (∀ u : ℝ, 0 < u → u ≤ 1 → ∀ j, 0 ≤ μ u j) ∧
  (∀ j, |s₁ j| ≤ M ∧ |s₂ j| ≤ M) ∧
  (∀ j, z j ^ 2 ≤ P m a j * spinorSq s₁ s₂ j) ∧
  Represents L μ z 0 f ∧
  Companion L μ (spinorSq s₁ s₂) 1 ∧
  (∀ k ≤ 2 * m + 8 * D + 2,
    Companion (L / ((m + 1 : ℝ) * D)) μ (U a k) (if k = 0 then 1 else 0)) ∧
  ∀ k ≤ m + D,
    Companion (L / ((m + 1 : ℝ) * D)) μ (exterior s₁ s₂ * U a k) 0

/-- Uniform zero exclusion for `Symᵐ(π) × (Σ ⊗ ξ)` across all `m ≥ 1` up to the
sharp complementary-series boundary `M < 1 + √2` (and including `M = 1 + √2`
for all `m ≥ 2`). -/
def Claim.symplecticSpinor : Prop :=
  ∀ {ι : Type} {m : ℕ} {M L : ℝ} {μ : ℝ → ι → ℝ}
    {a s₁ s₂ z : ι → ℝ} {f : ℂ → ℂ},
    1 ≤ m → 0 ≤ M → M ≤ 1 + √2 → (M < 1 + √2 ∨ 2 ≤ m) → 1 ≤ L →
    SpinorSystem m M L μ a s₁ s₂ z f →
    ∀ h : ℝ, 0 ≤ h → h ≤ 1 / ((16 : ℝ) ^ (2 * degreeOrder m M + 12) * L) →
      f (-(h : ℂ)) ≠ 0

/-- Diagonal-free analytic system for `Ad(π) × (Σ ⊗ ξ)` requiring only the second
and fourth symmetric powers `U₁, U₂` (Kim–Shahidi) and unitary twist real parts
`λ ∈ [-1, 1]` (with `λ = 0` at twist-ramified places). -/
def AdjointSystem (L : ℝ) (μ : ℝ → ι → ℝ)
    (a s₁ s₂ lam z₀ z₁ z₂ : ι → ℝ) (f : ℂ → ℂ) : Prop :=
  (∀ u : ℝ, 0 < u → u ≤ 1 → ∀ j, 0 ≤ μ u j) ∧
  (∀ j, |s₁ j| ≤ 2 ∧ |s₂ j| ≤ 2) ∧
  (∀ j, |lam j| ≤ 1) ∧
  (∀ j, z₀ j = lam j * spinor s₁ s₂ j ∧
        z₁ j = lam j * U a 1 j * spinor s₁ s₂ j ∧
        z₂ j = lam j * U a 2 j * spinor s₁ s₂ j) ∧
  Represents L μ z₁ 0 f ∧
  Companion L μ 1 1 ∧
  Companion L μ (U a 1) 0 ∧
  Companion L μ (U a 2) 0 ∧
  Companion L μ z₀ 0 ∧
  Companion L μ z₂ 0 ∧
  Companion L μ (exterior s₁ s₂) 0 ∧
  Companion L μ (exterior s₁ s₂ * U a 1) 0 ∧
  Companion L μ (exterior s₁ s₂ * U a 2) 0

/-- Effective zero-free interval for `Ad(π) × (Σ ⊗ ξ)` using only `Sym²` and
`Sym⁴` on the `GL₂` side and no diagonal `Σ × Σ̃` pole. -/
def Claim.adjointSpinor : Prop :=
  ∀ {ι : Type} {L : ℝ} {μ : ℝ → ι → ℝ}
    {a s₁ s₂ lam z₀ z₁ z₂ : ι → ℝ} {f : ℂ → ℂ},
    1 ≤ L → AdjointSystem L μ a s₁ s₂ lam z₀ z₁ z₂ f →
    ∀ h : ℝ, 0 ≤ h → h ≤ 1 / (10 ^ 14 * L) → f (-(h : ℂ)) ≠ 0

end TruthMines.Results.SymplecticSpinor
