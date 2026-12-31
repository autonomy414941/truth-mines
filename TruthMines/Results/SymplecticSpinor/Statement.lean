module

public import TruthMines.Results.SymmetricTensor.Statement
public import TruthMines.Core.NumberTheory.Analytic.DirichletZeros.EulerHalfDisk

/-!
# Zero exclusion for symmetric powers and Maaß adjoints against symplectic spinor lifts

Effective zero-free intervals without exceptional Landau–Siegel zeros for
Rankin–Selberg convolutions against genuine degree-four tempered symplectic
parameters of trivial symplectic multiplier (such as spinor transfers of
full-level non-Saito–Kurokawa holomorphic genus-two Siegel cuspidal Hecke
eigenforms on `Sp₄(ℤ)` by Pitale–Saha–Schmidt, Math. Ann. 360 (2014), 625–667,
or general-level non-CAP, non-endoscopic cuspidal `GSp₄` eigenforms of trivial
central character, whose exterior square splits as `1 ⊞ W₅` by Kim, J. Amer.
Math. Soc. 16 (2003), 139–183, and whose unramified reciprocal-pair traces
satisfy `|sᵢ| ≤ 2` at every prime power by Weissauer, Lecture Notes in Math.
1968 (2009)).

Compare Thorner, IMRN 2025 (arXiv:2404.06482v2), Thorner–Zhao,
arXiv:2601.04189v1, Proposition 1.1 and Theorem 1.3, Zhao,
arXiv:2508.06423v3, and `TruthMines.Results.SymmetricTensor`, where every
self-dual product without an exceptional zero has both factors built from
`GL₂` symmetric powers or `GL₂ × GL₂` tensor transfers (`(2 - A) Q ≤ 4`,
ratio `2`). Tempered symplectic spinor parameters satisfy the sharp cubic
envelope `4 (3 - 2 w) Q ≤ 27` (ratio `9/4 = 2.25`), which strictly exceeds the
`20/9` Cauchy–Schwarz ceiling of any `a⁴` multiplier at `m = 1` and is handled
uniformly across all `m ≥ 1` using `a⁶` and a six-character square.

We use the disk coordinate `w = 200 (s - 1)` and pole-cleared representations
from the shared Core Euler-half-disk estimates.

* `Claim.symplecticSpinor` covers all symmetric-power degrees `m ≥ 1`
  (including `m = 1`, Furusawa's degree-eight `GL₂ × GSp₄` spinor
  Rankin–Selberg L-function) with unbounded real `GL₂` traces `a`, requiring
  even symmetric powers only through `U_{2m+14}` and `W₅`-products through
  `U_{m+3}` at budget `L / (m + 1)`.
* `Claim.adjointSpinor` covers the degree-twelve adjoint-by-spinor product
  using only `U₁ = V₂(a)` and `U₂ = V₄(a)` (Gelbart–Jacquet `Sym²` and Kim
  `Sym⁴`, valid for general non-polyhedral `GL₂` Maaß cusp forms without higher
  symmetric powers or the diagonal `Σ × Σ̃` pole).
-/

@[expose] public section
noncomputable section

namespace TruthMines.Results.SymplecticSpinor

open TruthMines.Core.NumberTheory.Analytic.EulerHalfDisk SymmetricTensor

variable {ι : Type}

/-- Standard degree-four symplectic spinor trace `s₁ + s₂` of two reciprocal pairs. -/
def spinor (s₁ s₂ : ι → ℝ) (j : ι) : ℝ := s₁ j + s₂ j

/-- Squared degree-four symplectic spinor trace `(s₁ + s₂)²`. -/
def spinorSq (s₁ s₂ : ι → ℝ) (j : ι) : ℝ := (s₁ j + s₂ j) ^ 2

/-- Reduced degree-five exterior-square trace `1 + s₁ s₂` in `Λ²(Σ) = 1 ⊞ W₅`. -/
def exterior (s₁ s₂ : ι → ℝ) (j : ι) : ℝ := 1 + s₁ j * s₂ j

/-- Analytic system for `Symᵐ(π) × (Σ ⊗ ξ)` against a tempered degree-four
symplectic parameter pair `(s₁, s₂)`, with arbitrary real `GL₂` trace `a`. -/
def SpinorSystem (m : ℕ) (L : ℝ) (μ : ℝ → ι → ℝ)
    (a s₁ s₂ z : ι → ℝ) (f : ℂ → ℂ) : Prop :=
  (∀ u : ℝ, 0 < u → u ≤ 1 → ∀ j, 0 ≤ μ u j) ∧
  (∀ j, |s₁ j| ≤ 2 ∧ |s₂ j| ≤ 2) ∧
  (∀ j, z j ^ 2 ≤ P m a j * spinorSq s₁ s₂ j) ∧
  Represents L μ z 0 f ∧
  Companion L μ (spinorSq s₁ s₂) 1 ∧
  (∀ k ≤ 2 * m + 14,
    Companion (L / (m + 1)) μ (U a k) (if k = 0 then 1 else 0)) ∧
  ∀ k ≤ m + 3,
    Companion (L / (m + 1)) μ (exterior s₁ s₂ * U a k) 0

/-- Uniform zero exclusion for `Symᵐ(π) × (Σ ⊗ ξ)` across every degree `m ≥ 1`. -/
def Claim.symplecticSpinor : Prop :=
  ∀ {ι : Type} {m : ℕ} {L : ℝ} {μ : ℝ → ι → ℝ}
    {a s₁ s₂ z : ι → ℝ} {f : ℂ → ℂ},
    1 ≤ m → 1 ≤ L → SpinorSystem m L μ a s₁ s₂ z f →
    ∀ h : ℝ, 0 ≤ h → h ≤ 1 / (10 ^ 18 * L) → f (-(h : ℂ)) ≠ 0

/-- Diagonal-free analytic system for `Ad(π) × (Σ ⊗ ξ)` requiring only the second
and fourth symmetric powers `U₁, U₂` and unitary twist real parts `lam ∈ [-1, 1]`
(with `lam = 0` at twist-ramified places). -/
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
