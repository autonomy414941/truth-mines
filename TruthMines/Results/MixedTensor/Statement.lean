module

public import TruthMines.Core.NumberTheory.Analytic.DirichletZeros.EulerHalfDisk
public import TruthMines.Core.NumberTheory.Automorphic.RankinSelberg.GL2TracePolynomials

/-!
# Zero-free intervals without Landau–Siegel exceptions for mixed symmetric-power tensor products

Logarithmic zero-free intervals near the Euler boundary, without an exceptional
real zero, for mixed Rankin–Selberg products built from the unconditionally
modular symmetric-power and tensor transfers on `GL₂`: standard `πᵢ`,
normalized adjoint `Dᵢ(2) = Sym²(πᵢ) ⊗ ωᵢ⁻¹`, normalized cube
`Dᵢ(3) = Sym³(πᵢ) ⊗ ωᵢ⁻¹`, normalized fourth power `Dᵢ(4) = Sym⁴(πᵢ) ⊗ ωᵢ⁻²`
(Gelbart–Jacquet, Kim–Shahidi, and Kim), Ramakrishnan's `GL₂ × GL₂ → GL₄`
transfer `πᵢ boxtimes πₖ`, and Kim–Shahidi's `GL₂ × GL₃ → GL₆` transfer
`πᵢ boxtimes Dₖ(2)`.

Using the disk coordinate `w = 200 (s - 1)` and the pole-cleared logarithmic-
derivative representation framework of `TruthMines.Results.Fourfold` (with
arbitrary label type `ι`, arbitrary nonnegative common weights `m`, and
unbounded nonnegative squared two-dimensional traces `xᵢ ≥ 0`, requiring
neither temperedness nor regular algebraicity), this module specifies four
per-family zero-exclusion claims across seven configurations (`MixedKind`):

1. **`Claim.twoQuarticCoincident` (degree `15`, explicit constant `1 / (10^14 * L)`)**:
   resolves for twist-inequivalent non-polyhedral `GL₂` cusp forms the residual
   fourth-power coincidence case `D₀(4) = D₁(4)` left open in Thorner–Zhao
   (`arXiv:2601.04189v1`, Theorem 1.3(3) and normalized Theorem 13.1).
   This does not settle the same-twist-class `Sym⁶` issue in their Remark 13.2;
2. **`Claim.tripleCubic` (degrees `16` and `24`)**: uniform existence of `c > 0`
   excluding real zeros on `[-c / L, 0]` for
   `L(s, (π₀ boxtimes D₁(r)) × (D₂(3) ⊗ χ))` (`r ∈ {1, 2}`), extending
   Thorner–Zhao (`arXiv:2601.04189v1`, Theorem 1.3(1)) without fourth-power
   separation;
3. **`Claim.tripleQuartic` (degrees `20` and `30`)**: uniform existence of `c > 0`
   excluding real zeros on `[-c / L, 0]` for
   `L(s, (π₀ boxtimes D₁(r)) × (D₂(4) ⊗ χ))` (`r ∈ {1, 2}`), without fourth-power
   separation; and
4. **`Claim.fourMixed` (degrees `24` and `36`)**: uniform existence of `c > 0`
   excluding real zeros on `[-c / L, 0]` for
   `L(s, (π₀ boxtimes D₂(r)) × (π₁ boxtimes D₃(2) ⊗ χ))` (`r ∈ {1, 2}`), without
   fourth-power separation.
-/

@[expose] public section
noncomputable section

namespace TruthMines.Results.MixedTensor

open TruthMines.Core.NumberTheory.Analytic.EulerHalfDisk TruthMines.Core.NumberTheory.Automorphic.RankinSelberg.GL2Trace

variable {ι : Type}

/-- Two-power equality of normalized fourth symmetric powers (`i ∼₄ p`),
recording equality of `Dᵢ(4)` traces at both the prime power and its square
(compare `Fourfold.Coincident`). -/
def CoincidentPair (u v : ι → ℝ) : Prop :=
  fourth u = fourth v ∧ fourth (doubled u) = fourth (doubled v)

/-- Choice between a standard degree-two factor (`r = 1`, squared trace `x`)
and a normalized adjoint degree-three factor (`r = 2`, squared trace `(x - 1)²`). -/
inductive FactorType : Type
  | standard
  | adjoint
  deriving DecidableEq

/-- Squared absolute trace `Y(1) = x` or `Y(2) = (x - 1)²` of a `FactorType`. -/
def FactorType.sqTrace : FactorType → (ι → ℝ) → ι → ℝ
  | .standard, u, j => u j
  | .adjoint, u, j => adj u j ^ 2

/-- The seven mixed symmetric-power tensor configurations:
two-factor coincident quartic (`(2, 4)` under `0 ∼₄ 1`),
three-factor cubic (`(1, r, 3)` for `r ∈ {1, 2}`),
three-factor quartic (`(1, r, 4)` for `r ∈ {1, 2}`),
and four-factor mixed (`(1, 1, r, 2)` for `r ∈ {1, 2}`). -/
inductive MixedKind : Type
  | twoQuarticCoincident
  | tripleCubic (second : FactorType)
  | tripleQuartic (second : FactorType)
  | fourMixed (third : FactorType)
  deriving DecidableEq

/-- Number of independent `GL₂` input forms in each configuration. -/
abbrev MixedKind.arity : MixedKind → ℕ
  | .twoQuarticCoincident => 2
  | .tripleCubic _ => 3
  | .tripleQuartic _ => 3
  | .fourMixed _ => 4

/-- Upper bound `P(x)` on `t²` from the unramified unitary parameter inequality. -/
def MixedKind.boundTrace : (k : MixedKind) → (Fin k.arity → ι → ℝ) → ι → ℝ
  | .twoQuarticCoincident, x, j => adj (x 0) j ^ 2 * fourth (x 1) j ^ 2
  | .tripleCubic r, x, j => x 0 j * r.sqTrace (x 1) j * x 2 j
  | .tripleQuartic r, x, j => x 0 j * r.sqTrace (x 1) j
  | .fourMixed r, x, j => x 0 j * x 1 j * r.sqTrace (x 2) j * adj (x 3) j ^ 2

/-- Target unramified trace represented by `f`. -/
def MixedKind.targetTrace : (k : MixedKind) → (Fin k.arity → ι → ℝ) → (ι → ℝ) → ι → ℝ
  | .twoQuarticCoincident, _, t => t
  | .tripleCubic _, x, t => (adj (x 2) - 1) * t
  | .tripleQuartic _, x, t => fourth (x 2) * t
  | .fourMixed _, _, t => t

/-- Configuration-specific pole-zero companions (entire twisted Rankin–Selberg
products of unequal degrees in the three-factor rows) or fourth-power coincidence. -/
def MixedKind.extra : (k : MixedKind) → ℝ → (ℝ → ι → ℝ) →
    (Fin k.arity → ι → ℝ) → (ι → ℝ) → Prop
  | .twoQuarticCoincident, _, _, x, _ => CoincidentPair (x 0) (x 1)
  | .tripleCubic _, L, m, _, t => Companion L m t 0
  | .tripleQuartic _, L, m, x, t => Companion L m t 0 ∧ Companion L m (adj (x 2) * t) 0
  | .fourMixed _, _, _, _, _ => True

/-- Universal base companions for `n` pairwise twist-inequivalent non-polyhedral
`GL₂` cusp forms: incomplete Dedekind zeta (`1`, pole `1`), standard and
pairwise Rankin–Selberg functions of `Dᵢ(2)` and `Dᵢ(4)`, the holomorphic
quotient `L(s, Dᵢ(2) × Dᵢ(4)) / L(s, Dᵢ(4))` of trace `(aᵢ - 1) Bᵢ` (pole `0` by
Thorner–Zhao, `arXiv:2601.04189v1`, Corollary 3.6), and for each pair `i < p`
either pole-free separation of `Dᵢ(4) × Dₚ(4)` or two-power coincidence `i ∼₄ p`. -/
def BaseSystem {n : ℕ} (L : ℝ) (m : ℝ → ι → ℝ) (x : Fin n → ι → ℝ) : Prop :=
  (∀ u : ℝ, 0 < u → u ≤ 1 → ∀ j, 0 ≤ m u j) ∧
  (∀ i j, 0 ≤ x i j) ∧
  Companion L m 1 1 ∧
  (∀ i, Companion L m (adj (x i)) 0) ∧
  (∀ i, Companion L m (fourth (x i)) 0) ∧
  (∀ i, Companion L m (fourth (x i) * fourth (x i)) 1) ∧
  (∀ i, Companion L m ((adj (x i) - 1) * fourth (x i)) 0) ∧
  (∀ i p, Companion L m (adj (x i) * fourth (x p)) 0) ∧
  (∀ i p, i < p → Companion L m (adj (x i) * adj (x p)) 0) ∧
  (∀ i p, i < p →
    Companion L m (fourth (x i) * fourth (x p)) 0 ∨ CoincidentPair (x i) (x p))

/-- Complete analytic trace system for a mixed symmetric-power tensor product. -/
def MixedSystem (k : MixedKind) (L : ℝ) (m : ℝ → ι → ℝ)
    (x : Fin k.arity → ι → ℝ) (t : ι → ℝ) (f : ℂ → ℂ) : Prop :=
  BaseSystem L m x ∧
  (∀ j, t j ^ 2 ≤ k.boundTrace x j) ∧
  k.extra L m x t ∧
  Represents L m (k.targetTrace x t) 0 f

/-- Explicit real-zero exclusion on `[-1 / (10^14 * L), 0]` for the degree-`15`
coincident-quartic product `(D₀(2), D₁(4))` under `CoincidentPair (x 0) (x 1)`. -/
def Claim.twoQuarticCoincident : Prop :=
  ∀ {ι : Type} {L : ℝ} {m : ℝ → ι → ℝ}
    {x : Fin 2 → ι → ℝ} {t : ι → ℝ} {f : ℂ → ℂ},
    1 ≤ L → MixedSystem .twoQuarticCoincident L m x t f →
    ∀ h : ℝ, 0 ≤ h → h ≤ 1 / (10 ^ 14 * L) → f (-(h : ℂ)) ≠ 0

/-- Uniform real-zero exclusion for three-factor cubic mixed tensor products
`(π₀ boxtimes D₁(r)) × (D₂(3) ⊗ χ)` (`r ∈ {1, 2}`, degrees `16` and `24`). -/
def Claim.tripleCubic : Prop :=
  ∃ c : ℝ, 0 < c ∧
    ∀ (r : FactorType) {ι : Type} {L : ℝ} {m : ℝ → ι → ℝ}
      {x : Fin 3 → ι → ℝ} {t : ι → ℝ} {f : ℂ → ℂ},
      1 ≤ L → MixedSystem (.tripleCubic r) L m x t f →
      ∀ h : ℝ, 0 ≤ h → h ≤ c / L → f (-(h : ℂ)) ≠ 0

/-- Uniform real-zero exclusion for three-factor quartic mixed tensor products
`(π₀ boxtimes D₁(r)) × (D₂(4) ⊗ χ)` (`r ∈ {1, 2}`, degrees `20` and `30`). -/
def Claim.tripleQuartic : Prop :=
  ∃ c : ℝ, 0 < c ∧
    ∀ (r : FactorType) {ι : Type} {L : ℝ} {m : ℝ → ι → ℝ}
      {x : Fin 3 → ι → ℝ} {t : ι → ℝ} {f : ℂ → ℂ},
      1 ≤ L → MixedSystem (.tripleQuartic r) L m x t f →
      ∀ h : ℝ, 0 ≤ h → h ≤ c / L → f (-(h : ℂ)) ≠ 0

/-- Uniform real-zero exclusion for four-factor degree-six tensor products
`(π₀ boxtimes D₂(r)) × (π₁ boxtimes D₃(2) ⊗ χ)` (`r ∈ {1, 2}`, degrees `24` and `36`). -/
def Claim.fourMixed : Prop :=
  ∃ c : ℝ, 0 < c ∧
    ∀ (r : FactorType) {ι : Type} {L : ℝ} {m : ℝ → ι → ℝ}
      {x : Fin 4 → ι → ℝ} {t : ι → ℝ} {f : ℂ → ℂ},
      1 ≤ L → MixedSystem (.fourMixed r) L m x t f →
      ∀ h : ℝ, 0 ≤ h → h ≤ c / L → f (-(h : ℂ)) ≠ 0

end TruthMines.Results.MixedTensor
