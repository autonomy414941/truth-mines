module

/-
Copyright (c) 2026 Truth Mines. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

public import Mathlib.Algebra.ContinuedFractions.Computation.Translations
public import Mathlib.NumberTheory.Real.Irrational
public import Mathlib.Order.LiminfLimsup

/-!
# Statements for the One-Dimensional Dirichlet Spectrum and Origin of the Ray

Defines Gauss-map iterates, regular continued-fraction partial quotients, Dirichlet terms, the
one-dimensional Dirichlet spectrum `𝒟 ∩ ℝ`, and the ray-origin constant `μ`, together with the
open spectral gap `(6008 / 1000, 6011 / 1000)` and improved lower bound `μ ≥ 6011 / 1000`.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Results.OneDimDirichletSpectrum

/-- Repeated Gauss-map iterate `T^n(α)` (`x ↦ (Int.fract x)⁻¹`). For irrational `α`,
`gaussIter α (n + 1) = [a_{n+1}; a_{n+2}, ...]`. -/
noncomputable def gaussIter (α : ℝ) : ℕ → ℝ
  | 0 => α
  | n + 1 => (Int.fract (gaussIter α n))⁻¹

/-- The `n`-th regular continued fraction partial quotient `a_n(α)` for `α : ℝ`. -/
noncomputable def cfDigit (α : ℝ) (n : ℕ) : ℕ :=
  Int.toNat ⌊gaussIter α n⌋

/-- Finite regular continued fraction evaluation `[a₀; a₁, ..., aₖ]` on `List ℕ`. -/
def evalFinCF : List ℕ → ℚ
  | [] => 0
  | [a] => (a : ℚ)
  | a :: b :: t => (a : ℚ) + (evalFinCF (b :: t))⁻¹

/-- Backward finite continued fraction `[a_n; a_{n-1}, ..., a_1]` (`0` when `n = 0`). -/
noncomputable def cfBack (α : ℝ) (n : ℕ) : ℚ :=
  evalFinCF ((List.range n).reverse.map (fun k => cfDigit α (k + 1)))

/-- The `n`-th Dirichlet term `d_n(α) := [a_n; a_{n-1}, ..., a_1] * [a_{n+1}; a_{n+2}, ...]`. -/
noncomputable def dirichletTerm (α : ℝ) (n : ℕ) : ℝ :=
  (cfBack α n : ℝ) * gaussIter α (n + 1)

/-- The Dirichlet value `d(α) := limsup_{n → ∞} d_n(α)` in `EReal` (so unbounded partial
quotients yield `⊤`, never `0`). -/
noncomputable def dirichletValue (α : ℝ) : EReal :=
  Filter.limsup (fun n => (dirichletTerm α n : EReal)) Filter.atTop

/-- The finite part of the one-dimensional Dirichlet spectrum `𝒟 ∩ ℝ := { d(α) ∈ ℝ | α ∈ ℝ \ ℚ }`. -/
def dirichletSpectrum : Set ℝ :=
  { d : ℝ | ∃ α : ℝ, Irrational α ∧ dirichletValue α = (d : EReal) }

/-- The origin of the ray contained in `𝒟`: `μ := inf { R : [R, +∞) ⊆ 𝒟 }`. -/
noncomputable def dirichletRayOrigin : ℝ :=
  sInf { R : ℝ | Set.Ici R ⊆ dirichletSpectrum }

/-- **Open Spectral Gap `(6.008, 6.011)` and Improved Lower Bound `μ ≥ 6.011` on the Origin
of the Ray in the One-Dimensional Dirichlet Spectrum**. -/
def Claim.oneDimDirichletSpectrumGapAndRayOrigin6011_proved : Prop :=
  dirichletSpectrum ∩ Set.Ioo (6008 / 1000 : ℝ) (6011 / 1000 : ℝ) = ∅ ∧
    { R : ℝ | Set.Ici R ⊆ dirichletSpectrum }.Nonempty ∧
    (6011 / 1000 : ℝ) ≤ dirichletRayOrigin

end TruthMines.Results.OneDimDirichletSpectrum
