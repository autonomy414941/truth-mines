module

public import Mathlib.Analysis.Convolution
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Statements for Symmetry Breaking in Green's Autoconvolution Problem

Declares `Density`, `conv`, `selfConv`, `energy`, and `Claim.symmetry_breaking`.
-/

@[expose] public section

noncomputable section

open MeasureTheory

namespace TruthMines.Results.Autoconvolution

/-- A probability density on the interval, extended by zero to the line. -/
def Density (f : ℝ → ℝ) : Prop :=
  Integrable f ∧ (∀ x, 0 ≤ f x) ∧ (∀ x, 1 < |x| → f x = 0) ∧ (∫ x, f x) = 1

/-- Real convolution with respect to Lebesgue measure. -/
def conv (f g : ℝ → ℝ) (x : ℝ) : ℝ := ∫ y, f y * g (x - y)

/-- Autoconvolution on the real line with respect to Lebesgue measure. -/
def selfConv (f : ℝ → ℝ) := conv f f

/-- The `p`-th power of the norm, used only with its integrability condition. -/
def energy (p : ℝ) (f : ℝ → ℝ) : ℝ := ∫ x, selfConv f x ^ p

/-- For every real `p > 2`, a single probability density strictly beats
the entire symmetric class by a positive gap in `p`-th power energy. -/
def Claim.symmetry_breaking : Prop :=
  ∀ (p : ℝ), 2 < p →
    ∃ (f : ℝ → ℝ) (gap : ℝ), Density f ∧ Integrable (fun x => selfConv f x ^ p) ∧
      0 < gap ∧ ∀ g : ℝ → ℝ, Density g → (∀ᵐ x, g (-x) = g x) →
        Integrable (fun x => selfConv g x ^ p) → energy p f + gap ≤ energy p g

end TruthMines.Results.Autoconvolution
