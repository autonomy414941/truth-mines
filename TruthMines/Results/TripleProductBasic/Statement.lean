/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.TripleProductBasic.Statement.Physical

/-!
# Unramified GL₃ triple-product basic section on the matrix quotient

This is a local problem from the program of Getz–Gu–Hsu–Leslie,
arXiv:2503.21648v3, §§4.5, 5.2, 6.2, 7 and 10.6. Use the GL₁
auxiliary representation of inverse central character. The target
is the product in (7nA) with no correction factor. The second input
in the middle L-factor of the printed (8) is different. The precise
Euler factors and measures here are part of the statement.
-/

@[expose] public section
noncomputable section

namespace TruthMines.Results.TripleProductBasic

open TruthMines.Core.NumberTheory.Arith
open MeasureTheory
open Geometry

namespace Claim

/-- At every finite place one spherical section works for all three
sets of Satake roots and all four arguments. The scalar in the row
frame is independent of the character scale. It is normalized on
the integral open orbit and satisfies a quantitative decay bound.
For every logarithmic degree the physical estimate against the spherical
average has constant one beyond a universal residue threshold.
All supported points have frames, and all such frames satisfy
the estimate. The section respects every symmetry of its weights.
The physical character uses χ. The dual Whittaker and Fourier
characters use the opposite scale. For any representatives of the flag
quotient the integral gives the exact Euler product, with absolute convergence before
oscillation on the smaller cone. Set a and b identically one for
the complete product, or both zero for the pure degree-27 factor. -/
def spherical_triple_product_basic_section : Prop :=
  ∃ cutoff : ℕ → ℝ,
  ∀ (K : Type) [Field K] [NumberField K] (v : FinPlace K)
    (a b : B → ℂ) (ha : ∀ i, ‖a i‖ ≤ 1) (hb : ∀ i, ‖b i‖ ≤ 1),
    let A : Weights := ⟨a,b,ha,hb⟩
    Nonempty (Scale v) ∧ (∃ L, representatives v L) ∧
    ∃ f : Section v, smooth v f ∧ supported v f ∧ spherical v f ∧
      standard v f ∧ decay v f ∧
      (∀ x, Integrable (onChart v f x) (volume v)) ∧
      ∀ χ : Scale v, ∃ b₀ : Physical v,
        physicalSmooth v b₀ ∧ physicalCompact v b₀ ∧ physicalSupport v b₀ ∧
        physicalRadical v χ b₀ ∧ symmetric v A b₀ ∧ covered v b₀ ∧
        physicalRapid v cutoff b₀ ∧ restriction v (normalized v b₀) = f ∧
        let ξ := opposite v χ
        ∀ α : Satake,
          (∃ W : Functions v, unramified v ξ α W ∧ ∀ i, W i 1 = 1) ∧
          (∃ P : Parameters, (∀ i j, P.D i j = (α i j : ℂ)⁻¹) ∧ P.integralCone (rootQ v)) ∧
          ∀ (W : Functions v) (P : Parameters), unramified v ξ α W →
            (∀ i j, P.D i j = (α i j : ℂ)⁻¹) →
            let H := kernel v ξ (normalized v b₀) P α W
            regular v H ∧ descends v H ∧
            ∀ L, representatives v L →
              (P.cone (rootQ v) → P.euler (rootQ v) A ≠ 0 ∧
                HasSum (shellIntegral v id L H) (P.euler (rootQ v) A * ∏ i, W i 1)) ∧
              (P.integralCone (rootQ v) → P.cone (rootQ v) ∧ Summable (shellIntegral v norm L H))

end Claim

end TruthMines.Results.TripleProductBasic
