/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.TripleProductBasic.Statement.Original

/-!
# Unramified GL₃ triple-product basic section on the matrix quotient

This is a local problem from the program of Getz–Gu–Hsu–Leslie,
arXiv:2503.21648v3, §§4.5, 5.2, 6.2, 7 and 10.6. Use the GL₁
auxiliary representation of inverse central character. The target
is the product in (7nA) with no correction factor. The second input
in the middle L-factor of the printed (8) is different.
We specify the Euler factors and measures in explicit matrix and
Iwasawa coordinates. The height for rapid decay is logarithmic.
The theorem solves a local period problem in the program of
Conjecture 4.9. Identification with a Fourier-fixed basic function,
a Schwartz-space transform and global transfer remain open.
-/

@[expose] public section
noncomputable section

namespace TruthMines.Results.TripleProductBasic

open TruthMines.Core.NumberTheory.Arith
open MeasureTheory
open Geometry
open TruthMines.Results.TripleProductBasic.Fourier

namespace Claim

/-- One section for every unramified input at a finite place.
Its squared norm is minimal among all smooth spherical sections
with integral support, the prescribed line character, and the
normalized basic periods on the finite-order Satake locus.
The period formula for the minimizer itself works on the full
Satake torus, including collisions. The squared distance identity
holds even for competitors of infinite norm. Equality forces
pointwise equality on the entire physical model.

The coefficient in the frame is independent of the character scale,
is one on the integral open orbit, and gives full permutation
symmetry. For every logarithmic degree the rapid estimate has
constant one beyond a universal residue threshold. This uses the
sum of shears in the row coordinate. Over 3 the diagonal
coordinate version of (4.2.4) can cost an additional |3|⁻¹ᐟ².

The physical character uses χ. The dual Whittaker and Fourier
characters use the opposite scale. The full matrix period descends
through the unipotent stabilizer for arbitrary choices of central
and scalar-unit representatives. Every raw argument admits a
unique such decomposition. The integrals disintegrate over the
six Core Weil quotients independently of representatives and
right translation. The matrix period gives the exact Euler product
on the stated smaller cone. The reduced integral also converges
after oscillation on a larger cone for every set of flag
representatives. -/
def spherical_triple_product_basic_section : Prop :=
  ∃ cutoff : ℕ → ℝ,
  ∀ (K : Type) [Field K] [NumberField K] (v : FinPlace K),
    let A := unitWeights
    Nonempty (Scale v) ∧ (∃ L, representatives v L) ∧
    ∃ f : Section v, smooth v f ∧ supported v f ∧ spherical v f ∧
      standard v f ∧
      (∀ x, Integrable (onChart v f x) (volume v)) ∧
      ∀ χ : Scale v, ∃ b₀ : Physical v,
        physicalSmooth v b₀ ∧ physicalCompact v b₀ ∧ physicalSupport v b₀ ∧
        physicalRadical v χ b₀ ∧ symmetric v b₀ ∧ covered v b₀ ∧
        physicalRapid v cutoff b₀ ∧ restriction v (normalized v b₀) = f ∧
        squareNorm v (generator v b₀) ≠ ⊤ ∧ torsionTests χ A b₀ ∧
        (∀ c : Physical v, physicalSmooth v c → physicalCompact v c →
          physicalSupport v c → physicalRadical v χ c → torsionTests χ A c →
            squareNorm v (generator v c) =
              squareNorm v (generator v b₀) + squareNorm v (generator v (c-b₀)) ∧
            squareNorm v (generator v b₀) ≤ squareNorm v (generator v c) ∧
            (squareNorm v (generator v c) = squareNorm v (generator v b₀) → c = b₀)) ∧
        let ξ := opposite v χ
        ∀ α : Satake,
          (∃ W : Functions v, unramified v ξ α W ∧ ∀ i, W i 1 = 1) ∧
          (∃ P : Parameters, (∀ i j, P.D i j = (α i j : ℂ)⁻¹) ∧ P.integralCone (rootQ v)) ∧
          ∀ (W : Functions v) (P : Parameters), unramified v ξ α W →
            (∀ i j, P.D i j = (α i j : ℂ)⁻¹) →
            originalFormula P α W A b₀ ∧
            let H := kernel v ξ (normalized v b₀) P α W
            regular v H ∧ descends v H ∧
            ∀ L, representatives v L →
              (P.cone (rootQ v) → P.euler (rootQ v) A ≠ 0 ∧
                HasSum (shellIntegral v id L H) (P.euler (rootQ v) A * ∏ i, W i 1)) ∧
              (P.integralCone (rootQ v) → P.cone (rootQ v) ∧ Summable (shellIntegral v norm L H))

end Claim

end TruthMines.Results.TripleProductBasic
