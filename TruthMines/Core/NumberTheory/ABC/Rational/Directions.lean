-- SPDX-License-Identifier: Apache-2.0
-- Adapted from openai/math (commit 0a7d702b) for TruthMines.Core.
-- Modified for Truth Mines. Group the definitions and proofs from
-- Rational.Directions, Rational.ResidualCondition, Rational.ResidualLemma.
module

public import Mathlib.LinearAlgebra.Matrix.Notation
public import TruthMines.Core.NumberTheory.ABC.Rational.Form
public import TruthMines.Core.NumberTheory.ABC.Witt.Defs
public import TruthMines.Core.NumberTheory.ABC.Vanishing.Stability
import Mathlib.Tactic.FinCases

/-!
# The three coordinate systems (§4.5)

In direction `ℓ = 0, 1, 2`, the first coordinate of a pair `(x,y)` is
`x`, `y`, or `x+y`, respectively, and the second coordinate is `y`, `x`, or `y`.
Here `fromDir ℓ` recovers `(x,y)` from those coordinates. This is the matrix
used in the direction hypotheses for the auxiliary polynomial of §3, so
that pulling the polynomial back along it gives a polynomial vanishing
appropriately in the first variable.
-/

@[expose] public section

namespace TruthMines.Core.NumberTheory.ABC.Rational

variable {R : Type*} [Ring R]

/-- Inverse coordinate change: takes the chosen coordinates and returns
the standard coordinates. -/
def fromDir : Fin 3 → Matrix (Fin 2) (Fin 2) R :=
  ![!![1, 0; 0, 1], !![0, 1; 1, 0], !![1, -1; 0, 1]]

theorem fromDir_rightInverse (ℓ : Fin 3) : ∃ d, fromDir (R := R) ℓ * d = 1 := by
  refine ⟨![!![1, 0; 0, 1], !![0, 1; 1, 0], !![1, 1; 0, 1]] ℓ, ?_⟩
  fin_cases ℓ <;> simp [fromDir, Matrix.one_fin_two]

/-- Index of the complementary coordinate in direction `ℓ`. -/
def complementCoord : Fin 3 → Fin 3 := ![1, 0, 1]

/-- Given three ring elements that don't necessarily satisfy the addition
relation, this is the correction that must be added to the `ℓ`th element
to get the correct first coordinate of the pair in direction `ℓ`. -/
def discrepancy (a : Fin 3 → R) (ℓ : Fin 3) : R :=
  if ℓ = 2 then (a 0 + a 1) - a 2 else 0

variable {S T : Type*} [Ring S] [Ring T]

theorem fromDir_corrected (ℓ : Fin 3) (f : R →+* T) (g : S →+* T) (a : Fin 3 → S) :
    ((fromDir ℓ).map f).mulVec
      ![g (a ℓ) + g (discrepancy a ℓ), g (a (complementCoord ℓ))] =
      ![g (a 0), g (a 1)] := by
  funext i
  fin_cases ℓ <;> fin_cases i <;>
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, fromDir, complementCoord, discrepancy]

end TruthMines.Core.NumberTheory.ABC.Rational
end

@[expose] public section
noncomputable section

namespace TruthMines.Core.NumberTheory.ABC.Rational

open MvPolynomial TruthMines.Core.NumberTheory.ABC.Witt

/-- Evaluate an integer polynomial at `U = Z₀^P`, with
`Z₀` the tuple of base slots of the Witt variables. -/
def evalU (p s : ℕ) [NeZero s] {σ : Type} :
    MvPolynomial σ ℤ →+* WP σ s (ZMod p) :=
  eval₂Hom (Int.castRingHom _) fun j => X (j, 0) ^ (p ^ (s - 1))

/-- There is a common polynomial nonvanishing at the target, and,
for each direction `ℓ`, a polynomial representative
`Φ_ℓ = (∏ e, g_{ℓe}(U)^b_e) * R`
of its jets, with controlled degrees on the residual `R`.

Here `z` is the list of integer digit points, indexing the jets.
`p^(s-1)` is called `P` and `T * P` is `D`.
-/
def HasResidual (p s : ℕ) [Fact p.Prime] [NeZero s] {σ ι : Type} {E : ℕ}
    (F : Form σ E) (ε ρ : ℝ) (T : ℕ) (z : ι → σ → ℤ) (iStar : ι) : Prop :=
  let P := (p : ℝ) ^ (s - 1)
  let zw (i : ι) (j : σ) : W p s (ZMod p) := z i j
  ∃ Φ : WP σ s (ZMod p), waeval (zw iStar) Φ ≠ 0 ∧
    ∀ ℓ : Fin 3, ∃ R : WP σ s (ZMod p),
      Deg (wt p) ((F.mu ε ℓ * T - ∑ e, (quota ε T e : ℝ) * F.n ℓ e) * P) R ∧
      Deg (energy p) (((s : ℝ) - 1) * (T * P)) R ∧
      ∀ i, Jet (zw i) (ρ * (T * P))
        Φ ((∏ e, evalU p s (F.g ℓ e) ^ quota ε T e) * R)

end TruthMines.Core.NumberTheory.ABC.Rational
end
end

/-!
# Three polynomial representatives of one jet

The transfer step (§4.5) from an auxiliary polynomial as in §3
to `HasResidual`. We don't need positivity or smallness of ε here,
only that the jet length lost in translation is sufficiently small
relative to the allowance for reducing the multiplicity budget:
`s * ρ ≤ ε / 2`.
-/

@[expose] public section

namespace TruthMines.Core.NumberTheory.ABC.Rational

open MvPolynomial TruthMines.Core.NumberTheory.ABC.Witt Vanishing

/-- Given an auxiliary polynomial nonzero at the pair of values
at the target, produce the residuals `HasResidual`.
The three polynomials need only satisfy the addition relation at
the label points. The matrices `fromDir` are the three coordinate
changes used to pose the vanishing conditions on the auxiliary
polynomial in §3. -/
def ResidualLemma : Prop :=
  ∀ {p s : ℕ} [Fact p.Prime] [NeZero s] {ε ρ : ℝ}, (s : ℝ) * ρ ≤ ε / 2 →
    ∀ {σ ι : Type} {E T : ℕ} (F : Form σ E), E < p →
    ∀ {z : ι → σ → ℤ} {iStar : ι},
      (∀ i, eval (z i) (F.a 0) + eval (z i) (F.a 1) = eval (z i) (F.a 2)) →
    ∀ {f : WP (Fin 2) s (ZMod p)},
      TargetGood (p := p) ε (T * (p : ℝ) ^ (s - 1)) fromDir f →
      waeval (p := p) (A := ZMod p)
        ![eval (z iStar) (F.a 0), eval (z iStar) (F.a 1)] f ≠ 0 →
      HasResidual p s F ε ρ T z iStar

end TruthMines.Core.NumberTheory.ABC.Rational
