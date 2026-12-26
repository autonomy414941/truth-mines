module

public import TruthMines.Core.NumberTheory.Sieve.MaynardVariational
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Statements for Twin Prime Active-Tube and Simplex Bounds

Defines the Polymath `ε`-enlarged Maynard–Tao variational constant `enlargedMaynardConstant`,
the standard simplex integral operator `maynardSimplexOp`, the `(k - 1)`-dimensional
boundary-defect operator `boundaryDefectOp`, and the active-tube lift `activeTubeTerm` /
`activeTubeLift`, together with the five settled variational claims.
-/

set_option autoImplicit false

@[expose] public section

open scoped BigOperators
open MeasureTheory
open TruthMines.Core.NumberTheory.Sieve

namespace TruthMines.Results.TwinPrimeActiveTubeBounds

/-- Polymath `ε`-enlarged Maynard-Tao variational constant
`M_{k+1, ε} = sup { (∑_i J_{i, 1-ε}(F)) / I_{k+1, 1+ε}(F) : F admissible on (1+ε) • R_{k+1} }`. -/
noncomputable def enlargedMaynardConstant (k : ℕ) (eps : ℝ) : ℝ :=
  sSup {r : ℝ | ∃ F : (Fin (k + 1) → ℝ) → ℝ,
    IsAdmissibleSimplexTest (k + 1) (1 + eps) F ∧
      r = totalTruncatedMarginalEnergy eps F / simplexEnergy (k + 1) (1 + eps) F}

/-- The standard Maynard-Tao integral operator
`(L_{m+1} φ)(u) = ∑_{j=1}^{m+1} ∫_0^{1 - S_{-j}(u)} φ(insertNth j w u_{-j}) dw` on `R_{m+1}`. -/
noncomputable def maynardSimplexOp {m : ℕ}
    (φ : (Fin (m + 1) → ℝ) → ℝ) (u : Fin (m + 1) → ℝ) : ℝ :=
  ∑ j : Fin (m + 1), marginalFiberIntegral 1 j φ (deletedCoord j u)

/-- The `(m + 1)`-dimensional boundary-defect operator
`(A_{m+2} φ)(u) = (1 + ∑_j u_j) φ(u) - (L_{m+1} φ)(u)` on `R_{m+1}` governing `M_{m+2, ε}`
in the active-tube regime `δ = 1 - ε`. -/
noncomputable def boundaryDefectOp {m : ℕ}
    (φ : (Fin (m + 1) → ℝ) → ℝ) (u : Fin (m + 1) → ℝ) : ℝ :=
  (1 + ∑ j : Fin (m + 1), u j) * φ u - maynardSimplexOp φ u

/-- Single-coordinate rescaled active-tube summand `φ(t_{-i} / δ) · 1_{S_{-i}(t) ≤ δ}`. -/
noncomputable def activeTubeTerm {m : ℕ} (delta : ℝ)
    (φ : (Fin (m + 1) → ℝ) → ℝ) (i : Fin (m + 2)) (t : Fin (m + 2) → ℝ) : ℝ :=
  if deletedSum i t ≤ delta then φ (fun j => deletedCoord i t j / delta) else 0

/-- Active-tube lift `F_φ(t) = ∑_{i=1}^{m+2} φ(t_{-i} / δ) · 1_{S_{-i}(t) ≤ δ}` supported on
`(2 - δ) • R_{m+2} = (1 + ε) • R_{m+2}` for `δ = 1 - ε`. -/
noncomputable def activeTubeLift {m : ℕ} (delta : ℝ)
    (φ : (Fin (m + 1) → ℝ) → ℝ) (t : Fin (m + 2) → ℝ) : ℝ :=
  (dilatedSimplex (m + 2) (2 - delta)).indicator
    (fun x => ∑ i : Fin (m + 2), activeTubeTerm delta φ i x) t

/-- **Universal `k = 3` Enlarged-Simplex Parity Ceiling Across All `0 ≤ ε < 1`**. -/
def Claim.enlargedMaynardThreeUniversalCeiling : Prop :=
  ∀ eps : ℝ, 0 ≤ eps → eps < 1 →
    enlargedMaynardConstant 2 eps ≤ 2 - (1 - eps) / 10 ∧
      enlargedMaynardConstant 2 eps < 2

/-- **Improved Active-Tube Lower Bound on `M_{3, ε}` (`1.944528… > 1.91726`)**. -/
def Claim.enlargedMaynardThreeRecordLowerBound : Prop :=
  (∀ eps : ℝ, (1 : ℝ) / 3 ≤ eps → eps < 1 →
    2 - ((48253040149 : ℝ) / 438791723898) * (1 - eps) ≤ enlargedMaynardConstant 2 eps) ∧
    ((21973171 : ℝ) / 11300000) ≤ enlargedMaynardConstant 2 ((56 : ℝ) / 113) ∧
    ((95863 : ℝ) / 50000) < (21973171 : ℝ) / 11300000

/-- **Exact `k = 3 → 4` Parity-Threshold Sign Flip and Improved Lower Bound on `M_{4, ε}`
(`2.0722 > 2.05411`)**. -/
def Claim.enlargedMaynardFourParityCrossingAndRecord : Prop :=
  (∀ eps : ℝ, (1 : ℝ) / 3 ≤ eps → eps < 1 →
    2 + ((16278278572637 : ℝ) / 150264146243312) * (1 - eps) ≤ enlargedMaynardConstant 3 eps ∧
      enlargedMaynardConstant 2 eps < 2 ∧
      2 < enlargedMaynardConstant 3 eps) ∧
    ((10361 : ℝ) / 5000) ≤ enlargedMaynardConstant 3 ((1 : ℝ) / 3) ∧
    ((205411 : ℝ) / 100000) < (10361 : ℝ) / 5000

/-- **Exact `(k - 1)`-Dimensional Active-Tube Variational Reduction**. -/
def Claim.activeTubeVariationalReduction : Prop :=
  ∀ (m : ℕ) (eps : ℝ), (1 : ℝ) / 3 ≤ eps → eps < 1 →
    ∀ φ : (Fin (m + 1) → ℝ) → ℝ, Continuous φ → IsCoordSymmetric φ →
      totalTruncatedMarginalEnergy eps (activeTubeLift (1 - eps) φ) =
        ((m : ℝ) + 2) * (1 - eps) ^ (m + 1) *
          (∫ u in standardSimplex (m + 1), (2 * φ u - (1 - eps) * boundaryDefectOp φ u) ^ 2) ∧
      simplexEnergy (m + 2) (1 + eps) (activeTubeLift (1 - eps) φ) =
        ((m : ℝ) + 2) * (1 - eps) ^ (m + 1) *
          (∫ u in standardSimplex (m + 1),
            φ u * (2 * φ u - (1 - eps) * boundaryDefectOp φ u))

/-- **Improved Standard-Simplex Upper Bound `M_3 ≤ 8239 / 5000 < (3 / 2) log 3`**. -/
def Claim.standardMaynardThreeImprovedUpperBound : Prop :=
  standardMaynardConstant 2 ≤ (8239 : ℝ) / 5000 ∧
    ((8239 : ℝ) / 5000) < ((3 : ℝ) / 2) * Real.log 3

end TruthMines.Results.TwinPrimeActiveTubeBounds
