module

public import Mathlib.RingTheory.Polynomial.Pochhammer
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.RingTheory.Polynomial.Pochhammer

/-!
# Statements for the Determinant Degree of the Weak Lefschetz Matrix Family

Defines the `2 * boundL × 2 * boundL` polynomial matrix `lefschetzMatrix`, the exact and
conjectured degree formulas, and all headline claims resolving Conjecture 3.7 of Booth–Vraciu
(`arXiv:2612.00554v1`).
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.Results.LefschetzMatrixDeterminantDegree

open Polynomial

universe u

/-- The gap parameter `δ = L - K`. -/
def gapDelta (boundK boundL : ℕ) : ℕ :=
  boundL - boundK

/-- The linear coefficient `S = δ - K + 2 * a₃ = L - 2 * K + 2 * a₃` in the quadratic
degree exponent `shift * (S - 3 * shift)`. -/
def linearSlope (boundK boundL tailCount : ℕ) : ℤ :=
  (boundL : ℤ) - 2 * (boundK : ℤ) + 2 * (tailCount : ℤ)

/-- Candidate degree `L^2 - a₃ * δ + shift * (S - 3 * shift)` for block shift `shift`. -/
def quadTerm (boundK boundL tailCount shift : ℕ) : ℤ :=
  (boundL : ℤ) ^ 2 - (tailCount : ℤ) * ((boundL : ℤ) - (boundK : ℤ)) +
    (shift : ℤ) * (linearSlope boundK boundL tailCount - 3 * (shift : ℤ))

/-- Optimal shift maximizing `quadTerm` over `shift ∈ {0, …, tailCount}` (anchoring at the
lower maximizer when `S ≡ 3 (mod 6)` and `S ≥ 3`). -/
def optimalShift (boundK boundL tailCount : ℕ) : ℕ :=
  if linearSlope boundK boundL tailCount ≤ 2 then 0
  else ((linearSlope boundK boundL tailCount + 2) / 6).toNat

/-- Exact determinant degree of `lefschetzMatrix F boundK boundL tailCount parity`. -/
def exactDetDegree (boundK boundL tailCount : ℕ) : ℕ :=
  (quadTerm boundK boundL tailCount (optimalShift boundK boundL tailCount)).toNat

/-- Conjectured determinant degree `L^2 - a₃ * δ + max(0, δ - K + 2 * a₃ - 3)` from
Conjecture 3.7 of Booth–Vraciu (`arXiv:2612.00554v1`). -/
def conjecturedDetDegree (boundK boundL tailCount : ℕ) : ℤ :=
  (boundL : ℤ) ^ 2 - (tailCount : ℤ) * ((boundL : ℤ) - (boundK : ℤ)) +
    max 0 (linearSlope boundK boundL tailCount - 3)

/-- Polynomial binomial coefficient `binom(arg, deg)` as a polynomial in `F[X]`, equal to `0`
for `deg < 0` and `(descPochhammer F deg.toNat).comp arg / deg.toNat!` for `deg ≥ 0`. -/
noncomputable def polyChoose {F : Type u} [Field F] (arg : Polynomial F) (deg : ℤ) :
    Polynomial F :=
  if deg < 0 then 0
  else Polynomial.C ((deg.toNat.factorial : F)⁻¹) * (descPochhammer F deg.toNat).comp arg

/-- The `2 * boundL × 2 * boundL` polynomial matrix `A^(ε)(t)` of Booth–Vraciu
(`arXiv:2612.00554v1`, Equations (left-side-entries) and (right-side-entries)).
Here `parity = false` represents `ε = 0` and `parity = true` represents `ε = 1`. -/
noncomputable def lefschetzMatrix (F : Type u) [Field F]
    (boundK boundL tailCount : ℕ) (parity : Bool) :
    Matrix (Fin (2 * boundL)) (Fin (2 * boundL)) (Polynomial F) :=
  fun row col =>
    if col.val < 2 * boundL - tailCount then
      if row.val < boundL then
        polyChoose Polynomial.X ((row.val : ℤ) - (col.val : ℤ) + (boundK : ℤ))
      else
        polyChoose Polynomial.X
          ((col.val : ℤ) - (row.val : ℤ) + (gapDelta boundK boundL : ℤ))
    else
      let shiftIdx := col.val - (2 * boundL - tailCount)
      if row.val < boundL then
        ((-1 : F) ^ (gapDelta boundK boundL + row.val + 1 + shiftIdx)) •
          polyChoose
            (Polynomial.X + Polynomial.C ((boundL - 1 - row.val + shiftIdx : ℕ) : F))
            ((tailCount - 1 : ℕ) : ℤ)
      else
        ((-1 : F) ^ (row.val + 1 + boundK + shiftIdx + if parity then 1 else 0)) •
          Polynomial.C
            ((Nat.choose (2 * boundL - 1 - row.val + shiftIdx) (tailCount - 1) : ℕ) : F)

/-- Booth–Vraciu Determinant Degree Conjecture (Conjecture 3.7, `arXiv:2612.00554v1`). -/
def BoothVraciuDeterminantDegreeConjecture : Prop :=
  ∀ (F : Type) [Field F] [CharZero F]
    (boundK boundL tailCount : ℕ) (parity : Bool),
    1 ≤ boundK → 1 ≤ tailCount → boundK + tailCount ≤ boundL → boundL ≤ 2 * boundK →
    ((lefschetzMatrix F boundK boundL tailCount parity).det.natDegree : ℤ) =
      conjecturedDetDegree boundK boundL tailCount

/-- Exact universal determinant degree and classification statement. -/
def LefschetzMatrixExactDegreeAndClassification : Prop :=
  ∀ (F : Type) [Field F] [CharZero F]
    (boundK boundL tailCount : ℕ) (parity : Bool),
    1 ≤ boundK → 1 ≤ tailCount → boundK + tailCount ≤ boundL → boundL ≤ 2 * boundK →
    (lefschetzMatrix F boundK boundL tailCount parity).det ≠ 0 ∧
    ((lefschetzMatrix F boundK boundL tailCount parity).det.natDegree : ℤ) =
      (Finset.range (tailCount + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.succ_pos tailCount)⟩
        (fun shift => quadTerm boundK boundL tailCount shift) ∧
    ((((lefschetzMatrix F boundK boundL tailCount parity).det.natDegree : ℤ) =
        conjecturedDetDegree boundK boundL tailCount) ↔
      (boundL : ℤ) - 2 * (boundK : ℤ) + 2 * (tailCount : ℤ) ≤ 9)

/-! ## Claims -/

def Claim.exactDetDegree_eq_sup : Prop :=
  ∀ (boundK boundL tailCount : ℕ),
    1 ≤ boundK → 1 ≤ tailCount →
    boundK + tailCount ≤ boundL → boundL ≤ 2 * boundK →
    (exactDetDegree boundK boundL tailCount : ℤ) =
      (Finset.range (tailCount + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.succ_pos tailCount)⟩
        (fun shift => quadTerm boundK boundL tailCount shift)

def Claim.lefschetzMatrix_det_nonvanishing.{v} : Prop :=
  ∀ {F : Type v} [Field F] [CharZero F]
    (boundK boundL tailCount : ℕ) (parity : Bool),
    1 ≤ boundK → 1 ≤ tailCount →
    boundK + tailCount ≤ boundL → boundL ≤ 2 * boundK →
    (lefschetzMatrix F boundK boundL tailCount parity).det ≠ 0

def Claim.lefschetzMatrix_det_natDegree.{v} : Prop :=
  ∀ {F : Type v} [Field F] [CharZero F]
    (boundK boundL tailCount : ℕ) (parity : Bool),
    1 ≤ boundK → 1 ≤ tailCount →
    boundK + tailCount ≤ boundL → boundL ≤ 2 * boundK →
    (lefschetzMatrix F boundK boundL tailCount parity).det.natDegree =
      exactDetDegree boundK boundL tailCount

def Claim.boothVraciuConjecture_holds_iff.{v} : Prop :=
  ∀ {F : Type v} [Field F] [CharZero F]
    (boundK boundL tailCount : ℕ) (parity : Bool),
    1 ≤ boundK → 1 ≤ tailCount →
    boundK + tailCount ≤ boundL → boundL ≤ 2 * boundK →
    ((((lefschetzMatrix F boundK boundL tailCount parity).det.natDegree : ℤ) =
        conjecturedDetDegree boundK boundL tailCount) ↔
      (boundL : ℤ) - 2 * (boundK : ℤ) + 2 * (tailCount : ℤ) ≤ 9)

def Claim.boothVraciuConjecture_counterexample_smallest.{v} : Prop :=
  ∀ {F : Type v} [Field F] [CharZero F] (parity : Bool),
    (lefschetzMatrix F 5 10 5 parity).det.natDegree = 83 ∧
    conjecturedDetDegree 5 10 5 = 82 ∧
    ((lefschetzMatrix F 5 10 5 parity).det.natDegree : ℤ) ≠ conjecturedDetDegree 5 10 5 ∧
    (∀ boundK boundL tailCount : ℕ,
      1 ≤ boundK → 1 ≤ tailCount → boundK + tailCount ≤ boundL → boundL ≤ 2 * boundK →
      ((lefschetzMatrix F boundK boundL tailCount parity).det.natDegree : ℤ) ≠
        conjecturedDetDegree boundK boundL tailCount →
      5 ≤ boundK ∧ 10 ≤ boundL ∧ 5 ≤ tailCount)

def Claim.boothVraciuConjecture_quadratic_discrepancy.{v} : Prop :=
  ∀ {F : Type v} [Field F] [CharZero F]
    (scaleMult : ℕ) (parity : Bool), 1 ≤ scaleMult →
    (((lefschetzMatrix F (3 * scaleMult) (6 * scaleMult) (3 * scaleMult) parity).det.natDegree : ℤ) -
        conjecturedDetDegree (3 * scaleMult) (6 * scaleMult) (3 * scaleMult)) =
      3 * ((scaleMult : ℤ) - 1) ^ 2

def Claim.boothVraciuDeterminantDegreeConjecture_refuted : Prop :=
  ¬ BoothVraciuDeterminantDegreeConjecture

def Claim.lefschetzMatrixExactDegreeAndClassification_proved : Prop :=
  LefschetzMatrixExactDegreeAndClassification

end TruthMines.Results.LefschetzMatrixDeterminantDegree
