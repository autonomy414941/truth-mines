module

public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Definitions and Claims for Generalized Commutators on Matrix Algebras `M_n(F)`

Declares the generalized commutator `A * X * Y - B * Y * X`, its image, column space,
right-ideal sum, and the two settled claims resolving Question 7.2 (`q:CSA subspace`) of
Thiago Castilho de Mello and Prachi Saini (`arXiv:2610.04466`) for `R = M_n(F)` over every
field `F` and every `n : ℕ`.
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.Results.MatrixGeneralizedCommutator

/-- The generalized commutator `A * X * Y - B * Y * X` on `n × n` matrices over `F`. -/
def generalizedCommutator {F : Type*} [Field F] {n : ℕ}
    (leftCoeff rightCoeff xMat yMat : Matrix (Fin n) (Fin n) F) : Matrix (Fin n) (Fin n) F :=
  leftCoeff * xMat * yMat - rightCoeff * yMat * xMat

/-- The image `{ A * X * Y - B * Y * X | X, Y ∈ M_n(F) }` of the generalized commutator. -/
def generalizedCommutatorImage {F : Type*} [Field F] {n : ℕ}
    (leftCoeff rightCoeff : Matrix (Fin n) (Fin n) F) : Set (Matrix (Fin n) (Fin n) F) :=
  { target | ∃ xMat yMat, generalizedCommutator leftCoeff rightCoeff xMat yMat = target }

/-- The column space of an `n × n` matrix, defined as the range of left multiplication on `F^n`. -/
def colSpace {F : Type*} [Field F] {n : ℕ}
    (mat : Matrix (Fin n) (Fin n) F) : Submodule F (Fin n → F) :=
  LinearMap.range (Matrix.mulVecLin mat)

/-- The `F`-subspace `A * M_n(F) + B * M_n(F)`, described via column membership in
`colSpace A ⊔ colSpace B`. -/
def rightIdealSum {F : Type*} [Field F] {n : ℕ}
    (leftCoeff rightCoeff : Matrix (Fin n) (Fin n) F) : Submodule F (Matrix (Fin n) (Fin n) F) where
  carrier := { target | ∀ col : Fin n, target.col col ∈ colSpace leftCoeff ⊔ colSpace rightCoeff }
  add_mem' := by
    intro leftMat rightMat hLeft hRight col
    exact Submodule.add_mem _ (hLeft col) (hRight col)
  zero_mem' := by
    intro col
    exact Submodule.zero_mem (colSpace leftCoeff ⊔ colSpace rightCoeff)
  smul_mem' := by
    intro scalar mat hMat col
    exact Submodule.smul_mem _ scalar (hMat col)


/-- Affirmative resolution of Question 7.2 (`q:CSA subspace`) of de Mello and Saini
(`arXiv:2610.04466`) for `R = M_n(F)` over every field `F` and every `n : ℕ`: for all
`A, B ∈ M_n(F)`, the image `{ A * X * Y - B * Y * X | X, Y ∈ M_n(F) }` is an `F`-vector
subspace of `M_n(F)`. -/
def MatrixGeneralizedCommutatorIsSubspace : Prop :=
  ∀ (F : Type) [Field F] (n : ℕ) (leftCoeff rightCoeff : Matrix (Fin n) (Fin n) F),
    ∃ sub : Submodule F (Matrix (Fin n) (Fin n) F),
      (sub : Set (Matrix (Fin n) (Fin n) F)) = generalizedCommutatorImage leftCoeff rightCoeff

/-- Exact three-way classification of the generalized commutator image on `M_n(F)` over every
field `F` and every `n : ℕ`:
1. If `A = B` and `IsUnit A`, the image is `{ Z | (A⁻¹ * Z).trace = 0 }`.
2. If `A = B` and `¬ IsUnit A`, the image is the right ideal `{ Z | ∃ M, Z = A * M }`.
3. If `A ≠ B`, the image is the right-ideal sum `{ Z | ∃ X Y, Z = A * X + B * Y }`, attained by a
   single invertible witness `X ∈ GL_n(F)`. -/
def MatrixGeneralizedCommutatorExactClassification : Prop :=
  ∀ (F : Type) [Field F] (n : ℕ) (leftCoeff rightCoeff : Matrix (Fin n) (Fin n) F),
    (leftCoeff = rightCoeff → IsUnit leftCoeff →
      generalizedCommutatorImage leftCoeff rightCoeff =
        { target | (leftCoeff⁻¹ * target).trace = 0 }) ∧
    (leftCoeff = rightCoeff → ¬ IsUnit leftCoeff →
      generalizedCommutatorImage leftCoeff rightCoeff =
        { target | ∃ rightFactor, target = leftCoeff * rightFactor }) ∧
    (leftCoeff ≠ rightCoeff →
      generalizedCommutatorImage leftCoeff rightCoeff =
        { target | ∃ xMat yMat, target = leftCoeff * xMat + rightCoeff * yMat } ∧
      ∃ xMat : Matrix (Fin n) (Fin n) F,
        IsUnit xMat ∧
        ∀ target ∈ rightIdealSum leftCoeff rightCoeff,
          ∃ yMat : Matrix (Fin n) (Fin n) F,
            generalizedCommutator leftCoeff rightCoeff xMat yMat = target)

/-! ## Claims -/

def Claim.matrixGeneralizedCommutatorIsSubspace : Prop :=
  MatrixGeneralizedCommutatorIsSubspace

def Claim.matrixGeneralizedCommutatorExactClassification : Prop :=
  MatrixGeneralizedCommutatorExactClassification

end TruthMines.Results.MatrixGeneralizedCommutator
