import TruthMines.Frontier
import TruthMines.MatrixGeneralizedCommutator.Main

/-!
# Named Questions and Frontier for Generalized Commutators on Matrix Algebras

This module registers the complete affirmative resolution and exact subspace classification for
the full matrix algebra case `R = M_n(F)` of Question 7.2 (`q:CSA subspace`) of Thiago Castilho
de Mello and Prachi Saini, *Generalized commutator on octonion algebra* (`arXiv:2610.04466`),
over every field `F` (arbitrary characteristic, including `𝔽_2`, removing the paper's standing
`char F ≠ 2` assumption from Section 2) and every `n : ℕ` (settling all degrees `n ≥ 3` asked in
Question 7.2, reproving `n = 2`, covering `n = 1`, and including the degenerate zero-ring boundary
`n = 0` where the image is `{0}`).

Note: `Main.lean` proves all theorems universe-polymorphically (`F : Type*`); the frontier
propositions below instantiate `F : Type` (`Type 0`). For equal coefficients `A = B ≠ 0` on a
central division algebra `D`, de Mello and Saini note immediately before Question 7.2 that the
universal subspace statement already fails in degree `4` by Jang (`arXiv:2607.20315v2`), who
exhibited a degree-`4` division algebra containing a reduced-trace-zero element that is not a
single commutator (though a sum of two commutators).

## Settled
* `MatrixGeneralizedCommutatorIsSubspace` (**proved**): over every field `F : Type` and for every
  `n : ℕ` and `A, B ∈ M_n(F)`, the generalized commutator image
  `{ A * X * Y - B * Y * X | X, Y ∈ M_n(F) }` is an `F`-vector subspace of `M_n(F)`.
* `MatrixGeneralizedCommutatorExactClassification` (**proved**): exact three-way classification of
  `generalizedCommutatorImage A B` (invertible `A = B`, singular `A = B`, and `A ≠ B` with a
  single invertible witness `X ∈ GL_n(F)` realizing `A * M_n(F) + B * M_n(F)`).
-/

set_option autoImplicit false

namespace TruthMines.MatrixGeneralizedCommutator

open _root_.MatrixGeneralizedCommutator

/-! ## Settled questions -/

/-- Affirmative resolution of Question 7.2 (`q:CSA subspace`) of de Mello and Saini
(`arXiv:2610.04466`) for `R = M_n(F)` over every field `F` and every `n : ℕ`: for all
`A, B ∈ M_n(F)`, the image `{ A * X * Y - B * Y * X | X, Y ∈ M_n(F) }` is an `F`-vector
subspace of `M_n(F)`. -/
@[open_question, search_keys "2610.04466" "de Mello" "Saini" "generalized commutator" "central simple algebra"]
def MatrixGeneralizedCommutatorIsSubspace : Prop :=
  ∀ (F : Type) [Field F] (n : ℕ) (leftCoeff rightCoeff : Matrix (Fin n) (Fin n) F),
    ∃ sub : Submodule F (Matrix (Fin n) (Fin n) F),
      (sub : Set (Matrix (Fin n) (Fin n) F)) = generalizedCommutatorImage leftCoeff rightCoeff

/-- Proof of `MatrixGeneralizedCommutatorIsSubspace`. -/
theorem matrixGeneralizedCommutatorIsSubspace_proved :
    MatrixGeneralizedCommutatorIsSubspace :=
  fun _ _ _ leftCoeff rightCoeff =>
    exists_submodule_generalizedCommutatorImage leftCoeff rightCoeff

/-- Exact three-way classification of the generalized commutator image on `M_n(F)` over every
field `F` and every `n : ℕ`:
1. If `A = B` and `IsUnit A`, the image is `{ Z | (A⁻¹ * Z).trace = 0 }`.
2. If `A = B` and `¬ IsUnit A`, the image is the right ideal `{ Z | ∃ M, Z = A * M }`.
3. If `A ≠ B`, the image is the right-ideal sum `{ Z | ∃ X Y, Z = A * X + B * Y }`, attained by a
   single invertible witness `X ∈ GL_n(F)`. -/
@[open_question, search_keys "2610.04466" "de Mello" "Saini" "generalized commutator" "central simple algebra"]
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

/-- Proof of `MatrixGeneralizedCommutatorExactClassification`. -/
theorem matrixGeneralizedCommutatorExactClassification_proved :
    MatrixGeneralizedCommutatorExactClassification := by
  intro F _ n leftCoeff rightCoeff
  refine ⟨?_, ?_, ?_⟩
  · intro hEq hUnit
    subst hEq
    exact generalizedCommutatorImage_eq_of_eq_isUnit hUnit
  · intro hEq hSing
    subst hEq
    exact generalizedCommutatorImage_eq_of_eq_not_isUnit hSing
  · intro hNe
    exact ⟨generalizedCommutatorImage_eq_of_ne hNe,
      exists_unit_surjective_generalizedCommutator_of_ne hNe⟩

end TruthMines.MatrixGeneralizedCommutator
