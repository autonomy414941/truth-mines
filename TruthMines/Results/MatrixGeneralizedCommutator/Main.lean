module

public import TruthMines.Results.MatrixGeneralizedCommutator.AlbertMuckenhouptShoda
public import TruthMines.Results.MatrixGeneralizedCommutator.PencilReduction
public import TruthMines.Results.MatrixGeneralizedCommutator.SurjectivityWitness
public import TruthMines.Results.MatrixGeneralizedCommutator.Statement

/-!
# Complete Subspace Classification of Generalized Commutators on `M_n(F)`

This module combines the Albert-Muckenhoupt-Shoda theorem (`AlbertMuckenhouptShoda.lean`), the
row-completion and trace-duality reductions (`PencilReduction.lean`), and the single invertible
surjectivity witness (`SurjectivityWitness.lean`) to completely resolve Question 7.2
(`q:CSA subspace`) of Thiago Castilho de Mello and Prachi Saini, *Generalized commutator on
octonion algebra* (`arXiv:2610.04466`), for `R = M_n(F)` over every field `F` (arbitrary
characteristic, including `𝔽_2`) and every `n : ℕ`.

## Main theorems
1. `generalizedCommutatorImage_eq_of_eq_isUnit`:
   if `A = B` and `IsUnit A`, then `Im(g_{A, A}) = { Z | (A⁻¹ * Z).trace = 0 }`.
2. `generalizedCommutatorImage_eq_of_eq_not_isUnit`:
   if `A = B` and `¬ IsUnit A`, then `Im(g_{A, A}) = { Z | ∃ M, Z = A * M }`.
3. `exists_unit_surjective_generalizedCommutator_of_ne`:
   if `A ≠ B`, there exists a single invertible matrix `X` such that `Y ↦ A * X * Y - B * Y * X`
   maps onto `A * M_n(F) + B * M_n(F)`.
4. `generalizedCommutatorImage_eq_of_ne`:
   if `A ≠ B`, then `Im(g_{A, B}) = { Z | ∃ X Y, Z = A * X + B * Y }`.
5. `exists_submodule_generalizedCommutatorImage`:
   for every field `F`, `n : ℕ`, and `A, B ∈ M_n(F)`, `generalizedCommutatorImage A B` is an
   `F`-subspace of `M_n(F)`.
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.Results.MatrixGeneralizedCommutator

/-- Submodule `{ Z | (coeff⁻¹ * Z).trace = 0 }` realizing `coeff * sl_n(F)` when `IsUnit coeff`. -/
def leftMulTraceZeroSubmodule {F : Type*} [Field F] {n : ℕ}
    (coeff : Matrix (Fin n) (Fin n) F) : Submodule F (Matrix (Fin n) (Fin n) F) where
  carrier := { target | (coeff⁻¹ * target).trace = 0 }
  add_mem' := by
    intro leftMat rightMat hLeft hRight
    change (coeff⁻¹ * leftMat).trace = 0 at hLeft
    change (coeff⁻¹ * rightMat).trace = 0 at hRight
    change (coeff⁻¹ * (leftMat + rightMat)).trace = 0
    rw [mul_add, Matrix.trace_add, hLeft, hRight, add_zero]
  zero_mem' := by
    simp
  smul_mem' := by
    intro scalar mat hMat
    change (coeff⁻¹ * mat).trace = 0 at hMat
    change (coeff⁻¹ * (scalar • mat)).trace = 0
    rw [Matrix.mul_smul, Matrix.trace_smul, hMat, smul_zero]

/-- Submodule `{ Z | ∃ M, Z = coeff * M }` realizing the right ideal `coeff * M_n(F)`. -/
def rightIdealSubmodule {F : Type*} [Field F] {n : ℕ}
    (coeff : Matrix (Fin n) (Fin n) F) : Submodule F (Matrix (Fin n) (Fin n) F) where
  carrier := { target | ∃ rightFactor, target = coeff * rightFactor }
  add_mem' := by
    rintro _ _ ⟨leftFactor, rfl⟩ ⟨rightFactor, rfl⟩
    exact ⟨leftFactor + rightFactor, (mul_add _ _ _).symm⟩
  zero_mem' := ⟨0, (Matrix.mul_zero coeff).symm⟩
  smul_mem' := by
    rintro scalar _ ⟨factor, rfl⟩
    exact ⟨scalar • factor, (Matrix.mul_smul coeff scalar factor).symm⟩

/-- Exact classification when `A = B` and `A` is invertible:
`{ A * X * Y - A * Y * X | X, Y ∈ M_n(F) } = { Z | (A⁻¹ * Z).trace = 0 }`. -/
theorem generalizedCommutatorImage_eq_of_eq_isUnit {F : Type*} [Field F] {n : ℕ}
    {coeff : Matrix (Fin n) (Fin n) F} (hUnit : IsUnit coeff) :
    generalizedCommutatorImage coeff coeff =
      { target : Matrix (Fin n) (Fin n) F | (coeff⁻¹ * target).trace = 0 } := by
  ext target
  constructor
  · rintro ⟨xMat, yMat, rfl⟩
    have hMul :
        coeff⁻¹ * generalizedCommutator coeff coeff xMat yMat = xMat * yMat - yMat * xMat := by
      simp only [generalizedCommutator, mul_sub, ← Matrix.mul_assoc,
        nonsing_inv_mul_of_isUnit hUnit, Matrix.one_mul]
    change (coeff⁻¹ * generalizedCommutator coeff coeff xMat yMat).trace = 0
    rw [hMul, Matrix.trace_sub, Matrix.trace_mul_comm xMat yMat, sub_self]
  · intro hTrace
    rcases exists_commutator_of_trace_eq_zero (coeff⁻¹ * target) hTrace with ⟨xMat, yMat, hComm⟩
    refine ⟨xMat, yMat, ?_⟩
    have hScaled := congrArg (coeff * ·) hComm
    simp only [mul_sub, ← Matrix.mul_assoc, mul_nonsing_inv_of_isUnit hUnit,
      Matrix.one_mul] at hScaled
    exact hScaled

/-- Exact classification when `A = B` and `A` is singular:
`{ A * X * Y - A * Y * X | X, Y ∈ M_n(F) } = { Z | ∃ M, Z = A * M }`. -/
theorem generalizedCommutatorImage_eq_of_eq_not_isUnit {F : Type*} [Field F] {n : ℕ}
    {coeff : Matrix (Fin n) (Fin n) F} (hSingular : ¬ IsUnit coeff) :
    generalizedCommutatorImage coeff coeff =
      { target : Matrix (Fin n) (Fin n) F | ∃ rightFactor, target = coeff * rightFactor } := by
  ext target
  constructor
  · rintro ⟨xMat, yMat, rfl⟩
    refine ⟨xMat * yMat - yMat * xMat, ?_⟩
    simp [generalizedCommutator, mul_sub, Matrix.mul_assoc]
  · rintro ⟨rightFactor, rfl⟩
    rcases exists_leftMul_commutator_of_not_isUnit coeff rightFactor hSingular with
      ⟨xMat, yMat, hComm⟩
    refine ⟨xMat, yMat, ?_⟩
    simpa [generalizedCommutator, mul_sub, Matrix.mul_assoc] using hComm

/-- Single invertible witness theorem for `A ≠ B`: there exists a single invertible matrix `X`
such that `Y ↦ A * X * Y - B * Y * X` maps onto the entire subspace `A * M_n(F) + B * M_n(F)`. -/
theorem exists_unit_surjective_generalizedCommutator_of_ne {F : Type*} [Field F] {n : ℕ}
    {leftCoeff rightCoeff : Matrix (Fin n) (Fin n) F} (hNe : leftCoeff ≠ rightCoeff) :
    ∃ xMat : Matrix (Fin n) (Fin n) F,
      IsUnit xMat ∧
      ∀ target ∈ rightIdealSum leftCoeff rightCoeff,
        ∃ yMat : Matrix (Fin n) (Fin n) F,
          generalizedCommutator leftCoeff rightCoeff xMat yMat = target := by
  rcases exists_row_completed_pencil_of_ne hNe with
    ⟨leftComp, rightComp, hCompNe, hCompSpan, hTransfer⟩
  rcases exists_unit_adjoint_injective_of_ne_of_colSpace_sup_eq_top hCompNe hCompSpan with
    ⟨xMat, hXUnit, hAdjInj⟩
  have hSurj := surjective_genCommLinearMap_of_adjoint_injective hAdjInj
  exact ⟨xMat, hXUnit, hTransfer xMat hSurj⟩

/-- Exact classification when `A ≠ B`:
`{ A * X * Y - B * Y * X | X, Y ∈ M_n(F) } = { Z | ∃ X Y, Z = A * X + B * Y }`. -/
theorem generalizedCommutatorImage_eq_of_ne {F : Type*} [Field F] {n : ℕ}
    {leftCoeff rightCoeff : Matrix (Fin n) (Fin n) F} (hNe : leftCoeff ≠ rightCoeff) :
    generalizedCommutatorImage leftCoeff rightCoeff =
      { target : Matrix (Fin n) (Fin n) F |
          ∃ xMat yMat, target = leftCoeff * xMat + rightCoeff * yMat } := by
  rcases exists_unit_surjective_generalizedCommutator_of_ne hNe with ⟨xMat, _, hSurj⟩
  ext target
  constructor
  · intro hMem
    have hInSum : target ∈ rightIdealSum leftCoeff rightCoeff :=
      generalizedCommutatorImage_subset_rightIdealSum leftCoeff rightCoeff hMem
    rcases (mem_rightIdealSum_iff leftCoeff rightCoeff target).mp hInSum with ⟨leftF, rightF, hEq⟩
    exact ⟨leftF, rightF, hEq.symm⟩
  · rintro ⟨leftF, rightF, rfl⟩
    have hInSum : leftCoeff * leftF + rightCoeff * rightF ∈ rightIdealSum leftCoeff rightCoeff :=
      (mem_rightIdealSum_iff leftCoeff rightCoeff _).mpr ⟨leftF, rightF, rfl⟩
    rcases hSurj _ hInSum with ⟨yMat, hEq⟩
    exact ⟨xMat, yMat, hEq⟩

/-- **Affirmative resolution of de Mello–Saini Question 7.2 for `M_n(F)`**: for every field `F`,
every `n : ℕ`, and every pair of matrices `A, B ∈ M_n(F)`, the generalized commutator image
`{ A * X * Y - B * Y * X | X, Y ∈ M_n(F) }` is an `F`-vector subspace of `M_n(F)`. -/
theorem exists_submodule_generalizedCommutatorImage {F : Type*} [Field F] {n : ℕ}
    (leftCoeff rightCoeff : Matrix (Fin n) (Fin n) F) :
    ∃ sub : Submodule F (Matrix (Fin n) (Fin n) F),
      (sub : Set (Matrix (Fin n) (Fin n) F)) = generalizedCommutatorImage leftCoeff rightCoeff := by
  by_cases hEq : leftCoeff = rightCoeff
  · subst hEq
    by_cases hUnit : IsUnit leftCoeff
    · refine ⟨leftMulTraceZeroSubmodule leftCoeff, ?_⟩
      exact (generalizedCommutatorImage_eq_of_eq_isUnit hUnit).symm
    · refine ⟨rightIdealSubmodule leftCoeff, ?_⟩
      exact (generalizedCommutatorImage_eq_of_eq_not_isUnit hUnit).symm
  · refine ⟨rightIdealSum leftCoeff rightCoeff, ?_⟩
    ext target
    rw [SetLike.mem_coe, mem_rightIdealSum_iff, generalizedCommutatorImage_eq_of_ne hEq]
    constructor
    · rintro ⟨xMat, yMat, hEqSum⟩
      exact ⟨xMat, yMat, hEqSum.symm⟩
    · rintro ⟨xMat, yMat, hEqSum⟩
      exact ⟨xMat, yMat, hEqSum.symm⟩

end TruthMines.Results.MatrixGeneralizedCommutator
