module

public import TruthMines.Results.MatrixGeneralizedCommutator.Statement
import TruthMines.Results.MatrixGeneralizedCommutator.Main

set_option autoImplicit false

namespace TruthMines.Results.MatrixGeneralizedCommutator

public theorem matrixGeneralizedCommutatorIsSubspace :
    Claim.matrixGeneralizedCommutatorIsSubspace :=
  fun _ _ _ leftCoeff rightCoeff =>
    exists_submodule_generalizedCommutatorImage leftCoeff rightCoeff

public theorem matrixGeneralizedCommutatorExactClassification :
    Claim.matrixGeneralizedCommutatorExactClassification := by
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

end TruthMines.Results.MatrixGeneralizedCommutator
