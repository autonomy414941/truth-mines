module

public import TruthMines.Results.QuadraticPermutationEquivalence.Statement
import Mathlib.FieldTheory.Finite.Basic
import TruthMines.Results.QuadraticPermutationEquivalence.ShearClassification

/-!
# Proofs for Quadratic Permutation Equivalence and Fiberwise-Linear Shears
-/

set_option autoImplicit false

namespace TruthMines.Results.QuadraticPermutationEquivalence

universe u

public theorem baseChange_bijectivity_of_tameEquiv :
    Claim.baseChange_bijectivity_of_tameEquiv.{u} :=
  fun _ _ _ _ hEquiv => bijective_over_algebra_of_tameEquiv hEquiv

public theorem baseChange_bijectivity_of_paperEquiv :
    Claim.baseChange_bijectivity_of_paperEquiv.{u} :=
  fun _ _ _ _ hEquiv => bijective_over_algebra_of_paperEquiv hEquiv

public theorem universal_disproof_pangLiYuanZeng_conjecture :
    Claim.universal_disproof_pangLiYuanZeng_conjecture.{u} :=
  fun _ _ _ hOdd _ hDim => exists_quadratic_bijection_not_tameEquiv_id hOdd hDim

public theorem pangLiYuanZengQuadraticPermutationConjecture_refuted :
    Claim.pangLiYuanZengQuadraticPermutationConjecture_refuted := by
  intro hConj
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  have hOdd : Odd (Fintype.card (ZMod 3)) := by
    rw [ZMod.card]
    exact ⟨1, rfl⟩
  rcases universal_disproof_pangLiYuanZeng_conjecture.{0} (ZMod 3) hOdd 3 (le_refl 3) with
    ⟨sys, hQuad, hBij, _, hNotPaper⟩
  exact hNotPaper ((hConj (ZMod 3) hOdd 3 (le_refl 3) sys hQuad).mp hBij)

public theorem fiberwiseLinear_quadraticShear_classification :
    Claim.fiberwiseLinear_quadraticShear_classification.{u} :=
  fun _ _ mat =>
    ⟨fiberShear_isQuadratic mat,
     fiberShear_bijective_iff mat,
     (fiberShear_bijective_iff mat).trans
       (forall_det_one_add_smul_ne_zero_iff_no_nonzero_eigenvalue mat),
     fiberShear_paperEquiv_id_iff mat,
     fiberShear_tameEquiv_id_iff mat⟩

public theorem universal_disproof_all_finiteFields_fiberShear :
    Claim.universal_disproof_all_finiteFields_fiberShear.{u} :=
  fun _ _ _ => exists_fiberShear_bijection_not_tameEquiv_id_of_finiteField

end TruthMines.Results.QuadraticPermutationEquivalence
