module

public import Mathlib.RingTheory.LocalRing.Module
public import Mathlib.Algebra.Category.ModuleCat.Projective
public import Mathlib.LinearAlgebra.Finsupp.VectorSpace
public import Mathlib.RingTheory.LocalRing.Length

@[expose] public noncomputable section

namespace TruthMines.Core.RingTheory.LocalHomological

open IsLocalRing TensorProduct CategoryTheory Module
open scoped TensorProduct

universe u

variable (R : Type u) [CommRing R] [IsLocalRing R]

/-- The actual residue-head dimension of a finite module. -/
def coverRank (M : Type u) [AddCommGroup M] [Module R M] : ℕ :=
  Module.finrank (ResidueField R) (ResidueField R ⊗[R] M)

variable (M : Type u) [AddCommGroup M] [Module R M] [Module.Finite R M]

/-- A basis of the residue-field head of the finite module. -/
def headBasis : Basis (Fin (coverRank R M)) (ResidueField R)
    (ResidueField R ⊗[R] M) := Module.finBasis _ _

/-- Lift a basis of the residue-head through the pure-tensor reduction. -/
def coverGenerator (i : Fin (coverRank R M)) : M :=
  Function.surjInv (TensorProduct.mk_surjective R M (ResidueField R) residue_surjective)
    (headBasis R M i)

theorem coverGenerator_tmul (i : Fin (coverRank R M)) :
    (1 : ResidueField R) ⊗ₜ[R] coverGenerator R M i = headBasis R M i :=
  Function.rightInverse_surjInv
    (TensorProduct.mk_surjective R M (ResidueField R) residue_surjective) _

/-- The actual map from the finite free module on lifted head generators. -/
def coverMap : (Fin (coverRank R M) →₀ R) →ₗ[R] M :=
  Finsupp.linearCombination R (coverGenerator R M)

theorem coverMap_surjective : Function.Surjective (coverMap R M) := by
  rw [← LinearMap.range_eq_top, coverMap, Finsupp.range_linearCombination]
  exact IsLocalRing.span_eq_top_of_tmul_eq_basis (coverGenerator R M) (headBasis R M)
    (coverGenerator_tmul R M)

/-- The minimality of the cover: tensoring with the residue field makes
the cover an isomorphism. -/
theorem coverMap_baseChange_bijective :
    Function.Bijective ((coverMap R M).baseChange (ResidueField R)) := by
  let k := ResidueField R
  let F := Fin (coverRank R M) →₀ R
  let f := (coverMap R M).baseChange k
  have hs : Function.Surjective f :=
    (coverMap R M).lTensor_surjective k (coverMap_surjective R M)
  refine ⟨?_,hs⟩
  apply LinearMap.ker_eq_bot.mp
  apply Submodule.finrank_eq_zero.mp
  have hr := LinearMap.finrank_range_add_finrank_ker f
  rw [LinearMap.range_eq_top.mpr hs, finrank_top] at hr
  have hdim : Module.finrank k (k ⊗[R] F) = Module.finrank k (k ⊗[R] M) := by
    unfold F coverRank
    rw [Module.finrank_tensorProduct, Module.finrank_self, Module.finrank_finsupp_self,
      one_mul, Fintype.card_fin]
  change Module.finrank k (LinearMap.ker f) = 0
  rw [hdim] at hr
  omega

/-- The minimum number of generators is zero only for the zero module. -/
theorem coverRank_zero_iff : coverRank R M = 0 ↔ Subsingleton M := by
  unfold coverRank
  rw [← IsLocalRing.subsingleton_tensorProduct (R := R), Module.finrank_zero_iff]

end TruthMines.Core.RingTheory.LocalHomological
