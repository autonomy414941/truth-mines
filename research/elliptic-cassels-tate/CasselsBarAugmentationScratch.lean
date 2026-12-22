import CasselsBarRestrictionScratch

open CategoryTheory Rep Finsupp
open CasselsBarRestrictionScratch
open scoped TensorProduct MonoidAlgebra

set_option autoImplicit false
noncomputable section

namespace CasselsBarAugmentationScratch

variable {k G H : Type} [CommRing k] [Group G] [Group H]

/-- An actual bar basis vector in degree zero has augmentation one. -/
theorem bar_augmentation_basis (x : Fin 0 → G) :
    ((barResolution k G).π.f 0).hom (Finsupp.single x (MonoidAlgebra.single 1 1)) =
      (1 : k) := by
  change (standardComplex.ε k G).hom
    ((diagonalSuccIsoFree k G 0).inv.hom (Finsupp.single x (MonoidAlgebra.single 1 1))) = 1
  have ht : (leftRegularTensorTrivialIsoFree k G (Fin 0 → G)).inv.hom
      (Finsupp.single x (MonoidAlgebra.single 1 1)) =
        MonoidAlgebra.single (1 : G) (1 : k) ⊗ₜ[k] MonoidAlgebra.single x (1 : k) :=
    Representation.leftRegularTensorTrivialIsoFree_symm_apply_single_single x 1 1
  change (standardComplex.ε k G).hom
    ((diagonalSuccIsoTensorTrivial k G 0).inv.hom
      ((leftRegularTensorTrivialIsoFree k G (Fin 0 → G)).inv.hom _)) = 1
  rw [ht]
  let e := Action.diagonalSuccIsoTensorTrivial G 0
  have hμ := Representation.LinearizeMonoidal.μ_apply_single_single (k := k)
    (X := Action.leftRegular G) (Y := Action.trivial G (Fin 0 → G)) (1 : G) x 1 1
  have hv := Representation.linearizeMap_single (k := k) e.inv ((1 : G), x) ((1 : k) * 1)
  have hy := (congrArg (fun z => Representation.linearizeMap (k := k) e.inv z) hμ).trans hv
  change (standardComplex.ε k G).hom
    (Representation.linearizeMap (k := k) e.inv _) = 1
  calc
    _ = (standardComplex.ε k G).hom
        (MonoidAlgebra.single ((ConcreteCategory.hom e.inv.hom) ((1 : G), x)) (1 * 1)) :=
      congrArg (fun z : MonoidAlgebra k (Fin 1 → G) => (standardComplex.ε k G).hom z) hy
    _ = 1 := by simp [standardComplex.ε]

/-- Restriction on bar generators is compatible with the existing degree
zero augmentation in Mathlib's bar projective resolution. -/
theorem barComparison_augmentation₀ (f : H →* G) :
    (barComparison f).f 0 ≫ (resFunctor f).map ((barResolution k G).π.f 0) =
      ((barResolution k H).π.f 0) := by
  apply Rep.free_ext
  intro x
  change ((barResolution k G).π.f 0).hom ((barComponent f 0).hom
      (Finsupp.single x (MonoidAlgebra.single (1 : H) 1))) =
    ((barResolution k H).π.f 0).hom (Finsupp.single x (MonoidAlgebra.single 1 1))
  rw [barComponent_single,map_one,bar_augmentation_basis,bar_augmentation_basis]

#print axioms barComparison_augmentation₀

end CasselsBarAugmentationScratch
