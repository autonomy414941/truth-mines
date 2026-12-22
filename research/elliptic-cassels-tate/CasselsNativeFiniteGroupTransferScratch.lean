import CasselsShapiroNativeRestrictionScratch
import Mathlib.Algebra.Homology.Additive

open CategoryTheory Rep groupCohomology HomologicalComplex
open CasselsCoinducedTraceScratch CasselsShapiroNativeRestrictionScratch

set_option autoImplicit false
noncomputable section

namespace CasselsNativeFiniteGroupTransferScratch

variable {k G : Type} [CommRing k] [Group G]
variable (S : Subgroup G) (A : Rep.{0} k G) [Fintype (G ⧸ S)]

theorem coindUnit_comp_trace :
    coindUnit S A ≫ coindTrace S A = (Fintype.card (G ⧸ S)) • 𝟙 A := by
  apply Rep.hom_ext
  apply Representation.IntertwiningMap.ext
  apply LinearMap.ext
  intro a
  change (coindTrace S A).hom ((coindUnit S A).hom a) =
    (Fintype.card (G ⧸ S) • (LinearMap.id : A →ₗ[k] A)) a
  rw [LinearMap.smul_apply,LinearMap.id_apply]
  exact coindUnit_trace S A a

private instance groupCohomology_functor_additive (n : ℕ) :
    (groupCohomology.functor k G n).Additive where
  map_add {X Y} f g := by
    let C := groupCohomology.cochainsFunctor k G
    let H := homologyFunctor (ModuleCat k) (ComplexShape.up ℕ) n
    change H.map (C.map (f+g)) = H.map (C.map f) + H.map (C.map g)
    rw [Functor.map_add,Functor.map_add]

/-- Transfer on native group cohomology: inverse Shapiro followed by
the actual equivariant right-coset trace. -/
def nativeTransfer (n : ℕ) :
    groupCohomology (res S.subtype A) n ⟶ groupCohomology A n :=
  (groupCohomology.coindIso (res S.subtype A) n).inv ≫
    (groupCohomology.functor k G n).map (coindTrace S A)

theorem restriction_transfer_index (n : ℕ) :
    groupCohomology.map S.subtype (𝟙 (res S.subtype A)) n ≫ nativeTransfer S A n =
      (Fintype.card (G ⧸ S)) • 𝟙 (groupCohomology A n) := by
  let E := groupCohomology.functor k G n
  let e : E.obj (V S A) ≅ groupCohomology (res S.subtype A) n :=
    groupCohomology.coindIso (res S.subtype A) n
  let trace := coindTrace S A
  let unit := coindUnit S A
  have hS : E.map unit ≫ e.hom = groupCohomology.map S.subtype (𝟙 (res S.subtype A)) n :=
    shapiro_unit_is_native_restriction S A n
  calc
    _ = (E.map unit ≫ e.hom) ≫ e.inv ≫ E.map trace :=
      congrArg (fun z => z ≫ e.inv ≫ E.map trace) hS.symm
    _ = E.map unit ≫ E.map trace :=
      (Category.assoc (E.map unit) e.hom (e.inv ≫ E.map trace)).trans
        (congrArg (fun z : E.obj (V S A) ⟶ E.obj A => E.map unit ≫ z)
          (e.hom_inv_id_assoc (E.map trace)))
    _ = E.map (unit ≫ trace) := (E.map_comp _ _).symm
    _ = E.map ((Fintype.card (G ⧸ S)) • 𝟙 A) := congrArg (fun z => E.map z) (coindUnit_comp_trace S A)
    _ = _ := (E.map_nsmul).trans
      (congrArg (fun z : E.obj A ⟶ E.obj A => Fintype.card (G ⧸ S) • z) (E.map_id A))

#print axioms restriction_transfer_index

end CasselsNativeFiniteGroupTransferScratch
