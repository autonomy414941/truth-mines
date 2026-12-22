import Mathlib.CategoryTheory.Abelian.Ext

open CategoryTheory Opposite HomologicalComplex

set_option autoImplicit false
noncomputable section

namespace CasselsProjectiveResolutionPrecompScratch

variable {R : Type*} [Ring R]

abbrev unopChainMapFunctor (R : Type*) [Ring R] :=
  HomologicalComplex.unopFunctor (ModuleCat R) (ComplexShape.down ℕ)

/-- Naturality of the canonical unop homology identification, in the
direction used by the contravariant linear Yoneda complexes. -/
theorem homology_unop_naturality
    {K L : ChainComplex (ModuleCat R)ᵒᵖ ℕ} (t : K ⟶ L) (i : ℕ) :
    homologyMap ((unopChainMapFunctor R).map t.op) i ≫ (K.homologyUnop i).hom =
      (L.homologyUnop i).hom ≫ (homologyMap t i).unop := by
  let t₀ := (unopChainMapFunctor R).map t.op
  have ht : (HomologicalComplex.opFunctor (ModuleCat R) (ComplexShape.down ℕ).symm).map t₀.op = t := by
    ext j
    rfl
  have he := HomologicalComplex.homologyOp_hom_naturality t₀ i
  rw [ht] at he
  have h := congrArg (fun x => x.unop) he
  simp only [unop_comp,Quiver.Hom.unop_op] at h
  exact h.symm

variable {C : Type*} [Category C] [Abelian C] [EnoughProjectives C] [Linear R C]

abbrev yonedaChainFunctor (R : Type*) [Ring R] [Linear R C] (Y : C) :=
  (((linearYoneda R C).obj Y).rightOp.mapHomologicalComplex (ComplexShape.down ℕ))

/-- Precomposition by a chain map in the linear Yoneda cochain complexes. -/
def yonedaPrecomp (R : Type*) [Ring R] [Linear R C] (Y : C) {K L : ChainComplex C ℕ} (e : K ⟶ L) :
    L.linearYonedaObj R Y ⟶ K.linearYonedaObj R Y :=
  (unopChainMapFunctor R).map ((yonedaChainFunctor R Y).map e).op

/-- A chain comparison preserving the augmentation induces the identity
under the existing legacy Ext identifications used by group cohomology. -/
theorem isoExt_inv_precomp {X : C} (P Q : ProjectiveResolution X)
    (e : P.complex ⟶ Q.complex) (he : e.f 0 ≫ Q.π.f 0 = P.π.f 0)
    (Y : C) (n : ℕ) :
    homologyMap (yonedaPrecomp R Y e) n ≫ (P.isoExt n Y (R := R)).inv =
      (Q.isoExt n Y (R := R)).inv := by
  let F := ((linearYoneda R C).obj Y).rightOp
  let K := (yonedaChainFunctor R Y).obj P.complex
  let L := (yonedaChainFunctor R Y).obj Q.complex
  let t : K ⟶ L := (yonedaChainFunctor R Y).map e
  have h := ProjectiveResolution.isoLeftDerivedObj_hom_naturality
    (𝟙 X) P Q e (he.trans (Category.comp_id (P.π.f 0)).symm) F n
  have hAux : (Q.isoLeftDerivedObj F n).hom =
      (P.isoLeftDerivedObj F n).hom ≫ homologyMap t n := by
    calc
      _ = 𝟙 _ ≫ (Q.isoLeftDerivedObj F n).hom := (Category.id_comp _).symm
      _ = (F.leftDerived n).map (𝟙 X) ≫ (Q.isoLeftDerivedObj F n).hom :=
        congrArg (fun z => z ≫ (Q.isoLeftDerivedObj F n).hom) ((F.leftDerived n).map_id X).symm
      _ = _ := h
  have h' : (Q.isoLeftDerivedObj F n).hom.unop =
        (homologyMap t n).unop ≫ (P.isoLeftDerivedObj F n).hom.unop := by
    have hh := congrArg (fun x => x.unop) hAux
    exact hh.trans (show ((P.isoLeftDerivedObj F n).hom ≫ homologyMap t n).unop = _ from rfl)
  change homologyMap ((unopChainMapFunctor R).map t.op) n ≫ (K.homologyUnop n).hom ≫
      (P.isoLeftDerivedObj F n).hom.unop =
    (L.homologyUnop n).hom ≫ (Q.isoLeftDerivedObj F n).hom.unop
  calc
    _ = (homologyMap ((unopChainMapFunctor R).map t.op) n ≫ (K.homologyUnop n).hom) ≫
        (P.isoLeftDerivedObj F n).hom.unop := (Category.assoc _ _ _).symm
    _ = ((L.homologyUnop n).hom ≫ (homologyMap t n).unop) ≫
        (P.isoLeftDerivedObj F n).hom.unop :=
      congrArg (fun x => x ≫ (P.isoLeftDerivedObj F n).hom.unop) (homology_unop_naturality t n)
    _ = (L.homologyUnop n).hom ≫ ((homologyMap t n).unop ≫
        (P.isoLeftDerivedObj F n).hom.unop) := Category.assoc _ _ _
    _ = _ := congrArg (fun x => (L.homologyUnop n).hom ≫ x) h'.symm

#print axioms isoExt_inv_precomp

end CasselsProjectiveResolutionPrecompScratch
