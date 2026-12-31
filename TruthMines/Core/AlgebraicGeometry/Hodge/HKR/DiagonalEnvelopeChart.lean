module

public import TruthMines.Core.AlgebraicGeometry.Hodge.HKR.DiagonalGermStalkMaps

/-!
# The affine chart of the geometric diagonal envelope

Record compatibility on the ground field and on both local-ring factors,
not just abstract isomorphisms of the source and target.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace AlgebraicGeometry Opposite
open TopCat.Presheaf
open scoped AlgebraicGeometry

namespace TruthMines.Core.AlgebraicGeometry.Hodge.Hochschild.GlobalHKR

universe u

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {X S : Scheme.{u}}

/-- The constant-sheaf stalk isomorphism sends a scalar to the germ
of its global constant section, using the sheafification map. -/
theorem constantRingStalkIso_hom (x : X) (k : CommRingCat.{u}) :
    (constantRingStalkIso X x k).hom =
    (toSheafify (Opens.grothendieckTopology X) ((Functor.const (Opens X)ᵒᵖ).obj k)).app (op ⊤) ≫
      germ (X := (X : TopCat)) (((constantSheaf (Opens.grothendieckTopology X) CommRingCat).obj k).obj)
        ⊤ x trivial := by
  let P := (Functor.const (Opens X)ᵒᵖ).obj k
  have h := (isColimitConstCocone (OpenNhds x)ᵒᵖ k).comp_coconePointUniqueUpToIso_hom
    (colimit.isColimit ((OpenNhds.inclusion x).op ⋙ P)) (op (⟨⊤, trivial⟩ : OpenNhds x))
  change 𝟙 k ≫ _ = germ (X := (X : TopCat)) P ⊤ x trivial at h
  rw [Category.id_comp] at h
  change _ ≫ _ = _
  rw [h]
  exact stalkFunctor_map_germ (X := (X : TopCat)) ⊤ x trivial
    (toSheafify (Opens.grothendieckTopology X) P)

/-- The ground-ring action defined by sheafification is precisely restriction
of global base scalars followed by the germ on the source scheme. -/
theorem groundStructureStalk_eq (f : X ⟶ S) (x : X) :
    groundStructureStalk f x = f.appTop ≫ X.presheaf.germ ⊤ x trivial := by
  let J := Opens.grothendieckTopology X
  let hT := isTerminalTop (α := Opens X)
  let a := constantSheafAdj J CommRingCat.{u} hT
  let P := (Functor.const (Opens X)ᵒᵖ).obj (Γ(S, ⊤))
  have h : a.unit.app (Γ(S, ⊤)) ≫ (groundStructure f).hom.app (op ⊤) = f.appTop :=
    groundStructure_unit f
  have hunit : a.unit.app (Γ(S, ⊤)) = (toSheafify J P).app (op ⊤) := by
    change ((constantPresheafAdj CommRingCat hT).comp (sheafificationAdjunction J CommRingCat)).unit.app _ = _
    simp [Adjunction.comp_unit_app, P]
  rw [hunit] at h
  unfold groundStructureStalk
  rw [constantRingStalkIso_hom, Category.assoc]
  rw [TopCat.Presheaf.stalkFunctor_map_germ (X := (X : TopCat)) ⊤ x trivial (groundStructure f).hom]
  exact (Category.assoc ..).symm.trans (congrArg (· ≫ _) h)

section Chart

variable (R A : CommRingCat.{u}) [Algebra R A] (f : X ⟶ S) (e : Spec R ≅ S)
  (j : Spec A ⟶ X) [IsOpenImmersion j]
  (hj : j ≫ f = Spec.map (CommRingCat.ofHom (algebraMap R A)) ≫ e.hom)

local instance chartMapStalkIso {U V : Scheme.{u}} (i : U ⟶ V) [hi : IsOpenImmersion i] (x : U) :
    IsIso (i.stalkMap x) := (IsOpenImmersion.iff_isIso_stalkMap.mp hi).2 x

/-- The actual local-ring chart on the source. -/
def chartSourceStalkIso (p : PrimeSpectrum A) :
    X.presheaf.stalk (j p) ≅ CommRingCat.of (Localization.AtPrime p.asIdeal) :=
  asIso (j.stalkMap p) ≪≫ Spec.stalkIso A p

/-- The native base ring in the sheaf envelope identifies with the
coordinate ring of any affine presentation of the base. -/
def chartBaseRingIso : Γ(S, ⊤) ≅ R :=
  Scheme.Γ.mapIso e.op ≪≫ Scheme.ΓSpecIso R

/-- In an affine chart the ground action on the source stalk really is
the structure algebra R → A followed by localization at p. -/
theorem chart_ground_square
    (hj : j ≫ f = Spec.map (CommRingCat.ofHom (algebraMap R A)) ≫ e.hom)
    (p : PrimeSpectrum A) :
    groundStructureStalk f (j p) ≫ (chartSourceStalkIso A j p).hom =
      (chartBaseRingIso R e).hom ≫ CommRingCat.ofHom (algebraMap R A) ≫
        CommRingCat.ofHom (algebraMap A (Localization.AtPrime p.asIdeal)) := by
  rw [groundStructureStalk_eq]
  change (_ ≫ _) ≫ j.stalkMap p ≫ (Spec.stalkIso A p).hom = _
  simp only [Category.assoc, Scheme.Hom.germ_stalkMap_assoc]
  change f.appTop ≫ j.appTop ≫ (Spec A).presheaf.germ ⊤ p trivial ≫ (Spec.stalkIso A p).hom = _
  rw [Spec.germ_stalkMapIso_hom (R := A) p]
  change f.appTop ≫ j.appTop ≫ (Scheme.ΓSpecIso A).hom ≫ _ =
    (e.hom.appTop ≫ (Scheme.ΓSpecIso R).hom) ≫ _ ≫ _
  have ht := congrArg (fun (l : Spec A ⟶ S) => l.appTop) hj
  simp only [Scheme.Hom.comp_appTop] at ht
  rw [reassoc_of% ht]
  rw [Scheme.ΓSpecIso_naturality_assoc (show R ⟶ A from CommRingCat.ofHom (algebraMap R A))]
  simp only [Category.assoc]

end Chart

end TruthMines.Core.AlgebraicGeometry.Hodge.Hochschild.GlobalHKR
