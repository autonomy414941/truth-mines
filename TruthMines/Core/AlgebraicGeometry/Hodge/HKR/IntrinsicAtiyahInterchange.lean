module

public import TruthMines.Core.AlgebraicGeometry.Hodge.HKR.IntrinsicJetShiftCoordinates
public import TruthMines.Core.AlgebraicGeometry.Hodge.HKR.LocalizationSignedBoundary

/-! # Graded interchange for the intrinsic Atiyah natural transformation

The sign property proven on actual complexes is transported through the
localization. It therefore applies to arbitrary derived objects and to
the entire word, rather than just to chain maps on representatives. -/
@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Functor CategoryTheory.Limits AlgebraicGeometry DerivedCategory
namespace TruthMines.Core.AlgebraicGeometry.Hodge.Hochschild.KernelAction
open GlobalHKR ZariskiHKR Atiyah
universe u v
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
private theorem signedBoundary_iso {D : Type u} [Category.{v} D] [Preadditive D] [HasShift D ℤ]
    (F : D ⥤ D) [F.CommShift ℤ] (a : 𝟭 D ⟶ F ⋙ shiftFunctor D (1 : ℤ))
    {Y Z : D} (e : Y ≅ Z) (n : ℤ)
    (h : a.app (Y⟦n⟧) ≫ ((F.commShiftIso n).hom.app Y)⟦(1 : ℤ)⟧' =
      n.negOnePow • ((a.app Y)⟦n⟧' ≫ (shiftFunctorComm D 1 n).hom.app (F.obj Y))) :
    a.app (Z⟦n⟧) ≫ ((F.commShiftIso n).hom.app Z)⟦(1 : ℤ)⟧' =
      n.negOnePow • ((a.app Z)⟦n⟧' ≫ (shiftFunctorComm D 1 n).hom.app (F.obj Z)) := by
  let g := e.hom
  have hs : g⟦n⟧' ≫ a.app (Z⟦n⟧) = a.app (Y⟦n⟧) ≫ (F.map (g⟦n⟧'))⟦(1 : ℤ)⟧' :=
    a.naturality (g⟦n⟧')
  have hn : a.app Y ≫ (F.map g)⟦(1 : ℤ)⟧' = g ≫ a.app Z := (a.naturality g).symm
  have ht : (shiftFunctorComm D 1 n).hom.app (F.obj Y) ≫ (F.map g)⟦n⟧'⟦(1 : ℤ)⟧' =
      (F.map g)⟦(1 : ℤ)⟧'⟦n⟧' ≫ (shiftFunctorComm D 1 n).hom.app (F.obj Z) :=
    ((shiftFunctorComm D 1 n).hom.naturality (F.map g)).symm
  apply (cancel_epi (g⟦n⟧')).mp
  rw [← Category.assoc, hs, Category.assoc, ← (shiftFunctor D (1 : ℤ)).map_comp,
    F.commShiftIso_hom_naturality, CategoryTheory.Functor.map_comp, ← Category.assoc, h,
    Linear.units_smul_comp, Linear.comp_units_smul, Category.assoc, ht,
    ← (shiftFunctor D n).map_comp_assoc, hn, CategoryTheory.Functor.map_comp, Category.assoc]

attribute [local instance] HasDerivedCategory.standard
variable {X S : Scheme.{u}} (f : X ⟶ S) [IsAffine S] [Smooth f]

abbrev intrinsicCotangentAction := (ordinaryExteriorAction f 1).mapDerivedCategory

theorem derivedJetAtiyah_shift (Y : DerivedCategory X.Modules) (n : ℤ) :
    (derivedJetAtiyah f).app (Y⟦n⟧) ≫ (((intrinsicCotangentAction f).commShiftIso n).hom.app Y)⟦(1 : ℤ)⟧' =
    n.negOnePow • (((derivedJetAtiyah f).app Y)⟦n⟧' ≫
      (shiftFunctorComm _ 1 n).hom.app ((intrinsicCotangentAction f).obj Y)) := by
  let P := (Q : CochainComplex X.Modules ℤ ⥤ DerivedCategory X.Modules)
  let T := ordinaryExteriorAction f 1
  let M := P.objPreimage Y
  apply signedBoundary_iso (intrinsicCotangentAction f) (derivedJetAtiyah f) (P.objObjPreimageIso Y) n
  exact signedBoundary_of_factor T.mapDerivedCategoryFactors (derivedJetAtiyah f) (cochainAtiyahWithForms f)
    (derivedAtiyah_coordinates f) M n (intrinsicCochainAtiyah_shift f M n)

/-- Repeated fresh jets differ from powers of the original object's
Atiyah class by the Koszul interchange sign in the genuine derived category. -/
theorem intrinsicJet_decalage (Y : DerivedCategory X.Modules) (n : ℕ) :
    successiveBoundaryPower (intrinsicCotangentAction f) (derivedJetAtiyah f) Y n =
    ((-1 : ℤ)^n.choose 2) • originalBoundaryPower (intrinsicCotangentAction f) (derivedJetAtiyah f) Y n :=
  trueBoundary_decalage _ _ _ (fun i => derivedJetAtiyah_shift f _ (i : ℤ)) n

end TruthMines.Core.AlgebraicGeometry.Hodge.Hochschild.KernelAction
