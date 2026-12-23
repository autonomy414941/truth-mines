module

public import TruthMines.Core.Geometry.Hodge.HKR.DenseModuleTensor
public import TruthMines.Core.Geometry.Hodge.HKR.ZariskiHKRCalculus
public import Mathlib.AlgebraicGeometry.Modules.Sheaf

/-!
# Ordinary Zariski module-sheaf HKR

For a smooth morphism with affine base, the genuine diagonal Tor and Ext on
affine charts descend to module sheaves on all ordinary Zariski opens.
The HKR identifications on those charts descend to isomorphisms over
the structure sheaf, not only to additive isomorphisms.

The modules here are the intrinsic extensions of the chartwise modules.
No identification with intrinsic derived sheaf Ext on the fiber product,
global Todd-corrected operation, or global derived splitting is asserted.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite
open scoped MonoidalCategory

namespace TruthMines.Core.Geometry.Hodge.Hochschild.ZariskiHKR

open DenseModuleSite

universe u

/-- Comparison over the structure sheaf, from the genuine affine basis to the
standard category of scheme modules on ordinary opens. -/
def ordinaryModuleEquiv (X : Scheme.{u}) : SheafOfModules (siteRingSheaf X) ≌ X.Modules :=
  denseModuleSheafEquiv (J := Scheme.AffineZariskiSite.grothendieckTopology X)
    (Scheme.AffineZariskiSite.toOpensFunctor X) X.ringCatSheaf

variable {X S : Scheme.{u}} (f : X ⟶ S) [IsAffine S] [Smooth f]

/-- Diagonal Tor on ordinary Zariski opens. -/
def ordinaryTor (n : ℕ) : X.Modules :=
  (ordinaryModuleEquiv X).functor.obj (nativeZariskiSheaf f n)

/-- Exterior Kähler forms on ordinary Zariski opens. -/
def ordinaryForms (n : ℕ) : X.Modules :=
  (ordinaryModuleEquiv X).functor.obj (formsZariskiSheaf f n)

/-- Diagonal Ext on ordinary Zariski opens. -/
def ordinaryExt (n : ℕ) : X.Modules :=
  (ordinaryModuleEquiv X).functor.obj (siteExtSheaf f n)

/-- Dual exterior Kähler forms on ordinary Zariski opens. -/
def ordinaryPolyDual (n : ℕ) : X.Modules :=
  (ordinaryModuleEquiv X).functor.obj (sitePolyDualSheaf f n)

/-- Homological HKR as an actual ordinary Zariski module isomorphism. -/
def ordinaryHKRIso (n : ℕ) : ordinaryTor f n ≅ ordinaryForms f n :=
  (ordinaryModuleEquiv X).functor.mapIso (zariskiHKRSheafIso f n)

/-- Cohomological HKR as an actual ordinary Zariski module isomorphism. -/
def ordinaryExtHKRIso (n : ℕ) : ordinaryExt f n ≅ ordinaryPolyDual f n :=
  (ordinaryModuleEquiv X).functor.mapIso (siteExtHKRSheafIso f n)

/-- Tensor in the category of ordinary scheme modules, given by sheafification
of the standard tensor presheaf. -/
abbrev ordinaryTensor (X : Scheme.{u}) (M N : X.Modules) : X.Modules :=
  sheafTensor X.sheaf M N

set_option backward.isDefEq.respectTransparency false in
/-- The ordinary tensor of the native cap inputs, identified with the
extension of the already-sheafy chart tensor. -/
def ordinaryCapInput (i k : ℕ) :
    (ordinaryModuleEquiv X).functor.obj (siteCapTensorSheaf f i k) ≅
      ordinaryTensor X (ordinaryExt f i) (ordinaryTor f (i + k)) :=
  denseTensorPresentation (Scheme.AffineZariskiSite.toOpensFunctor X) X.sheaf
    (siteExtSheaf f i) (nativeZariskiSheaf f (i + k)) (siteCapTensorSheaf f i k).isSheaf

set_option backward.isDefEq.respectTransparency false in
/-- The corresponding tensor comparison for exterior contraction. -/
def ordinaryContractionInput (i k : ℕ) :
    (ordinaryModuleEquiv X).functor.obj (siteContractionTensorSheaf f i k) ≅
      ordinaryTensor X (ordinaryPolyDual f i) (ordinaryForms f (i + k)) :=
  denseTensorPresentation (Scheme.AffineZariskiSite.toOpensFunctor X) X.sheaf
    (sitePolyDualSheaf f i) (formsZariskiSheaf f (i + k)) (siteContractionTensorSheaf f i k).isSheaf

set_option backward.isDefEq.respectTransparency false in
/-- The tensor comparison for the native Yoneda product. -/
def ordinaryYonedaInput (i j : ℕ) :
    (ordinaryModuleEquiv X).functor.obj (siteYonedaTensorSheaf f i j) ≅
      ordinaryTensor X (ordinaryExt f i) (ordinaryExt f j) :=
  denseTensorPresentation (Scheme.AffineZariskiSite.toOpensFunctor X) X.sheaf
    (siteExtSheaf f i) (siteExtSheaf f j) (siteYonedaTensorSheaf f i j).isSheaf

set_option backward.isDefEq.respectTransparency false in
/-- The tensor comparison for the genuine exterior wedge. -/
def ordinaryWedgeInput (i j : ℕ) :
    (ordinaryModuleEquiv X).functor.obj (siteWedgeTensorSheaf f i j) ≅
      ordinaryTensor X (ordinaryPolyDual f i) (ordinaryPolyDual f j) :=
  denseTensorPresentation (Scheme.AffineZariskiSite.toOpensFunctor X) X.sheaf
    (sitePolyDualSheaf f i) (sitePolyDualSheaf f j) (siteWedgeTensorSheaf f i j).isSheaf

/-- Ordinary Zariski cap with the actual sheaf tensor as source. -/
def ordinaryCap (i k : ℕ) :
    ordinaryTensor X (ordinaryExt f i) (ordinaryTor f (i + k)) ⟶ ordinaryTor f k :=
  (ordinaryCapInput f i k).inv ≫ (ordinaryModuleEquiv X).functor.map (siteCapSheaf f i k)

/-- The exterior contraction on the ordinary structure sheaf. -/
def ordinaryContraction (i k : ℕ) :
    ordinaryTensor X (ordinaryPolyDual f i) (ordinaryForms f (i + k)) ⟶ ordinaryForms f k :=
  (ordinaryContractionInput f i k).inv ≫ (ordinaryModuleEquiv X).functor.map (exteriorContractionSheaf f i k)

/-- Ordinary Yoneda multiplication with the actual sheaf tensor as source. -/
def ordinaryYoneda (i j : ℕ) :
    ordinaryTensor X (ordinaryExt f i) (ordinaryExt f j) ⟶ ordinaryExt f (i + j) :=
  (ordinaryYonedaInput f i j).inv ≫ (ordinaryModuleEquiv X).functor.map (siteYonedaSheaf f i j)

/-- Exterior wedge of the polyvector modules on ordinary opens. -/
def ordinaryWedge (i j : ℕ) :
    ordinaryTensor X (ordinaryPolyDual f i) (ordinaryPolyDual f j) ⟶ ordinaryPolyDual f (i + j) :=
  (ordinaryWedgeInput f i j).inv ≫ (ordinaryModuleEquiv X).functor.map (exteriorWedgeSheaf f i j)

set_option backward.isDefEq.respectTransparency false in
theorem ordinaryCapInput_natural (i k : ℕ) :
    (ordinaryModuleEquiv X).functor.map (capSheafTensorHKR f i k).hom ≫
      (ordinaryContractionInput f i k).hom =
    (ordinaryCapInput f i k).hom ≫
      (sheafTensorIso X.sheaf (ordinaryExtHKRIso f i) (ordinaryHKRIso f (i + k))).hom :=
  denseTensorPresentation_natural (Scheme.AffineZariskiSite.toOpensFunctor X) X.sheaf
    (siteExtHKRSheafIso f i) (zariskiHKRSheafIso f (i + k))
    (siteCapTensorSheaf f i k).isSheaf (siteContractionTensorSheaf f i k).isSheaf

set_option backward.isDefEq.respectTransparency false in
theorem ordinaryYonedaInput_natural (i j : ℕ) :
    (ordinaryModuleEquiv X).functor.map (yonedaSheafTensorHKR f i j).hom ≫
      (ordinaryWedgeInput f i j).hom =
    (ordinaryYonedaInput f i j).hom ≫
      (sheafTensorIso X.sheaf (ordinaryExtHKRIso f i) (ordinaryExtHKRIso f j)).hom :=
  denseTensorPresentation_natural (Scheme.AffineZariskiSite.toOpensFunctor X) X.sheaf
    (siteExtHKRSheafIso f i) (siteExtHKRSheafIso f j)
    (siteYonedaTensorSheaf f i j).isSheaf (siteWedgeTensorSheaf f i j).isSheaf

set_option backward.isDefEq.respectTransparency false in
/-- The native cap versus exterior contraction square in the actual category
of modules over the ordinary Zariski structure sheaf. -/
theorem ordinaryZariskiHKRCapSquare (i k : ℕ) :
    (sheafTensorIso X.sheaf (ordinaryExtHKRIso f i) (ordinaryHKRIso f (i + k))).hom ≫
      ordinaryContraction f i k =
    ordinaryCap f i k ≫ (ordinaryHKRIso f k).hom := by
  apply (cancel_epi (ordinaryCapInput f i k).hom).mp
  rw [← Category.assoc, ← ordinaryCapInput_natural f i k]
  simp only [ordinaryContraction, ordinaryCap, Category.assoc, Iso.hom_inv_id_assoc, ordinaryHKRIso,
    Functor.mapIso_hom, ← Functor.map_comp, siteCapHKRSquare]

set_option backward.isDefEq.respectTransparency false in
/-- The native Yoneda versus exterior wedge square in the actual category of
modules over the ordinary Zariski structure sheaf. -/
theorem ordinaryZariskiHKRYonedaSquare (i j : ℕ) :
    (sheafTensorIso X.sheaf (ordinaryExtHKRIso f i) (ordinaryExtHKRIso f j)).hom ≫ ordinaryWedge f i j =
    ordinaryYoneda f i j ≫ (ordinaryExtHKRIso f (i + j)).hom := by
  apply (cancel_epi (ordinaryYonedaInput f i j).hom).mp
  rw [← Category.assoc, ← ordinaryYonedaInput_natural f i j]
  simp only [ordinaryWedge, ordinaryYoneda, Category.assoc, Iso.hom_inv_id_assoc, ordinaryExtHKRIso,
    Functor.mapIso_hom, ← Functor.map_comp, siteYonedaHKRSquare]


end TruthMines.Core.Geometry.Hodge.Hochschild.ZariskiHKR
