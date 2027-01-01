module

public import TruthMines.Core.AlgebraicGeometry.Hodge.HKR.DenseModuleTensor
public import TruthMines.Core.AlgebraicGeometry.Hodge.HKR.ZariskiHKRCalculus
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

open CategoryTheory CategoryTheory.Abelian AlgebraicGeometry Opposite
open scoped MonoidalCategory TensorProduct ModuleCat.Algebra

namespace TruthMines.Core.AlgebraicGeometry.Hodge.Hochschild.ZariskiHKR

open DenseModuleSite TruthMines.Core.AlgebraicGeometry.Hodge.Hochschild

universe u

/-- Comparison over the structure sheaf, from the genuine affine basis to the
standard category of scheme modules on ordinary opens. -/
def ordinaryModuleEquiv (X : Scheme.{u}) : SheafOfModules (siteRingSheaf X) ≌ X.Modules :=
  denseModuleSheafEquiv (J := Scheme.AffineZariskiSite.grothendieckTopology X)
    (Scheme.AffineZariskiSite.toOpensFunctor X) X.ringCatSheaf

variable {X S : Scheme.{u}} (f : X ⟶ S) [IsAffine S] [Smooth f]

/-- The ordinary module sheaf extending the chartwise diagonal Tor modules. -/
def ordinaryTor (n : ℕ) : X.Modules :=
  (ordinaryModuleEquiv X).functor.obj (nativeZariskiSheaf f n)

/-- The ordinary module sheaf extending the chartwise exterior Kähler modules. -/
def ordinaryForms (n : ℕ) : X.Modules :=
  (ordinaryModuleEquiv X).functor.obj (formsZariskiSheaf f n)

/-- The ordinary module sheaf extending the chartwise diagonal Ext modules. -/
def ordinaryExt (n : ℕ) : X.Modules :=
  (ordinaryModuleEquiv X).functor.obj (siteExtSheaf f n)

/-- The ordinary module sheaf extending the chartwise dual exterior Kähler modules. -/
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

/-- Recover chart sections of an extended module, by an isomorphism over the
actual section ring, not only by an additive comparison. -/
def ordinarySectionsIso (X : Scheme.{u}) (M : SheafOfModules (siteRingSheaf X))
    (U : X.AffineZariskiSite) :
    ((ordinaryModuleEquiv X).functor.obj M).val.obj (op U.toOpens) ≅ M.val.obj (op U) :=
  (PresheafOfModules.evaluation (siteRingSheaf X).obj (op U)).mapIso
    ((SheafOfModules.forget (siteRingSheaf X)).mapIso ((ordinaryModuleEquiv X).unitIso.app M).symm)

/-- Sections of the ordinary Tor extension on a genuine affine chart. -/
abbrev ordinaryTorSectionsIso (n : ℕ) (U : X.AffineZariskiSite) :
    (ordinaryTor f n).val.obj (op U.toOpens) ≅ nativeSections f n U :=
  ordinarySectionsIso X (nativeZariskiSheaf f n) U

/-- Sections of the ordinary Ext extension on a genuine affine chart. -/
abbrev ordinaryExtSectionsIso (n : ℕ) (U : X.AffineZariskiSite) :
    (ordinaryExt f n).val.obj (op U.toOpens) ≅ extSections f U n :=
  ordinarySectionsIso X (siteExtSheaf f n) U

/-- Sections of the extended exterior Kähler module on an affine chart. -/
abbrev ordinaryFormsSectionsIso (n : ℕ) (U : X.AffineZariskiSite) :
    (ordinaryForms f n).val.obj (op U.toOpens) ≅ (siteFormsPresheaf f n).obj (op U) :=
  ordinarySectionsIso X (formsZariskiSheaf f n) U

/-- Sections of the extended dual exterior Kähler module on an affine chart. -/
abbrev ordinaryPolyDualSectionsIso (n : ℕ) (U : X.AffineZariskiSite) :
    (ordinaryPolyDual f n).val.obj (op U.toOpens) ≅ (sitePolyDual f n).obj (op U) :=
  ordinarySectionsIso X (sitePolyDualSheaf f n) U

/-- Canonical isomorphism of ordinary sheaf tensors induced by two module isomorphisms. -/
def ordinaryTensorIso (X : Scheme.{u}) {M N M' N' : X.Modules}
    (e : M ≅ M') (g : N ≅ N') : ordinaryTensor X M N ≅ ordinaryTensor X M' N' :=
  sheafTensorIso X.sheaf e g

/-- The unit sends a tensor of sections into sections of the sheaf tensor.
It is not asserted to be an isomorphism on arbitrary opens. -/
def ordinaryTensorUnitAt (X : Scheme.{u}) (M N : X.Modules) (V : TopologicalSpace.Opens X) :
    (sectionTensor X.sheaf M N).obj (op V) ⟶ (ordinaryTensor X M N).val.obj (op V) :=
  ((moduleSheafifyAdj X.sheaf).unit.app (sectionTensor X.sheaf M N)).app (op V)

set_option backward.isDefEq.respectTransparency false in
/-- Evaluating a transported pairing on a chart recovers the original
pairing on the corresponding two chart sections. -/
theorem ordinaryPairing_tmul (X : Scheme.{u}) (U : X.AffineZariskiSite)
    {M N Q : SheafOfModules (siteRingSheaf X)}
    (h : Presheaf.IsSheaf (Scheme.AffineZariskiSite.grothendieckTopology X)
      (sectionTensor (siteCommRingSheaf X) M N).presheaf)
    (p : pointwiseTensorSheaf (siteCommRingSheaf X) M N h ⟶ Q)
    (x : M.val.obj (op U)) (y : N.val.obj (op U)) :
    let E := ordinaryModuleEquiv X
    let G := Scheme.AffineZariskiSite.toOpensFunctor X
    (ordinarySectionsIso X Q U).hom
      (((denseTensorPresentation G X.sheaf M N h).inv ≫ E.functor.map p).val.app (op U.toOpens)
        (ordinaryTensorUnitAt X (E.functor.obj M) (E.functor.obj N) U.toOpens
          ((ordinarySectionsIso X M U).inv x ⊗ₜ[affineSectionRing U] (ordinarySectionsIso X N U).inv y))) =
      p.val.app (op U) (x ⊗ₜ[affineSectionRing U] y) := by
  let E := ordinaryModuleEquiv X
  let G := Scheme.AffineZariskiSite.toOpensFunctor X
  let t := denseTensorAtBasis G X.sheaf M N h
  let q := (denseTensorPresentation G X.sheaf M N h).inv ≫ E.functor.map p
  let z := x ⊗ₜ[affineSectionRing U] y
  have h₀ := denseTensorPresentation_pairing G X.sheaf M N Q h p
  have he := congrArg (fun a : pointwiseTensorSheaf (siteCommRingSheaf X) M N h ⟶ Q =>
    a.val.app (op U) z) h₀
  have hd : t.hom.val.app (op U) z =
      ordinaryTensorUnitAt X (E.functor.obj M) (E.functor.obj N) U.toOpens
        ((ordinarySectionsIso X M U).inv x ⊗ₜ[affineSectionRing U] (ordinarySectionsIso X N U).inv y) :=
    denseTensorAtBasis_tmul G X.sheaf M N h (op U) x y
  change (ordinarySectionsIso X Q U).hom (q.val.app (op U.toOpens) (t.hom.val.app (op U) z)) =
    p.val.app (op U) z at he
  change (ordinarySectionsIso X Q U).hom (q.val.app (op U.toOpens) _) = p.val.app (op U) z
  exact (congrArg (fun a => (ordinarySectionsIso X Q U).hom (q.val.app (op U.toOpens) a))
    hd.symm).trans he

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
      (ordinaryTensorIso X (ordinaryExtHKRIso f i) (ordinaryHKRIso f (i + k))).hom :=
  denseTensorPresentation_natural (Scheme.AffineZariskiSite.toOpensFunctor X) X.sheaf
    (siteExtHKRSheafIso f i) (zariskiHKRSheafIso f (i + k))
    (siteCapTensorSheaf f i k).isSheaf (siteContractionTensorSheaf f i k).isSheaf

set_option backward.isDefEq.respectTransparency false in
theorem ordinaryYonedaInput_natural (i j : ℕ) :
    (ordinaryModuleEquiv X).functor.map (yonedaSheafTensorHKR f i j).hom ≫
      (ordinaryWedgeInput f i j).hom =
    (ordinaryYonedaInput f i j).hom ≫
      (ordinaryTensorIso X (ordinaryExtHKRIso f i) (ordinaryExtHKRIso f j)).hom :=
  denseTensorPresentation_natural (Scheme.AffineZariskiSite.toOpensFunctor X) X.sheaf
    (siteExtHKRSheafIso f i) (siteExtHKRSheafIso f j)
    (siteYonedaTensorSheaf f i j).isSheaf (siteWedgeTensorSheaf f i j).isSheaf

set_option backward.isDefEq.respectTransparency false in
/-- The native cap versus exterior contraction square in the actual category
of modules over the ordinary Zariski structure sheaf. -/
theorem ordinaryZariskiHKRCapSquare (i k : ℕ) :
    (ordinaryTensorIso X (ordinaryExtHKRIso f i) (ordinaryHKRIso f (i + k))).hom ≫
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
    (ordinaryTensorIso X (ordinaryExtHKRIso f i) (ordinaryExtHKRIso f j)).hom ≫ ordinaryWedge f i j =
    ordinaryYoneda f i j ≫ (ordinaryExtHKRIso f (i + j)).hom := by
  apply (cancel_epi (ordinaryYonedaInput f i j).hom).mp
  rw [← Category.assoc, ← ordinaryYonedaInput_natural f i j]
  simp only [ordinaryWedge, ordinaryYoneda, Category.assoc, Iso.hom_inv_id_assoc, ordinaryExtHKRIso,
    Functor.mapIso_hom, ← Functor.map_comp, siteYonedaHKRSquare]

set_option maxHeartbeats 500000 in
set_option backward.isDefEq.respectTransparency false in
/-- On affine sections, the ordinary action sends a genuine sheaf-tensor
generator to the native diagonal-Tor cap value. -/
theorem ordinaryCap_on_affine (U : X.AffineZariskiSite) (i k : ℕ)
    (x : extSections f U i) (w : nativeSections f (i + k) U) :
    letI := siteGroundAlgebra f U
    (ordinaryTorSectionsIso f k U).hom
      ((ordinaryCap f i k).val.app (op U.toOpens)
        (ordinaryTensorUnitAt X (ordinaryExt f i) (ordinaryTor f (i + k)) U.toOpens
          ((ordinaryExtSectionsIso f i U).inv x ⊗ₜ[affineSectionRing U]
            (ordinaryTorSectionsIso f (i + k) U).inv w))) =
    relativeCap (baseGlobalSections S) (affineSectionRing U) x
      (rfl : i + k = i + k) w := by
  let := siteGroundAlgebra f U
  have h := ordinaryPairing_tmul X U (M := siteExtSheaf f i)
    (N := nativeZariskiSheaf f (i + k)) (Q := nativeZariskiSheaf f k)
    (siteCapTensorSheaf f i k).isSheaf (siteCapSheaf f i k) x w
  exact h.trans (siteCapPresheaf_tmul f U i k x w)

set_option maxHeartbeats 500000 in
set_option backward.isDefEq.respectTransparency false in
/-- On affine sections, ordinary Yoneda multiplication evaluates a genuine
sheaf-tensor generator to the native Yoneda composite. -/
theorem ordinaryYoneda_on_affine (U : X.AffineZariskiSite) (i j : ℕ)
    (x : extSections f U i) (y : extSections f U j) :
    letI := siteGroundAlgebra f U
    (ordinaryExtSectionsIso f (i + j) U).hom
      ((ordinaryYoneda f i j).val.app (op U.toOpens)
        (ordinaryTensorUnitAt X (ordinaryExt f i) (ordinaryExt f j) U.toOpens
          ((ordinaryExtSectionsIso f i U).inv x ⊗ₜ[affineSectionRing U]
            (ordinaryExtSectionsIso f j U).inv y))) =
    x.comp y (rfl : i + j = i + j) := by
  let := siteGroundAlgebra f U
  have h := ordinaryPairing_tmul X U (M := siteExtSheaf f i)
    (N := siteExtSheaf f j) (Q := siteExtSheaf f (i + j))
    (siteYonedaTensorSheaf f i j).isSheaf (siteYonedaSheaf f i j) x y
  exact h.trans (siteYonedaPresheaf_tmul f U i j x y)

end TruthMines.Core.AlgebraicGeometry.Hodge.Hochschild.ZariskiHKR
