module

public import TruthMines.Core.AlgebraicGeometry.Hodge.HKR.EmbeddedExtEquivalence

/-! # Native geometric diagonal Ext equals tensor-envelope Ext

The coefficient on the square is exactly direct image along the scheme
diagonal. The proof factors that direct image through its true ring of
germs, then changes to the flat-epimorphic tensor envelope. Both
restrictions permit arbitrary coefficient modules in both slots.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace AlgebraicGeometry Opposite
open TopCat.Presheaf

namespace TruthMines.Core.AlgebraicGeometry.Hodge.Hochschild.GlobalHKR

universe u
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {X Y S : Scheme.{u}}

/-- The ringed-space adjunction factorization is the scheme structure
map, rather than an auxiliary action with the same source and target. -/
theorem inverseImageToStructure_triangle (s : X ⟶ Y) :
    (TopCat.Sheaf.pullbackPushforwardAdjunction CommRingCat s.base).unit.app Y.sheaf ≫
        (TopCat.Sheaf.pushforward CommRingCat s.base).map (inverseImageToStructure s) =
      (show Y.sheaf ⟶ (TopCat.Sheaf.pushforward CommRingCat s.base).obj X.sheaf from ⟨s.c⟩) := by
  let a := TopCat.Sheaf.pullbackPushforwardAdjunction CommRingCat s.base
  exact (a.homEquiv_unit (f := inverseImageToStructure s)).symm.trans (Equiv.apply_symm_apply _ _)

/-- An actual module on a scheme, regarded as a module for the inverse
image of the ambient structure sheaf. -/
abbrev germRestriction (s : X ⟶ Y) : X.Modules ⥤ ringModules (inverseImageStructureRing s) :=
  SheafOfModules.restrictScalars.{u} ((sheafCompose (Opens.grothendieckTopology X)
    (forget₂ _ RingCat)).map (inverseImageToStructure s))

/-- Native scheme direct image factors through the ring of germs.
The isomorphism is the identity on sections, with the scalar action
identified using the actual scheme morphism. -/
def schemeGermPushIso (s : X ⟶ Y) :
    germRestriction s ⋙ coefficientPushforward s.base
      ((TopCat.Sheaf.pullbackPushforwardAdjunction CommRingCat s.base).unit.app Y.sheaf)
      ≅ Scheme.Modules.pushforward s :=
  NatIso.ofComponents (fun M => (SheafOfModules.fullyFaithfulForget _).preimageIso <|
    PresheafOfModules.isoMk (fun U => ModuleCat.isoMk (Iso.refl _) fun r => by
      ext z
      let V := (Opens.map s.base).obj U.unop
      have h := congrArg (fun (v : Y.sheaf ⟶ (TopCat.Sheaf.pushforward CommRingCat s.base).obj X.sheaf) =>
        v.hom.app U) (inverseImageToStructure_triangle s)
      exact congrArg (fun t : X.presheaf.obj (op V) => t • (show M.val.obj (op V) from z))
        (ConcreteCategory.congr_hom h r).symm)
      (fun {_ _} _ => by rfl)) (fun {_ _} _ => by rfl)

/-- Arbitrary geometric diagonal coefficients restricted to the actual
tensor envelope, before taking any resolution or associated homology. -/
abbrev envelopeRestriction (f : X ⟶ S) : X.Modules ⥤ ringModules (diagonalEnvelopeSheaf f) :=
  germRestriction (pullback.diagonal f) ⋙
    coefficientPushforward (𝟙 (X : TopCat)) (scalarMapOverId (envelopeToDiagonalGerms f))

/-- An unconditional, all-degrees comparison of Ext on the geometric
fibre square with Ext over the tensor-envelope sheaf, for a separated
scheme over an affine base and arbitrary (not necessarily coherent) modules. -/
def geometricDiagonalExtOverEnvelope (R : CommRingCat.{u}) (e : Spec R ≅ S) (f : X ⟶ S)
    [IsSeparated f] (M N : X.Modules) (i : ℕ) :
    Abelian.Ext.{u} ((diagonalPushforward f).obj M) ((diagonalPushforward f).obj N) i ≃+
      Abelian.Ext.{u} ((envelopeRestriction f).obj M) ((envelopeRestriction f).obj N) i := by
  let s := pullback.diagonal f
  let G := coefficientPushforward s.base
    ((TopCat.Sheaf.pullbackPushforwardAdjunction CommRingCat s.base).unit.app (pullback f f).sheaf)
  let p := schemeGermPushIso s
  let a := (p.app M).symm
  let b := (p.app N).symm
  let D := Abelian.extFunctor (C := (pullback f f).Modules) i
  let α := ((D.mapIso a.symm.op).app ((diagonalPushforward f).obj N)).addCommGroupIsoToAddEquiv
  let β := ((D.obj (op (G.obj ((germRestriction s).obj M)))).mapIso b).addCommGroupIsoToAddEquiv
  exact α.trans (β.trans ((schemeClosedGermExt s ((germRestriction s).obj M)
    ((germRestriction s).obj N) i).trans
      (geometricEnvelopeExt R e f ((germRestriction s).obj M) ((germRestriction s).obj N) i).symm))

end TruthMines.Core.AlgebraicGeometry.Hodge.Hochschild.GlobalHKR
