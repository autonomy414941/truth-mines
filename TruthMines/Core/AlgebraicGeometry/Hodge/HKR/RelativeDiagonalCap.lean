module

public import TruthMines.Core.AlgebraicGeometry.Hodge.HKR.RelativeHochschild
public import TruthMines.Core.AlgebraicGeometry.Hodge.HKR.ResolvedCapComparison

/-!
# Cap on relative Hochschild Tor

The cap action is defined directly over the original enveloping algebra
on its genuine diagonal Ext and Tor. It does not use smoothness or a
localized algebra. Exact initial scalar extension transports this action
through the standard derived scalar-extension comparison.
-/

public section

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian
open scoped TensorProduct ModuleCat.Algebra
open TruthMines.Core.AlgebraicGeometry.Hodge.Hochschild.ResolvedCap

namespace TruthMines.Core.AlgebraicGeometry.Hodge.Hochschild

universe u

section Flat

variable {S U B : Type u} [CommRing S] [CommRing U] [CommRing B]
    [HasDerivedCategory (ModuleCat.{u} S)] [HasDerivedCategory (ModuleCat.{u} U)]

set_option backward.isDefEq.respectTransparency false in
/-- The standard flat scalar-extension comparison intertwines the native
self-Ext operations on each left-derived side. -/
theorem derivedAction_flatExtension (f : S →+* U) (g : U →+* B) (hf : f.Flat)
    {p : S →+* B} (hp : g.comp f = p)
    (X : ModuleCat.{u} S) {i n k : ℕ} (x : Ext X X i) (h : i + k = n) :
    let L := ModuleCat.extendScalars f
    let F := ModuleCat.extendScalars g
    letI : PreservesFiniteLimits L := ModuleCat.preservesFiniteLimits_extendScalars_of_flat hf
    letI : L.PreservesProjectiveObjects :=
      Functor.preservesProjectiveObjects_of_adjunction_of_preservesEpimorphisms
        (ModuleCat.extendRestrictScalarsAdj f)
    let P := ProjectiveResolution.of X
    derivedAction P (ModuleCat.extendScalars p) x h ≫
        (flatExtensionCompositionOfCompEq f g hf X hp k).hom =
      (flatExtensionCompositionOfCompEq f g hf X hp n).hom ≫
        derivedAction (L.mapProjectiveResolution P) F (x.mapExactFunctor L) h := by
  subst p
  let L := ModuleCat.extendScalars f
  let F := ModuleCat.extendScalars g
  let G := ModuleCat.extendScalars (g.comp f)
  let : PreservesFiniteLimits L := ModuleCat.preservesFiniteLimits_extendScalars_of_flat hf
  let : L.PreservesProjectiveObjects :=
    Functor.preservesProjectiveObjects_of_adjunction_of_preservesEpimorphisms
      (ModuleCat.extendRestrictScalarsAdj f)
  let P := ProjectiveResolution.of X
  let s := (ModuleCat.extendScalarsComp f g).symm
  have he :
      (Functor.mapHomologicalComplexCompIso s (ComplexShape.down ℕ)).symm.app P.complex =
        extendScalarsCompOnComplex f g P.complex := by
    apply Iso.ext
    ext j : 1
    rfl
  have hd (l : ℕ) :
      exactCompositeLeftDerivedIso L F G P s l = flatExtensionCompositionOfCompEq f g hf X rfl l := by
    rw [flatExtensionCompositionOfCompEq_rfl, exactCompositeLeftDerivedIso, flatExtensionComposition]
    exact congrArg (fun d =>
      (P.isoLeftDerivedObj G l) ≪≫
        (HomologicalComplex.homologyFunctor (ModuleCat.{u} B) (ComplexShape.down ℕ) l).mapIso d ≪≫
          ((L.mapProjectiveResolution P).isoLeftDerivedObj F l).symm) he
  have hx := derivedAction_exactComposite L F G P s x h
  rw [hd, hd] at hx
  exact hx

end Flat

section Diagonal

variable (R A : Type u) [CommRing R] [CommRing A] [Algebra R A]

/-- Cap on the ordinary diagonal Ext/Tor model over the original
commutative enveloping algebra, without a smoothness assumption. The
Tor side computes classical relative Hochschild homology when the
algebra is flat over the ground ring. -/
@[expose] def relativeCap {i n k : ℕ} (x : relativeCohomology R A (ModuleCat.of A A) i)
    (h : i + k = n) : relative R A n ⟶ relative R A k :=
  letI := HasDerivedCategory.standard (ModuleCat (Envelope R A))
  derivedAction (ProjectiveResolution.of (diagonal R A))
    (ModuleCat.extendScalars (multiplication R A)) x h

/-- Additivity of the diagonal cap in the acting native Ext class. -/
theorem relativeCap_add {i n k : ℕ} (x y : relativeCohomology R A (ModuleCat.of A A) i) (h : i + k = n) :
    relativeCap R A (x + y) h = relativeCap R A x h + relativeCap R A y h := by
  let := HasDerivedCategory.standard (ModuleCat (Envelope R A))
  exact derivedAction_add (ProjectiveResolution.of (diagonal R A))
    (ModuleCat.extendScalars (multiplication R A)) x y h

/-- Successive diagonal cap operations agree with native Yoneda composition. -/
theorem relativeCap_comp {i j l n m k : ℕ}
    (x : relativeCohomology R A (ModuleCat.of A A) i)
    (y : relativeCohomology R A (ModuleCat.of A A) j)
    (hi : i + m = n) (hj : j + k = m) (hl : i + j = l) :
    relativeCap R A x hi ≫ relativeCap R A y hj =
      relativeCap R A (x.comp y hl) (show l + k = n by omega) := by
  let := HasDerivedCategory.standard (ModuleCat (Envelope R A))
  exact derivedAction_comp (ProjectiveResolution.of (diagonal R A))
    (ModuleCat.extendScalars (multiplication R A)) x y hi hj hl

/-- The identity extension acts as the identity on diagonal Tor. -/
theorem relativeCap_unit (n : ℕ) :
    relativeCap R A (Ext.mk₀ (𝟙 (diagonal R A))) (Nat.zero_add n) = 𝟙 (relative R A n) := by
  let := HasDerivedCategory.standard (ModuleCat (Envelope R A))
  exact derivedAction_unit (ProjectiveResolution.of (diagonal R A))
    (ModuleCat.extendScalars (multiplication R A)) n

end Diagonal

end TruthMines.Core.AlgebraicGeometry.Hodge.Hochschild
