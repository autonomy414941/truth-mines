module

public import TruthMines.Core.AlgebraicGeometry.Hodge.HKR.AtiyahGermDirectImageExt
public import TruthMines.Core.AlgebraicGeometry.Hodge.HKR.GeometricAtiyahDiagonalCoefficient

/-! # Evaluating the known geometric diagonal comparison on a native extension
Localization retains the ambient germ action on the nonreduced jet. Its
counit is used only at the diagonal-supported endpoints. Thus the inverse
comparison is explicitly exact localization followed by closed pushforward,
not the pushforward of an extension over the reduced structure sheaf.
-/
@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TopologicalSpace
open CategoryTheory.Abelian
namespace TruthMines.Core.AlgebraicGeometry.Hodge.Hochschild.Atiyah
open GlobalHKR ZariskiHKR
universe u
variable {X S : Scheme.{u}} (f : X ⟶ S) [IsAffine S] [IsSeparated f]
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

attribute [local instance] localize_additive localize_left_exact

abbrev restrictGermToEnvelope :=
  coefficientPushforward (𝟙 (X : TopCat)) (scalarMapOverId (envelopeToDiagonalGerms f))

/-- Actual localization of an arbitrary native exact extension, with its
endpoint actions restored by the counit on germ modules. -/
def germLocalizationOfClass {M N : ringModules (inverseImageStructureRing (pullback.diagonal f))}
    {n : ℕ} (x : Ext.{u} ((restrictGermToEnvelope f).obj M) ((restrictGermToEnvelope f).obj N) n) :
    Ext.{u} M N n :=
  (Ext.mk₀ (localizeGermIso f M).inv).comp
    ((x.mapExactFunctor (localizeEnvelope f)).comp (Ext.mk₀ (localizeGermIso f N).hom) (add_zero n))
    (zero_add n)

theorem geometricEnvelopeExt_localization (R : CommRingCat.{u}) (eS : Spec R ≅ S)
    {M N : ringModules (inverseImageStructureRing (pullback.diagonal f))} {n : ℕ}
    (x : Ext.{u} ((restrictGermToEnvelope f).obj M) ((restrictGermToEnvelope f).obj N) n) :
    geometricEnvelopeExt R eS f M N n x = germLocalizationOfClass f x := by
  rfl

/-- Exact realization of a tensor-envelope class with diagonal endpoints;
the middle extension objects retain all nilpotent ambient scalars. -/
def realizeDiagonalExtension {M N : X.Modules} {n : ℕ}
    (x : Ext.{u} ((envelopeRestriction f).obj M) ((envelopeRestriction f).obj N) n) :
    Ext.{u} ((diagonalPushforward f).obj M) ((diagonalPushforward f).obj N) n :=
  germClassOnSquare f (germLocalizationOfClass f x)

/-- The pre-existing geometric comparison sends this explicit extension
back to the identical starting Ext class in every degree. -/
theorem geometricDiagonalExtOverEnvelope_realize (R : CommRingCat.{u}) (eS : Spec R ≅ S)
    {M N : X.Modules} {n : ℕ} (x : Ext.{u} ((envelopeRestriction f).obj M) ((envelopeRestriction f).obj N) n) :
    geometricDiagonalExtOverEnvelope R eS f M N n (realizeDiagonalExtension f x) = x := by
  unfold realizeDiagonalExtension
  rw [geometricDiagonalExtOverEnvelope_germ]
  apply (geometricEnvelopeExt R eS f _ _ n).injective
  have h : geometricEnvelopeExt R eS f _ _ n (closedPushExt (𝟙 (X : TopCat))
      (scalarMapOverId (envelopeToDiagonalGerms f)) Topology.IsClosedEmbedding.id (germLocalizationOfClass f x)) =
      germLocalizationOfClass f x := by
    unfold geometricEnvelopeExt
    exact closedPushExt_recover _ _ _ _ _ _
  exact h.trans (geometricEnvelopeExt_localization f R eS x).symm

end TruthMines.Core.AlgebraicGeometry.Hodge.Hochschild.Atiyah
