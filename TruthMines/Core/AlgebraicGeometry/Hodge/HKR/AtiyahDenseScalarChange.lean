module

public import TruthMines.Core.AlgebraicGeometry.Hodge.HKR.AtiyahRingedSheafification
public import TruthMines.Core.AlgebraicGeometry.Hodge.HKR.DenseModuleSite

/-! # Compatible change of coefficients across the affine-basis equivalence -/
@[expose] public noncomputable section
open CategoryTheory
namespace TruthMines.Core.AlgebraicGeometry.Hodge.Hochschild.Atiyah
open ZariskiHKR.DenseModuleSite
universe u
variable {C D : Type u} [Category.{u} C] [Category.{u} D]
  {J : GrothendieckTopology C} {K : GrothendieckTopology D}
  (G : C ⥤ D) [G.IsLocallyFull K] [G.IsCoverDense K] [G.IsDenseSubsite J K]
  {R S : Sheaf K RingCat.{u}} (ψ : R ⟶ S)
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- Restricting a module to basis opens and restricting its coefficient
ring commute: on each additive section the comparison is the identity. -/
def denseRestrictScalarSections (N : SheafOfModules.{u} S) :
    (restriction (J := J) G R).obj ((SheafOfModules.restrictScalars ψ).obj N) ≅
    (SheafOfModules.restrictScalars ((G.sheafPushforwardContinuous RingCat J K).map ψ)).obj
      ((restriction (J := J) G S).obj N) :=
  (SheafOfModules.fullyFaithfulForget _).preimageIso <| PresheafOfModules.isoMk
    (fun U => ModuleCat.isoMk (Iso.refl _) (fun _ => by rfl))
    (fun {_ _} _ => by rfl)

/-- This is the corresponding comparison in the inverse direction of the
dense equivalence: it is not an assertion that every open is affine. -/
def denseExtendRestrictionIso (M : SheafOfModules.{u} (smallRing (J := J) G S)) :
    (denseModuleSheafEquiv (J := J) G R).functor.obj
      ((SheafOfModules.restrictScalars ((G.sheafPushforwardContinuous RingCat J K).map ψ)).obj M) ≅
    (SheafOfModules.restrictScalars ψ).obj ((denseModuleSheafEquiv (J := J) G S).functor.obj M) := by
  let E := denseModuleSheafEquiv (J := J) G R
  let F := denseModuleSheafEquiv (J := J) G S
  let q := SheafOfModules.restrictScalars ((G.sheafPushforwardContinuous RingCat J K).map ψ)
  apply E.fullyFaithfulInverse.preimageIso
  exact (E.unitIso.app (q.obj M)).symm ≪≫ q.mapIso (F.unitIso.app M) ≪≫
    (denseRestrictScalarSections (J := J) G ψ (F.functor.obj M)).symm

/-- Sheafifying a basis module with its restricted action realizes the
same ordinary module as restricting its sheafification. -/
def denseSheafifyRestrictedIso
    {R₀ S₀ : Cᵒᵖ ⥤ RingCat.{u}}
    (α : R₀ ⟶ (smallRing (J := J) G R).obj) (β : S₀ ⟶ (smallRing (J := J) G S).obj)
    [Presheaf.IsLocallyInjective J α] [Presheaf.IsLocallySurjective J α]
    [Presheaf.IsLocallyInjective J β] [Presheaf.IsLocallySurjective J β]
    [J.WEqualsLocallyBijective AddCommGrpCat.{u}] [HasWeakSheafify J AddCommGrpCat.{u}]
    (q : R₀ ⟶ S₀) (h : α ≫ ((G.sheafPushforwardContinuous RingCat J K).map ψ).hom = q ≫ β)
    (M : PresheafOfModules.{u} S₀) :
    (denseModuleSheafEquiv (J := J) G R).functor.obj
      ((PresheafOfModules.sheafification α).obj ((PresheafOfModules.restrictScalars q).obj M)) ≅
    (SheafOfModules.restrictScalars ψ).obj ((denseModuleSheafEquiv (J := J) G S).functor.obj
      ((PresheafOfModules.sheafification β).obj M)) :=
  (denseModuleSheafEquiv (J := J) G R).functor.mapIso
      (sheafifyRestrictedIso α β q ((G.sheafPushforwardContinuous RingCat J K).map ψ) h M) ≪≫
    denseExtendRestrictionIso (J := J) G ψ _

end TruthMines.Core.AlgebraicGeometry.Hodge.Hochschild.Atiyah
