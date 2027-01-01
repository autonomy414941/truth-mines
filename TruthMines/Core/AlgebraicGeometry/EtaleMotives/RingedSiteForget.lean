module

public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Sheafification
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Colimits
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Abelian

/-! # Exact forgetting of module sheaves on a ringed site -/

@[expose] public section
open CategoryTheory CategoryTheory.Functor Limits
universe u v w
noncomputable section
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {D : Type u} [Category.{v} D] {J : GrothendieckTopology D}
variable [HasSheafify J Ab.{w}] [J.WEqualsLocallyBijective Ab.{w}]
variable (T : Sheaf J RingCat.{w})

/-- Forgetting module structure commutes with finite colimits of sheaves.
Unlike the topological-space case, the site here need not be a category of opens. -/
theorem ringedSite_toAb_finiteColimits : PreservesFiniteColimits (SheafOfModules.toSheaf.{w} T) where
  preservesFiniteColimits K _ _ := by
    constructor
    intro F
    let G := SheafOfModules.toSheaf.{w} T
    let E := SheafOfModules.forget.{w} T
    let L := PresheafOfModules.sheafification (𝟙 T.obj)
    have : PreservesFiniteColimits (L ⋙ G) :=
      preservesFiniteColimits_of_natIso (PresheafOfModules.sheafificationCompToSheaf (𝟙 T.obj)).symm
    have : PreservesColimit ((F ⋙ E) ⋙ L) G :=
      preservesColimit_of_preserves_colimit_cocone
        (isColimitOfPreserves L (colimit.isColimit (F ⋙ E)))
        (isColimitOfPreserves (L ⋙ G) (colimit.isColimit (F ⋙ E)))
    let e : ((F ⋙ E) ⋙ L) ≅ F :=
      Functor.isoWhiskerLeft F (asIso (PresheafOfModules.sheafificationAdjunction (𝟙 T.obj)).counit) ≪≫ Functor.rightUnitor F
    exact preservesColimit_of_iso_diagram G e

end TruthMines.Core.AlgebraicGeometry.EtaleMotives
