module

public import Mathlib.Algebra.Category.Ring.Adjunctions
public import Mathlib.Algebra.Category.Ring.Limits
public import Mathlib.CategoryTheory.Sites.Whiskering
/-!
# Forgetting commutative rings on sites

A limit of commutative rings which exists in the coefficient universe
remains a limit of rings, without an upper bound on the diagram's
object universe. The free commutative ring adjunction shows that its
existing limit forces its set of compatible sections to be small;
the native small-sections limits then give preservation. This yields
the actual commutative-to-ring sheaf forgetful functor on larger sites,
including the small étale site at its ordinary coefficient universe.
-/

@[expose] public section
open CategoryTheory Limits
universe u v w
noncomputable section
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- Forgetting commutativity preserves any existing limit. -/
theorem commRingForget_preservesExistingLimit {I : Type u} [Category.{v} I]
    (F : I ⥤ CommRingCat.{w}) :
    PreservesLimit F (forget₂ CommRingCat.{w} RingCat.{w}) where
  preserves {c} hc := by
    letI : HasLimit F := ⟨⟨c, hc⟩⟩
    letI : HasLimit (F ⋙ forget CommRingCat.{w}) :=
      ⟨⟨(forget CommRingCat.{w}).mapCone c, isLimitOfPreserves _ hc⟩⟩
    letI : Small.{w} (F ⋙ forget CommRingCat.{w}).sections :=
      (Types.hasLimit_iff_small_sections _).mp inferInstance
    letI : Small.{w} ((F ⋙ forget₂ CommRingCat.{w} RingCat.{w}) ⋙ forget RingCat.{w}).sections :=
      inferInstanceAs (Small.{w} (F ⋙ forget CommRingCat.{w}).sections)
    letI : PreservesLimit F (forget₂ CommRingCat.{w} RingCat.{w}) :=
      preservesLimit_of_preserves_limit_cone (CommRingCat.limitConeIsLimit F)
        (RingCat.limitConeIsLimit (F ⋙ forget₂ CommRingCat.{w} RingCat.{w}))
    exact ⟨isLimitOfPreserves _ hc⟩

/-- No universe bound on the diagram is needed for preservation. -/
theorem commRingForget_preservesLimitsOfSize :
    PreservesLimitsOfSize.{v,u} (forget₂ CommRingCat.{w} RingCat.{w}) where
  preservesLimitsOfShape := ⟨fun {F} => commRingForget_preservesExistingLimit F⟩

instance (priority := 1100) ringedSiteCommForgetSheafCompose {D : Type u} [Category.{v} D]
    (J : GrothendieckTopology D) :
    J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w}) := by
  letI : PreservesLimitsOfSize.{v,max u v} (forget₂ CommRingCat.{w} RingCat.{w}) :=
    commRingForget_preservesLimitsOfSize
  exact hasSheafCompose_of_preservesLimitsOfSize J

end TruthMines.Core.AlgebraicGeometry.EtaleMotives
