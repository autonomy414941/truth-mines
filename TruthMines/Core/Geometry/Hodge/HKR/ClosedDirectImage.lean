module

public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.Topology.Sheaves.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Colimits
public import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor

/-!
# Exact direct image of modules under a closed embedding

Direct image is exact for arbitrary sheaves of modules, with no
quasi-coherence or flatness condition on the coefficient-ring map:
on the closed subset the abelian stalks are unchanged, and off it they
are zero. This applies also to the inverse-image ring of a geometric
diagonal, not just to the structure sheaf on its source.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open TopCat.Presheaf
open scoped AlgebraicGeometry

namespace TruthMines.Core.Geometry.Hodge.Hochschild.GlobalHKR

universe u

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- Colimits of ringed-space modules are sheafified presheaf-module colimits;
forgetting scalars preserves finite colimits. -/
theorem forgetModuleSheaf_preservesFiniteColimits {X : TopCat.{u}} (R : Sheaf (Opens.grothendieckTopology X) RingCat.{u}) :
    PreservesFiniteColimits (SheafOfModules.toSheaf.{u} R) := by
  let A := PresheafOfModules.sheafification.{u} (𝟙 R.obj)
  let U := SheafOfModules.toSheaf.{u} R
  let B := SheafOfModules.forget.{u} R
  let adj := PresheafOfModules.sheafificationAdjunction.{u} (𝟙 R.obj)
  have ce : B ⋙ A ≅ 𝟭 _ := asIso adj.counit
  have e := PresheafOfModules.sheafificationCompToSheaf.{u} (𝟙 R.obj)
  constructor
  intro J _ _
  constructor
  intro K
  let K' := K ⋙ B
  have : PreservesColimit K' (A ⋙ U) := preservesColimit_of_natIso K' e.symm
  have : PreservesColimit (K' ⋙ A) U :=
    preservesColimit_of_preserves_colimit_cocone
      (isColimitOfPreserves A (colimit.isColimit K'))
      (isColimitOfPreserves (A ⋙ U) (colimit.isColimit K'))
  exact preservesColimit_of_iso_diagram U ((Functor.associator _ _ _) ≪≫
    Functor.isoWhiskerLeft K ce ≪≫ K.rightUnitor)

variable {X Y : TopCat.{u}}

private abbrev abStalk (X : TopCat.{u}) (p : X) : X.Sheaf Ab.{u} ⥤ Ab.{u} :=
  TopCat.Sheaf.forget Ab.{u} X ⋙ stalkFunctor Ab.{u} p

private def stalkPushMap (f : X ⟶ Y) (x : X) :
    TopCat.Sheaf.pushforward Ab.{u} f ⋙ abStalk Y (f x) ⟶ abStalk X x where
  app M := TopCat.Presheaf.stalkPushforward Ab.{u} f M.obj x
  naturality {M N} h := by
    apply stalk_hom_ext
    intro V hxV
    change ((f _* M.obj).germ V (f x) hxV) ≫
        ((stalkFunctor Ab.{u} (f x)).map ((TopCat.Presheaf.pushforward Ab.{u} f).map h.hom) ≫
          TopCat.Presheaf.stalkPushforward Ab.{u} f N.obj x) =
      ((f _* M.obj).germ V (f x) hxV) ≫
        (TopCat.Presheaf.stalkPushforward Ab.{u} f M.obj x ≫ (stalkFunctor Ab.{u} x).map h.hom)
    simp

private theorem outsideStalkZero (f : X ⟶ Y) (hf : Topology.IsClosedEmbedding f)
    (M : X.Sheaf Ab.{u}) {y : Y} (hy : y ∉ Set.range f) :
    IsZero ((f _* M.obj).stalk y) := by
  let P := f _* M.obj
  let O : Opens Y := ⟨(Set.range f)ᶜ, hf.isClosed_range.isOpen_compl⟩
  rw [IsZero.iff_id_eq_zero]
  apply stalk_hom_ext
  intro V hyV
  change P.germ V y hyV ≫ 𝟙 _ = _ ≫ 0
  rw [Category.comp_id, comp_zero]
  let W := V ⊓ O
  have hyW : y ∈ W := ⟨hyV, hy⟩
  have he : (Opens.map f).obj W = ⊥ := by
    ext x
    change (f x ∈ V ∧ f x ∉ Set.range f) ↔ False
    simp
  have hT := M.isTerminalOfEqEmpty he
  have hz : IsZero (P.obj (op W)) := (IsZero.iff_id_eq_zero _).2 (hT.hom_ext _ _)
  rw [← P.germ_res (homOfLE (inf_le_left : W ≤ V)) y hyW]
  rw [hz.eq_of_src (P.germ W y hyW) 0, comp_zero]

private theorem abClosedPushforward_exact (f : X ⟶ Y) (hf : Topology.IsClosedEmbedding f)
    (K : ShortComplex (X.Sheaf Ab.{u})) (hex : K.Exact) :
    (K.map (TopCat.Sheaf.pushforward Ab.{u} f)).Exact := by
  apply (TopCat.Sheaf.exact_iff_stalkFunctor_map_exact _).mpr
  intro y
  by_cases h : y ∈ Set.range f
  · obtain ⟨x, rfl⟩ := h
    let α := stalkPushMap f x
    have each (M : X.Sheaf Ab.{u}) : IsIso (α.app M) :=
      TopCat.Presheaf.stalkPushforward.stalkPushforward_iso_of_isInducing
        Ab.{u} hf.isInducing M.obj x
    have : IsIso α := (NatTrans.isIso_iff_isIso_app α).mpr each
    exact ShortComplex.exact_of_iso (K.mapNatIso (asIso α).symm)
      ((TopCat.Sheaf.exact_iff_stalkFunctor_map_exact K).mp hex x)
  · apply ShortComplex.exact_of_isZero_X₂
    exact outsideStalkZero f hf K.X₂ h

/-- Direct image on all sheaves of modules on a topologically closed
embedded ringed subspace preserves homology. The sheaf of rings on the
source need not be the restriction of the target sheaf of rings. -/
theorem closedPushforward_preservesHomology (f : X ⟶ Y) (hf : Topology.IsClosedEmbedding f)
    {R : Sheaf (Opens.grothendieckTopology X) RingCat.{u}} {S : Sheaf (Opens.grothendieckTopology Y) RingCat.{u}}
    (φ : S ⟶ (TopCat.Sheaf.pushforward RingCat f).obj R) :
    (SheafOfModules.pushforward.{u} (F := Opens.map f) φ).PreservesHomology := by
  let U := SheafOfModules.toSheaf.{u} R
  let V := SheafOfModules.toSheaf.{u} S
  have : U.Additive := { map_add := rfl }
  have h₁ := forgetModuleSheaf_preservesFiniteColimits R
  have h₂ := forgetModuleSheaf_preservesFiniteColimits S
  let G := SheafOfModules.pushforward.{u} (F := Opens.map f) φ
  have : G.Additive := { map_add := rfl }
  apply (G.exact_tfae.out 2 3).mp
  intro K hex
  apply ((K.map G).exact_map_iff_of_faithful V).mp
  exact abClosedPushforward_exact f hf (K.map U) (hex.map U)

end TruthMines.Core.Geometry.Hodge.Hochschild.GlobalHKR
