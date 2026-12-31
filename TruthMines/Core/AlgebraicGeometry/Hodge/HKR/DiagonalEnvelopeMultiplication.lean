module

public import TruthMines.Core.AlgebraicGeometry.Hodge.HKR.GeometricDiagonalChangeOfRings

/-! # The geometric coefficient action is multiplication

On either tensor factor the geometric diagonal restricts by the identity.
Thus restriction of arbitrary geometric coefficients to the envelope is
the usual multiplication action, not just some flat-epimorphic change
of rings with the same source and target.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open TopCat.Presheaf

namespace TruthMines.Core.AlgebraicGeometry.Hodge.Hochschild.GlobalHKR

universe u

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

local instance (Z : TopCat.{u}) : HasPushouts (TopCat.Sheaf CommRingCat.{u} Z) :=
  inferInstanceAs (HasPushouts (Sheaf (Opens.grothendieckTopology Z) CommRingCat.{u}))

variable {X Y S : Scheme.{u}}

/-- The geometric adjoint ring map at a stalk is the original scheme
map at that same point under the true stalk-of-inverse-image comparison. -/
theorem inverseImageToStructure_stalk (s : X ⟶ Y) (x : X) :
    (inverseImageStructureRingStalkIso s x).hom ≫
      (stalkFunctor CommRingCat.{u} x).map (inverseImageToStructure s).hom = s.stalkMap x := by
  rw [inverseImageStructureRingStalkIso_hom]
  apply stalk_hom_ext
  intro V hx
  simp only [Category.assoc, stalkFunctor_map_germ_assoc, Scheme.Hom.germ_stalkMap]
  let F : TopCat.Presheaf CommRingCat.{u} (X : TopCat) := (inverseImageStructureRing s).obj
  let v := (inverseImageToStructure s).hom
  let unit := ((TopCat.Sheaf.pullbackPushforwardAdjunction CommRingCat s.base).unit.app Y.sheaf).hom
  change unit.app (op V) ≫ _ ≫ _ ≫ (stalkFunctor CommRingCat.{u} x).map v = _
  trans unit.app (op V) ≫ F.germ (s ⁻¹ᵁ V) x hx ≫ (stalkFunctor CommRingCat.{u} x).map v
  · apply congrArg (unit.app (op V) ≫ ·)
    exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ (stalkFunctor CommRingCat.{u} x).map v)
      (stalkPushforward_germ CommRingCat s.base F V x hx))
  rw [stalkFunctor_map_germ (s ⁻¹ᵁ V) x hx v]
  have h := congrArg (fun (a : Y.sheaf ⟶ (TopCat.Sheaf.pushforward CommRingCat s.base).obj X.sheaf) =>
    a.hom.app (op V)) (inverseImageToStructure_triangle s)
  change unit.app (op V) ≫ v.app (op (s ⁻¹ᵁ V)) = s.app V at h
  exact (Category.assoc _ _ _).symm.trans
    (congrArg (· ≫ X.presheaf.germ (s ⁻¹ᵁ V) x hx) h)

/-- A scheme-theoretic retraction gives a genuine ring-sheaf section. -/
theorem retractionToInverseImage_section (s : X ⟶ Y) (r : Y ⟶ X) (h : s ≫ r = 𝟙 X) :
    retractionToInverseImage s r h ≫ inverseImageToStructure s = 𝟙 X.sheaf := by
  let a := retractionToInverseImage s r h ≫ inverseImageToStructure s
  have ha (x : X) : (stalkFunctor CommRingCat.{u} x).map a.hom = 𝟙 _ := by
    let t := (X.presheaf.stalkCongr (.of_eq (show r (s x) = x from
      congrArg (fun (g : X ⟶ X) => g x) h))).hom
    rw [← cancel_epi t]
    change t ≫ (stalkFunctor CommRingCat.{u} x).map
      ((retractionToInverseImage s r h).hom ≫ (inverseImageToStructure s).hom) = t ≫ 𝟙 _
    rw [Functor.map_comp, ← Category.assoc, retractionToInverseImage_stalk,
      Category.assoc, inverseImageToStructure_stalk, ← Scheme.Hom.stalkMap_comp,
      Scheme.Hom.stalkMap_congr_hom _ _ h, Scheme.Hom.stalkMap_id]
  apply (sheafToPresheaf (Opens.grothendieckTopology X) CommRingCat.{u}).map_injective
  apply NatTrans.ext
  funext U
  apply ConcreteCategory.hom_ext
  intro z
  apply TopCat.Presheaf.section_ext X.sheaf U.unop
  intro x hx
  have he := congrArg (X.presheaf.germ U.unop x hx ≫ ·) (ha x)
  rw [stalkFunctor_map_germ] at he
  exact ConcreteCategory.congr_hom he z

/-- As a sheaf morphism the action through the geometric diagonal is exactly
the tensor multiplication folding the two structure sheaves. -/
theorem geometricEnvelope_multiplication (f : X ⟶ S) :
    envelopeToDiagonalGerms f ≫ inverseImageToStructure (pullback.diagonal f) =
      pushout.desc (𝟙 X.sheaf) (𝟙 X.sheaf) (by simp) := by
  apply pushout.hom_ext
  · rw [left_envelopeToDiagonalGerms_assoc, pushout.inl_desc]
    exact retractionToInverseImage_section _ _ _
  · rw [right_envelopeToDiagonalGerms_assoc, pushout.inr_desc]
    exact retractionToInverseImage_section _ _ _

end TruthMines.Core.AlgebraicGeometry.Hodge.Hochschild.GlobalHKR
