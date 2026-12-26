module
public import Mathlib.CategoryTheory.Localization.CalculusOfFractions
public import Mathlib.CategoryTheory.Functor.Derived.PointwiseRightDerived

/-!
# Pointwise right-derived functors via left fractions

A partial localization computation need not assume that a total right
derived functor exists on the whole category. We give a colimit
criterion at an object, using the left fraction description of arrows
into that object. Applied to closed support on the small etale site,
this identifies the unrestricted cohomological degree range of the
canonical derived support value.
-/

@[expose] public section
noncomputable section
namespace TruthMines.Core.CategoryTheory.DerivedPointwiseFractions
open _root_.CategoryTheory _root_.CategoryTheory.Limits
variable {A D E : Type*} [Category A] [Category D] [Category E]
  (Q : A ⥤ D) (W : MorphismProperty A) [Q.IsLocalization W] [W.HasLeftCalculusOfFractions]
  (F : A ⥤ E) (G : D ⥤ E) (α : F ⟶ Q ⋙ G)
  (P : A → Prop) (hP : ∀ C, P C → IsIso (α.app C))
  (Y : A) (hY : P Y)
  (h : ∀ B, Nonempty (Q.obj Y ≅ Q.obj B) →
    ∃ C, ∃ u : B ⟶ C, P C ∧ IsIso (Q.map u))

/-- A pointwise right-derived value is computed at a representative on
which the comparison is invertible, provided every isomorphic
localized representative can be mapped by an inverted morphism to
another such object. Left fractions are essential: the denominator
goes out of the target representative. -/
def pointwiseAt : (Functor.LeftExtension.mk G α).IsPointwiseLeftKanExtensionAt (Q.obj Y) := by
  let jY := CostructuredArrow.mk (𝟙 (Q.obj Y))
  letI := hP Y hY
  refine {desc := fun s => inv (α.app Y) ≫ s.ι.app jY, fac := ?_, uniq := ?_}
  · intro s j
    obtain ⟨φ, hφ⟩ := Localization.exists_leftFraction Q W j.hom
    obtain ⟨C,u,hC,hu⟩ := h φ.Y' ⟨asIso (Q.map φ.s)⟩
    let v := φ.s ≫ u
    have hv : IsIso (Q.map v) := by dsimp [v]; rw [Functor.map_comp]; infer_instance
    let jC := CostructuredArrow.mk (inv (Q.map v))
    let d := inv (α.app Y) ≫ s.ι.app jY
    have he : Q.map (φ.f ≫ u) ≫ inv (Q.map v) = j.hom := by
      rw [← cancel_mono (Q.map v), Category.assoc, IsIso.inv_hom_id, Category.comp_id,
        hφ]
      dsimp [v]
      rw [Functor.map_comp, Functor.map_comp, φ.map_comp_map_s_assoc]
    let a : j ⟶ jC := CostructuredArrow.homMk (φ.f ≫ u) he
    let b : jY ⟶ jC := CostructuredArrow.homMk v (by simp [jC,jY])
    have ha : F.map (φ.f ≫ u) ≫ s.ι.app jC = s.ι.app j := by
      simpa [a] using s.ι.naturality a
    have hb : F.map v ≫ s.ι.app jC = s.ι.app jY := by
      simpa [b] using s.ι.naturality b
    have := hP C hC
    have hvF : IsIso (F.map v) := by
      have hv' : IsIso (F.map v ≫ α.app C) := by
        rw [α.naturality]
        change IsIso (α.app Y ≫ G.map (Q.map v))
        infer_instance
      exact (isIso_comp_right_iff _ _).1 hv'
    have hd : α.app C ≫ G.map (inv (Q.map v)) ≫ d = s.ι.app jC := by
      apply (cancel_epi (F.map v)).1
      rw [← Category.assoc, α.naturality, Category.assoc]
      change α.app Y ≫ G.map (Q.map v) ≫ G.map (inv (Q.map v)) ≫ d = _
      rw [← Functor.map_comp_assoc, IsIso.hom_inv_id, _root_.CategoryTheory.Functor.map_id, Category.id_comp]
      dsimp [d]
      rw [IsIso.hom_inv_id_assoc, hb]
    change (α.app j.left ≫ G.map j.hom) ≫ d = s.ι.app j
    rw [← he, Functor.map_comp]
    simp only [Category.assoc]
    change α.app j.left ≫ (Q ⋙ G).map (φ.f ≫ u) ≫ G.map (inv (Q.map v)) ≫ d = _
    rw [← α.naturality_assoc, hd, ha]
  · intro s m hm
    have e := hm jY
    change (α.app Y ≫ G.map (𝟙 (Q.obj Y))) ≫ m = s.ι.app jY at e
    simp [← e]
end TruthMines.Core.CategoryTheory.DerivedPointwiseFractions
