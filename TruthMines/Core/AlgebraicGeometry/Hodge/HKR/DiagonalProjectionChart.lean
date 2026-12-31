module

public import TruthMines.Core.AlgebraicGeometry.Hodge.HKR.DiagonalEnvelopeChart

/-!
# The two geometric projection arrows in affine charts

A retraction of a section, in linked charts, recovers the genuine map
on local rings. Applied to the two projections of the square, this
computes the maps out of the two factors of the tensor envelope.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace AlgebraicGeometry Opposite
open TopCat.Presheaf
open scoped AlgebraicGeometry

namespace TruthMines.Core.AlgebraicGeometry.Hodge.Hochschild.GlobalHKR

universe u

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {X Y P Q : Scheme.{u}}

/-- In any commutative chart of a retraction of a section, the inverse
image factor map is the chart ring map, with all point transports included. -/
theorem retraction_chart_stalk (s : X ⟶ Y) (r : Y ⟶ X) (hs : s ≫ r = 𝟙 X)
    (j : P ⟶ X) (c : Q ⟶ Y) (b : Q ⟶ P) (hr : c ≫ r = b ≫ j) (q : Q)
    (hy : s (j (b q)) = c q) :
    (stalkFunctor CommRingCat.{u} (j (b q))).map (retractionToInverseImage s r hs).hom ≫
      (inverseImageStructureRingStalkIso s (j (b q))).inv ≫
      (Y.presheaf.stalkCongr (.of_eq hy)).hom ≫ c.stalkMap q =
    j.stalkMap (b q) ≫ b.stalkMap q := by
  let x := j (b q)
  have hx : r (s x) = x := congrArg (fun (g : X ⟶ X) => g x) hs
  rw [← cancel_epi (X.presheaf.stalkCongr (.of_eq hx)).hom]
  rw [reassoc_of% retractionToInverseImage_stalk s r hs x]
  simp only [x, Iso.hom_inv_id_assoc]
  rw [reassoc_of% Scheme.Hom.stalkMap_congr_point r (s x) (c q) hy]
  rw [← Scheme.Hom.stalkMap_comp]
  rw [Scheme.Hom.stalkMap_congr_hom _ _ hr q]
  simp only [Scheme.Hom.stalkMap_comp, TopCat.Presheaf.stalkCongr_hom]
  exact TopCat.Presheaf.stalkSpecializes_comp_assoc (X := (X : TopCat)) X.presheaf _ _ _

/-- With affine charts, the endpoint arrow itself is the localized ring
homomorphism induced by the homomorphism of coordinate rings. -/
theorem affine_retraction_chart_stalk (s : X ⟶ Y) (r : Y ⟶ X) (hs : s ≫ r = 𝟙 X)
    {A D : CommRingCat.{u}} (j : Spec A ⟶ X) [IsOpenImmersion j] (c : Spec D ⟶ Y)
    (k : A ⟶ D) (hr : c ≫ r = Spec.map k ≫ j) (q : PrimeSpectrum D)
    (p : PrimeSpectrum A) (hp : p = q.comap k.hom)
    (hy : s (j p) = c q) :
    (stalkFunctor CommRingCat.{u} (j p)).map (retractionToInverseImage s r hs).hom ≫
      (inverseImageStructureRingStalkIso s (j p)).inv ≫
      (Y.presheaf.stalkCongr (.of_eq hy)).hom ≫ c.stalkMap q ≫ (Spec.stalkIso D q).hom =
    (chartSourceStalkIso A j p).hom ≫ CommRingCat.ofHom
      (Localization.localRingHom p.asIdeal q.asIdeal k.hom (congrArg PrimeSpectrum.asIdeal hp)) := by
  subst p
  have h0 := retraction_chart_stalk s r hs j c (Spec.map k) hr q hy
  have h1 := congrArg (· ≫ (Spec.stalkIso D q).hom) h0
  simp only [Category.assoc] at h1
  calc
    _ = _ := h1
    _ = _ := by
      rw [← Scheme.localRingHom_comp_stalkIso k q]
      simp [chartSourceStalkIso, Category.assoc]
      rfl

end TruthMines.Core.AlgebraicGeometry.Hodge.Hochschild.GlobalHKR
