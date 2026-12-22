import CasselsYonedaRestrictionScratch
import CasselsProjectiveResolutionPrecompScratch
import Mathlib.RepresentationTheory.Homological.GroupCohomology.Shapiro

open CategoryTheory Rep groupCohomology HomologicalComplex
open CasselsYonedaRestrictionScratch CasselsProjectiveResolutionPrecompScratch

set_option autoImplicit false
noncomputable section

namespace CasselsRestrictionYonedaNaturalityScratch

variable {k H G : Type} [CommRing k] [Group H] [Group G]

/-- The native projective-resolution isomorphism for a concrete lift to
the bar resolution is the cochain comparison of that lift. -/
theorem groupCohomologyIso_via_bar_lift (A : Rep k G) (n : ℕ)
    (P : ProjectiveResolution (trivial k G k)) (b : P.complex ⟶ (barResolution k G).complex)
    (hb : b.f 0 ≫ (barResolution k G).π.f 0 = P.π.f 0) :
    (groupCohomologyIso A n P).hom =
      homologyMap (inhomogeneousCochainsIso A).hom n ≫ homologyMap (yonedaPrecomp k A b) n := by
  have he := isoExt_inv_precomp P (barResolution k G) b hb A n (R := k)
  have he₀ : homologyMap (yonedaPrecomp k A b) n =
      ((barResolution k G).isoExt n A (R := k)).inv ≫ (P.isoExt n A (R := k)).hom := by
    calc
      _ = (homologyMap (yonedaPrecomp k A b) n ≫ (P.isoExt n A (R := k)).inv) ≫
          (P.isoExt n A (R := k)).hom := by simp
      _ = _ := congrArg (fun x => x ≫ (P.isoExt n A (R := k)).hom) he
  rw [he₀]
  rfl

theorem yonedaRestrict_precomp_left (f : H →* G)
    {K K' : ChainComplex (Rep k G) ℕ} {L : ChainComplex (Rep k H) ℕ}
    {A : Rep k G} {B : Rep k H} (φ : res f A ⟶ B)
    (l : L ⟶ ((resFunctor f).mapHomologicalComplex (ComplexShape.down ℕ)).obj K)
    (e : K ⟶ K') :
    yonedaPrecomp k A e ≫ yonedaRestrict f φ l =
      yonedaRestrict f φ (l ≫ ((resFunctor f).mapHomologicalComplex (ComplexShape.down ℕ)).map e) := by
  ext i : 1
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro w
  let w' : K'.X i ⟶ A := w
  change l.f i ≫ (resFunctor f).map (e.f i ≫ w') ≫ φ =
    (l.f i ≫ (resFunctor f).map (e.f i)) ≫ (resFunctor f).map w' ≫ φ
  have hr := (resFunctor f).map_comp (e.f i) w'
  rw [hr]
  simp only [Category.assoc]

theorem yonedaRestrict_precomp_right (f : H →* G)
    {K : ChainComplex (Rep k G) ℕ} {L L' : ChainComplex (Rep k H) ℕ}
    {A : Rep k G} {B : Rep k H} (φ : res f A ⟶ B)
    (l : L ⟶ ((resFunctor f).mapHomologicalComplex (ComplexShape.down ℕ)).obj K)
    (e : L' ⟶ L) :
    yonedaRestrict f φ l ≫ yonedaPrecomp k B e = yonedaRestrict f φ (e ≫ l) := by
  ext i : 1
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro w
  let w' : K.X i ⟶ A := w
  change e.f i ≫ (l.f i ≫ (resFunctor f).map w' ≫ φ) =
    (e.f i ≫ l.f i) ≫ (resFunctor f).map w' ≫ φ
  exact (Category.assoc _ _ _).symm

theorem yonedaRestrict_factor (f : H →* G)
    {K : ChainComplex (Rep k G) ℕ} {L : ChainComplex (Rep k H) ℕ}
    {A : Rep k G} {B : Rep k H} (φ : res f A ⟶ B)
    (l : L ⟶ ((resFunctor f).mapHomologicalComplex (ComplexShape.down ℕ)).obj K) :
    yonedaRestrict f φ l =
      yonedaRestrict f φ (𝟙 _) ≫ yonedaPrecomp k B l := by
  rw [yonedaRestrict_precomp_right, Category.comp_id]

/-- Two augmentation-compatible comparisons induce the same relative
cohomology map. This uses the existing projective derived-functor comparison,
not an assumed uniqueness of explicit cocycle formulas. -/
theorem homology_yonedaRestrict_congr (S : Subgroup G)
    {X : Rep k G} (P : ProjectiveResolution X)
    (Q : ProjectiveResolution ((resFunctor S.subtype).obj X))
    {A : Rep k G} {B : Rep k S} (φ : res S.subtype A ⟶ B)
    (l m : Q.complex ⟶ ((resFunctor S.subtype).mapProjectiveResolution P).complex)
    (hl : l.f 0 ≫ ((resFunctor S.subtype).mapProjectiveResolution P).π.f 0 = Q.π.f 0)
    (hm : m.f 0 ≫ ((resFunctor S.subtype).mapProjectiveResolution P).π.f 0 = Q.π.f 0)
    (n : ℕ) :
    homologyMap (yonedaRestrict S.subtype φ l) n =
      homologyMap (yonedaRestrict S.subtype φ m) n := by
  let P₀ := (resFunctor S.subtype).mapProjectiveResolution P
  have c₁ := isoExt_inv_precomp Q P₀ l hl B n (R := k)
  have c₂ := isoExt_inv_precomp Q P₀ m hm B n (R := k)
  have hc : homologyMap (yonedaPrecomp k B l) n = homologyMap (yonedaPrecomp k B m) n :=
    (cancel_mono (Q.isoExt n B (R := k)).inv).1 (c₁.trans c₂.symm)
  rw [yonedaRestrict_factor S.subtype φ l, yonedaRestrict_factor S.subtype φ m,
      homologyMap_comp, homologyMap_comp]
  exact congrArg (fun x => homologyMap (yonedaRestrict S.subtype φ (𝟙 _)) n ≫ x) hc

#print axioms groupCohomologyIso_via_bar_lift
#print axioms homology_yonedaRestrict_congr

end CasselsRestrictionYonedaNaturalityScratch
