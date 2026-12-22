import CasselsBarRestrictionScratch

open CategoryTheory Opposite Rep Finsupp
open groupCohomology CasselsBarRestrictionScratch

set_option autoImplicit false
noncomputable section

namespace CasselsYonedaRestrictionScratch

variable {k H G : Type} [CommRing k] [Group H] [Group G]

/-- Transport cochains by restricting the coefficients, precomposing with
the comparison of chain complexes, and applying the coefficient map. -/
def yonedaRestrict (f : H →* G) {K : ChainComplex (Rep k G) ℕ} {L : ChainComplex (Rep k H) ℕ}
    {A : Rep k G} {B : Rep k H} (φ : res f A ⟶ B)
    (l : L ⟶ ((resFunctor f).mapHomologicalComplex (ComplexShape.down ℕ)).obj K) :
    K.linearYonedaObj k A ⟶ L.linearYonedaObj k B where
  f i := ModuleCat.ofHom
    ({ toFun := fun w => l.f i ≫ (resFunctor f).map w ≫ φ
       map_add' a b := by
         rw [(resFunctor f).map_add,Preadditive.add_comp,Preadditive.comp_add]
       map_smul' r w := by
         have hr : (resFunctor f).map (r • w) = r • (resFunctor f).map w := rfl
         rw [hr,Linear.smul_comp,Linear.comp_smul]
         rfl
     } : (K.X i ⟶ A) →ₗ[k] (L.X i ⟶ B))
  comm' i j _ := by
    ext w
    let w₀ : K.X i ⟶ A := w
    change L.d j i ≫ (l.f i ≫ (resFunctor f).map w₀ ≫ φ) =
      l.f j ≫ (resFunctor f).map (K.d j i ≫ w₀) ≫ φ
    have hd : L.d j i ≫ l.f i = l.f j ≫ (resFunctor f).map (K.d j i) :=
      (l.comm j i).symm
    rw [Functor.map_comp, ← Category.assoc, hd]
    simp only [Category.assoc]

theorem yonedaRestrict_f_apply (f : H →* G) {K : ChainComplex (Rep k G) ℕ}
    {L : ChainComplex (Rep k H) ℕ} {A : Rep k G} {B : Rep k H} (φ : res f A ⟶ B)
    (l : L ⟶ ((resFunctor f).mapHomologicalComplex (ComplexShape.down ℕ)).obj K) (i : ℕ)
    (w : K.X i ⟶ A) :
    (yonedaRestrict f φ l).f i w = l.f i ≫ (resFunctor f).map w ≫ φ := rfl

theorem freeLift_at_basis {A : Rep k G} {α : Type} (w : α → A) (t : α) :
    (freeLift k G A w).hom (Finsupp.single t (MonoidAlgebra.single 1 1)) = w t := by
  change Representation.freeLift A.ρ w
    (Finsupp.single t (MonoidAlgebra.single 1 1)) = _
  rw [Representation.freeLift_single_single,map_one]
  exact one_smul k _

/-- The native inhomogeneous restriction map is the bar-comparison map
after the existing inhomogeneous-cochains/linear-Yoneda isomorphism. -/
theorem cochainsMap_via_bar (f : H →* G)
    {A : Rep k G} {B : Rep k H} (φ : res f A ⟶ B) :
    cochainsMap f φ ≫ (inhomogeneousCochainsIso B).hom =
      (inhomogeneousCochainsIso A).hom ≫ yonedaRestrict f φ (barComparison f) := by
  ext n : 1
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro w
  change freeLift k H B (fun t => φ.hom (w (f ∘ t))) =
    barComponent f n ≫ (resFunctor f).map (freeLift k G A w) ≫ φ
  apply Rep.free_ext
  intro t
  change (freeLift k H B (fun t' => φ.hom (w (f ∘ t')))).hom
        (Finsupp.single t (MonoidAlgebra.single 1 1)) =
    φ.hom ((freeLift k G A w).hom
      ((barComponent f n).hom (Finsupp.single t (MonoidAlgebra.single 1 1))))
  rw [freeLift_at_basis,barComponent_single,map_one,freeLift_at_basis]

#print axioms cochainsMap_via_bar

end CasselsYonedaRestrictionScratch
