module

public import TruthMines.Core.Geometry.Hodge.HKR.AtiyahPrincipalParts
public import TruthMines.Core.Geometry.Hodge.HKR.EtaleBaseChange
public import Mathlib.Algebra.Category.CommAlgCat.Basic

/-! # Functoriality of the first diagonal thickening

All chart morphisms act on the genuine ring of jets by the quotient of
the tensor square morphism, before passage to derived categories.
-/

@[expose] public noncomputable section

open CategoryTheory
open scoped TensorProduct
namespace TruthMines.Core.Geometry.Hodge.Hochschild.Atiyah
universe u
variable {k : Type u} [CommRing k]
variable {A B T : Type u} [CommRing A] [CommRing B] [CommRing T]
  [Algebra k A] [Algebra k B] [Algebra k T]

/-- Both endpoints restrict along the same morphism, so the diagonal ideal
maps into the target diagonal ideal. -/
theorem diagonalIdeal_le_comap (g : A →ₐ[k] B) :
    KaehlerDifferential.ideal k A ≤
      (KaehlerDifferential.ideal k B).comap (Algebra.TensorProduct.map g g) := by
  let : Algebra A B := g.toRingHom.toAlgebra
  let : IsScalarTower k A B := IsScalarTower.of_algebraMap_eq'
    (RingHom.ext fun a => (g.commutes a).symm)
  intro z hz
  change multiplication k B (envelopeMap k A B z) = 0
  have e := DFunLike.congr_fun (multiplication_comp_envelopeMap k A B) z
  change multiplication k B (envelopeMap k A B z) =
    g (multiplication k A z) at e
  exact e.trans ((congrArg g (show multiplication k A z = 0 from hz)).trans g.map_zero)

/-- The ring morphism on first principal parts, induced by changing both
endpoints and not by a choice of splitting. -/
def principalMap (g : A →ₐ[k] B) : principalParts k A →ₐ[k] principalParts k B :=
  Ideal.quotientMapₐ _ (Algebra.TensorProduct.map g g)
    (le_trans (Ideal.pow_right_mono (diagonalIdeal_le_comap g) 2) (Ideal.le_comap_pow _ 2))

@[simp] theorem principalMap_mk (g : A →ₐ[k] B) (z : Envelope k A) :
    principalMap g (Ideal.Quotient.mk _ z) =
      Ideal.Quotient.mk _ (Algebra.TensorProduct.map g g z) := rfl

@[simp] theorem principalMap_id :
    principalMap (AlgHom.id k A) = AlgHom.id k (principalParts k A) := by
  ext z
  obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective z
  simp

@[simp] theorem principalMap_comp (g : A →ₐ[k] B) (h : B →ₐ[k] T) :
    principalMap (h.comp g) = (principalMap h).comp (principalMap g) := by
  ext z
  obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective z
  change Ideal.Quotient.mk _ (Algebra.TensorProduct.map (h.comp g) (h.comp g) r) =
    Ideal.Quotient.mk _ (Algebra.TensorProduct.map h h (Algebra.TensorProduct.map g g r))
  exact congrArg (Ideal.Quotient.mk _) (DFunLike.congr_fun
    (Algebra.TensorProduct.map_comp h g h g) r)

/-- Categorical form ready for precomposition with a diagram of affine charts. -/
def principalPartsFunctor : CommAlgCat.{u} k ⥤ CommAlgCat.{u} k where
  obj A := CommAlgCat.of k (principalParts k A)
  map f := CommAlgCat.ofHom (principalMap f.hom)
  map_id A := by apply CommAlgCat.hom_ext; exact principalMap_id
  map_comp f g := by apply CommAlgCat.hom_ext; exact principalMap_comp f.hom g.hom

/-- The first jets commute with the ordinary universal differential on the
generators. This fixes the sign in every chart. -/
theorem principalMap_conormalInclusion_D (g : A →ₐ[k] B) (a : A) :
    principalMap g (conormalInclusion k A (KaehlerDifferential.D k A a)) =
      conormalInclusion k B (KaehlerDifferential.D k B (g a)) := by
  rw [conormalInclusion_D, conormalInclusion_D, principalMap_mk]
  simp

/-- Scalar restriction on the conormal obtained functorially from both actual ideals. -/
def conormalMap (g : A →ₐ[k] B) : Ω[A⁄k] →ₗ[k] Ω[B⁄k] :=
  Ideal.mapCotangent _ _ (Algebra.TensorProduct.map g g) (diagonalIdeal_le_comap g)

/-- Naturality of the whole first-principal-parts injection, not just its image. -/
theorem principalMap_conormalInclusion (g : A →ₐ[k] B) (v : Ω[A⁄k]) :
    principalMap g (conormalInclusion k A v) =
      conormalInclusion k B (conormalMap g v) := by
  obtain ⟨r, rfl⟩ := KaehlerDifferential.fromIdeal_surjective k A v
  change principalMap g (-(Ideal.Quotient.mk _ r.1)) =
    -(Ideal.Quotient.mk _ (Algebra.TensorProduct.map g g r.1))
  rw [map_neg, principalMap_mk]

/-- Compare the restriction of the actual conormal with the universal
derivations. The pointwise formula also fixes the orientation. -/
theorem conormalMap_D (g : A →ₐ[k] B) (a : A) :
    conormalMap g (KaehlerDifferential.D k A a) = KaehlerDifferential.D k B (g a) := by
  apply (principalPartsSES_shortExact k B).moduleCat_injective_f
  exact (principalMap_conormalInclusion g _).symm.trans (principalMap_conormalInclusion_D g a)

/-- Naturality on the quotient: augmentation is genuinely diagonal multiplication. -/
theorem principalAugmentation_natural (g : A →ₐ[k] B) (x : principalParts k A) :
    principalAugmentation k B (principalMap g x) = g (principalAugmentation k A x) := by
  obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective x
  let : Algebra A B := g.toRingHom.toAlgebra
  let : IsScalarTower k A B := IsScalarTower.of_algebraMap_eq'
    (RingHom.ext fun a => (g.commutes a).symm)
  exact DFunLike.congr_fun (multiplication_comp_envelopeMap k A B) r

end TruthMines.Core.Geometry.Hodge.Hochschild.Atiyah
