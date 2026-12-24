module

public import TruthMines.Core.Geometry.Hodge.HKR.DiagonalDegreeOne
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.ExtClass

/-! # Principal parts of order one on the diagonal

The affine chart of the universal Atiyah extension uses the actual square of
the diagonal ideal. The choice of inclusion sends `da` to left minus right,
as in Căldăraru, *The Mukai pairing II*, proof of Proposition 4.4.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Abelian
open scoped TensorProduct ChangeOfRings
namespace TruthMines.Core.Geometry.Hodge.Hochschild.Atiyah

open DiagonalDegreeOne
universe u
variable (k A : Type u) [CommRing k] [CommRing A] [Algebra k A]

/-- Coordinate ring of the first infinitesimal neighborhood of the diagonal. -/
abbrev principalParts := Envelope k A ⧸ (KaehlerDifferential.ideal k A) ^ 2

/-- The conormal inclusion with the left-minus-right convention. -/
def conormalInclusion :
    symmCoefficient k A (ModuleCat.of A Ω[A⁄k]) ⟶
      ModuleCat.of (Envelope k A) (principalParts k A) := by
  let e : symmCoefficient k A (ModuleCat.of A Ω[A⁄k]) ⟶
      ModuleCat.of (Envelope k A) Ω[A⁄k] :=
    ModuleCat.ofHom (X := symmCoefficient k A (ModuleCat.of A Ω[A⁄k]))
      (Y := ModuleCat.of (Envelope k A) Ω[A⁄k])
      { toFun := fun x => x
        map_add' := fun _ _ => rfl
        map_smul' := fun r x =>
          (envelope_smul_kaehler k A r (show Ω[A⁄k] from x)).symm }
  exact e ≫ ModuleCat.ofHom (X := ModuleCat.of (Envelope k A) Ω[A⁄k])
    (Y := ModuleCat.of (Envelope k A) (principalParts k A))
    (-(KaehlerDifferential.ideal k A).cotangentToQuotientSquare)

/-- Apply diagonal multiplication after reducing modulo the square of its kernel. -/
def principalAugmentation : ModuleCat.of (Envelope k A) (principalParts k A) ⟶ diagonal k A :=
  ModuleCat.ofHom (X := ModuleCat.of (Envelope k A) (principalParts k A)) (Y := diagonal k A)
    { toFun := (Algebra.TensorProduct.lmul' k (S := A)).kerSquareLift
      map_add' := map_add _
      map_smul' := fun r x => by
        change (Algebra.TensorProduct.lmul' k (S := A)).kerSquareLift
          ((Ideal.Quotient.mk _ r) * x) = multiplication k A r * _
        exact map_mul _ _ _ }

set_option backward.isDefEq.respectTransparency false in
/-- Căldăraru's differential in the genuine quotient ring. -/
theorem conormalInclusion_D (a : A) :
    conormalInclusion k A (KaehlerDifferential.D k A a) =
      Ideal.Quotient.mk _ (a ⊗ₜ[k] (1 : A) - (1 : A) ⊗ₜ[k] a) := by
  change -(Ideal.Quotient.mk _ ((1 : A) ⊗ₜ[k] a - a ⊗ₜ[k] (1 : A))) = _
  rw [map_sub, neg_sub, map_sub]

/-- On the conormal the right scalar from the jet algebra already acts by
the usual scalar of the base algebra, though the two embeddings of the base
need not agree on the entire jet algebra. -/
theorem conormalInclusion_right_smul (a : A) (v : Ω[A⁄k]) :
    conormalInclusion k A (a • v) =
      Ideal.Quotient.mk _ ((1 : A) ⊗ₜ[k] a) * conormalInclusion k A v := by
  have h := (conormalInclusion k A).hom.map_smul ((1 : A) ⊗ₜ[k] a)
    (show symmCoefficient k A (ModuleCat.of A Ω[A⁄k]) from v)
  change conormalInclusion k A (multiplication k A ((1 : A) ⊗ₜ[k] a) • v) =
    Ideal.Quotient.mk _ ((1 : A) ⊗ₜ[k] a) * conormalInclusion k A v at h
  have hμ : multiplication k A ((1 : A) ⊗ₜ[k] a) = a := by
    change Algebra.TensorProduct.lmul' k ((1 : A) ⊗ₜ[k] a) = a
    rw [Algebra.TensorProduct.lmul'_apply_tmul, one_mul]
  rwa [hμ] at h

/-- The diagonal multiplication annihilates the embedded conormal. -/
theorem conormal_aug_zero :
    conormalInclusion k A ≫ principalAugmentation k A = 0 := by
  ext x
  obtain ⟨r, rfl⟩ := KaehlerDifferential.fromIdeal_surjective k A (x : Ω[A⁄k])
  change (Algebra.TensorProduct.lmul' k (S := A)).kerSquareLift
    (-(Ideal.Quotient.mk _ r.1)) = 0
  rw [map_neg, AlgHom.kerSquareLift_mk, show Algebra.TensorProduct.lmul' k r.1 = 0 from r.2, neg_zero]

/-- The first-neighborhood extension in modules over the actual enveloping algebra. -/
def principalPartsSES : ShortComplex (ModuleCat.{u} (Envelope k A)) :=
  ShortComplex.mk (conormalInclusion k A) (principalAugmentation k A) (conormal_aug_zero k A)

set_option backward.isDefEq.respectTransparency false in
theorem principalPartsSES_shortExact : (principalPartsSES k A).ShortExact where
  mono_f := by
    apply (ModuleCat.mono_iff_injective _).mpr
    intro x y h
    exact (KaehlerDifferential.ideal k A).cotangentToQuotientSquare_injective (neg_injective h)
  exact := by
    rw [ShortComplex.moduleCat_exact_iff]
    intro x hx
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective x
    have h : r ∈ KaehlerDifferential.ideal k A := hx
    refine ⟨-(KaehlerDifferential.fromIdeal k A ⟨r, h⟩), ?_⟩
    change -((KaehlerDifferential.ideal k A).cotangentToQuotientSquare
      (-((KaehlerDifferential.ideal k A).toCotangent ⟨r,h⟩))) = _
    rw [map_neg, neg_neg]
    rfl
  epi_g := by
    apply (ModuleCat.epi_iff_surjective _).mpr
    intro x
    obtain ⟨r, hr⟩ := multiplication_surjective k A x
    exact ⟨Ideal.Quotient.mk _ r, hr⟩

/-- The extension class of the first infinitesimal neighborhood, rather than
the image of a class stipulated under an HKR isomorphism. -/
def universalClass : relativeCohomology k A (ModuleCat.of A Ω[A⁄k]) 1 :=
  (principalPartsSES_shortExact k A).extClass

set_option backward.isDefEq.respectTransparency false in
/-- The actual quotient morphism from the diagonal ideal sequence. The left
map is the negative conormal quotient because our jet injection sends
`da` to left minus right. -/
def diagonalToPrincipalParts : diagonalSES k A ⟶ principalPartsSES k A where
  τ₁ := intoIdealHom k A (ModuleCat.of A Ω[A⁄k]) (-LinearMap.id)
  τ₂ := ModuleCat.ofHom (X := ModuleCat.of (Envelope k A) (Envelope k A))
    (Y := ModuleCat.of (Envelope k A) (principalParts k A)) ((KaehlerDifferential.ideal k A)^2).mkQ
  τ₃ := 𝟙 _
  comm₁₂ := by
    ext r
    change -((KaehlerDifferential.ideal k A).cotangentToQuotientSquare
      (-(KaehlerDifferential.fromIdeal k A r))) = _
    rw [map_neg, neg_neg]
    rfl
  comm₂₃ := by ext; rfl

/-- Independently identify the jet extension with the existing geometric
degree-one functional, including the change of conormal convention. -/
theorem universalClass_eq_conormalExtOne :
    universalClass k A = conormalExtOne k A (ModuleCat.of A Ω[A⁄k]) (-LinearMap.id) := by
  let h := ShortComplex.ShortExact.extClass_naturality
    (diagonalSES_exact k A) (principalPartsSES_shortExact k A) (diagonalToPrincipalParts k A)
  change (diagonalSES_exact k A).extClass.comp
    (Ext.mk₀ (intoIdealHom k A (ModuleCat.of A Ω[A⁄k]) (-LinearMap.id))) (add_zero 1) =
    (Ext.mk₀ (𝟙 _)).comp (universalClass k A) (zero_add 1) at h
  rw [Ext.mk₀_id_comp] at h
  exact h.symm

end TruthMines.Core.Geometry.Hodge.Hochschild.Atiyah
