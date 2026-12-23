module

public import TruthMines.OddTrace.ResidueImage

/-!
# Computing a scheme residue degree in a field of coordinates

Both residue fields are embedded in an ambient field. Identifying
their images as two specified subfields computes the rank of the
actual map of scheme residue fields.
-/

@[expose] public section


namespace TruthMines.OddTrace


noncomputable section

namespace Twist

namespace AffineDegree

open AlgebraicGeometry CategoryTheory

universe u v

theorem identify {A B L : Type*} [Field A] [Field B] [Field L]
    (f : A →+* L) (g : B →+* L) (e : f.fieldRange = g.fieldRange) :
    ∃ i : A ≃+* B, ∀ a, g (i a) = f a := by
  let j := f.rangeRestrictFieldEquiv.trans (RingEquiv.subfieldCongr e)
  refine ⟨j.trans g.rangeRestrictFieldEquiv.symm,fun a => ?_⟩
  exact g.rangeRestrictFieldEquiv_apply_symm_apply (j a)

theorem compare {X Y : Scheme.{u}} (p : X ⟶ Y) (x : X)
    {L : Type u} [Field L] (m : X.residueField x ⟶ CommRingCat.of L)
    (F : Type v) [Field F] [Algebra F L] (E : IntermediateField F L)
    (hl : (p.residueFieldMap x ≫ m).hom.fieldRange = (algebraMap F L).fieldRange)
    (hu : m.hom.fieldRange = E.toSubfield) :
    p.residueDegree x = Module.finrank F E := by
  obtain ⟨i,hi⟩ := identify _ _ hl
  have he : m.hom.fieldRange = (algebraMap E L).fieldRange := by
    rw [hu]
    ext z
    constructor
    · intro hz
      exact ⟨⟨z,hz⟩,rfl⟩
    · rintro ⟨z,rfl⟩
      exact z.prop
  obtain ⟨j,hj⟩ := identify _ _ he
  let _ := (p.residueFieldMap x).hom.toAlgebra
  refine Algebra.finrank_eq_of_equiv_equiv i j ?_
  ext z
  change algebraMap E L (algebraMap F E (i z)) =
    algebraMap E L (j ((p.residueFieldMap x).hom z))
  rw [← IsScalarTower.algebraMap_apply,hj,hi]
  rfl

variable {R S : CommRingCat.{u}} {L : Type u} [Field L]

theorem residue_degree (g : R ⟶ S) (f : S ⟶ CommRingCat.of L)
    (F : Type v) [Field F] [Algebra F L] (E : IntermediateField F L)
    (hl : Subfield.closure (Set.range (g ≫ f).hom) = (algebraMap F L).fieldRange)
    (hu : Subfield.closure (Set.range f.hom) = E.toSubfield) :
    (Spec.map g).residueDegree (Spec.map f (zeroPoint L)) = Module.finrank F E := by
  apply compare _ _ (lift f) F E
  · rw [image,← Category.assoc,natural,Category.assoc,lift_ev,hl]
  · rw [image,lift_ev,hu]

end AffineDegree

end Twist

end

end TruthMines.OddTrace
