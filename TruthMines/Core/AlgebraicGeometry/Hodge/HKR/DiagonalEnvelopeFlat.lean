module

public import TruthMines.Core.AlgebraicGeometry.Hodge.HKR.DiagonalEnvelopeStalkLocalization
public import Mathlib.RingTheory.RingHom.Flat
public import Mathlib.Algebra.Category.Ring.Instances

/-!
# Flatness of the canonical tensor-envelope comparison

The geometric morphism of ring sheaves to the inverse image of the
square structure ring is flat on every stalk. The source scheme is
arbitrary over an affine base; no smoothness or coefficient coherence
is needed for this part of the comparison.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite
open TopCat.Presheaf
open scoped AlgebraicGeometry

namespace TruthMines.Core.AlgebraicGeometry.Hodge.Hochschild.GlobalHKR

universe u

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- Every stalk of the actual sheaf comparison to the geometric
diagonal is flat over the tensor-envelope stalk. -/
theorem geometricEnvelope_stalk_flat_epi {X S : Scheme.{u}} (R : CommRingCat.{u})
    (e : Spec R ≅ S) (f : X ⟶ S) (x : X) :
    let α := (stalkFunctor CommRingCat.{u} x).map (envelopeToDiagonalGerms f).hom
    α.hom.Flat ∧ Epi α := by
  dsimp only
  obtain ⟨A, j, hi, p, rfl⟩ := Scheme.exists_Spec_apply_eq x
  let v : Spec A ⟶ Spec R := (j ≫ f) ≫ e.inv
  let k : R ⟶ A := (Scheme.Spec.preimage (X := op A) (Y := op R) v).unop
  let : Algebra R A := k.hom.toAlgebra
  have hk : Spec.map k = v := Scheme.Spec.map_preimage v
  have hj : j ≫ f = Spec.map (CommRingCat.ofHom (algebraMap R A)) ≫ e.hom := by
    change j ≫ f = Spec.map k ≫ e.hom
    rw [hk]
    simp [v]
  let P : PrimeSpectrum A := p
  let a := geometricEnvelopeArrowIso R A f e j hj P
  let B := Localization.AtPrime P.asIdeal
  let D := Localization.AtPrime (diagonalPrime R A P).asIdeal
  let : Algebra (Envelope R B) D := (chartEnvelopeToLocalRing R A P).toAlgebra
  let q := (IsLocalRing.maximalIdeal B).comap (multiplication R B)
  have : IsLocalization.AtPrime D q := chartEnvelopeToLocalRing_isLocalization R A P
  exact ⟨(RingHom.Flat.respectsIso.arrow_mk_iso_iff a).2 (IsLocalization.flat D q.primeCompl),
    ((MorphismProperty.epimorphisms CommRingCat).arrow_mk_iso_iff a).2
      (IsLocalization.epi q.primeCompl D)⟩

end TruthMines.Core.AlgebraicGeometry.Hodge.Hochschild.GlobalHKR
