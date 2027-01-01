/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.Deformation.GlobalTime
public import Mathlib.Algebra.Category.Ring.Constructions

/-! # Trivialization on the parameter torus, with its projections -/

open _root_.AlgebraicGeometry CategoryTheory CategoryTheory.Limits LaurentPolynomial
open scoped TensorProduct
@[expose] public noncomputable section
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.NormalDeformation
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
universe u
variable {k R : Type u} [CommRing k] [CommRing R] [Algebra k R]

abbrev torus (k : Type u) [CommRing k] := Spec (CommRingCat.of (LaurentPolynomial k))

def torusInclusion (k : Type u) [CommRing k] :
    torus k ⟶ Spec (CommRingCat.of (Polynomial k)) :=
  Spec.map (CommRingCat.ofHom (Polynomial.toLaurent (R := k)))

def torusBase (k : Type u) [CommRing k] : torus k ⟶ Spec (CommRingCat.of k) :=
  Spec.map (CommRingCat.ofHom (LaurentPolynomial.C (R := k)))

/-- The inclusion of the parameter torus in the affine line is a morphism over the base. -/
@[reassoc] theorem torusInclusion_over (k : Type u) [CommRing k] :
    torusInclusion k ≫ Spec.map (CommRingCat.ofHom (Polynomial.C (R := k))) = torusBase k := by
  rw [torusInclusion,torusBase,← Spec.map_comp]
  apply congrArg Spec.map
  exact CommRingCat.hom_ext (RingHom.ext fun a ↦ Polynomial.toLaurent_C a)

def torusScalar (k R : Type u) [CommRing k] [CommRing R] [Algebra k R] :
    LaurentPolynomial k →+* LaurentPolynomial R :=
  (LaurentPolynomial.invert (R := R)).toRingEquiv.toRingHom.comp
    (AddMonoidAlgebra.mapRingHom ℤ (algebraMap k R))

def torusToTime : Spec (CommRingCat.of (LaurentPolynomial R)) ⟶ torus k :=
  Spec.map (CommRingCat.ofHom (torusScalar k R))

def torusToChart (I : Ideal R) :
    Spec (CommRingCat.of (LaurentPolynomial R)) ⟶ deformationScheme I :=
  Spec.map (CommRingCat.ofHom (extendedRees I).val.toRingHom)

theorem torusToChart_original (I : Ideal R) :
    torusToChart I ≫ toOriginal I = torusBase R := by
  simp only [torusToChart,toOriginal,← Spec.map_comp]; rfl

theorem torusScalar_parameter (I : Ideal R) :
    (torusScalar k R).comp Polynomial.toLaurent =
      (extendedRees I).val.toRingHom.comp (baseParameter k I) := by
  apply Polynomial.ringHom_ext
  · intro a
    change LaurentPolynomial.invert ((AddMonoidAlgebra.mapRingHom ℤ (algebraMap k R))
      (Polynomial.toLaurent (Polynomial.C a))) = (baseParameter k I (Polynomial.C a)).val
    rw [baseParameter_C,Polynomial.toLaurent_C]
    change LaurentPolynomial.invert ((AddMonoidAlgebra.mapRingHom ℤ (algebraMap k R))
      (AddMonoidAlgebra.single 0 a)) = LaurentPolynomial.C _
    rw [AddMonoidAlgebra.mapRingHom_single,LaurentPolynomial.single_eq_C,LaurentPolynomial.invert_C]
  · change LaurentPolynomial.invert ((AddMonoidAlgebra.mapRingHom ℤ (algebraMap k R))
      (Polynomial.toLaurent Polynomial.X)) = (baseParameter k I Polynomial.X).val
    rw [baseParameter_X,Polynomial.toLaurent_X]
    change LaurentPolynomial.invert ((AddMonoidAlgebra.mapRingHom ℤ (algebraMap k R))
      (AddMonoidAlgebra.single 1 1)) = T (-1)
    rw [AddMonoidAlgebra.mapRingHom_single,map_one]
    exact invert_T 1

/-- The open parameter torus pulls the affine deformation back to the Laurent
extension, compatibly both with the original-scheme map and with the torus coordinate. -/
theorem torusChartCartesian (I : Ideal R) :
    IsPullback (torusToChart I) (torusToTime (k := k) (R := R)) (toAffineLine k I) (torusInclusion k) := by
  let _ : IsLocalization ((Submonoid.powers (Polynomial.X : Polynomial k)).map (baseParameter k I))
      (LaurentPolynomial R) := by
    rw [Submonoid.map_powers,baseParameter_X]
    exact away_isLocalization I
  exact isPullback_SpecMap_of_isPushout _ _ _ _
    (CommRingCat.isPushout_of_isLocalization (baseParameter k I) (torusScalar k R)
      (torusScalar_parameter I) (Submonoid.powers Polynomial.X))

def torusProductEquiv : R ⊗[k] LaurentPolynomial k ≃ₐ[R] LaurentPolynomial R :=
  (AddMonoidAlgebra.scalarTensorEquiv (M := ℤ) k R).trans LaurentPolynomial.invert

def torusProductIso : Spec (CommRingCat.of (LaurentPolynomial R)) ≅
    pullback (Spec.map (CommRingCat.ofHom (algebraMap k R))) (torusBase k) :=
  Scheme.Spec.mapIso (torusProductEquiv (k := k) (R := R)).toRingEquiv.toCommRingCatIso.op ≪≫
    (pullbackSpecIso k R (LaurentPolynomial k)).symm

theorem torusProductCartesian :
    IsPullback (torusBase R) (torusToTime (k := k) (R := R))
      (Spec.map (CommRingCat.ofHom (algebraMap k R))) (torusBase k) := by
  let e := torusProductIso (k := k) (R := R)
  have fst : e.hom ≫ pullback.fst _ _ = torusBase R := by
    change (Spec.map (CommRingCat.ofHom (torusProductEquiv (k := k) (R := R)).toRingEquiv.toRingHom) ≫
      (pullbackSpecIso k R (LaurentPolynomial k)).inv) ≫ pullback.fst _ _ = _
    rw [Category.assoc,pullbackSpecIso_inv_fst,← Spec.map_comp]
    apply congrArg Spec.map
    exact CommRingCat.hom_ext (RingHom.ext fun a ↦ (torusProductEquiv (k := k) (R := R)).commutes a)
  have snd : e.hom ≫ pullback.snd _ _ = torusToTime (k := k) (R := R) := by
    change (Spec.map (CommRingCat.ofHom (torusProductEquiv (k := k) (R := R)).toRingEquiv.toRingHom) ≫
      (pullbackSpecIso k R (LaurentPolynomial k)).inv) ≫ pullback.snd _ _ = _
    rw [Category.assoc,pullbackSpecIso_inv_snd,← Spec.map_comp]
    apply congrArg Spec.map
    refine CommRingCat.hom_ext (RingHom.ext fun z ↦ ?_)
    change LaurentPolynomial.invert ((AddMonoidAlgebra.scalarTensorEquiv k R) ((1:R) ⊗ₜ[k] z)) = _
    rw [AddMonoidAlgebra.scalarTensorEquiv_tmul,one_smul]
    rfl
  exact .of_iso_pullback ⟨by rw [← fst,← snd,Category.assoc,Category.assoc,pullback.condition]⟩ e fst snd

end TruthMines.Core.AlgebraicGeometry.EtaleMotives.NormalDeformation
