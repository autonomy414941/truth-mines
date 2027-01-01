/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.FiniteNormDivisor
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.LocalOrderTransport
public import Mathlib.AlgebraicGeometry.OrderOfVanishing

/-! # Scheme orders versus local norm orders on a finite affine cover

The function-field and stalk appearing in the scheme's principal divisor
are transported from the ordinary fraction field and the localization at
the given prime. No regularity assumption is needed.
-/

@[expose] public noncomputable section
open _root_.AlgebraicGeometry CategoryTheory TopologicalSpace Order

namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.ChowPush

universe u

variable {A : CommRingCat.{u}} [IsDomain A] [IsNoetherianRing A]

set_option backward.isDefEq.respectTransparency false

/-- A rational function on the affine scheme in its native generic stalk. -/
abbrev affineRatFunction (A : CommRingCat.{u}) [IsDomain A] (z : FractionRing A) :
    (Spec A).functionField :=
  (FractionRing.algEquiv A (Spec A).functionField) z

omit [IsNoetherianRing A] in
/-- Passage from affine functions through any stalk to the generic stalk. -/
theorem stalk_fraction_tower (p : Spec A) (a : A) :
    algebraMap ((Spec A).presheaf.stalk p) (Spec A).functionField
      ((StructureSheaf.toStalk A p) a) = algebraMap A (Spec A).functionField a := by
  exact ConcreteCategory.congr_hom (StructureSheaf.toStalk_stalkSpecializes
    ((genericPoint_spec (Spec A)).specializes (Set.mem_univ p))) a

/-- At a point of codimension one, the native geometric order homomorphism
is the native order of the localized ring on the genuine fraction field. -/
theorem affine_ordHom (p : PrimeSpectrum A) (hp : coheight (show Spec A from p) = 1)
    (z : FractionRing A) :
    (Spec A).ordHom p hp
        ((FractionRing.algEquiv A (Spec A).functionField) z) =
      letI : Ring.KrullDimLE 1 (Localization.AtPrime p.asIdeal) :=
        Ring.krullDimLE_iff.mpr (by rw [IsLocalization.AtPrime.ringKrullDim_eq_height p.asIdeal,
          idealHeight_eq_coheight A p,hp]; exact le_rfl)
      Ring.ordFrac (Localization.AtPrime p.asIdeal) z := by
  let R := Localization.AtPrime p.asIdeal
  let E := (Spec A).functionField
  let T := (Spec A).presheaf.stalk p
  let : Ring.KrullDimLE 1 R := Ring.krullDimLE_iff.mpr (by
    rw [IsLocalization.AtPrime.ringKrullDim_eq_height p.asIdeal,idealHeight_eq_coheight A p,hp]
    exact le_rfl)
  let : Ring.KrullDimLE 1 T := krullDimLE_of_coheight_le (X := Spec A) (z := p) (n := 1) (by simpa using hp.le)
  let e := (Spec.stalkIso A p).symm.commRingCatIsoToRingEquiv
  let φ := (FractionRing.algEquiv A E).toRingHom
  change Ring.ordFrac T (φ z) = Ring.ordFrac R z
  apply order_fraction_map e φ _ z
  have he (a : A) : e (algebraMap A R a) = (StructureSheaf.toStalk A p) a :=
    (StructureSheaf.stalkIso A p).commutes a
  have hh : φ.comp (algebraMap R (FractionRing A)) =
      (algebraMap T E).comp e.toRingHom := by
    apply IsLocalization.ringHom_ext p.asIdeal.primeCompl
    ext a
    simp only [RingHom.comp_apply]
    change φ (algebraMap R (FractionRing A) (algebraMap A R a)) =
      algebraMap T E (e (algebraMap A R a))
    rw [← IsScalarTower.algebraMap_apply,he,stalk_fraction_tower]
    exact (FractionRing.algEquiv A E).commutes a
  exact RingHom.congr_fun hh

/-- The signed (integer) order at the affine point. -/
theorem affine_ord (p : PrimeSpectrum A) (hp : coheight (show Spec A from p) = 1)
    (z : FractionRing A) (hz : z ≠ 0) :
    (Spec A).ord ((FractionRing.algEquiv A (Spec A).functionField) z) p =
      letI : Ring.KrullDimLE 1 (Localization.AtPrime p.asIdeal) :=
        Ring.krullDimLE_iff.mpr (by rw [IsLocalization.AtPrime.ringKrullDim_eq_height p.asIdeal,
          idealHeight_eq_coheight A p,hp]; exact le_rfl)
      WithZero.log (Ring.ordFrac (Localization.AtPrime p.asIdeal) z) := by
  have hn : (FractionRing.algEquiv A (Spec A).functionField) z ≠ 0 :=
    (map_ne_zero _).mpr hz
  rw [Scheme.ord_eq_unzero_ordHom hp hn,WithZero.toAdd_unzero_eq_log,affine_ordHom p hp]

end TruthMines.Core.AlgebraicGeometry.EtaleMotives.ChowPush
