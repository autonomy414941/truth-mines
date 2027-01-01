/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.DivisorialResidueOrder
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.CartierProperRestriction
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.ComponentFunctionOrder

/-! # The first order of a flag in the stalk is the geometric Weil order -/

@[expose] public noncomputable section
open _root_.AlgebraicGeometry CategoryTheory TopologicalSpace Order
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives
universe u
variable {X : Scheme.{u}}
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem stalkPrime_generizes (z : X) (p : PrimeSpectrum (X.presheaf.stalk z)) :
    X.fromSpecStalk z p ⤳ z :=
  (show X.fromSpecStalk z p ∈ {x : X | x ⤳ z} from Scheme.range_fromSpecStalk (X:=X) ▸ Set.mem_range_self _)

/-- Over the given stalk, localization at a prime is the generization map. -/
theorem stalkPrime_specializes_map (z : X) (p : PrimeSpectrum (X.presheaf.stalk z)) :
    X.presheaf.stalkSpecializes (stalkPrime_generizes z p) ≫ (X.fromSpecStalk z).stalkMap p =
      StructureSheaf.toStalk (X.presheaf.stalk z) p := by
  apply TopCat.Presheaf.stalk_hom_ext
  intro U hz
  rw [TopCat.Presheaf.germ_stalkSpecializes_assoc,Scheme.Hom.germ_stalkMap,
    Scheme.fromSpecStalk_app hz]
  simp only [Category.assoc,TopCat.Presheaf.germ_res]
  rfl

/-- The localization of the stalk at an arbitrary prime is the stalk of
the corresponding point, even away from the generic points of components. -/
def stalkFlagEquiv (z : X) (p : PrimeSpectrum (X.presheaf.stalk z)) :
    X.presheaf.stalk (X.fromSpecStalk z p) ≃+* Localization.AtPrime p.asIdeal := by
  have := fromSpecStalk_flat z
  have := isIso_stalkMap_flat_preimmersion (X.fromSpecStalk z) p
  exact (asIso ((X.fromSpecStalk z).stalkMap p)).commRingCatIsoToRingEquiv.trans
    (StructureSheaf.stalkIso (X.presheaf.stalk z) p).symm.toRingEquiv

theorem stalkFlagEquiv_specializes (z : X) (p : PrimeSpectrum (X.presheaf.stalk z)) (a : X.presheaf.stalk z) :
    stalkFlagEquiv z p (X.presheaf.stalkSpecializes (stalkPrime_generizes z p) a) =
      algebraMap (X.presheaf.stalk z) (Localization.AtPrime p.asIdeal) a := by
  change (StructureSheaf.stalkIso (X.presheaf.stalk z) p).symm
    ((X.fromSpecStalk z).stalkMap p (X.presheaf.stalkSpecializes _ a)) = _
  rw [show (X.fromSpecStalk z).stalkMap p (X.presheaf.stalkSpecializes _ a) =
    StructureSheaf.toStalk (X.presheaf.stalk z) p a from congr($(CommRingCat.hom_ext_iff.mp (stalkPrime_specializes_map z p)) a)]
  exact (StructureSheaf.stalkIso (X.presheaf.stalk z) p).symm.commutes a

theorem stalkFlag_coheight (z : X) (p : PrimeSpectrum (X.presheaf.stalk z)) :
    coheight (X.fromSpecStalk z p) = p.asIdeal.height := by
  have h := ringKrullDim_eq_of_ringEquiv (stalkFlagEquiv z p)
  rw [ringKrullDim_stalk_eq_coheight,IsLocalization.AtPrime.ringKrullDim_eq_height p.asIdeal (Localization.AtPrime p.asIdeal)] at h
  exact_mod_cast h

theorem generize_algebraMap [IsIntegral X] {x z : X} (h : x ⤳ z) (a : X.presheaf.stalk z) :
    algebraMap _ X.functionField (X.presheaf.stalkSpecializes h a) =
      algebraMap (X.presheaf.stalk z) X.functionField a := by
  exact congr($(CommRingCat.hom_ext_iff.mp (X.presheaf.stalkSpecializes_comp ((genericPoint_spec X).specializes
    (Set.mem_univ x)) h)) a)

/-- The first divisorial order on a stalk flag is the ambient Weil order.
It uses lengths, not a discrete valuation assumption on the divisor. -/
theorem heightOneFractionOrder_eq_schemeOrd [IsIntegral X] [_root_.AlgebraicGeometry.IsNoetherian X]
    (z : X) (p : PrimeSpectrum (X.presheaf.stalk z)) (hp : p.asIdeal.height = 1)
    (q : X.functionField) (hq : q ≠ 0) :
    heightOneFractionOrder p hp q = X.ord q (X.fromSpecStalk z p) := by
  let R := X.presheaf.stalk z
  let x := X.fromSpecStalk z p
  let ψ := X.presheaf.stalkSpecializes (stalkPrime_generizes z p)
  have hx : coheight x = 1 := (stalkFlag_coheight z p).trans hp
  have hv (a : R) : algebraMap _ X.functionField (ψ a) = algebraMap R X.functionField a :=
    generize_algebraMap (stalkPrime_generizes z p) a
  have hn (a : R) (ha : a ≠ 0) : ψ a ≠ 0 := by
    intro e
    exact ha (IsFractionRing.injective R X.functionField (by rw [← hv a,e,map_zero,map_zero]))
  have ho (a : R) : Ring.ord (X.presheaf.stalk x) (ψ a) =
      Ring.ord (Localization.AtPrime p.asIdeal) (algebraMap R _ a) := by
    rw [← stalkFlagEquiv_specializes z p a]
    exact (order_ringEquiv (stalkFlagEquiv z p) (ψ a)).symm
  obtain ⟨a,b,hb,rfl⟩ := IsFractionRing.div_surjective (A := R) q
  have ha : a ≠ 0 := fun h ↦ hq (by simp [h])
  have hb' : b ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hb
  rw [heightOneFractionOrder_of_fraction p hp ha hb']
  rw [← hv a]
  rw [← hv b]
  rw [ord_of_local_fraction hx (hn _ ha) (hn _ hb'),ho,ho]

/-- The height-one subalgebra of the common function field agrees with the
geometric stalk; unlike just taking the order zero locus this retains all
local units on a singular curve. -/
def stalkDivisorialEquiv [IsIntegral X] (z : X) (p : PrimeSpectrum (X.presheaf.stalk z)) :
    X.presheaf.stalk (X.fromSpecStalk z p) ≃+* divisorialLocalRing (K:=X.functionField) p :=
  (stalkFlagEquiv z p).trans (IsLocalization.algEquiv p.asIdeal.primeCompl (Localization.AtPrime p.asIdeal)
    (divisorialLocalRing (K:=X.functionField) p)).toRingEquiv

theorem stalkDivisorialEquiv_specializes [IsIntegral X] (z : X) (p : PrimeSpectrum (X.presheaf.stalk z))
    (a : X.presheaf.stalk z) :
    stalkDivisorialEquiv z p (X.presheaf.stalkSpecializes (stalkPrime_generizes z p) a) =
      algebraMap _ (divisorialLocalRing (K:=X.functionField) p) a := by
  unfold stalkDivisorialEquiv
  rw [RingEquiv.trans_apply,stalkFlagEquiv_specializes]
  exact (IsLocalization.algEquiv p.asIdeal.primeCompl (Localization.AtPrime p.asIdeal)
    (divisorialLocalRing (K:=X.functionField) p)).commutes a

theorem stalkDivisorialEquiv_in_field [IsIntegral X] (z : X) (p : PrimeSpectrum (X.presheaf.stalk z))
    (a : X.presheaf.stalk (X.fromSpecStalk z p)) :
    (stalkDivisorialEquiv z p a).val = algebraMap _ X.functionField a := by
  let R := X.presheaf.stalk z
  let A := X.presheaf.stalk (X.fromSpecStalk z p)
  let B := divisorialLocalRing (K:=X.functionField) p
  let e := stalkDivisorialEquiv z p
  have he : B.val.toRingHom = (algebraMap A X.functionField).comp e.symm.toRingHom := by
    apply IsLocalization.ringHom_ext p.asIdeal.primeCompl
    ext r
    change algebraMap R X.functionField r = algebraMap A X.functionField (e.symm (algebraMap R B r))
    rw [← stalkDivisorialEquiv_specializes z p r]
    exact (generize_algebraMap (stalkPrime_generizes z p) r).symm.trans
      (congrArg (algebraMap A X.functionField) (e.symm_apply_apply _)).symm
  exact (RingHom.congr_fun he (e a)).trans (congrArg (algebraMap A X.functionField) (e.symm_apply_apply a))

theorem localFractionUnit_iff_geometric [IsIntegral X] (z : X) (p : PrimeSpectrum (X.presheaf.stalk z))
    (q : X.functionFieldˣ) :
    isLocalFractionUnit p q.val ↔ q ∈ stalkRationalUnits X (X.fromSpecStalk z p) := by
  let e := stalkDivisorialEquiv z p
  constructor
  · rintro ⟨b,hb⟩
    refine ⟨Units.map e.symm.toMonoidHom b,Units.ext ?_⟩
    change algebraMap _ X.functionField (e.symm b.val) = q.val
    exact (stalkDivisorialEquiv_in_field z p _).symm.trans ((congrArg Subtype.val (e.apply_symm_apply b.val)).trans hb)
  · rintro ⟨a,rfl⟩
    exact ⟨Units.map e.toMonoidHom a,stalkDivisorialEquiv_in_field z p a.val⟩

end TruthMines.Core.AlgebraicGeometry.EtaleMotives
