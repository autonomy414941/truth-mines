module

public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.NormalRationalUnits

/-! # Normality detects regular functions by nonnegative divisor orders.
This is the affine form of the height-one intersection theorem,
with actual scheme stalks and their common function field. -/

@[expose] public section
open _root_.AlgebraicGeometry CategoryTheory Opposite TopologicalSpace Order IsLocalRing WithZero
open TruthMines.Core.RingTheory.NormalHeightOne
noncomputable section
universe u
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.PicardChow
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X]

theorem stalkRegular_of_ord_nonneg (hn : ∀ x : X, IsIntegrallyClosed (X.presheaf.stalk x))
    {x : X} (hx : coheight x = 1) (q : X.functionField) (hq : q ≠ 0)
    (ho : 0 ≤ X.ord q x) :
    ∃ a : X.presheaf.stalk x, algebraMap (X.presheaf.stalk x) X.functionField a = q := by
  let R := X.presheaf.stalk x
  letI : IsIntegrallyClosed R := hn x
  have hd : ringKrullDim R = 1 := by rw [ringKrullDim_stalk_eq_coheight,hx]; rfl
  letI : IsDiscreteValuationRing R := discreteValuationRing_of_normal_dim_one R hd
  have hq' := (X.ord_eq_iff hx hq).1 (show X.ord q x = X.ord q x from rfl)
  change Ring.ordFrac R q = WithZero.exp (X.ord q x) at hq'
  have h := WithZero.one_le_exp_iff.2 ho
  rw [← hq',Ring.ordFrac_eq_valuation_inv] at h
  apply IsDiscreteValuationRing.exists_lift_of_le_one
  exact (one_le_inv₀ (Valuation.pos_iff _ |>.2 hq)).1 h

theorem affineRegular_of_ord_nonneg (hn : ∀ x : X, IsIntegrallyClosed (X.presheaf.stalk x))
    (U : X.Opens) (hU : IsAffineOpen U) [Nonempty U] (q : X.functionField) (hq : q ≠ 0)
    (ho : ∀ x ∈ U, coheight x = 1 → 0 ≤ X.ord q x) :
    ∃ a : Γ(X,U), X.germToFunctionField U a = q := by
  let R := Γ(X,U)
  let K := X.functionField
  letI : IsFractionRing R K := functionField_isFractionRing_of_isAffineOpen X U hU
  letI : IsNoetherianRing R := IsLocallyNoetherian.component_noetherian ⟨U,hU⟩
  letI : IsIntegrallyClosed R := affineNormal_of_stalkNormal hU (fun x _ => hn x)
  apply (mem_range_iff_height_one R K q).2
  intro P hP
  have hx : coheight (hU.fromSpec P) = 1 := (affinePrime_height U hU P).symm.trans hP
  obtain ⟨b,hb⟩ := stalkRegular_of_ord_nonneg hn hx q hq (ho _ (hU.isoSpec.inv P).prop hx)
  rw [← hb]
  exact affineStalkRegular_mem_atPrime U hU P b

theorem regular_ord_nonneg {U : X.Opens} [Nonempty U] (a : Γ(X,U)) (ha : a ≠ 0)
    {x : X} (hx : x ∈ U) (hd : coheight x = 1) :
    0 ≤ X.ord (X.germToFunctionField U a) x := by
  let R := X.presheaf.stalk x
  have hdim : ringKrullDim R = 1 := by rw [ringKrullDim_stalk_eq_coheight,hd]; rfl
  letI : Ring.KrullDimLE 1 R := Ring.krullDimLE_iff.mpr hdim.le
  have hb : X.presheaf.germ U x hx a ≠ 0 :=
    fun e => ha ((germ_injective_of_isIntegral X x hx) (e.trans (map_zero _).symm))
  have hq : X.germToFunctionField U a ≠ 0 :=
    (map_ne_zero_iff _ (X.germToFunctionField_injective U)).2 ha
  have h := (X.ord_eq_iff hd hq).1 (show X.ord (X.germToFunctionField U a) x =
    X.ord (X.germToFunctionField U a) x from rfl)
  change Ring.ordFrac R (X.germToFunctionField U a) = WithZero.exp (X.ord (X.germToFunctionField U a) x) at h
  apply WithZero.one_le_exp_iff.1
  rw [← h]
  change 1 ≤ Ring.ordFrac R (X.germToFunctionField U a)
  rw [← X.algebraMap_germ_eq_germToFunctionField hx]
  exact Ring.ordFrac_ge_one_of_ne_zero hb

theorem regular_ord_zero_iff (hn : ∀ x : X, IsIntegrallyClosed (X.presheaf.stalk x))
    {U : X.Opens} [Nonempty U] (a : Γ(X,U)) (ha : a ≠ 0)
    {x : X} (hx : x ∈ U) (hd : coheight x = 1) :
    X.ord (X.germToFunctionField U a) x = 0 ↔ IsUnit (X.presheaf.germ U x hx a) := by
  let R := X.presheaf.stalk x
  letI : IsIntegrallyClosed R := hn x
  have hdim : ringKrullDim R = 1 := by rw [ringKrullDim_stalk_eq_coheight,hd]; rfl
  letI : IsDiscreteValuationRing R := discreteValuationRing_of_normal_dim_one R hdim
  have hq : X.germToFunctionField U a ≠ 0 :=
    (map_ne_zero_iff _ (X.germToFunctionField_injective U)).2 ha
  rw [X.ord_eq_iff hd hq]
  change Ring.ordFrac R (X.germToFunctionField U a) = 1 ↔ _
  rw [← X.algebraMap_germ_eq_germToFunctionField hx]
  exact Ring.isUnit_iff_ordFrac_one_of_isDiscreteValuationRing.symm

end TruthMines.Core.AlgebraicGeometry.EtaleMotives.PicardChow
