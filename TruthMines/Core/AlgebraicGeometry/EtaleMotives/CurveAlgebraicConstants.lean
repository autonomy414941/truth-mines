/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.ProperPrincipalCycle
public import Mathlib.RingTheory.FractionalIdeal.Operations
public import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic

/-! # Algebraic constants have zero principal cycle, even on singular curves
A stalk of a singular integral curve need not contain the field of constants
of its function field. Instead use a common denominator for all powers of
an integral element in its finite generated stalk algebra. This does not
assume normality, smoothness, separability, or a valuation ring. -/

@[expose] public noncomputable section
open _root_.AlgebraicGeometry CategoryTheory TopologicalSpace Order
open scoped nonZeroDivisors
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.ChowPush
universe u

section Local
variable {R F : Type*} [CommRing R] [IsDomain R] [IsNoetherianRing R] [Ring.KrullDimLE 1 R]
  [Field F] [Algebra R F] [IsFractionRing R F]

/-- A possibly nonnormal one-dimensional domain's signed order is
nonnegative on the nonzero elements of its integral closure. -/
theorem integral_logOrder_nonneg {z : F} (hz : z ≠ 0) (hi : IsIntegral R z) :
    0 ≤ WithZero.log (Ring.ordFrac R z) := by
  obtain ⟨d,hd,h⟩ := FractionalIdeal.isFractional_adjoin_integral (nonZeroDivisors R) z hi
  have hd0 : algebraMap R F d ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective R F)).mpr
    (mem_nonZeroDivisors_iff_ne_zero.mp hd)
  have hz0 : Ring.ordFrac R z ≠ 0 := (map_ne_zero _).mpr hz
  have hd1 : Ring.ordFrac R (algebraMap R F d) ≠ 0 := (map_ne_zero _).mpr hd0
  have hall (n : ℕ) :
      0 ≤ WithZero.log (Ring.ordFrac R (algebraMap R F d)) + (n : ℤ) * WithZero.log (Ring.ordFrac R z) := by
    have hm : z ^ n ∈ Algebra.adjoin R ({z} : Set F) := (Algebra.adjoin R ({z} : Set F)).pow_mem (Algebra.subset_adjoin (Set.mem_singleton z)) n
    obtain ⟨a,ha⟩ := h (z ^ n) hm
    change algebraMap R F a = d • z ^ n at ha
    rw [Algebra.smul_def] at ha
    have ha0 : a ≠ 0 := fun e ↦ mul_ne_zero hd0 (pow_ne_zero _ hz) (ha.symm.trans (e ▸ map_zero _))
    have hh := (WithZero.log_le_log one_ne_zero ((map_ne_zero _).mpr ((map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr ha0))).mpr
      (Ring.ordFrac_ge_one_of_ne_zero (K := F) ha0)
    rw [WithZero.log_one,ha,map_mul,map_pow,WithZero.log_mul hd1 (pow_ne_zero n hz0),WithZero.log_pow] at hh
    simpa only [nsmul_eq_mul] using hh
  by_contra! hneg
  let D := WithZero.log (Ring.ordFrac R (algebraMap R F d))
  have hn := hall (D.natAbs + 1)
  have hd' : D ≤ D.natAbs := by cases D <;> simp; omega
  change 0 ≤ D + _ * _ at hn
  have hle : WithZero.log (Ring.ordFrac R z) ≤ -1 := by omega
  have hi' := mul_le_mul_of_nonneg_left hle (show (0 : ℤ) ≤ ((D.natAbs+1 : ℕ) : ℤ) by positivity)
  omega

/-- If both an element and its inverse are integral, the signed local order is zero. -/
theorem integral_unit_logOrder {z : F} (hz : z ≠ 0) (hi : IsIntegral R z) (hii : IsIntegral R z⁻¹) :
    WithZero.log (Ring.ordFrac R z) = 0 := by
  have h := integral_logOrder_nonneg (R := R) (inv_ne_zero hz) hii
  rw [map_inv₀,WithZero.log_inv] at h
  exact le_antisymm (by omega) (integral_logOrder_nonneg hz hi)
end Local

variable {K : Type u} [Field K] {X : Scheme.{u}}

/-- The actual structural map of the base field into a local ring. -/
def stalkScalar (s : X ⟶ Spec (.of K)) (x : X) : CommRingCat.of K ⟶ X.presheaf.stalk x :=
  (Scheme.Spec.preimage (X.fromSpecStalk x ≫ s)).unop

@[simp] theorem specMap_stalkScalar (s : X ⟶ Spec (.of K)) (x : X) :
    Spec.map (stalkScalar s x) = X.fromSpecStalk x ≫ s := Scheme.Spec.map_preimage _

section Integral
variable [IsIntegral X]
abbrev genericScalar (s : X ⟶ Spec (.of K)) : CommRingCat.of K ⟶ X.functionField :=
  stalkScalar s (genericPoint X)

theorem stalkScalar_toGeneric (s : X ⟶ Spec (.of K)) (x : X) :
    (algebraMap (X.presheaf.stalk x) X.functionField).comp (stalkScalar s x).hom = (genericScalar s).hom := by
  have e : stalkScalar s x ≫ X.presheaf.stalkSpecializes ((genericPoint_spec X).specializes (Set.mem_univ x)) =
    genericScalar s := by
    apply Spec.map_inj.mp
    simp [Spec.map_comp,genericScalar]
  exact congrArg CommRingCat.Hom.hom e

/-- The divisor of an element of the relative algebraic closure of the
ground field is zero, though the element need not extend to a global
regular section on a nonnormal scheme. -/
theorem principalCycle_of_algebraic [_root_.AlgebraicGeometry.IsNoetherian X]
    (s : X ⟶ Spec (.of K)) (z : X.functionField)
    (ha : letI := (genericScalar s).hom.toAlgebra; IsAlgebraic K z) : principalCycle z = 0 := by
  by_cases hz : z = 0
  · subst z; ext x; simp
  let := (genericScalar s).hom.toAlgebra
  have hi := ha.isIntegral
  have hii : IsIntegral K z⁻¹ := hi.inv
  ext x
  change X.ord z x = 0
  by_cases hx : coheight x = 1
  · let := (stalkScalar s x).hom.toAlgebra
    have : IsScalarTower K (X.presheaf.stalk x) X.functionField :=
      IsScalarTower.of_algebraMap_eq' (stalkScalar_toGeneric s x).symm
    have : Ring.KrullDimLE 1 (X.presheaf.stalk x) := krullDimLE_of_coheight_le hx.le
    rw [X.ord_eq_unzero_ordHom hx hz,WithZero.toAdd_unzero_eq_log]
    exact integral_unit_logOrder hz hi.tower_top hii.tower_top
  · exact X.ord_eq_zero_of_coheight_neq_one hx z
end Integral

end TruthMines.Core.AlgebraicGeometry.EtaleMotives.ChowPush
