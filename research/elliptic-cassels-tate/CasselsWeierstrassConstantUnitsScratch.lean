import CasselsNativeFractionalDivisorScratch
import CasselsWeierstrassAffineDedekindScratch

set_option autoImplicit false
noncomputable section

namespace CasselsWeierstrassConstantUnitsScratch

open WeierstrassCurve Affine Polynomial IsDedekindDomain FractionalIdeal
open CasselsNativeFractionalDivisorScratch CasselsWeierstrassAffineDedekindScratch
open scoped Polynomial.Bivariate nonZeroDivisors

variable {F : Type} [Field F] (W : WeierstrassCurve.Affine F)
local notation "Crd" => W.CoordinateRing
local notation "L" => W.FunctionField

/-- The units of the actual affine Weierstrass coordinate ring are
scalars. Multiplicativity of the native norm and its degree formula
rule out a nonconstant unit directly. -/
theorem coordinateRing_unit_is_constant (u : Crdˣ) :
    ∃ a : Fˣ, algebraMap F Crd (a : F) = (u : Crd) := by
  have hU : IsUnit (Algebra.norm F[X] (u : Crd)) :=
    u.isUnit.map (Algebra.norm F[X])
  have hdeg : (Algebra.norm F[X] (u : Crd)).degree = 0 := by
    rw [Polynomial.degree_eq_natDegree hU.ne_zero,
      Polynomial.natDegree_eq_zero_of_isUnit hU]
    rfl
  obtain ⟨p,q,hu⟩ := CoordinateRing.exists_smul_basis_eq (u : Crd)
  rw [← hu,CoordinateRing.degree_norm_smul_basis] at hdeg
  have hq : q = 0 := by
    by_contra hn
    have h := le_max_right (2 • p.degree) (2 • q.degree + 3)
    rw [hdeg,Polynomial.degree_eq_natDegree hn,two_nsmul] at h
    have h' : q.natDegree + q.natDegree + 3 ≤ 0 :=
      WithBot.coe_le_coe.mp (show (↑(q.natDegree+q.natDegree+3) : WithBot ℕ) ≤ ↑(0 : ℕ) from h)
    omega
  have hp : p ≠ 0 := by
    intro e
    rw [e,hq,zero_smul,zero_smul,zero_add] at hu
    exact u.ne_zero hu.symm
  have hpn : p.natDegree = 0 := by
    have h := le_max_left (2 • p.degree) (2 • q.degree + 3)
    rw [hdeg,Polynomial.degree_eq_natDegree hp,two_nsmul] at h
    have h' : p.natDegree+p.natDegree ≤ 0 :=
      WithBot.coe_le_coe.mp (show (↑(p.natDegree+p.natDegree) : WithBot ℕ) ≤ ↑(0 : ℕ) from h)
    omega
  have hpc : p = C (p.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hpn
  have hn : p.coeff 0 ≠ 0 := by
    intro e
    apply hp
    rw [hpc,e,C_0]
  refine ⟨Units.mk0 (p.coeff 0) hn,?_⟩
  rw [hq,zero_smul,add_zero,Algebra.smul_def,mul_one,hpc] at hu
  exact hu

variable [IsAlgClosed F] [W.IsElliptic]
local instance : IsDedekindDomain Crd := coordinateRing_isDedekindDomain W
local notation "IFrac" => FractionalIdeal Crd⁰ L

private theorem principal_eq_one_of_affineDivisor_zero (f : Lˣ)
    (h : affinePrincipalDivisor (R := Crd) L (Additive.ofMul f) = 0) :
    toPrincipalIdeal Crd L f = 1 := by
  have hf : fractionalDivisorEquiv (R := Crd) L (Additive.ofMul (toPrincipalIdeal Crd L f)) =
      fractionalDivisorEquiv (R := Crd) L (0 : Additive IFracˣ) :=
    h.trans (map_zero _).symm
  exact Additive.ofMul.injective ((fractionalDivisorEquiv (R := Crd) L).injective hf)

private theorem exists_integral_value (f : Lˣ) (h : toPrincipalIdeal Crd L f = 1) :
    ∃ a : Crd, algebraMap Crd L a = (f : L) := by
  apply (FractionalIdeal.mem_one_iff Crd⁰).mp
  have he := congrArg (fun I : IFracˣ => (I : IFrac)) h
  rw [coe_toPrincipalIdeal,Units.val_one] at he
  rw [← he]
  exact FractionalIdeal.mem_spanSingleton_self _ _

/-- The kernel of the affine principal divisor on genuine units of
the Weierstrass function field is exactly the scalar units. -/
theorem affinePrincipalDivisor_zero_iff_constants (f : Lˣ) :
    affinePrincipalDivisor (R := Crd) L (Additive.ofMul f) = 0 ↔
      ∃ a : Fˣ, (Units.map (algebraMap F L) a) = f := by
  constructor
  · intro hf
    have h := principal_eq_one_of_affineDivisor_zero W f hf
    have hi : toPrincipalIdeal Crd L f⁻¹ = 1 := by rw [map_inv,h,inv_one]
    obtain ⟨x,hx⟩ := exists_integral_value W f h
    obtain ⟨y,hy⟩ := exists_integral_value W f⁻¹ hi
    have hm : x*y = 1 := by
      apply IsFractionRing.injective Crd L
      rw [map_mul,hx,hy,← Units.val_mul,mul_inv_cancel,Units.val_one,map_one]
    let u : Crdˣ := ⟨x,y,hm,by rw [mul_comm]; exact hm⟩
    obtain ⟨a,ha⟩ := coordinateRing_unit_is_constant W u
    refine ⟨a,Units.ext ?_⟩
    change algebraMap F L (a : F) = (f : L)
    rw [IsScalarTower.algebraMap_apply F Crd L,ha]
    exact hx
  · rintro ⟨a,rfl⟩
    have h : toPrincipalIdeal Crd L (Units.map (algebraMap F L) a) = 1 := by
      apply toPrincipalIdeal_eq_iff.mpr
      change spanSingleton Crd⁰ (algebraMap F L (a : F)) = 1
      rw [IsScalarTower.algebraMap_apply F Crd L,← FractionalIdeal.coeIdeal_span_singleton,
        Ideal.span_singleton_eq_top.mpr (a.isUnit.map (algebraMap F Crd))]
      rfl
    change fractionalDivisorEquiv (R := Crd) L (Additive.ofMul (toPrincipalIdeal Crd L
      (Units.map (algebraMap F L) a))) = 0
    rw [h]
    exact map_zero _

#print axioms coordinateRing_unit_is_constant
#print axioms affinePrincipalDivisor_zero_iff_constants

end CasselsWeierstrassConstantUnitsScratch
