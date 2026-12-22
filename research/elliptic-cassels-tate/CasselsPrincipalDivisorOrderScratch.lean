import CasselsNativeFractionalDivisorScratch
import Mathlib.RingTheory.DedekindDomain.AdicValuation

set_option autoImplicit false
noncomputable section

namespace CasselsPrincipalDivisorOrderScratch

open IsDedekindDomain FractionalIdeal
open CasselsNativeFractionalDivisorScratch
open scoped nonZeroDivisors WithZero

variable {R K : Type} [CommRing R] [IsDedekindDomain R] [Field K]
variable [Algebra R K] [IsFractionRing R K]
local notation "JFrac" => FractionalIdeal R⁰ K

/-- The coefficient of a native principal fractional divisor is the
usual signed order from the native adic valuation, with no
normalization choice. -/
theorem affinePrincipalDivisor_apply_eq_neg_log (p : HeightOneSpectrum R) (f : Kˣ) :
    affinePrincipalDivisor (R := R) K (Additive.ofMul f) p =
      -WithZero.log (p.valuation K (f : K)) := by
  change fractionalDivisorEquiv K (Additive.ofMul (toPrincipalIdeal R K f)) p = _
  rw [fractionalDivisorEquiv_apply]
  obtain ⟨a,b,hb,hq⟩ := IsFractionRing.div_surjective R (f : K)
  have ha : a ≠ 0 := by
    intro hz
    rw [hz,map_zero,zero_div] at hq
    exact f.ne_zero hq.symm
  have hJ : (toPrincipalIdeal R K f : JFrac) =
      spanSingleton R⁰ ((algebraMap R K) b)⁻¹ * ↑(Ideal.span {a}) := by
    rw [coe_toPrincipalIdeal,coeIdeal_span_singleton,← map_mul,mul_comm,← div_eq_mul_inv]
    rw [hq]
  rw [FractionalIdeal.count_well_defined K p (toPrincipalIdeal R K f).ne_zero hJ]
  rw [← hq,map_div₀,p.valuation_of_algebraMap,p.valuation_of_algebraMap,
    p.intValuation_if_neg ha,p.intValuation_if_neg (nonZeroDivisors.coe_ne_zero ⟨b,hb⟩),← WithZero.exp_sub,WithZero.log_exp]
  ring

#print axioms affinePrincipalDivisor_apply_eq_neg_log

end CasselsPrincipalDivisorOrderScratch
