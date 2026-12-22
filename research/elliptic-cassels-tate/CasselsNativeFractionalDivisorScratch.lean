import Mathlib.RingTheory.DedekindDomain.Factorization
import Mathlib.RingTheory.ClassGroup.Basic

set_option autoImplicit false
noncomputable section

namespace CasselsNativeFractionalDivisorScratch

open IsDedekindDomain FractionalIdeal
open scoped nonZeroDivisors

variable {R : Type} [CommRing R] [IsDedekindDomain R]
variable (L : Type) [Field L] [Algebra R L] [IsFractionRing R L]
local notation "IFrac" => FractionalIdeal R⁰ L
local notation "Prime" => HeightOneSpectrum R

private def exponents (I : IFracˣ) : Prime →₀ ℤ :=
  Finsupp.ofSupportFinite (fun p => FractionalIdeal.count L p (I : IFrac))
    (Filter.eventually_cofinite.mp (FractionalIdeal.finite_factors (I : IFrac)))

@[simp]
private theorem exponents_apply (I : IFracˣ) (p : Prime) :
    exponents L I p = FractionalIdeal.count L p (I : IFrac) := rfl

private def exponentHom : Additive IFracˣ →+ (Prime →₀ ℤ) where
  toFun I := exponents L I.toMul
  map_zero' := by
    ext p
    change FractionalIdeal.count L p (1 : IFrac) = 0
    exact FractionalIdeal.count_one L p
  map_add' I J := by
    ext p
    simp only [exponents_apply,Finsupp.add_apply]
    exact FractionalIdeal.count_mul L p I.toMul.ne_zero J.toMul.ne_zero

/-- Divisor exponents are exactly the native finite ideal factorization,
with inverse taking the indicated product of actual fractional prime
ideals. This gives the genuine affine divisor group for a smooth curve. -/
def fractionalDivisorEquiv : Additive IFracˣ ≃+ (Prime →₀ ℤ) :=
  AddEquiv.ofBijective (exponentHom L) ⟨by
    intro I J h
    apply Additive.toMul.injective
    apply Units.ext
    rw [← FractionalIdeal.finprod_heightOneSpectrum_factorization' L I.toMul.ne_zero,
      ← FractionalIdeal.finprod_heightOneSpectrum_factorization' L J.toMul.ne_zero]
    apply finprod_congr
    intro p
    have hp := congrArg (fun d : Prime →₀ ℤ => d p) h
    change FractionalIdeal.count L p (I.toMul : IFrac) =
      FractionalIdeal.count L p (J.toMul : IFrac) at hp
    rw [hp]
  ,by
    intro D
    let I : IFrac := D.prod (fun p n => (p.asIdeal : IFrac)^n)
    have hI : I ≠ 0 := Finset.prod_ne_zero_iff.mpr fun p _ =>
      zpow_ne_zero _ (FractionalIdeal.coeIdeal_ne_zero.mpr p.ne_bot)
    refine ⟨Additive.ofMul (Units.mk0 I hI),?_⟩
    ext p
    exact FractionalIdeal.count_finsuppProd L p D⟩

@[simp]
theorem fractionalDivisorEquiv_apply (I : IFracˣ) (p : Prime) :
    fractionalDivisorEquiv L (Additive.ofMul I) p =
      FractionalIdeal.count L p (I : IFrac) := rfl

/-- The actual function-to-divisor map via the native principal
fractional ideal, before adding the omitted point at infinity. -/
def affinePrincipalDivisor : Additive Lˣ →+ (Prime →₀ ℤ) :=
  (fractionalDivisorEquiv L).toAddMonoidHom.comp
    (toPrincipalIdeal R L).toAdditive

#print axioms fractionalDivisorEquiv
#print axioms affinePrincipalDivisor

end CasselsNativeFractionalDivisorScratch
