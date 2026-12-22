import CasselsNativeFractionalDivisorScratch

set_option autoImplicit false
noncomputable section

namespace CasselsNativePrincipalClassExactScratch

open IsDedekindDomain FractionalIdeal
open CasselsNativeFractionalDivisorScratch
open scoped nonZeroDivisors

variable {R : Type} [CommRing R] [IsDedekindDomain R]
variable (L : Type) [Field L] [Algebra R L] [IsFractionRing R L]
local notation "IFrac" => FractionalIdeal R⁰ L
local notation "Div" => HeightOneSpectrum R →₀ ℤ

/-- The map from genuine affine divisors to the native class group. -/
def classOfDiv : Div →+ Additive (ClassGroup R) :=
  (ClassGroup.mk L).toAdditive.comp (fractionalDivisorEquiv L).symm.toAddMonoidHom

private theorem isPrincipal_iff (I : IFracˣ) :
    (I : Submodule R L).IsPrincipal ↔ ∃ t : Lˣ, toPrincipalIdeal R L t = I := by
  constructor
  · intro h
    obtain ⟨x,hx⟩ := h.principal
    have hf : spanSingleton R⁰ x = (I : IFrac) := by
      apply Subtype.coe_injective
      exact (coe_spanSingleton R⁰ x).trans hx.symm
    have hn : x ≠ 0 := by
      intro he
      rw [he,spanSingleton_zero] at hf
      exact I.ne_zero hf.symm
    exact ⟨Units.mk0 x hn,toPrincipalIdeal_eq_iff.mpr hf⟩
  · rintro ⟨t,rfl⟩
    refine ⟨⟨(t : L),?_⟩⟩
    change ((toPrincipalIdeal R L t : IFrac) : Submodule R L) = _
    rw [coe_toPrincipalIdeal,coe_spanSingleton]

/-- The kernel really consists of divisors of rational functions on
the original curve (via its native fraction field) and is not an
assumed exactness field. -/
theorem classOfDiv_zero_iff (D : Div) :
    classOfDiv L D = 0 ↔
      ∃ t : Lˣ, affinePrincipalDivisor L (Additive.ofMul t) = D := by
  let e : Additive IFracˣ ≃+ Div := fractionalDivisorEquiv L
  let I : IFracˣ := (e.symm D).toMul
  change Additive.ofMul (ClassGroup.mk L I) = Additive.ofMul 1 ↔ _
  rw [Additive.ofMul.injective.eq_iff,ClassGroup.mk_eq_one_iff,isPrincipal_iff]
  apply exists_congr
  intro t
  change toPrincipalIdeal R L t = I ↔ e (Additive.ofMul (toPrincipalIdeal R L t)) = D
  refine ⟨fun ht => ?_,fun ht => ?_⟩
  · rw [ht]
    exact e.apply_symm_apply D
  · apply Additive.ofMul.injective
    apply e.injective
    exact ht.trans (e.apply_symm_apply D).symm

#print axioms classOfDiv_zero_iff

end CasselsNativePrincipalClassExactScratch
