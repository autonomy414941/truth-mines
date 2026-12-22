import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Algebra.Group.TypeTags.Hom

set_option autoImplicit false

universe u v

namespace CasselsReciprocityCharacterNormalizationScratch

/-- Comparing all mixed norm kernels with one fixed unramified
character is sufficient. The hypothesis on valuation-one elements is
supplied by a primitive auxiliary Frobenius value of suitable order.
The proof does not require a global extension theorem for arbitrary
local characters or prescribe ramified eigenvalues. -/
theorem match_on_all_of_mixed_kernels {A : Type u} {T : Type v} [CommGroup A] [CommGroup T]
    (degree : A →* Multiplicative ℤ) (π : A) (hπ : degree π = Multiplicative.ofAdd 1)
    (α β η : A →* T)
    (hgenerate : ∀ a, degree a = Multiplicative.ofAdd 1 → ∃ k : ℤ, η a ^ k = α a)
    (sameKernel : ∀ (k : ℤ) (a : A),
      α a / η a ^ k = 1 ↔ β a / η a ^ k = 1) :
    α = β := by
  have hFirst (a : A) (ha : degree a = Multiplicative.ofAdd 1) : α a = β a := by
    obtain ⟨k,hk⟩ := hgenerate a ha
    have hB := div_eq_one.mp ((sameKernel k a).1 (div_eq_one.mpr hk.symm))
    exact hk.symm.trans hB.symm
  have hPi := hFirst π hπ
  have hUnits (a : A) (ha : degree a = 1) : α a = β a := by
    have hAP : degree (a*π) = Multiplicative.ofAdd 1 := by rw [map_mul,ha,one_mul,hπ]
    have hEq := hFirst (a*π) hAP
    rw [map_mul,map_mul,hPi] at hEq
    exact mul_right_cancel hEq
  ext a
  let n := (degree a).toAdd
  let u := a / π ^ n
  have hu : degree u = 1 := by
    unfold u
    rw [map_div,map_zpow,hπ,div_eq_one]
    apply Multiplicative.toAdd.injective
    change n = (Multiplicative.ofAdd (1 : ℤ) ^ n).toAdd
    simp
  have hEq := hUnits u hu
  unfold u at hEq
  rw [map_div,map_div,map_zpow,map_zpow,hPi] at hEq
  exact div_left_inj.mp hEq

#print axioms match_on_all_of_mixed_kernels

end CasselsReciprocityCharacterNormalizationScratch
