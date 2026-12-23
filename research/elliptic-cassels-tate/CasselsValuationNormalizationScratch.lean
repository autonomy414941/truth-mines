import CasselsNativeUnitPrimitiveScratch

set_option autoImplicit false
noncomputable section

namespace CasselsValuationNormalizationScratch

open CasselsNativeUnitPrimitiveScratch
open scoped WithZero

variable {F : Type} [Field F]
variable (v : Valuation F ℤᵐ⁰) (π : Fˣ)
variable (hπ : v (π : F) = WithZero.exp (-1 : ℤ))

include hπ in
/-- A map preserving the vertical units and the normalized value of
the distinguished coefficient uniformizer preserves the entire
valuation. This isolates the geometric requirement on translations:
preserve the local ring and its units. -/
theorem valuation_preserved_of_unit_stability (f : F →+* F)
    (hπf : v (f (π : F)) = WithZero.exp (-1 : ℤ))
    (hu : ∀ x : Fˣ, v (x : F) = 1 → v (f (x : F)) = 1) (x : Fˣ) :
    v (f (x : F)) = v (x : F) := by
  let n : ℤ := WithZero.log (v (x : F))
  let a := unitPart v π x
  have huv : v (f (a : F)) = 1 := hu a (unitPart_value v π hπ x)
  have hx : v (x : F) ≠ 0 := (map_ne_zero v).mpr x.ne_zero
  have hn : n • (-1 : ℤ) = -n := by simp
  have hp : WithZero.exp (-1 : ℤ) ^ n = (v (x : F))⁻¹ := by
    rw [← WithZero.exp_zsmul,hn,WithZero.exp_neg]
    exact congrArg Inv.inv (WithZero.exp_log hx)
  change v (f ((x * π ^ n : Fˣ) : F)) = 1 at huv
  simp only [Units.val_mul,Units.val_zpow_eq_zpow_val,map_mul,map_zpow₀,hπf,hp] at huv
  rw [← div_eq_mul_inv,div_eq_one_iff_eq hx] at huv
  exact huv

#print axioms valuation_preserved_of_unit_stability

end CasselsValuationNormalizationScratch
