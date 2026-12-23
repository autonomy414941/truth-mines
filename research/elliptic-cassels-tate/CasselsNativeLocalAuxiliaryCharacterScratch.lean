import CasselsAuxiliaryFrobeniusOrderScratch
import TruthMines.Core.NumberTheory.Arith.CFT.Twisting
import Mathlib.Algebra.Order.GroupWithZero.Basic

set_option autoImplicit false
noncomputable section

namespace CasselsNativeLocalAuxiliaryCharacterScratch

open TruthMines.Core.NumberTheory.Arith TruthMines.Core.NumberTheory.Arith.Local
open TruthMines.Core.NumberTheory.Arith.CFT
open TruthMines.Core.NumberTheory.Transcendence
open CasselsAuxiliaryFrobeniusOrderScratch
open scoped Classical

variable (K : IntermediateField ℚ ℂ) [NumberField K]
variable {p : ℕ} [Fact p.Prime] (ι : qbar →+* Qpbar p)

/-- An actual global cyclotomic character whose restriction at the
given finite place is unramified and takes the prescribed primitive
value at arithmetic Frobenius. The auxiliary modulus is q^n−1,
coprime to the residue characteristic. -/
theorem exists_unramified_primitive_auxiliary (n : ℕ) [NeZero n] :
    ∃ η : GalChar K,
      (∀ g : localGal K ι, g.val ∈ inertia p → η (resK K ι g) = 1) ∧
      ∀ g : GK K, IsGeoFrobK K ι g⁻¹ → η g = tateRoot n := by
  let q := resCard K ι
  let m := q^n-1
  have hq : 1 < q := one_lt_resCard K ι
  have hm : 0 < m := Nat.sub_pos_of_lt (one_lt_pow₀ hq (NeZero.ne n))
  letI : NeZero m := ⟨hm.ne'⟩
  have hEq : q^n = m+1 := (Nat.sub_add_cancel (one_lt_pow₀ hq (NeZero.ne n)).le).symm
  have hpm : ¬ p ∣ m := by
    intro h
    have hd : p ∣ q^n := dvd_trans (p_dvd_resCard K ι) (dvd_pow_self q (NeZero.ne n))
    rw [hEq] at hd
    have he := Nat.dvd_sub hd h
    rw [Nat.add_sub_cancel_left] at he
    exact (Fact.out : p.Prime).not_dvd_one he
  obtain ⟨u,hU,hOrd⟩ := exists_modular_unit_order q n hq (NeZero.pos n)
  let u₀ : (ZMod m)ˣ := u
  have hu : (u₀ : ZMod m) = q := hU
  have ho : orderOf u₀ = n := hOrd
  obtain ⟨φ,hφ⟩ := exists_char_eq u₀ (z := tateRoot n)
    (by rw [ho,(isPrimitiveRoot_tateRoot n).pow_eq_one])
  refine ⟨Descent.cycChar K φ,?_,?_⟩
  · intro g h
    rw [Descent.cycChar_apply]
    change φ (modCyc m (resQ ι g.val)) = 1
    rw [modCyc_inertia ι h hpm,map_one]
  · intro g hg
    rw [Descent.cycChar_apply]
    have hG := hg.modCyc_inv (n := m) hpm
    have hU' : modCyc m (g : GQ) = u₀ := by
      apply Units.ext
      rw [hu]
      simpa only [Subgroup.coe_inv, inv_inv] using hG
    rw [hU',hφ]

#print axioms exists_unramified_primitive_auxiliary

end CasselsNativeLocalAuxiliaryCharacterScratch
