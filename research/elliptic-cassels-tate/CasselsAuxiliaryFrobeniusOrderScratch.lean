import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Algebra.Order.GroupWithZero.Basic

set_option autoImplicit false
noncomputable section

namespace CasselsAuxiliaryFrobeniusOrderScratch

/-- In the auxiliary modulus \(q^n-1\), the residue cardinality q
has order exactly n. This provides unramified test characters of
arbitrary order without a prime distribution hypothesis. -/
theorem exists_modular_unit_order (q n : ℕ) (hq : 1 < q) (hn : 0 < n) :
    ∃ u : (ZMod (q^n-1))ˣ, (u : ZMod (q^n-1)) = q ∧ orderOf u = n := by
  let m := q^n-1
  have hpow : 1 < q^n := one_lt_pow₀ hq hn.ne'
  have hm : 0 < m := Nat.sub_pos_of_lt hpow
  letI : NeZero m := ⟨hm.ne'⟩
  have hN : q^n = m+1 := (Nat.sub_add_cancel hpow.le).symm
  have hP : (q : ZMod m)^n = 1 := by
    rw [← Nat.cast_pow,hN,Nat.cast_add,Nat.cast_one,ZMod.natCast_self,zero_add]
  have hn₁ : n-1+1=n := Nat.sub_add_cancel hn
  have hQ : (q : ZMod m) * (q : ZMod m)^(n-1) = 1 := by
    rw [← pow_succ',hn₁,hP]
  let u : (ZMod m)ˣ := ⟨q,(q : ZMod m)^(n-1),hQ,(mul_comm _ _).trans hQ⟩
  refine ⟨u,rfl,?_⟩
  have hu : u^n = 1 := by
    apply Units.ext
    change (Units.coeHom (ZMod m)) (u^n) = (Units.coeHom (ZMod m)) 1
    rw [map_pow,map_one]
    exact hP
  have hd : orderOf u ∣ n := orderOf_dvd_of_pow_eq_one hu
  by_contra hne
  let d := orderOf u
  have hd₀ : 0 < d := orderOf_pos u
  have hdn : d < n := (Nat.le_of_dvd hn hd).lt_of_ne hne
  have hP' : (q : ZMod m)^d = 1 := by
    have he := congrArg (Units.coeHom (ZMod m)) (pow_orderOf_eq_one u)
    rw [map_pow,map_one] at he
    exact he
  have hD : 1 < q^d := one_lt_pow₀ hq hd₀.ne'
  have hSmall : q^d-1 < m :=
    Nat.sub_lt_sub_right hD.le (Nat.pow_lt_pow_right hq hdn)
  have he : q^d ≡ 1 [MOD m] := by
    apply (ZMod.natCast_eq_natCast_iff (q^d) 1 m).1
    rwa [Nat.cast_pow,Nat.cast_one]
  have hMd : m ∣ q^d-1 := (Nat.modEq_iff_dvd' hD.le).1 he.symm
  exact (not_le.mpr hSmall) (Nat.le_of_dvd (Nat.sub_pos_of_lt hD) hMd)

#print axioms exists_modular_unit_order

end CasselsAuxiliaryFrobeniusOrderScratch
