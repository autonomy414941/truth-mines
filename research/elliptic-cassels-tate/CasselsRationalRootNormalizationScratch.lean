import CasselsRationalCircleTorsionScratch
import TruthMines.Core.NumberTheory.Transcendence.Shared.ModCyc

set_option autoImplicit false
noncomputable section

namespace CasselsRationalRootNormalizationScratch

open TruthMines.Core.NumberTheory.Transcendence CasselsRationalCircleTorsionScratch
open Complex

private def raw (r : ℚ) : qbar := tateChar r.den (r.num : ZMod r.den)

private theorem raw_ne_zero (r : ℚ) : raw r ≠ 0 := tateChar_ne_zero _

private theorem coe_raw (r : ℚ) : (raw r : ℂ) = exp (2 * Real.pi * I * (r : ℂ)) := by
  rw [raw,coe_tateChar_intCast,mul_div_assoc]
  have h : (r.num : ℂ) / (r.den : ℂ) = (r : ℂ) := by exact_mod_cast Rat.num_div_den r
  rw [h]

/-- The normalization shared with the analytic reciprocity character:
(a/n) is sent to the standard positive (n)-th root to the power
(a), not to its inverse or to a separately chosen primitive root. -/
private def entry : ℚ →+ Additive qbarˣ where
  toFun r := Additive.ofMul (Units.mk0 (raw r) (raw_ne_zero r))
  map_zero' := by
    apply Additive.toMul.injective
    apply Units.ext
    apply qbar.val.injective
    change (raw 0 : ℂ) = 1
    rw [coe_raw]
    simp
  map_add' a b := by
    apply Additive.toMul.injective
    apply Units.ext
    apply qbar.val.injective
    change (raw (a+b) : ℂ) = (raw a : ℂ) * (raw b : ℂ)
    rw [coe_raw,coe_raw,coe_raw,Rat.cast_add,mul_add,Complex.exp_add]

private theorem entry_eq_zero_iff (r : ℚ) :
    entry r = 0 ↔ r ∈ AddSubgroup.zmultiples (1 : ℚ) := by
  rw [AddSubgroup.mem_zmultiples_iff]
  constructor
  · intro h
    have hp := congrArg (fun x : Additive qbarˣ => ((Additive.toMul x).val : ℂ)) h
    change (raw r : ℂ) = 1 at hp
    rw [coe_raw,Complex.exp_eq_one_iff] at hp
    obtain ⟨n,hn⟩ := hp
    have hc : (n : ℂ) = r := by
      have hu : (2 * (Real.pi : ℂ) * I) ≠ 0 := by
        exact mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero)) I_ne_zero
      apply (mul_right_inj' hu).mp
      simpa only [mul_assoc,mul_left_comm,mul_comm] using hn.symm
    have hr : (n : ℚ) = r := by exact_mod_cast hc
    exact ⟨n,by simpa only [zsmul_one] using hr⟩
  · rintro ⟨n,hn⟩
    have hr : (n : ℚ) = r := by simpa only [zsmul_one] using hn
    apply Additive.toMul.injective
    apply Units.ext
    apply qbar.val.injective
    change (raw r : ℂ) = 1
    rw [coe_raw,← hr,Rat.cast_intCast,Complex.exp_eq_one_iff]
    exact ⟨n,by ring⟩

/-- Rationals modulo integers act by the canonical coherent complex
root of unity, viewed in the same algebraic closure used by Core. -/
def rationalRoot : rationalModIntegers →+ Additive qbarˣ :=
  QuotientAddGroup.lift _ entry (fun r hr => (entry_eq_zero_iff r).2 hr)

theorem rationalRoot_injective : Function.Injective rationalRoot := by
  apply (injective_iff_map_eq_zero _).2
  intro x hx
  obtain ⟨r,rfl⟩ := QuotientAddGroup.mk'_surjective (AddSubgroup.zmultiples (1 : ℚ)) x
  change entry r = 0 at hx
  exact (QuotientAddGroup.eq_zero_iff r).2 ((entry_eq_zero_iff r).1 hx)

theorem rationalRoot_at_denominator (n : ℕ) [NeZero n] (a : ℤ) :
    ((rationalRoot (finiteInvariantIntoRationalModIntegers n (a : ZMod n))).toMul.val : ℂ) =
      (tateChar n (a : ZMod n) : ℂ) := by
  rw [finiteInvariantIntoRationalModIntegers_intCast,coe_tateChar_intCast]
  change (raw ((a : ℚ) / (n : ℚ)) : ℂ) = _
  rw [coe_raw,Rat.cast_div,Rat.cast_intCast,Rat.cast_natCast,mul_div_assoc]

theorem exists_rationalRoot_of_pow_eq_one (n : ℕ) [NeZero n] (z : qbarˣ)
    (hz : z.val ^ n = 1) : ∃ x : rationalModIntegers, (rationalRoot x).toMul = z := by
  obtain ⟨a,ha⟩ := exists_tateChar hz
  obtain ⟨b,rfl⟩ := ZMod.intCast_surjective a
  refine ⟨finiteInvariantIntoRationalModIntegers n (b : ZMod n),?_⟩
  apply Units.ext
  apply qbar.val.injective
  change ((rationalRoot (finiteInvariantIntoRationalModIntegers n (b : ZMod n))).toMul.val : ℂ) =
    (z.val : ℂ)
  rw [rationalRoot_at_denominator,ha]

#print axioms rationalRoot_injective
#print axioms exists_rationalRoot_of_pow_eq_one

end CasselsRationalRootNormalizationScratch
