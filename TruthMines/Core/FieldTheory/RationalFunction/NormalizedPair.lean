module

public import Mathlib.FieldTheory.RatFunc.Basic

/-! # Uniqueness of the monic coprime rational-function presentation -/

@[expose] public noncomputable section

namespace TruthMines.Core.FieldTheory.RationalFunction

open Polynomial
open scoped Classical

variable {k : Type*} [Field k]

theorem ratFunc_eq_of_normalized_pair (r : RatFunc k) (p q : k[X])
    (hq : q.Monic) (hcop : IsCoprime p q)
    (h : r = algebraMap _ _ p / algebraMap _ _ q) :
    r.num = p ∧ r.denom = q := by
  have hx := (RatFunc.num_mul_eq_mul_denom_iff hq.ne_zero).mpr h
  have hd₁ : r.denom ∣ q := (RatFunc.denom_dvd hq.ne_zero).mpr ⟨p,h⟩
  have hd₂ : q ∣ r.denom := hcop.symm.dvd_of_dvd_mul_left (by rw [← hx]; exact dvd_mul_left q r.num)
  have hq' := Polynomial.eq_of_monic_of_associated r.monic_denom hq
    (associated_of_dvd_dvd hd₁ hd₂)
  rw [hq'] at hx
  exact ⟨mul_right_cancel₀ hq.ne_zero hx,hq'⟩

end TruthMines.Core.FieldTheory.RationalFunction
