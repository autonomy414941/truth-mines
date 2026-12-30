module

public import TruthMines.Results.DyadicFractions.Substitution

/-!
# Parity and degrees after removing a common monomial

Each new coefficient can see only one parity of the number of
second-column choices. Conversely, every surviving mixed coefficient
has an exact destination in the next array.
-/

@[expose] public section
noncomputable section

namespace TruthMines.DyadicFractions

open Filter Finset
open scoped Polynomial
open scoped Classical Topology

open TruthMines.Core.NumberTheory.ContinuedFractions TruthMines.SparseFractions Matrix

variable {J K : Type} [Fintype J] [Field K]

variable {O : Type} {A : J → Prop} {t : K} {D : ℕ}

open Polynomial

variable {P Q : Packet O J K} {h : ℕ}

theorem shift_parity (he : ∀ o b, shift t A (P o) b = X^h * Q o b) : Restricted Q := by
  intro o k
  refine ⟨(-1:K)^(k+h),pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero),?_⟩
  intro b hb
  have hn : (shift t A (P o) b).coeff (k+h) ≠ 0 := by
    rwa [he,coeff_X_pow_mul]
  rw [shift,coeff_X_pow_mul'] at hn
  split at hn
  next hl =>
    have hd : 2 ∣ k+h-level b := by
      by_contra hv
      apply hn
      simp only [finsetSum_coeff,coeff_C_mul,coeff_expand (by decide : 0 < 2),
        ite_eq_right hv,mul_zero,sum_const_zero]
    obtain ⟨d,hd⟩ := hd
    rw [show k+h = level b + 2*d by omega,pow_add,pow_mul,neg_sq,one_pow,one_pow,mul_one]
  next => contradiction

theorem shift_travels (he : ∀ o b, shift t A (P o) b = X^h * Q o b) : Travels t A P Q := by
  refine ⟨h,?_⟩
  intro o k b hb
  have hn : (X^h * Q o b).coeff (2*k+level b) ≠ 0 := by
    rw [← he,shift,coeff_X_pow_mul]
    simp only [finsetSum_coeff,coeff_C_mul,coeff_expand_mul' (by decide : 0 < 2)]
    exact hb
  rw [coeff_X_pow_mul'] at hn
  split at hn
  next hl => exact ⟨_,Nat.sub_add_cancel hl,hn⟩
  next => contradiction

end TruthMines.DyadicFractions
