module

public import TruthMines.Results.StabilizerBarrier.System
public import TruthMines.Results.StabilizerEnergy.Pauli
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Every pair of nonzero vectors is connected by a Pauli word
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace TruthMines.Results.StabilizerBarrier

open Finset
open scoped InnerProductSpace Classical ComplexConjugate
open TruthMines.Results.StabilizerEnergy

variable {n : ℕ}

theorem opposite_signs (x : ZMod 2) : sign x * sign x = 1 := by
  unfold sign
  split <;> simp

theorem character_pair (x y : Bits n) :
    (∑ b : Bits n, sign (pairing b x) * sign (pairing b y)) =
      if x = y then (Fintype.card (Bits n) : ℂ) else (0 : ℂ) := by
  by_cases he : x = y
  · subst y
    simp [opposite_signs]
  rw [ite_eq_right he]
  obtain ⟨i,hi⟩ : ∃ i, x i ≠ y i := by
    by_contra! h
    exact he (funext h)
  let a : Bits n := fun j => if j = i then 1 else 0
  have ha (w : Bits n) : pairing a w = w i := by
    simp [pairing,a,ite_mul]
  let f (b : Bits n) := sign (pairing b x) * sign (pairing b y)
  have hf (b : Bits n) : f ((Equiv.addLeft a) b) = -(f b) := by
    change sign (pairing (a+b) x) * sign (pairing (a+b) y) = -(_ * _)
    rw [pairing_add_left,pairing_add_left,ha,ha,sign_add,sign_add,sign_opp hi]
    linear_combination -(sign (pairing b x) * sign (pairing b y)) * opposite_signs (y i)
  have hs := Equiv.sum_comp (Equiv.addLeft a) f
  simp only [hf,sum_neg_distrib] at hs
  exact neg_eq_self.mp hs

theorem phase_ne (p : Label n) : phase p ≠ 0 :=
  norm_ne_zero_iff.mp (by rw [phase_norm]; exact one_ne_zero)

theorem spin_link {x y : Input n} (hx : x ≠ 0) (hy : y ≠ 0) :
    ∃ b, ⟪x,spin b y⟫_ℂ ≠ 0 := by
  by_contra! h
  obtain ⟨i,hi⟩ : ∃ i, x i ≠ 0 := by
    by_contra! he
    exact hx (PiLp.ext he)
  obtain ⟨j,hj⟩ : ∃ j, y j ≠ 0 := by
    by_contra! he
    exact hy (PiLp.ext he)
  let d := i + j
  have hz (b : Bits n) : ⟪x,pauli (d,b) y⟫_ℂ = 0 := by
    have he := h (d,b)
    rw [spin_apply,inner_smul_right] at he
    exact (mul_eq_zero.mp he).resolve_left (phase_ne _)
  let f (z : Bits n) := y (z+d) * conj (x z)
  have hf (b : Bits n) : ∑ z, sign (pairing b z) * f z = 0 := by
    rw [← hz b,PiLp.inner_apply]
    refine sum_congr rfl fun z _ => ?_
    rw [RCLike.inner_apply]
    exact (mul_assoc _ _ _).symm
  have he : ∑ b, sign (pairing b i) * ∑ z, sign (pairing b z) * f z = 0 := by
    simp [hf]
  simp only [mul_sum,← mul_assoc] at he
  rw [sum_comm] at he
  simp only [← sum_mul,character_pair] at he
  have hd : i+d = j := by rw [show d=i+j from rfl,← add_assoc,bits_self,zero_add]
  have h0 : (Fintype.card (Bits n) : ℂ) ≠ 0 := by
    exact_mod_cast (Fintype.card_pos (α := Bits n)).ne'
  simp only [ite_mul,zero_mul,sum_ite_eq,mem_univ,ite_true] at he
  exact (mul_ne_zero h0 (show f i ≠ 0 by simp [f,hd,hi,hj])) he

end TruthMines.Results.StabilizerBarrier
