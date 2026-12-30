module

public import TruthMines.Results.DyadicFractions.Weights

public import Mathlib.Tactic.LinearCombination
/-!
# Turning parity into a reversal of the active weights

The parity involution is diagonal before a change of digit. After
the change, a triangular change of coordinates makes the involution
anti-diagonal at each affected slot. The unaffected slots retain
the original parity action.
-/

@[expose] public section
noncomputable section

namespace TruthMines.DyadicFractions

open Filter Finset
open scoped Polynomial
open scoped Classical Topology

open TruthMines.Core.NumberTheory.ContinuedFractions TruthMines.SparseFractions Matrix

variable {J K : Type} [Fintype J] [Field K]

def level (b : Bits J) := ∑ j, (b j).val

theorem level_le (b : Bits J) : level b ≤ Fintype.card J := by
  calc
    _ ≤ ∑ _j : J, 1 := sum_le_sum fun j _ => Nat.le_of_lt_succ (b j).isLt
    _ = _ := by simp

theorem diagonal_pack (s : K) :
    pack (fun _ : J => torus s) = diagonal (fun b => s ^ level b) := by
  ext b c
  rw [pack_apply,Matrix.diagonal_apply]
  by_cases h : b = c
  · subst c
    rw [ite_eq_left rfl,level,← prod_pow_eq_pow_sum]
    refine prod_congr rfl fun j _ => ?_
    generalize b j = i
    fin_cases i <;> simp [torus]
  · obtain ⟨j,hj⟩ := Function.ne_iff.mp h
    rw [ite_eq_right h]
    apply prod_eq_zero (mem_univ j)
    generalize b j = i, c j = k at hj ⊢
    fin_cases i <;> fin_cases k <;> simp [torus] at hj ⊢

/-- Each layer of coefficients has a definite parity. -/
def Parity (v : Bits J → K) :=
  ∃ e : K, e ≠ 0 ∧ ∀ b, v b ≠ 0 → (-1:K) ^ level b = e

structure Ordinary (t : K) : Prop where
  left : -2 * t * (1+t) ≠ 0
  right : -2 * t * (1-t) ≠ 0
  center : 1 - 2*t^2 ≠ 0

def tilt (x : Fin 2) (t : K) :=
  if x = 0 then -(1-2*t^2)/(-2*t*(1-t)) else (1-2*t^2)/(-2*t*(1+t))

theorem Ordinary.ne {t : K} (h : Ordinary t) (x : Fin 2) : tilt x t ≠ 0 := by
  unfold tilt
  split
  · exact div_ne_zero (neg_ne_zero.mpr h.center) h.right
  · exact div_ne_zero h.center h.left

def turn (x : Fin 2) (t : K) : Mat K :=
  raise x (tilt x t) * shock t * torus (-1) * shock (-t) * raise x (-tilt x t)

theorem turn_zero {t : K} (ht : Ordinary t) (x i : Fin 2) : turn x t i i = 0 := by
  have h₀ := div_mul_cancel₀ (-(1-2*t^2)) ht.right
  have h₁ := div_mul_cancel₀ (1-2*t^2) ht.left
  fin_cases x <;> fin_cases i <;>
    simp [turn,raise,tilt,shock,torus,upper,lower,Matrix.mul_apply,Fin.sum_univ_two]
  all_goals simp at h₀ h₁
  all_goals first | linear_combination h₀ | linear_combination -h₀ |
    linear_combination h₁ | linear_combination -h₁

theorem turn_mul (x : Fin 2) (t : K) : turn x t * (raise x (tilt x t) * shock t) =
    (raise x (tilt x t) * shock t) * torus (-1) := by
  unfold turn
  rw [mul_assoc, ← mul_assoc (raise x (-tilt x t)),← raise_add,neg_add_cancel,raise_zero,
    one_mul,mul_assoc,shock_cancel,mul_one]

def reflect (A : J → Prop) (x : Fin 2) (t : K) :=
  pack fun j => if A j then turn x t else torus (-1)

theorem reflect_mul (A : J → Prop) (x : Fin 2) (t : K) :
    reflect A x t * (act A (raise x (tilt x t)) * act A (shock t)) =
      (act A (raise x (tilt x t)) * act A (shock t)) * pack (fun _ => torus (-1)) := by
  simp only [reflect,act,← pack_mul]
  congr 1
  funext j
  split
  · exact turn_mul _ _
  · simp

theorem Parity.reflects {v : Bits J → K} (h : Parity v) (A : J → Prop) (x : Fin 2) (t : K) :
    let w := act A (raise x (tilt x t)) *ᵥ act A (shock t) *ᵥ v
    ∃ e : K, e ≠ 0 ∧ reflect A x t *ᵥ w = e • w := by
  obtain ⟨e,he,hv⟩ := h
  have hp : pack (fun _ => torus (-1)) *ᵥ v = e • v := by
    funext b
    rw [diagonal_pack,mulVec_diagonal,Pi.smul_apply,smul_eq_mul]
    by_cases hb : v b = 0
    · simp [hb]
    · rw [hv b hb]
  refine ⟨e,he,?_⟩

  rw [mulVec_mulVec,mulVec_mulVec,mul_assoc,reflect_mul,← mulVec_mulVec,hp,mulVec_smul,← mulVec_mulVec]

theorem reverse_cost {A : J → Prop} {x : Fin 2} {t : K} (ht : Ordinary t)
    {b c : Bits J} (h : reflect A x t b c ≠ 0) (r : J → ℝ) :
    Agree A b c ∧ cost A r x c = -cost A r x b := by
  have hm := prod_ne_zero_iff.mp h
  dsimp only at hm
  constructor
  · intro j hj
    by_contra hn
    have hh := hm j (mem_univ _)
    rw [ite_eq_right hj] at hh
    generalize b j = i, c j = k at hh hn
    fin_cases i <;> fin_cases k <;> simp [torus] at hh hn
  · rw [cost,cost,← sum_neg_distrib]
    refine sum_congr rfl fun j _ => ?_
    by_cases hj : A j
    · have hne : b j ≠ c j := by
        intro he
        exact hm j (mem_univ _) (by rw [ite_eq_left hj,he,turn_zero ht])
      rw [ite_eq_left hj,ite_eq_left hj]
      generalize b j = i, c j = k at hne ⊢
      fin_cases i <;> fin_cases k <;> fin_cases x <;> simp [signAt] at hne ⊢
    · simp [hj]

end TruthMines.DyadicFractions
