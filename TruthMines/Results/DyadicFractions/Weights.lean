module

public import TruthMines.Results.SparseFractions.Shock

/-!
# Triangular operators on a tensor of two-dimensional spaces

Apply one matrix in the slots selected by a mask. A nontrivial
transition through a triangular operator strictly increases a signed
weight, with room to spare, even when each slot has its own cost.
-/

@[expose] public section
noncomputable section

namespace TruthMines.DyadicFractions

open Filter Finset
open scoped Polynomial
open scoped Classical Topology

open TruthMines.Core.NumberTheory.ContinuedFractions TruthMines.SparseFractions Matrix

variable {J K : Type} [Fintype J] [Field K]

def act (A : J → Prop) (M : Mat K) : Tensor J K :=
  pack fun j => if A j then M else 1

theorem act_one (A : J → Prop) : act A (1 : Mat K) = 1 := by
  simp only [act,ite_self,pack_one]

theorem act_mul (A : J → Prop) (M N : Mat K) : act A (M*N) = act A M * act A N := by
  rw [act,act,act,← pack_mul]
  congr 1
  funext j
  split <;> simp

def Agree (A : J → Prop) (b c : Bits J) := ∀ j, ¬ A j → b j = c j

variable {A : J → Prop} {b c : Bits J} {M : Mat K}

omit [Fintype J] in
theorem Agree.trans {d : Bits J} (h : Agree A b c) (h' : Agree A c d) : Agree A b d :=
  fun j hj => (h j hj).trans (h' j hj)

omit [Fintype J] in
theorem Agree.symm (h : Agree A b c) : Agree A c b := fun j hj => (h j hj).symm

theorem agree_of_entry (h : act A M b c ≠ 0) : Agree A b c := by
  intro j hj
  have he := prod_ne_zero_iff.mp h j (mem_univ _)
  by_contra hn
  exact he (by simp [hj,hn])

theorem active_entry (h : act A M b c ≠ 0) {j : J} (hj : A j) : M (b j) (c j) ≠ 0 := by
  simpa only [ite_eq_left hj] using prod_ne_zero_iff.mp h j (mem_univ _)

theorem source {v : Bits J → K} {T : Tensor J K} (h : (T *ᵥ v) b ≠ 0) :
    ∃ c, T b c ≠ 0 ∧ v c ≠ 0 := by
  obtain ⟨c,_,hc⟩ := exists_ne_zero_of_sum_ne_zero h
  exact ⟨c,(mul_ne_zero_iff.mp hc)⟩

def signAt (x i : Fin 2) (a : ℝ) : ℝ := if i = x then a else -a

def cost (A : J → Prop) (r : J → ℝ) (x : Fin 2) (b : Bits J) : ℝ :=
  ∑ j, if A j then signAt x (b j) (r j) else 0

def raise (x : Fin 2) (s : K) : Mat K :=
  1 + if x = 0 then upper s else lower s

theorem raise_add (x : Fin 2) (s t : K) : raise x (s+t) = raise x s * raise x t := by
  ext i j
  fin_cases x <;> fin_cases i <;> fin_cases j <;>
    simp [raise,upper,lower,Matrix.mul_apply,Fin.sum_univ_two,add_comm]

theorem raise_zero (x : Fin 2) : raise x (0 : K) = 1 := by
  ext i j
  fin_cases x <;> fin_cases i <;> fin_cases j <;> simp [raise,upper,lower]

theorem raise_self (A : J → Prop) (x : Fin 2) (s : K) (b : Bits J) :
    act A (raise x s) b b = 1 := by
  refine prod_eq_one fun j _ => ?_
  generalize b j = i
  by_cases hj : A j <;> fin_cases i <;> fin_cases x <;>
    simp [hj,raise,upper,lower]

theorem rise {x i j : Fin 2} {s : K} (h : raise x s i j ≠ 0)
    (hne : i ≠ j) (a : ℝ) (ha : 1 ≤ a) : signAt x j a + 2 ≤ signAt x i a := by
  fin_cases x <;> fin_cases i <;> fin_cases j <;>
    simp [raise,upper,lower,signAt] at hne h ⊢ <;> linarith

theorem cost_rise {x : Fin 2} {s : K} (h : act A (raise x s) b c ≠ 0) (hne : b ≠ c)
    {r : J → ℝ} (hr : ∀ j, 1 ≤ r j) : cost A r x c + 2 ≤ cost A r x b := by
  have ht (j : J) (hj : b j ≠ c j) :
      (if A j then signAt x (c j) (r j) else 0) + 2 ≤
        (if A j then signAt x (b j) (r j) else 0) := by
    have ha : A j := by_contra fun hn => hj (agree_of_entry h _ hn)
    rw [ite_eq_left ha,ite_eq_left ha]
    exact rise (active_entry h ha) hj _ (hr j)
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hne
  unfold cost
  rw [← sum_erase_add _ _ (mem_univ j),← sum_erase_add _ (fun j =>
    if A j then signAt x (b j) (r j) else 0) (mem_univ j),add_assoc]
  refine add_le_add (sum_le_sum fun i _ => ?_) (ht _ hj)
  by_cases hi : b i = c i
  · rw [hi]
  · exact (le_add_of_nonneg_right (by norm_num : (0 : ℝ) ≤ 2)).trans (ht _ hi)

end TruthMines.DyadicFractions
