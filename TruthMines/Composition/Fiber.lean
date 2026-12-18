module

public import TruthMines.Composition.Channel

/-!
# Counting a histogram fiber by exposing the first draw
-/

@[expose] public section

noncomputable section

namespace TruthMines.Composition

open Finset Function Real
open scoped Classical

open EvenSums TruthMines.Core.InformationTheory.SubsetSum

open Nat

variable {q s : ℕ}

def fiber (s : ℕ) (u : Fin q → ℕ) :=
  (univ : Finset (Fin s → Fin q)).filter (fun w ↦ tally w = u)

def down (u : Fin q → ℕ) (i j : Fin q) := u j - if i=j then 1 else 0

def start (i : Fin q) (w : Fin s → Fin q) : Fin (s+1) → Fin q :=
  Fin.cons (α := fun _ ↦ Fin q) i w

theorem start_tally (i : Fin q) (w : Fin s → Fin q) (c : Fin q) :
    tally (start i w) c = (if i=c then 1 else 0) + tally w c := by
  unfold tally start
  rw [Fin.sum_univ_succ]
  simp

theorem start_iff (i : Fin q) (w : Fin s → Fin q) (u : Fin q → ℕ) :
    tally (start i w) = u ↔ 0 < u i ∧ tally w = down u i := by
  constructor
  · rintro rfl
    refine ⟨by simp [start_tally],?_⟩
    funext c
    rw [down,start_tally]
    omega
  · rintro ⟨h,hw⟩
    funext c
    rw [start_tally, hw, down]
    by_cases he : i = c
    · subst c
      simp
      omega
    simp [he]

theorem fiber_succ (s : ℕ) (u : Fin q → ℕ) :
    (fiber (s+1) u).card = ∑ i, if 0 < u i then (fiber s (down u i)).card else 0 := by
  let e := Fin.consEquiv (n := s) (fun _ ↦ Fin q)
  have he : (fiber (s+1) u).card =
      ∑ w : Fin (s+1) → Fin q, if tally w = u then 1 else 0 := by simp [fiber]
  rw [he, ← Equiv.sum_comp e, Fintype.sum_prod_type]
  apply sum_congr rfl
  intro i _
  change (∑ w : Fin s → Fin q, if tally (start i w) = u then 1 else 0) = _
  by_cases h : 0 < u i <;> simp [start_iff,h,fiber]

theorem down_total {u : Fin q → ℕ} (ht : ∑ j, u j = s+1) {i : Fin q} (hi : 0 < u i) :
    ∑ j, down u i j = s := by
  have hh (j) : down u i j + (if i=j then 1 else 0) = u j := by
    unfold down
    split
    · subst j
      omega
    omega
  have he := sum_congr (s₁ := univ) rfl (fun j _ ↦ hh j)
  simp [sum_add_distrib,ht] at he
  exact he

theorem down_product (u : Fin q → ℕ) (i : Fin q) :
    ∏ j, (u j).factorial =
      (if 0 < u i then u i else 1) * ∏ j, (down u i j).factorial := by
  rw [← mul_prod_erase _ _ (mem_univ i),
    ← mul_prod_erase _ (fun j ↦ (down u i j).factorial) (mem_univ i),← mul_assoc]
  congr 1
  · simp only [down,ite_true]
    cases u i <;> simp [factorial_succ]
  apply prod_congr rfl
  intro j hj
  simp [down,(mem_erase.mp hj).1.symm]

theorem fiber_size (u : Fin q → ℕ) (ht : ∑ j, u j = s) :
    (fiber s u).card * ∏ j, (u j).factorial = s.factorial := by
  induction s generalizing u with
  | zero =>
    have he : u = fun _ ↦ 0 := funext (fun j ↦
      (sum_eq_zero_iff_of_nonneg (fun _ _ ↦ Nat.zero_le _)).mp ht j (mem_univ j))
    subst u
    have hh (w : Fin 0 → Fin q) : tally w = fun _ ↦ 0 := by funext j; simp [tally]
    simp [fiber,hh]
  | succ n ih =>
    rw [fiber_succ,sum_mul,factorial_succ,← ht,sum_mul]
    apply sum_congr rfl
    intro i _
    by_cases hi : 0 < u i
    · rw [ite_eq_left hi,down_product u i,ite_eq_left hi,mul_left_comm,ih _ (down_total ht hi)]
    · simp [Nat.eq_zero_of_not_pos hi]

end TruthMines.Composition
