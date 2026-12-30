module

public import TruthMines.Results.PairedPartitions.Triangle
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section

namespace TruthMines.Results.PairedPartitions

open Finset
open scoped BigOperators Classical

variable {K : Type} [Field K]

def back (i : Fin 3) (a : K) (v : Triple K) : Triple K :=
  if i = 0 then (v.1 + a * v.2.2, v.2.1, v.2.2)
  else if i = 1 then (v.1, v.2.1 + a * v.1, v.2.2)
  else (v.1, v.2.1, v.2.2 + a * v.2.1)

lemma shear_zero (i : Fin 3) (v : Triple K) : shear i 0 v = v := by
  fin_cases i <;> simp [shear]

lemma back_zero (i : Fin 3) (v : Triple K) : back i 0 v = v := by
  fin_cases i <;> simp [back]

lemma shear_add (i : Fin 3) (a b : K) (v : Triple K) :
    shear i a (shear i b v) = shear i (a + b) v := by
  fin_cases i <;> simp [shear] <;> ring

lemma back_add (i : Fin 3) (a b : K) (v : Triple K) :
    back i a (back i b v) = back i (a + b) v := by
  fin_cases i <;> simp [back] <;> ring

lemma forward_comm (i : Fin 3) (a b : K) (v : Triple K) :
    shear i a (shear (i+1) b (shear i (-a) (shear (i+1) (-b) v))) = back i (a*b) v := by
  fin_cases i <;> norm_num [shear, back] <;> ring

lemma reverse_comm (i : Fin 3) (a b : K) (v : Triple K) :
    back i a (back (i+2) b (back i (-a) (back (i+2) (-b) v))) = shear i (a*b) v := by
  fin_cases i <;> norm_num [shear, back] <;> ring

variable [Algebra P K]

def dir (x : K) (i : Fin 3) : Cycle (Triple K) where
  act := label x i
  zero v := by simp [label, shear_zero]
  add a b v := by simp [label, shear_add, add_mul]

def rev (x : K) (i : Fin 3) : Cycle (Triple K) where
  act c v := back i (algebraMap P K c * x^2) v
  zero v := by simp [back_zero]
  add a b v := by simp [back_add, add_mul]

lemma heisenberg (x : K) (i : Fin 3) : Heis (dir x i) (dir x (i+1)) (rev x i) := by
  constructor <;> intro a b v <;> fin_cases i <;>
    norm_num [dir, rev, label, shear, back] <;> ring

lemma triangle (x : K) : Triangle (dir x 0) (dir x 1) (dir x 2) :=
  ⟨⟨_, heisenberg x 0⟩, ⟨_, heisenberg x 1⟩, ⟨_, heisenberg x 2⟩⟩

lemma change_tag (l r : K) (i : Fin 3) (c : P) (v : Triple K) :
    label (r-l) i c (label l i c v) = label r i c v := by
  simp [label, shear_add, mul_sub]

variable [Fintype K]

lemma fibre_sum (l r : K) (i : Fin 3) (f g : Triple K → ℝ) :
    (∑ c, ∑ v, f (label l i c v) * g (label r i c v)) =
      5 * ip f ((dir (r-l) i).av g) := by
  have h : (∑ c, ∑ v, f (label l i c v) * g (label r i c v)) =
      ∑ c, ∑ v, f v * g (label (r-l) i c v) := by
    apply sum_congr rfl
    intro c _
    refine Fintype.sum_equiv ((dir l i).perm c) _ _ fun v => ?_
    change _ = f (label l i c v) * g (label (r-l) i c (label l i c v))
    rw [change_tag]
  rw [h, sum_comm]
  rw [ip, mul_sum]
  apply sum_congr rfl
  intro v _
  simp only [Cycle.av_apply, dir, ← mul_sum]
  ring

lemma correlation (l r : K) (f g : Triple K → ℝ) :
    (∑ i, ∑ c, ∑ v, f (label l i c v) * g (label r i c v)) =
      5 * (ip f ((dir (r-l) 0).av g) + ip f ((dir (r-l) 1).av g) +
        ip f ((dir (r-l) 2).av g)) := by
  rw [Fin.sum_univ_three, fibre_sum, fibre_sum, fibre_sum]
  ring

end TruthMines.Results.PairedPartitions
