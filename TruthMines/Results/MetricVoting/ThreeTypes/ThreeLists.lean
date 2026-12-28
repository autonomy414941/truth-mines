module

public import TruthMines.Results.MetricVoting.ThreeTypes.Mesh
public import TruthMines.Results.MetricVoting.ThreeTypes.Witness
public import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Three orders on the same tail

The leaders X,Y,Z are 0,1,2. A lower score means an earlier position.
The lists are X T Z Y, Y T₀ Z T₁ X, Z T Y X. Only the displayed
position relative to the leaders and strict coordinate comparisons
within T enter the lower bounds.
-/

@[expose] public section

noncomputable section

namespace TruthMines.MetricVoting.ThreeTypes.Witness

open Finset Mesh
open scoped Classical

variable {J : Type} [Fintype J] {a b c k g D r x y z v ε : ℝ}
  (s : Layout a b c k g D r) (p : Lottery J) (t : J → Site a b c k g D)

def first : I ⊕ J → ℝ := Sum.elim ![-1,3,2] fun j => (t j).x
def middle : I ⊕ J → ℝ := Sum.elim ![4,-1,1.5] fun j => if (t j).early then (t j).y else 2+(t j).y
def last : I ⊕ J → ℝ := Sum.elim ![3,2,-1] fun j => (t j).z

def orders : I → I ⊕ J → ℝ := ![first t,middle t,last t]

def weights (x y z v : ℝ) : I ⊕ J → ℝ := Sum.elim ![x,y,z] fun j => v*p.prob j

include s in
omit [Fintype J] in
theorem positions (j : J) :
    0 ≤ first t (.inr j) ∧ first t (.inr j) ≤ 1 ∧
    0 ≤ middle t (.inr j) ∧ middle t (.inr j) ≤ 3 ∧
    (middle t (.inr j) < 1.5 ↔ (t j).early) ∧
    (1.5 < middle t (.inr j) ↔ ¬ (t j).early) ∧
    0 ≤ last t (.inr j) ∧ last t (.inr j) ≤ 1 := by
  obtain ⟨lx,ux⟩ := (t j).X
  obtain ⟨ly,uy⟩ := (t j).Y
  obtain ⟨lz,uz⟩ := (t j).Z
  have ha := s.a0
  have hb := s.b0
  have hc := s.c0
  have tot := s.total
  by_cases h : (t j).early <;> simp [first,middle,last,h] <;> constructor <;>
    repeat' first | constructor | linarith

include s in
omit [Fintype J] in
theorem favorites (i : I) (j : I ⊕ J) (h : Sum.inl i ≠ j) :
    orders t i (.inl i) < orders t i j := by
  cases j with
  | inl l =>
    fin_cases i <;> fin_cases l <;> norm_num [orders,first,middle,last] at *
  | inr j =>
    obtain ⟨hx,_,hy,_,_,_,hz,_⟩ := positions s t j
    fin_cases i <;> simp [orders] <;>
      norm_num [first,middle,last] at * <;> linarith

theorem weights_nn (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) (hv : 0 ≤ v) (i : I ⊕ J) :
    0 ≤ weights p x y z v i := by
  cases i with
  | inl i => fin_cases i <;> simp [weights,hx,hy,hz]
  | inr i => exact mul_nonneg hv (p.nonneg _)

theorem weight_sum (total : x+y+z+v=1) : ∑ i, weights p x y z v i = 1 := by
  rw [Fintype.sum_sum_type]
  simp [weights,I,Fin.sum_univ_succ,← mul_sum,p.total]
  linarith only [total]

theorem parts (x y z v : ℝ) (P : I ⊕ J → ℝ) (j : I ⊕ J) :
    tally (weights p x y z v) P j =
      x * mark (P (.inl 0) < P j) + y * mark (P (.inl 1) < P j) +
      z * mark (P (.inl 2) < P j) + v * ∑ i, p.prob i * mark (P (.inr i) < P j) := by
  unfold tally
  rw [Fintype.sum_sum_type]
  simp [weights,I,Fin.sum_univ_succ,mul_assoc,← mul_sum,add_assoc]

omit [Fintype J] in
theorem y_lt {i j : J} (h : (t i).y < (t j).y) : middle t (.inr i) < middle t (.inr j) := by
  simp only [middle,Sum.elim_inr]
  split_ifs with h₁ h₂ h₂
  · exact h
  · linarith
  · exact False.elim (h.not_ge (((t j).left h₂).trans ((t i).right h₁)))
  linarith

end TruthMines.MetricVoting.ThreeTypes.Witness

end
