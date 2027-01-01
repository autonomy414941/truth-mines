module

public import TruthMines.Results.Switching.Average
public import TruthMines.Results.Switching.Vectors
public import TruthMines.Core.Combinatorics.GraphConstructions
public import Mathlib.Combinatorics.SimpleGraph.Sum
import Mathlib.Tactic.NormNum

/-! Pair the disjoint sum with a complete graph by categorical
product. Use its six colors for the rank bound on the right
summand and for the real bound on the left. -/

@[expose] public noncomputable section

open scoped Classical
open Finset SimpleGraph TruthMines.Core.Combinatorics
namespace TruthMines.Results.Switching

variable {n : ℕ}

abbrev Input (n : ℕ) := Site n ⊕ Option Point
abbrev Pair (n : ℕ) := Input n × Fin 6
def source (f : Guess n) := lift f ⊕g partner
def product (f : Guess n) := categorical (source f) (completeGraph (Fin 6))

def count (z : Site n) (x : Pair n) : ℕ :=
  Sum.elim (demand z) (fun _ => 1) x.1

def productFit (f : Guess n) (z : Site n) : Fit (product f) (count z) where
  row x i := Sum.elim (fun v => (starFit f z).row v i) (fun _ => axis x.2) x.1
  col x i := Sum.elim (fun v => (starFit f z).col v i) (fun _ => axis x.2) x.1
  diag := by
    rintro ⟨v|v,t⟩ i j hi hj
    · exact (starFit f z).diag v i j hi hj
    change i < 1 at hi
    change j < 1 at hj
    simp [show i = 0 by omega, show j = 0 by omega]
  edge := by
    rintro ⟨v|v,s⟩ ⟨w|w,t⟩ e i j hi hj
    · exact (starFit f z).edge v w e.1 i j hi hj
    · exact False.elim (by simpa [source] using e.1)
    · exact False.elim (by simpa [source] using e.1)
    · have h : s ≠ t := e.2
      simp [h.symm]

def cost (x : Pair n) : ℝ := Sum.elim (fun _ => 6) (fun _ => 5) x.1

theorem cost_pos (x : Pair n) : 0 < cost x := by
  rcases x with ⟨v|v,t⟩ <;> norm_num [cost]

abbrev Dim := Option (Fin 6 ⊕ Option Point)
def realVec (x : Pair n) (i : Dim) : ℝ :=
  i.elim 1 (fun j => Sum.elim
    (fun _ => Sum.elim (simplex x.2) (fun _ => 0) j)
    (fun v => Sum.elim (fun _ => 0) (partnerVec v) j) x.1)

theorem real_none (x : Pair n) : realVec x none = 1 := rfl

theorem real_self (x : Pair n) : realVec x ⬝ᵥ realVec x = cost x := by
  rw [dotProduct,Fintype.sum_option,Fintype.sum_sum_type]
  rcases x with ⟨v|v,t⟩
  · have h := simplex_dot t t
    rw [dotProduct,ite_eq_left rfl] at h
    norm_num [cost,realVec,h]
  have h := partner_self v
  rw [dotProduct] at h
  norm_num [cost,realVec,h]

theorem real_edge (f : Guess n) {x y : Pair n} (e : (product f).Adj x y) :
    realVec x ⬝ᵥ realVec y = 0 := by
  rw [dotProduct,Fintype.sum_option,Fintype.sum_sum_type]
  rcases x with ⟨v|v,s⟩ <;> rcases y with ⟨w|w,t⟩
  · have h := simplex_dot s t
    have ne : s ≠ t := e.2
    rw [dotProduct,ite_eq_right ne] at h
    norm_num [realVec,h]
  · exact False.elim (by simpa [source] using e.1)
  · exact False.elim (by simpa [source] using e.1)
  have h := partner_edge v w e.1
  rw [dotProduct] at h
  norm_num [realVec,h]

end TruthMines.Results.Switching
