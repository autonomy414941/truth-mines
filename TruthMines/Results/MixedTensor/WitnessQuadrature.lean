module

public import TruthMines.Results.MixedTensor.Statement
import Mathlib.Tactic

/-! # Finite quadrature with a nonidentical coincident pair of fourth powers

The first two inputs are Galois-conjugate icosahedral trace rows. The last
two inputs are independent three-node quadratures. All pole residues of the
companion system are exact, including the elementary-cubic quotient trace.
-/

@[expose] public section
noncomputable section

namespace TruthMines.Results.MixedTensor.WitnessQuadrature

open TruthMines.Core.NumberTheory.Analytic.EulerHalfDisk TruthMines.Core.NumberTheory.Automorphic.RankinSelberg.GL2Trace Finset

abbrev Node := Fin 5 × Fin 3 × Fin 3
def prob₅ : Fin 5 → ℝ := ![1/60,15/60,20/60,12/60,12/60]
def prob₃ : Fin 3 → ℝ := ![1/3,1/2,1/6]
def mass (p : Node) : ℝ := prob₅ p.1 * prob₃ p.2.1 * prob₃ p.2.2
def plus : ℝ := (3+Real.sqrt 5)/2
def minus : ℝ := (3-Real.sqrt 5)/2
def first : Fin 5 → ℝ := ![4,0,1,plus,minus]
def second : Fin 5 → ℝ := ![4,0,1,minus,plus]
def three : Fin 3 → ℝ := ![0,1,3]

def row (i : Fin 4) (p : Node) : ℝ :=
  ![first p.1,second p.1,three p.2.1,three p.2.2] i

lemma plus_sq : plus^2 = 3*plus-1 := by
  unfold plus; nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5)]
lemma minus_sq : minus^2 = 3*minus-1 := by
  unfold minus; nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5)]
lemma pm : plus*minus=1 := by
  unfold plus minus; nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5)]
lemma ps : plus+minus=3 := by unfold plus minus; ring

theorem mass_nonneg (p : Node) : 0 ≤ mass p := by
  rcases p with ⟨i,j,l⟩
  fin_cases i <;> fin_cases j <;> fin_cases l <;> norm_num [mass, prob₃, prob₅]

theorem row_nonneg (i : Fin 4) (p : Node) : 0 ≤ row i p := by
  have hp : 0 ≤ plus := by dsimp [plus]; positivity
  have hm : 0 ≤ minus := by dsimp [minus]; nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ)≤5)]
  rcases p with ⟨b,c,d⟩
  fin_cases i
  · fin_cases b <;> norm_num [row,first,hp,hm]
  · fin_cases b <;> norm_num [row,second,hp,hm]
  · fin_cases c <;> norm_num [row,three]
  · fin_cases d <;> norm_num [row,three]

def B (i : Fin 4) (p : Node) : ℝ :=
  ![(![5,1,-1,0,0] : Fin 5 → ℝ) p.1, (![5,1,-1,0,0] : Fin 5 → ℝ) p.1,
    (![1,-1,1] : Fin 3 → ℝ) p.2.1,(![1,-1,1] : Fin 3 → ℝ) p.2.2] i

theorem fourth_table (i : Fin 4) : fourth (row i) = B i := by
  funext p; rcases p with ⟨b,c,d⟩
  fin_cases i
  · fin_cases b <;> norm_num [fourth, row, first, B, plus_sq, minus_sq]
  · fin_cases b <;> norm_num [fourth, row, second, B, plus_sq, minus_sq]
  · fin_cases c <;> norm_num [fourth, row, three, B]
  · fin_cases d <;> norm_num [fourth, row, three, B]

theorem pair_coincident : CoincidentPair (row 0) (row 1) := by
  refine ⟨by rw [fourth_table,fourth_table]; rfl, ?_⟩
  have h₁ : (plus-2)^2 = minus := by linarith [plus_sq, ps]
  have h₂ : (minus-2)^2 = plus := by linarith [minus_sq, ps]
  funext p; rcases p with ⟨b,c,d⟩
  fin_cases b <;> norm_num [fourth,doubled,row,first,second,h₁,h₂,plus_sq,minus_sq]

def E (f : Node → ℝ) : ℝ := ∑ p, mass p * f p

private theorem fold (f : Node → ℝ) :
    E f = ∑ a : Fin 5, prob₅ a * ∑ b : Fin 3, prob₃ b * ∑ c : Fin 3, prob₃ c*f (a,b,c) := by
  simp only [E,Fintype.sum_prod_type,mul_sum]
  apply sum_congr rfl; intro i _
  apply sum_congr rfl; intro j _
  apply sum_congr rfl; intro l _
  unfold mass; ring

local macro "quad" : tactic => `(tactic|
  (rw [fold]; norm_num [Fin.sum_univ_five,Fin.sum_univ_three,prob₅,prob₃,
       row,first,second,three,B,adj,Pi.mul_apply,Pi.sub_apply,Pi.one_apply]
     <;> linarith only [ps,pm,plus_sq,minus_sq]))

theorem total : E 1 = 1 := by quad
theorem mean_adj (i : Fin 4) : E (adj (row i)) = 0 := by fin_cases i <;> quad
theorem mean_fourth (i : Fin 4) : E (fourth (row i)) = 0 := by
  rw [fourth_table]; fin_cases i <;> quad
theorem mean_square (i : Fin 4) : E (fourth (row i) * fourth (row i)) = 1 := by
  rw [fourth_table]; fin_cases i <;> quad
theorem mean_quot (i : Fin 4) : E ((adj (row i)-1)*fourth (row i)) = 0 := by
  rw [fourth_table]; fin_cases i <;> quad
theorem mean_adj_fourth (i j : Fin 4) : E (adj (row i)*fourth (row j)) = 0 := by
  rw [fourth_table]; fin_cases i <;> fin_cases j <;> quad
theorem mean_adj_adj (i j : Fin 4) (h : i < j) : E (adj (row i)*adj (row j)) = 0 := by
  fin_cases i <;> fin_cases j <;> norm_num at h <;> quad
theorem mean_fourth_fourth (i j : Fin 4) (h : i < j) (hne : ¬ (i=0 ∧ j=1)) :
    E (fourth (row i)*fourth (row j)) = 0 := by
  simp only [fourth_table]
  fin_cases i <;> fin_cases j <;>
    first | (exfalso; exact hne ⟨rfl,rfl⟩) | (norm_num at h; done) | quad

end TruthMines.Results.MixedTensor.WitnessQuadrature
