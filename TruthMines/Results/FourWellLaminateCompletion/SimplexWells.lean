module

public import TruthMines.Results.FourWellLaminateCompletion.FirstMixedMerge
public import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-! The four wells over a centred tetrahedron. Every symmetric second-row
matrix gives a law commuting with all minors; distinct off-diagonals give
an obstruction that survives the addition of the entire correction plane. -/
@[expose] public noncomputable section
namespace TruthMines.Results.FourWellLaminateCompletion.Simplex

def wells (x y z a b c : ℝ) : Fin 4 → Mat 3 := ![
  rows ![1,0,0] ![x,a,b],
  rows ![0,1,0] ![a,y,c],
  rows ![0,0,1] ![b,c,z],
  rows ![-1,-1,-1] 0]

theorem centre_first (x y z a b c : ℝ) : ∑ i, wells x y z a b c i 0 = 0 := by
  ext j; fin_cases j <;> norm_num [wells,rows,Fin.sum_univ_succ]

theorem commutes_minors (x y z a b c : ℝ) (i j : Fin 3) :
    ∑ l, minor (wells x y z a b c l 0) (wells x y z a b c l 1) i j = 0 := by
  fin_cases i <;> fin_cases j <;> simp [wells,rows,minor,Fin.sum_univ_succ] <;> ring

private theorem nonflat (x y z a b c : ℝ) (i : Fin 4) : wells x y z a b c i 0 ≠ 0 := by
  intro h
  have e₀ := congrFun h 0
  have e₁ := congrFun h 1
  have e₂ := congrFun h 2
  fin_cases i <;> norm_num [wells,rows] at e₀ e₁ e₂

private theorem pair_skew (x y z a b c : ℝ) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (i j : Fin 4) (hij : i ≠ j) : ¬ Incident (wells x y z a b c i 0) (wells x y z a b c i 1)
      (wells x y z a b c j 0) (wells x y z a b c j 1) := by
  rintro (h | h | ⟨s,hs,h⟩ | ⟨s,t,h⟩)
  · exact nonflat x y z a b c i h
  · exact nonflat x y z a b c j h
  · have e₀ := congrFun h 0
    have e₁ := congrFun h 1
    have e₂ := congrFun h 2
    fin_cases i <;> fin_cases j <;> first
      | exact hij rfl
      | norm_num [wells,rows] at e₀ e₁ e₂ <;> linarith
  · have e₀ := congrFun h 0
    have e₁ := congrFun h 1
    have e₂ := congrFun h 2
    fin_cases i <;> fin_cases j <;> first
      | exact hij rfl
      | (simp [wells,rows] at e₀ e₁ e₂
         first | exact hab (by linarith) | exact hac (by linarith) | exact hbc (by linarith))

/-- An open family (arbitrary diagonals, pairwise distinct off-diagonals)
of equal-weight, all-minor-compatible four-well laws that cannot be
completed, regardless of the chosen root second row. -/
theorem generic_no_completion (x y z a b c : ℝ) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (q : Row 3) : ¬ Completes (wells x y z a b c) (fun _ => 1) q :=
  no_completion_of_skew q (nonflat ..) ⟨0,zero_lt_one⟩ (pair_skew x y z a b c hab hac hbc)

end TruthMines.Results.FourWellLaminateCompletion.Simplex
end
