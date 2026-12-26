module
public import TruthMines.Results.WeakStationaryEnd.Statement
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FunProp

noncomputable section
open Filter Real
open TruthMines.Results.SmoothExtremalKerrUniqueness
open TruthMines.Results.StationaryPrehorizonClosure

namespace TruthMines.Results.WeakStationaryEnd

private theorem flat_test {b R : ℝ} (hb : 0 ≤ b) (he : b < 1) :
    let g : Sym2Field4 := fun _ => Matrix.of (flat b)
    let U := {p | R < radius p}
    SatisfiesEinsteinVacuum4 g U ∧ IsKillingField4 timeField g U ∧
    WeakDecay g b ∧ (∀ p : Vec4, R < radius p → g p 0 0 < 0) := by
  intro g U
  have hc : ∀ x i j k, christoffel4 g x i j k = 0 := by
    intros
    simp [g, christoffel4, pderiv4]
  have hs : IsLorentzianMatrix4 (Matrix.of (flat b)) := by
    constructor
    · ext i j
      fin_cases i <;> fin_cases j <;> rfl
    · rw [Matrix.det_succ_row_zero]
      simp only [Fin.sum_univ_four, Matrix.det_fin_three, Matrix.submatrix_apply]
      norm_num [Fin.succAbove, Fin.castSucc, Fin.succ, flat]
      linarith
    · refine ⟨mkVec4 1 0 0 (-b), ?_, ?_⟩
      · norm_num [quadForm4, bilinForm4, Fin.sum_univ_four, mkVec4, flat]
        ring
      intro u hu hn
      norm_num [bilinForm4, Fin.sum_univ_four, mkVec4, flat] at hu
      have h0 : u 0 = 0 := by linear_combination -hu
      norm_num [quadForm4, bilinForm4, Fin.sum_univ_four, flat, h0]
      by_contra! hf
      apply hn
      ext i
      fin_cases i <;> simp <;> nlinarith [sq_nonneg (u 1), sq_nonneg (u 2), sq_nonneg (u 3)]
  refine ⟨⟨⟨?_, fun i j => contDiffOn_const, fun _ _ => hs⟩, ?_⟩, ⟨fun i => contDiffOn_const, ?_⟩,
    ⟨1, zero_lt_one, ?_⟩, ?_⟩
  · apply isOpen_lt continuous_const
    unfold radius
    exact ((continuous_apply _).abs.max ((continuous_apply _).abs.max (continuous_apply _).abs))
  · intros
    simp [ricci4, riemann4, hc, pderiv4]
  · intros
    simp [lieDerivMetric4, timeField, g, pderiv4]
  · filter_upwards with t p hp i j k l
    have hz : pderiv4 k (fun q => g q i j) = fun _ => 0 := by
      ext
      simp [pderiv4, g]
    rw [hz]
    simp [g, pderiv4, (exp_pos _).le]
  · intro p _
    change b ^ 2 - 1 < 0
    nlinarith

end TruthMines.Results.WeakStationaryEnd
