module

public import TruthMines.Results.OptimalMatrixOrbitDimension.DeficitContradiction
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-! # Quantitative obstruction for every non-linear map of matrix orbits -/

@[expose] public section

namespace TruthMines.Results.OptimalMatrixOrbitDimension

theorem real_dimension_obstruction {r n m : ℕ} (hr : 0 < r) (hn : 2 ≤ n)
    (hm : m < n*(n+1)/2) :
    ¬ AdmitsDistortion ℝ r n m (Real.sqrt 2*(1+dimensionGap n)) := by
  classical
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n≠0)
  let b := stdOrthonormalBasis ℝ ℝ
  intro h
  obtain ⟨F,hF⟩ := admits_rowBounds ⟨0,hr⟩ h
  apply no_embedding_below_frame b _ _ F hF
  all_goals
    simp only [TraceAtom,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,Module.finrank_self,mul_one]
    have hc := card_upper_twice (n+1)
    simp only [Nat.add_sub_cancel] at hc
    have he : (n+1)*(n+1+1)=2*(n+Fintype.card (Upper (n+1))+1) := by
      calc
        _ = (n+1)*n+2*(n+1) := by ring
        _ = _ := by rw [← hc]; ring
    have hp : (n+1)^2=2*Fintype.card (Upper (n+1))+n+1 := by rw [hc]; ring
    simp only [Nat.succ_eq_add_one,he,Nat.mul_div_cancel_left _ (by decide : 0<2)] at hm
    omega

theorem complex_dimension_obstruction {r n m : ℕ} (hr : 0 < r) (hn : 2 ≤ n)
    (hm : m < n*n) :
    ¬ AdmitsDistortion ℂ r n m (Real.sqrt 2*(1+dimensionGap n)) := by
  classical
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n≠0)
  let b := stdOrthonormalBasis ℝ ℂ
  intro h
  obtain ⟨F,hF⟩ := admits_rowBounds ⟨0,hr⟩ h
  apply no_embedding_below_frame b _ _ F hF
  all_goals
    simp only [TraceAtom,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,Complex.finrank_real_complex]
    have hc := card_upper_twice (n+1)
    simp only [Nat.add_sub_cancel] at hc
    have he : (n+1)*(n+1)=n+2*Fintype.card (Upper (n+1))+1 := by rw [hc]; ring
    simp only [Nat.succ_eq_add_one,he] at hm
    simp only [sq,he,mul_comm (Fintype.card _) 2]
    omega

end TruthMines.Results.OptimalMatrixOrbitDimension
