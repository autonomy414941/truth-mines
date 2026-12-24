module

public import TruthMines.MixedRamification.Expansion

/-!
# Simultaneous vanishing after finite base change

In the standard rank-six coordinate system the three rational
observations below recover every vector. This eliminates finite
monodromy vectors independently of the weight used in the trace.
-/

@[expose] public section

namespace TruthMines.MixedRamification

noncomputable section

open KS
open scoped TensorProduct

namespace Family

open Matrix
open scoped Matrix

private def recover1 : Rect 6 6 := Entries.read 6 6
  [[8, -6, 0, 0, 0, 0],
   [-6, 2, 0, 0, 0, 0],
   [18, -6, 0, 0, 0, 0],
   [-12, 9, 0, 0, 0, 0],
   [20, -10, 0, 0, 0, 0],
   [-10, 10, 0, 0, 0, 0]]

private def recover2 : Rect 6 6 := Entries.read 6 6
  [[8, -6, 0, 0, 0, 0],
   [-6, 2, 0, 0, 0, 0],
   [38, -6, 0, 0, 0, 0],
   [-22, 19, 0, 0, 0, 0],
   [0, -10, 0, 0, 0, 0],
   [-10, -10, 0, 0, 0, 0]]

private def recover3 : Rect 6 6 := Entries.read 6 6
  [[0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0],
   [-20, 0, 0, 0, 0, 0],
   [10, -10, 0, 0, 0, 0],
   [-20, 20, 0, 0, 0, 0],
   [20, 0, 0, 0, 0, 0]]

private theorem recover :
    recover1 * delta + recover2 * (delta * local2) + recover3 * (delta * local3) =
      (20 : ℤ) • (1 : Sq 6) := by
  apply Entries.ext
  simp only [Entries.add_eval, Entries.product_eval]
  decide +kernel

theorem delta_zero {x : Six} (h : expanding x = 0) : action delta x = 0 := by
  obtain ⟨h₀,h₁⟩ := leading_zero h
  funext i
  fin_cases i
  · exact h₀
  · exact h₁
  all_goals
    norm_num [action, delta, scalar_apply, Matrix.one_apply, local1, Entries.read,
      mulVec, dotProduct, Fin.sum_univ_succ]

theorem no_finite_orbit {S : Set Six} (hs : S.Finite)
    (h₁ : ∀ v ∈ S, action local1 v ∈ S) (h₂ : ∀ v ∈ S, action local2 v ∈ S)
    (h₃ : ∀ v ∈ S, action local3 v ∈ S) : ∀ v ∈ S, v = 0 := by
  intro v hv
  have e := congrArg (fun A => action A v) recover
  have he (w : Six) (hw : w ∈ S) := delta_zero (expanding_zero hs h₁ h₂ w hw)
  have hz : action ((20 : ℤ) • (1 : Sq 6)) v = (20 : ℚ) • v := by
    rw [action, mulVecLin_apply, scalar_z, scalar, map_one, smul_mulVec, one_mulVec]
    norm_num
  simp only [action_add, action_mul, he v hv, he _ (h₂ v hv), he _ (h₃ v hv),
    map_zero, add_zero, hz] at e
  exact (smul_eq_zero.mp e.symm).resolve_left (by norm_num)

end Family

end

end TruthMines.MixedRamification
