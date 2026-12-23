module

public import TruthMines.SevenMonodromy.General

/-!
# The two ramified markings are generically distinct

The rational quadratic spaces are isometric, but at a general period
no rational isometry can preserve that period. Such a map would have
to be multiplication by an element whose square is u.
-/

@[expose] public section


namespace TruthMines.SevenMonodromy

open Matrix
open scoped Matrix


noncomputable section

namespace Period

theorem not_root (x y : ℚ) (h : x^2 - y^2 = 0) (k : 2*x*y + 5*y^2 = 1) : False := by
  have m : (x-y)*(x+y) = 0 := by linarith
  rcases mul_eq_zero.mp m with h' | h'
  · have h₇ : ¬IsSquare (7 : ℚ) := by norm_num
    rw [sub_eq_zero.mp h'] at k
    exact h₇ ⟨7*y,by linarith⟩
  · have h₃ : ¬IsSquare (3 : ℚ) := by norm_num
    rw [show x = -y by linarith only [h']] at k
    exact h₃ ⟨3*y,by linarith⟩

def IsometryAt (q r : Sq 6) (z : ℂ) (M : RatMat) : Prop :=
  Preserves M z ∧ ∀ v w : Six, pair q (M *ᵥ v) (M *ᵥ w) = pair r v w

theorem distinct {z : ℂ} (hz : General z) (M : RatMat) :
    ¬ IsometryAt atSeven otherSeven z M := by
  rintro ⟨hp,hi⟩
  obtain ⟨x,y,rfl⟩ := (hz.2 M).mp hp
  have h (v : Six) : (x • (1 : RatMat) + y • scalar ℚ unit) *ᵥ v = fieldMap x y v := by
    rw [add_mulVec, smul_mulVec, smul_mulVec, one_mulVec]
    rfl
  have e₀ := hi (axis 1 0) (axis 1 0)
  have e₁ := hi (axis 1 0) (axis 0 1)
  have he : fieldMap x y (axis 0 1) = axis (-y) (x+5*y) := by
    rw [fieldMap_apply, unit_action]
    funext i
    fin_cases i <;> simp [axis]
    ring
  simp only [h,fieldMap_axis,he] at e₀ e₁
  simp [pair, axis, scalar_apply, atSeven, otherSeven, Entries.read, dotProduct, mulVec,
    Fin.sum_univ_succ] at e₀ e₁
  exact not_root x y (by linarith) (by linarith)

end Period

end

end TruthMines.SevenMonodromy
