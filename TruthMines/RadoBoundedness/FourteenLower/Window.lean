import TruthMines.RadoBoundedness.FourteenLower.WindowReplay
import TruthMines.RadoBoundedness.FourteenLower.DyadicSix

/-!
# An exact geometric covering threshold for x + 14y = 2z

A set avoiding positive solutions misses a five-term geometric progression of
ratio 7/2. A colour class of the explicit dyadic colouring meets every such
six-term progression.
-/

set_option autoImplicit false

namespace TruthMines.RadoBoundedness.FourteenLower.Window

set_option Elab.async false in
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem noModel : Model → False :=
  replay_five_window "../../../experiments/rado-three-variable-lower/one-fourteen-two/five-window.rup"

/-- Every red set avoiding the equation leaves a five-term progression blue. -/
theorem exists_five_avoiding_red (red : ℕ → Prop)
    (avoid : ∀ x y z : ℕ, 0<x → 0<y → 0<z → x+14*y=2*z →
      red x → red y → red z → False) :
    ∃ n : ℕ, 0<n ∧ ∀ i : Fin 5, ¬red (2^(4-i.val)*7^i.val*n) := by
  classical
  by_contra! cover
  apply (model_of_cover red avoid ?_).elim noModel
  intro n hn
  obtain ⟨i, hi⟩ := cover n hn
  exact ⟨i, by fin_cases i <;> exact hi⟩

/-- There is a red set avoiding the equation that meets every six-term progression. -/
theorem exists_red_hitting_six :
    ∃ red : ℕ → Prop,
      (∀ x y z : ℕ, 0<x → 0<y → 0<z → x+14*y=2*z →
        red x → red y → red z → False) ∧
      ∀ n : ℕ, 0<n → ∃ i : Fin 6, red (2^(5-i.val)*7^i.val*n) := by
  refine ⟨fun n => dyadicSix n=0, ?_, fun _ hn => dyadicSix_hits hn 0⟩
  intro x y z hx hy hz eqn ca cb cc
  exact dyadicSix_avoids hx hy hz eqn (ca.trans cb.symm) (cb.trans cc.symm)

end TruthMines.RadoBoundedness.FourteenLower.Window
