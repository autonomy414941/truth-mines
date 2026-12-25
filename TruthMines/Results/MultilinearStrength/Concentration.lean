module

public import TruthMines.Results.MultilinearStrength.Cover

/-! A short partition decomposition must concentrate almost its entire
budget on the cut separating the first two slots from the last two. -/

@[expose] public section

namespace TruthMines.Results.MultilinearStrength
open Module LinearMap Finset
noncomputable section

variable {K I : Type} [Field K] [Fintype I] [Infinite K]

theorem Cover.forced (C : Cover I K) :
    24 * Fintype.card I ≤ 3 * C.cost + codim C.Y + C.e := by
  obtain ⟨x,hx,h⟩ := contraction C.X
  obtain ⟨Y,hy,hy',hc⟩ := eqns C.Y (fun i => C.xy i x)
  obtain ⟨Z,hz,hz',hd⟩ := eqns C.Z (fun i => C.xz i x)
  obtain ⟨U,hw,hw',he⟩ := eqns C.U (fun i => C.xw i x)
  have hh : ∀ y ∈ Y, ∀ z ∈ Z, ∀ w ∈ U, tensor x y z w = 0 := by
    intro y h₁ z h₂ w h₃
    rw [C.eqn x hx y (hy h₁) z (hz h₂) w (hw h₃)]
    simp [Pairs.val,hy' _ h₁,hz' _ h₂,hw' _ h₃]
  have hr := h _ _ _ hh
  rw [Fintype.card_fin] at hc hd he
  have ha := size C.X
  have hb := size C.Y
  have hi := size C.Z
  have hj := size C.U
  unfold cost
  omega

end
end TruthMines.Results.MultilinearStrength
