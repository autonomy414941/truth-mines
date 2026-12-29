module

public import TruthMines.Results.LefschetzDiagonal.Action

/-! Obtaining homogeneous partial inverses on the primitive bottoms. -/

@[expose] public section

namespace TruthMines.Results.LefschetzDiagonal

open Module Finset

variable {V : Type*} [AddCommGroup V] [Module ℚ V]
  {G : ℤ → Submodule ℚ V} {L T : Module.End ℚ V} {n : ℕ}

variable {A : Subalgebra ℚ (End ℚ V)}

/-- A partial inverse need only take the top to the bottom for its own
weight. The effects in other grades are unrestricted except for homogeneity. -/
def Partial (n : ℕ) (G : ℤ → Submodule ℚ V) (L : End ℚ V)
    (A : Subalgebra ℚ (End ℚ V)) : Prop :=
  ∀ w ≤ n, ∃ R ∈ A, Shift G (-2*(w : ℤ)) R ∧
      ∀ u, Bottom G L w u → R ((L^w) u) = u

theorem Inverses.partial (h : Inverses n G L A) : Partial n G L A := by
  intro w hw
  obtain ⟨R, hR, hg, hinv, _⟩ := h w hw
  exact ⟨R, hR, hg, fun u hu => hinv u hu.1⟩

private theorem iterate_to_bottom (h : Strings n G L)
    (hs : Shift G (-2) T) (he : Equation L T) (w i : ℕ) (hi : i ≤ w) :
    ∃ c : ℚ, c ≠ 0 ∧ ∀ u, Bottom G L w u → (T^i) ((L^i) u) = c • u := by
  induction i with
  | zero => exact ⟨1, one_ne_zero, fun _ _ => by simp⟩
  | succ i ih =>
    obtain ⟨c, hc, ha⟩ := ih (by omega)
    refine ⟨weight w (i+1)*c, mul_ne_zero (weight_ne hi) hc, ?_⟩
    intro u hu
    rw [pow_succ, End.mul_apply, action h hs he hu, down, Nat.add_sub_cancel,
      map_smul, ha u hu, smul_smul]

theorem Diagonal.partial (h : Strings n G L) (hd : Diagonal G L A) : Partial n G L A := by
  obtain ⟨T, ht, hs, he⟩ := hd
  intro w _
  obtain ⟨c, hc, ha⟩ := iterate_to_bottom h hs he w w le_rfl
  refine ⟨c⁻¹ • (T^w), A.smul_mem (A.pow_mem ht w) _, hs.scalePowers w _, ?_⟩
  intro u hu
  rw [LinearMap.smul_apply, ha u hu, smul_smul, inv_mul_cancel₀ hc, one_smul]

end TruthMines.Results.LefschetzDiagonal
