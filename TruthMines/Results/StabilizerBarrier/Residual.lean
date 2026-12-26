module

public import TruthMines.Results.StabilizerBarrier.First
import Mathlib.Tactic.Linarith

/-!
# The orthogonal residual
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace TruthMines.Results.StabilizerBarrier

open Finset
open scoped InnerProductSpace Classical ComplexConjugate

variable {Ω : Type} [Fintype Ω] {l m : ℕ}

namespace Frame

variable {F : Frame Ω l} {v : Vec Ω} {T : Finset (Label l)}
    {Y : Op Ω} {L : Label l → Op Ω}

namespace Split

variable (h : F.Split v T Y L)
include h

theorem inner_left {z : Vec Ω} (hz : z ∈ F.fixed v T) (x : Vec Ω) :
    ⟪Y x,z⟫_ℂ = ⟪x,z⟫_ℂ := by
  simpa only [inner_conj_symm] using congrArg (starRingEnd ℂ) (h.inner z hz x)

theorem symmetric : (1-Y).IsSymmetric := by
  intro x y
  have he := (h.inner _ (h.passes x) y).symm.trans (h.inner_left (h.passes y) x)
  rw [LinearMap.sub_apply,LinearMap.sub_apply,Module.End.one_apply,Module.End.one_apply,
    inner_sub_left,inner_sub_right,he]

theorem residual (x : Vec Ω) : ‖x - Y x‖^2 = ‖x‖^2 - ‖Y x‖^2 := by
  rw [norm_sub_sq (𝕜 := ℂ),← h.inner_left (h.passes x)]
  have e := inner_self_eq_norm_sq (𝕜 := ℂ) (Y x)
  linarith

theorem residual_energy (x : Vec Ω) : energy (1-Y) x = ‖x - Y x‖^2 := by
  rw [energy,LinearMap.sub_apply,Module.End.one_apply,inner_sub_right,
    ← h.inner_left (h.passes x), Complex.sub_re,h.residual]
  exact congrArg₂ (· - ·) (inner_self_eq_norm_sq (𝕜 := ℂ) x)
    (inner_self_eq_norm_sq (𝕜 := ℂ) (Y x))

theorem squares_le (x : Vec Ω) : ∑ a ∈ T, ‖L a x‖^2 ≤ ‖x‖^2 :=
  (le_add_of_nonneg_left (sq_nonneg _)).trans_eq (h.squares x)

end Split

end Frame

end TruthMines.Results.StabilizerBarrier
