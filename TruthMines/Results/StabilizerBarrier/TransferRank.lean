module

public import TruthMines.Results.StabilizerBarrier.CopyTransfer
public import TruthMines.Results.StabilizerBarrier.SpectralCut
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Divisibility from almost invariant matrix units on a subspace
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace TruthMines.Results.StabilizerBarrier

open Finset
open scoped InnerProductSpace Classical ComplexConjugate


variable {ρ ν : Type} [Fintype ρ] [Fintype ν] {l : ℕ}
  {F : Frame (Sector ρ ν) l} {v : Vec (Sector ρ ν)} {T : Finset (Label l)}
  {Y : Op (Sector ρ ν)} {L : Label l → Op (Sector ρ ν)}

namespace Frame.Split

variable (h : F.Split v T Y L)
  (ht : ∀ x ∈ F.fixed v T, ∀ a c : Fin 3, ‖moveCopy a c x - Y (moveCopy a c x)‖ ≤ ‖x‖/8)
include h

theorem compress_residual (x : Vec (Sector ρ ν)) (c : Fin 3) :
    energy (compress (1-Y)) (row c x) = ‖moveCopy 0 c x - Y (moveCopy 0 c x)‖^2 := by
  rw [← h.residual_energy,energy,energy,move_apply,ortho_copy]
  rfl

include ht

theorem transfer_dual {x : Vec (Sector ρ ν)} (hx : x ∈ (F.fixed v T)ᗮ) (a c : Fin 3) :
    ‖Y (moveCopy a c x)‖ ≤ ‖x‖/8 := by
  let u := Y (moveCopy a c x)
  have he : ⟪u,u⟫_ℂ = ⟪moveCopy c a u - Y (moveCopy c a u),x⟫_ℂ := by
    have ho : ⟪Y (moveCopy c a u),x⟫_ℂ = 0 :=
      (Submodule.mem_orthogonal _ _).mp hx _ (h.passes _)
    rw [inner_sub_left,ho,sub_zero,move_inner]
    exact h.inner _ (h.passes _) _
  have hb : ‖u‖^2 ≤ ‖u‖/8 * ‖x‖ := by
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ),he]
    refine (Complex.re_le_norm _).trans ((norm_inner_le_norm _ _).trans ?_)
    exact mul_le_mul_of_nonneg_right (ht u (h.passes _) c a) (norm_nonneg _)
  change ‖u‖ ≤ _
  by_cases hu : ‖u‖ = 0
  · rw [hu]; positivity
  apply le_of_mul_le_mul_left _ (lt_of_le_of_ne (norm_nonneg u) (Ne.symm hu))
  linarith

theorem rank_of_transfer
    (hi : ∀ x ∈ F.fixed v T, ‖x‖^2 ≤ 2 * ‖inside x‖^2) :
    3 ∣ Module.finrank ℂ (F.fixed v T) := by
  have he := compress_symmetric h.symmetric
  apply triple_cut _ (Spectral.level he) (Spectral.coefficients he) exterior
  · simp [Sector,Spectral.Index,Vec,finrank_euclideanSpace]
  · intro x hx hn
    rw [Spectral.weight_eq,Spectral.mass_eq]
    have hs : (∑ c : Fin 3, energy (compress (1-Y)) (row c x)) ≤
        ∑ _c : Fin 3, (‖x‖/8)^2 := by
      apply sum_le_sum
      intro c _
      rw [h.compress_residual]
      exact pow_le_pow_left₀ (norm_nonneg _) (ht x hx 0 c) 2
    rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat] at hs
    linarith only [hs,hi x hx,pow_pos (norm_pos_iff.mpr hn) 2]
  · intro x hx hb hn
    rw [Spectral.weight_eq,Spectral.mass_eq,inside_of_exterior hb]
    have hs : ∑ c : Fin 3, (‖row c x‖^2 - (‖x‖/8)^2) ≤
        ∑ c : Fin 3, energy (compress (1-Y)) (row c x) := by
      apply sum_le_sum
      intro c _
      rw [h.compress_residual,h.residual]
      have ha : ‖moveCopy 0 c x‖ = ‖row c x‖ := copy_norm _ _
      rw [ha]
      exact sub_le_sub_left (pow_le_pow_left₀ (norm_nonneg _) (h.transfer_dual ht hx 0 c) 2) _
    rw [sum_sub_distrib,← inside_norm,inside_of_exterior hb,sum_const,
      card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat] at hs
    linarith only [hs,pow_pos (norm_pos_iff.mpr hn) 2]

end Frame.Split

end TruthMines.Results.StabilizerBarrier
