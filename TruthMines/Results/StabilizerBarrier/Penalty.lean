module

public import TruthMines.Results.StabilizerBarrier.First
import Mathlib.Tactic.Linarith

/-!
# A gapped sum of joint failures, one per block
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

theorem self {x : Vec Ω} (hx : x ∈ F.fixed v T) : Y x = x := by
  have he : ‖x - Y x‖^2 = 0 := by
    rw [h.residual,← inner_self_eq_norm_sq (𝕜 := ℂ) x,← inner_self_eq_norm_sq (𝕜 := ℂ) (Y x),
      h.inner_left (h.passes x),h.inner x hx,sub_self]
  exact (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp he))).symm

theorem residual_small {x : Vec Ω} (hx : x ∈ F.fixed v T) (y : Vec Ω) :
    energy (1-Y) y ≤ ‖x-y‖^2 := by
  rw [h.residual_energy,norm_sub_rev x y]
  have he := h.residual (y-x)
  rw [map_sub,h.self hx,sub_sub_sub_cancel_right] at he
  exact he.trans_le (sub_le_self _ (sq_nonneg _))

theorem squares_le (x : Vec Ω) : ∑ a ∈ T, ‖L a x‖^2 ≤ ‖x‖^2 :=
  (le_add_of_nonneg_left (sq_nonneg _)).trans_eq (h.squares x)

theorem squares_orthogonal {x : Vec Ω} (hx : x ∈ (F.fixed v T)ᗮ) :
    ∑ a ∈ T, ‖L a x‖^2 = ‖x‖^2 := by
  have h0 := (Submodule.mem_orthogonal' _ _).mp hx _ (h.passes x)
  rw [← h.inner_left (h.passes x)] at h0
  simpa only [inner_self_eq_zero.mp h0,norm_zero,zero_pow (by decide : (2:ℕ) ≠ 0),zero_add]
    using h.squares x

end Split

structure Cover (F : Frame Ω l) (v : Vec Ω) (T : Finset (Label l))
    (C : Fin m → Finset (Label l)) (P : Fin m → Op Ω) : Prop where
  sub : ∀ i, C i ⊆ T
  all : ∀ a ∈ T, ∃ i, a ∈ C i
  part : ∀ i, ∃ L', F.Split v (C i) (P i) L'

namespace Cover

variable {C : Fin m → Finset (Label l)} {P : Fin m → Op Ω}
    (hc : F.Cover v T C P)

def penalty (P : Fin m → Op Ω) : Op Ω := ∑ i, (1 - P i)

theorem penalty_energy (P : Fin m → Op Ω) (x : Vec Ω) :
    energy (penalty P) x = ∑ i, energy (1 - P i) x := by
  simp only [penalty,energy,LinearMap.sum_apply,inner_sum,Complex.re_sum]

include hc

theorem penalty_symmetric : (penalty P).IsSymmetric := by
  intro x y
  simp only [penalty,LinearMap.sum_apply,inner_sum,sum_inner]
  exact sum_congr rfl fun i _ => (hc.part i).choose_spec.symmetric x y

theorem penalty_small {x : Vec Ω} (hx : x ∈ F.fixed v T) (y : Vec Ω) :
    energy (penalty P) y ≤ m * ‖x-y‖^2 := by
  rw [penalty_energy]
  refine (sum_le_sum (s := univ) (fun i _ => (hc.part i).choose_spec.residual_small
    (x := x) (fun a ha => hx a (hc.sub i ha)) y)).trans (le_of_eq ?_)
  simp

theorem penalty_gap (hT : F.Compatible T)
    {x : Vec Ω} (hx : x ∈ (F.fixed v T)ᗮ) : ‖x‖^2 ≤ energy (penalty P) x := by
  obtain ⟨Y,L,h⟩ := F.first_failure v T hT
  rw [penalty_energy,← h.squares_orthogonal hx]
  calc
    _ ≤ ∑ a ∈ T, ∑ i, ‖L a (x - P i x)‖^2 := by
      refine sum_le_sum fun a ha => ?_
      obtain ⟨i,hi⟩ := hc.all a ha
      have hz := h.kills a ha (P i x) ((hc.part i).choose_spec.passes x a hi)
      have he : L a (x - P i x) = L a x := by rw [map_sub,hz,sub_zero]
      exact (congrArg (fun z => ‖z‖^2) he.symm).trans_le
        (single_le_sum (f := fun j => ‖L a (x - P j x)‖^2) (fun j _ => sq_nonneg _)
          (mem_univ i))
    _ ≤ _ := by
      rw [sum_comm]
      exact sum_le_sum fun i _ =>
        (h.squares_le _).trans_eq ((hc.part i).choose_spec.residual_energy x).symm

end Cover
end Frame

end TruthMines.Results.StabilizerBarrier
