module

public import TruthMines.Results.StabilizerBarrier.Failure

/-!
# A sum of commuting failures with unit gap
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace TruthMines.Results.StabilizerBarrier

open Finset
open scoped InnerProductSpace Classical ComplexConjugate

variable {Ω : Type} [Fintype Ω] {l m : ℕ}

namespace Frame

variable (F : Frame Ω l)

def penalty (v : Vec Ω) (T : Finset (Label l)) : Op Ω :=
  ∑ a ∈ T, F.failTest v a

theorem penalty_symmetric (v : Vec Ω) (T : Finset (Label l)) :
    (F.penalty v T).IsSymmetric := by
  intro x y
  simp only [penalty,LinearMap.sum_apply,inner_sum,sum_inner]
  exact sum_congr rfl fun a _ => F.fail_symmetric v a x y

theorem penalty_energy (v x : Vec Ω) (T : Finset (Label l)) :
    energy (F.penalty v T) x = ∑ a ∈ T, ‖F.failTest v a x‖^2 := by
  simp only [energy,penalty,LinearMap.sum_apply,inner_sum,Complex.re_sum]
  exact sum_congr rfl fun a _ => F.fail_energy v a x

theorem penalty_small {v x : Vec Ω} {T : Finset (Label l)}
    (hx : x ∈ F.fixed v T) (y : Vec Ω) :
    energy (F.penalty v T) y ≤ T.card * ‖x - y‖^2 := by
  rw [F.penalty_energy, ← nsmul_eq_mul,← sum_const]
  refine sum_le_sum fun a ha => ?_
  have hn := F.norm_fail v a (x-y)
  rw [map_sub,F.fail_zero (hx a ha),zero_sub,norm_neg] at hn
  exact pow_le_pow_left₀ (norm_nonneg _) hn _

theorem penalty_gap (v : Vec Ω) (T : Finset (Label l)) (hc : F.Compatible T)
    {x : Vec Ω} (hx : x ∈ (F.fixed v T)ᗮ) : ‖x‖^2 ≤ energy (F.penalty v T) x := by
  obtain ⟨y,hy,_,hd,_⟩ := F.union_bound v T hc x
  rw [F.penalty_energy]
  refine le_trans ?_ hd
  have e := (Submodule.mem_orthogonal' _ _).mp hx y hy
  rw [norm_sub_sq (𝕜 := ℂ),e]
  simp

end Frame

end TruthMines.Results.StabilizerBarrier
