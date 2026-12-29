module

public import TruthMines.Results.StabilizerBarrier.Copies
public import TruthMines.Results.StabilizerBarrier.Residual
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-!
# Effect identities under the protected compression
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace TruthMines.Results.StabilizerBarrier

open Finset
open scoped InnerProductSpace Classical ComplexConjugate

variable {ρ ν : Type} [Fintype ρ] [Fintype ν] {l m k g : ℕ}

def outside (w : Vec (Sector ρ ν)) : ℝ := ∑ i : ν, ‖w (.inr i)‖^2

theorem split_norm (x : Vec (Sector ρ ν)) : ‖inside x‖^2 + outside x = ‖x‖^2 := by
  rw [inside_norm,outside,EuclideanSpace.norm_sq_eq,Fintype.sum_sum_type,Fintype.sum_prod_type]
  simp [EuclideanSpace.norm_sq_eq]

namespace Model

variable (M : Model (Sector ρ ν) l m) {b : ℝ} {v : Vec (Sector ρ ν)}
  {T : Finset (Label l)}

theorem block_identical (hp : Protected M b) (i : Fin m) {A : Op (Sector ρ ν)}
    (ha : A ∈ Submodule.span ℂ (M.frame.W '' M.block i)) : identical A := by
  induction ha using Submodule.span_induction with
  | mem A h =>
    obtain ⟨p,hp',rfl⟩ := h
    exact hp.2 i p hp'
  | zero => intro a c x y; simp
  | add A D _ _ hA hD =>
    intro a c x y
    rw [LinearMap.add_apply,inner_add_right,LinearMap.add_apply,inner_add_right,
      hA a c,hD a c]
    by_cases h : a = c <;> simp [h]
  | smul z A _ hA =>
    intro a c x y
    rw [LinearMap.smul_apply,inner_smul_right,LinearMap.smul_apply,inner_smul_right,hA a c]
    by_cases h : a = c <;> simp [h]

end Model

end TruthMines.Results.StabilizerBarrier
