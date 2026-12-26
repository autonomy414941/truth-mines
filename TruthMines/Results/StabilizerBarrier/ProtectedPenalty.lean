module

public import TruthMines.Results.StabilizerBarrier.Copies
public import TruthMines.Results.StabilizerBarrier.Penalty
public import TruthMines.Results.StabilizerBarrier.Leakage
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-!
# Failure tests under the protected compression
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace TruthMines.Results.StabilizerBarrier

open Finset
open scoped InnerProductSpace Classical ComplexConjugate

variable {ρ ν : Type} [Fintype ρ] [Fintype ν] {l m k g : ℕ}

theorem exterior_norm (x : Vec (Sector ρ ν)) : ‖x - inside x‖^2 = outside x := by
  rw [EuclideanSpace.norm_sq_eq,Fintype.sum_sum_type]
  simp [outside]

theorem split_norm (x : Vec (Sector ρ ν)) : ‖inside x‖^2 + outside x = ‖x‖^2 := by
  rw [inside_norm,outside,EuclideanSpace.norm_sq_eq,Fintype.sum_sum_type,Fintype.sum_prod_type]
  simp [EuclideanSpace.norm_sq_eq]

namespace Model

variable (M : Model (Sector ρ ν) l m) {b : ℝ} {v : Vec (Sector ρ ν)}
  {C : Finset (Label l)}

theorem failure_identical (hp : Protected M b) (v : Vec (Sector ρ ν)) (p : Label l)
    (h : p ∈ M.words) : identical (M.frame.failTest v p) := by
  obtain ⟨i,hi⟩ := (M.mem_words _).mp h
  intro a c x y
  rw [M.frame.fail_apply,M.frame.fail_apply,inner_smul_right,inner_smul_right,
    inner_sub_right, inner_sub_right,inner_copy a c]
  rcases M.frame.signed_cases v p with e|e
  · rw [e,hp.2 i p hi a c]
    by_cases h : a = c <;> simp [h]
  · rw [e,LinearMap.neg_apply,LinearMap.neg_apply,inner_neg_right,inner_neg_right,
      hp.2 i p hi a c]
    by_cases h : a = c <;> simp [h]

theorem penalty_identical (hp : Protected M b) (v : Vec (Sector ρ ν))
    (hc : C ⊆ M.words) : identical (M.frame.penalty v C) := by
  intro a c x y
  rw [Frame.penalty,LinearMap.sum_apply,LinearMap.sum_apply,inner_sum,inner_sum]
  by_cases h : a = c
  · rw [ite_eq_left h]
    exact sum_congr rfl fun p h' => (M.failure_identical hp v p (hc h') a c x y).trans (ite_eq_left h)
  · rw [ite_eq_right h]
    exact sum_eq_zero fun p h' => (M.failure_identical hp v p (hc h') a c x y).trans (ite_eq_right h)

theorem cut_strict {x : Vec (Sector ρ ν)} (hn : x ≠ 0) (hx : x ∈ M.frame.fixed v C)
    (hc : C.card ≤ k*m) {η : ℝ} (hη : (1 + 2 * (k : ℝ) * m) * η < 1)
    (ho : outside x ≤ η * ‖x‖^2) :
    energy (M.frame.penalty v C) (inside x) < 1/2 * ‖inside x‖^2 := by
  have he := M.frame.penalty_small hx (inside x)
  rw [exterior_norm] at he
  have hc' : (C.card : ℝ) ≤ k * (m : ℝ) := by exact_mod_cast hc
  have he' := he.trans (mul_le_mul_of_nonneg_right hc' (outside_nonneg x))
  have h₁ := mul_le_mul_of_nonneg_left ho (by positivity : 0 ≤ 1 + 2 * (k : ℝ) * m)
  have h₂ := mul_lt_mul_of_pos_right hη (pow_pos (norm_pos_iff.mpr hn) 2)
  linarith only [he',h₁,h₂,split_norm x]

end Model

end TruthMines.Results.StabilizerBarrier
