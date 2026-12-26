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
  {T : Finset (Label l)}

theorem block_identical (hp : Protected M b) (i : Fin m) {A : Op (Sector ρ ν)}
    (ha : A ∈ M.frame.algebra (M.block i)) : identical A := by
  unfold Frame.algebra at ha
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

theorem grouped (hp : Protected M b) (hv : M.Outcome T v) :
    ∃ (C : Fin m → Finset (Label l)) (P : Fin m → Op (Sector ρ ν)),
      M.frame.Cover v T C P ∧ identical (Frame.Cover.penalty P) := by
  let C := fun i => T.filter fun a => a ∈ M.block i
  have hs (i : Fin m) : C i ⊆ T := filter_subset _ _
  have hc (i : Fin m) : M.frame.Compatible (C i) :=
    fun a ha p hp' => hv.selected.compatible a (hs i ha) p (hs i hp')
  choose P L h using fun i => M.frame.first_failure v (C i) (hc i)
  refine ⟨C,P,⟨hs,?_,fun i => ⟨L i,h i⟩⟩,?_⟩
  · intro a ha
    obtain ⟨i,hi⟩ := (M.mem_words _).mp (hv.selected.sub ha)
    exact ⟨i,mem_filter.mpr ⟨ha,hi⟩⟩
  · have he (i : Fin m) : identical (1 - P i) :=
      M.block_identical hp i ((M.frame.algebra (M.block i)).sub_mem (M.frame.algebra_one _)
        ((h i).member _ fun a ha => (mem_filter.mp ha).2))
    intro a c x y
    rw [Frame.Cover.penalty,LinearMap.sum_apply,LinearMap.sum_apply,inner_sum,inner_sum]
    by_cases hh : a = c
    · rw [ite_eq_left hh]
      exact sum_congr rfl fun i _ => (he i a c x y).trans (ite_eq_left hh)
    · rw [ite_eq_right hh]
      exact sum_eq_zero fun i _ => (he i a c x y).trans (ite_eq_right hh)

theorem cut_strict {C : Fin m → Finset (Label l)} {P : Fin m → Op (Sector ρ ν)}
    (hc : M.frame.Cover v T C P) {x : Vec (Sector ρ ν)} (hn : x ≠ 0)
    (hx : x ∈ M.frame.fixed v T) {η : ℝ} (hη : (1 + 2 * (m : ℝ)) * η < 1)
    (ho : outside x ≤ η * ‖x‖^2) :
    energy (Frame.Cover.penalty P) (inside x) < 1/2 * ‖inside x‖^2 := by
  have he := hc.penalty_small hx (inside x)
  rw [exterior_norm] at he
  have h₁ := mul_le_mul_of_nonneg_left ho (by positivity : 0 ≤ 1 + 2 * (m : ℝ))
  have h₂ := mul_lt_mul_of_pos_right hη (pow_pos (norm_pos_iff.mpr hn) 2)
  linarith only [he,h₁,h₂,split_norm x]

end Model

end TruthMines.Results.StabilizerBarrier
