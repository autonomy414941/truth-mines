module
public import TruthMines.Results.DistributedReadoutBarrier.ClockEdges
public import TruthMines.Results.DistributedReadoutBarrier.ClockScale
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

import Mathlib.Tactic.FieldSimp
/-! Averaging over the orders reproduces the norm of the full clock state. -/

open scoped Matrix
open Finset
open TruthMines.Core.OperatorTheory.ManyBody.Kitaev

namespace TruthMines.Results.DistributedReadoutBarrier
noncomputable section


namespace Clock

variable {α : Type} [Fintype α] {d t : ℕ} {z : ℝ} {s : ℕ → ℝ}

public theorem avg_sum {Ω : Type} [Fintype Ω] (d : ℕ) (f : Ω → ℕ → ℝ) :
    average (fun w => ∑ t ∈ range d, f w t) =
    ∑ t ∈ range d, average (fun w => f w t) := by
  simp only [average]
  rw [sum_comm,Finset.sum_div]

public theorem avg_mono {Ω : Type} [Fintype Ω] (f g : Ω → ℝ) (h : ∀ i, f i ≤ g i) :
    average f ≤ average g :=
  div_le_div_of_nonneg_right (sum_le_sum fun i _ => h i) (by positivity)

public theorem avg_mul {Ω : Type} [Fintype Ω] (f : Ω → ℝ) (c : ℝ) :
    average (fun w => c * f w) = c * average f := by
  rw [average,average,← mul_sum,mul_div_assoc]

public theorem avg_div {Ω : Type} [Fintype Ω] (f : Ω → ℝ) (c : ℝ) :
    average (fun w => f w / c) = average f / c := by
  rw [average,average,← Finset.sum_div,div_right_comm]

public theorem avg_const_add {Ω : Type} [Fintype Ω] [Nonempty Ω] (c : ℝ) (f : Ω → ℝ) :
    average (fun w => c + f w) = c + average f := by
  have h : (0:ℝ) < Fintype.card Ω := by exact_mod_cast Fintype.card_pos
  rw [average,average,sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,add_div,
    mul_div_cancel_left₀ _ h.ne']

@[expose] public def state (s : ℕ → ℝ) (x : Subsets d → α → ℂ) (S : Subsets d) :=
  (s S.card:ℂ) • x S

@[expose] public def along (x : Subsets d → α → ℂ) (σ : Orders d) (t : ℕ) := x (front σ t)

public theorem norm_layer (s : ℕ → ℝ) (x : Subsets d → α → ℂ) (ht : t < d) :
    average (fun σ : Orders d => levelMass d s t * vectorNormSq (along x σ t)) =
      ∑ S ∈ layer d t, vectorNormSq (state s x S) := by
  have h := Nat.choose_pos ht.le
  rw [avg_mul]
  unfold along
  rw [by_layer ht (fun S => vectorNormSq (x S)),levelMass,mul_comm (d.choose t:ℝ),mul_assoc,
    mul_div_cancel₀ _ (by positivity),mul_sum]
  refine sum_congr rfl fun S hS => ?_
  rw [state,(mem_powersetCard.mp hS).2,scaled_norm]

public theorem norm_average (s : ℕ → ℝ) (x : Subsets d → α → ℂ) :
    average (fun σ => mass d (levelMass d s) (along x σ)) = dataNorm d (state s x) := by
  simp only [mass,dataNorm]
  rw [avg_sum]
  exact sum_congr rfl fun _ h => norm_layer s x (mem_range.mp h)

omit [Fintype α] in
public theorem represent (hw : profile d z s) (v : Subsets d → α → ℂ) :
    ∃ x, v = state s x := by
  refine ⟨fun S => (s S.card:ℂ)⁻¹ • v S,?_⟩
  funext S
  have hs : S.card ≤ d := by simpa using card_le_univ S
  have ht : (s S.card:ℂ) ≠ 0 := by exact_mod_cast (hw.1 S.card hs).ne'
  rw [state,smul_inv_smul₀ ht]

end Clock

end
end TruthMines.Results.DistributedReadoutBarrier
