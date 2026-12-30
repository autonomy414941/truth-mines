module
public import TruthMines.Results.DistributedReadoutBarrier.ClockMass
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

import Mathlib.Tactic.FieldSimp
/-! Averaging the gradients and the input penalty gives the sum of the physical tests. -/

open scoped Matrix
open Finset
open TruthMines.Core.OperatorTheory.ManyBody.Kitaev

namespace TruthMines.Results.DistributedReadoutBarrier
noncomputable section


namespace Clock

variable {α : Type} [Fintype α] {d t : ℕ} {z : ℝ} {s : ℕ → ℝ}

private theorem edge_average (hw : profile d z s) (x : Subsets d → α → ℂ) (ht : t < d) :
    average (fun σ : Orders d =>
      vectorNormSq (along x σ (t+1) - along x σ t) / resistance d (levelMass d s) t) =
      (∑ S ∈ layer d t, ∑ i ∈ Sᶜ, test (s t) (s (t+1)) (state s x S)
        (state s x (insert i S))) / d := by
  rw [avg_div]
  unfold along
  rw [by_edge ht (fun S T => vectorNormSq (x T - x S)),conductance ht hw,mul_sum]
  congr 1
  apply sum_congr rfl
  intro S hS
  have hs := (mem_powersetCard.mp hS).2
  rw [mul_sum]
  refine sum_congr rfl fun i hi => ?_
  rw [state,state,card_insert_of_notMem (mem_compl.mp hi),hs,scaled_test]

public theorem walk_average (hw : profile d z s) (x : Subsets d → α → ℂ) :
    average (fun σ => walk d (levelMass d s) (along x σ)) = lattice d s (state s x) := by
  simp only [walk,lattice]
  rw [avg_sum,Finset.sum_div]
  exact sum_congr rfl fun t ht => edge_average hw x (mem_range.mp ht)

public theorem cost_average (hw : profile d z s) (B : Op α) (x : Subsets d → α → ℂ) :
    average (fun σ => cost d (levelMass d s) B (along x σ)) = folded d s B (state s x) := by
  have h0 (σ : Orders d) : along x σ 0 = x ∅ := by rw [along,front_zero]
  simp only [cost,h0]
  rw [avg_div,avg_const_add,walk_average hw,folded,state,card_empty,
    Matrix.mulVec_smul,scaled_norm,levelMass]
  simp

public theorem end_condition (hw : profile d z s) (J : Op α) (x : Subsets d → α → ℂ)
    (he : state s x univ = J *ᵥ state s x ∅) (σ : Orders d) :
    along x σ d = J *ᵥ along x σ 0 := by
  have hp : (s 0:ℂ) ≠ 0 := by exact_mod_cast (hw.1 0 (Nat.zero_le d)).ne'
  rw [state,state,card_fin,hw.2.1,card_empty,Matrix.mulVec_smul] at he
  rw [along,along,front_zero,front_end]
  exact (smul_right_injective _ hp) he

end Clock

end
end TruthMines.Results.DistributedReadoutBarrier
