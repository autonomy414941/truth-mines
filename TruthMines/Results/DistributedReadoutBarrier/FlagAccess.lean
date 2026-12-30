module
public import TruthMines.Results.DistributedReadoutBarrier.FlagUnitary
public import TruthMines.Results.DistributedReadoutBarrier.FlagSpaces
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

import Mathlib.Tactic.FieldSimp
/-! The phase for an omitted port commutes exactly with the corresponding tests. -/

open scoped Matrix
open Finset
open TruthMines.Core.OperatorTheory.ManyBody.Kitaev

namespace TruthMines.Results.DistributedReadoutBarrier
noncomputable section

namespace Interlace

variable {β : Type} [Fintype β] [DecidableEq β]


variable {C : Hidden β} {F : Finset (Fin C.ports)} {n : ℕ} {a : ℕ → ℂ}

public theorem permitted (h : C.valid) (hn' : F.card + n ≤ C.q + 1)
    (ha : a 0 = -1) (he : a n = 1) (hu : ∀ i, ‖a i‖ = 1) :
    C.solution F (phaseFlag (level C F) n a) := by
  obtain ⟨h1,h2⟩ := flag_unitary (grows C F) he hu
  refine ⟨h1,h2,?_,?_,?_⟩
  · intro x hx
    rw [phaseFlag,Matrix.add_mulVec,Matrix.one_mulVec,Matrix.sum_mulVec]
    have hz : (∑ i ∈ range n,
        ((a i - a (i+1)) • proj (level C F i)) *ᵥ x) = 0 := by
      apply sum_eq_zero
      intro i hi
      have := mem_range.mp hi
      rw [Matrix.smul_mulVec,orthogonal h (by omega) hx,smul_zero]
    rw [hz,add_zero]
  · intro x hx
    have h0 := (evaluate (on_first (grows C F)) he).1
    rw [ha] at h0
    have hz := congrArg (fun A : Op β => A *ᵥ x) h0
    simp only [← Matrix.mulVec_mulVec, fixes (start h F hx), Matrix.neg_mulVec,neg_one_smul] at hz
    exact hz
  · intro A hA
    rw [phaseFlag,Matrix.mul_add,Matrix.add_mul,Matrix.one_mul,Matrix.mul_one,Matrix.mul_sum,
        Matrix.sum_mul]
    congr 1
    apply sum_congr rfl
    intro i hi
    have := mem_range.mp hi
    rw [Matrix.mul_smul, Matrix.smul_mul, stable (by omega) hA]

end Interlace

end
end TruthMines.Results.DistributedReadoutBarrier
