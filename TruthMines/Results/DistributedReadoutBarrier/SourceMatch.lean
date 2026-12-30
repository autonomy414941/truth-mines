module
public import TruthMines.Results.DistributedReadoutBarrier.SourceSpace
public import TruthMines.Results.DistributedReadoutBarrier.MeterProof
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
/-! A sign extension matches every clean report and commutes with the accessible tests. -/

open scoped Matrix
open Finset
open TruthMines.Core.OperatorTheory.ManyBody.Kitaev

namespace TruthMines.Results.DistributedReadoutBarrier
noncomputable section

namespace Frame

variable {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
  {M : Frame α β} {E : PortTests β} {q : ℕ}


variable {F : Finset (Fin E.n)} {U : Op β}

omit [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β] in
private theorem solve_two (x y z w : Matrix β α ℂ)
    (h : x+y = z+w) (h' : x-y = -(z-w)) : x = w := by
  ext i j
  have ha := congrArg (fun M : Matrix β α ℂ => M i j) h
  have hb := congrArg (fun M : Matrix β α ℂ => M i j) h'
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply] at ha hb
  linear_combination (ha + hb) / 2

public theorem paired (hu : (M.hidden E q).solution F U) : M.align U := by
  refine ⟨hu.1,?_⟩
  intro y
  have hp : U * (M.plus y)ᴴ = (M.plus y)ᴴ := by
    apply Matrix.ext_of_mulVec_single
    intro i
    rw [← Matrix.mulVec_mulVec, hu.2.2.1 _ (M.plus_mem E q _ _)]
  have hm : U * (M.minus y)ᴴ = -(M.minus y)ᴴ := by
    apply Matrix.ext_of_mulVec_single
    intro i
    rw [← Matrix.mulVec_mulVec,hu.2.2.2.1 _ (M.minus_mem E q _ _),Matrix.neg_mulVec]
  rw [plus,Matrix.conjTranspose_add, Matrix.mul_add] at hp
  rw [minus,Matrix.conjTranspose_sub,Matrix.mul_sub] at hm
  have he := congrArg Matrix.conjTranspose (solve_two _ _ _ _ hp hm)
  rw [Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,Matrix.conjTranspose_conjTranspose] at he
  rw [← Matrix.mul_assoc,← he, Matrix.mul_assoc,hu.1,Matrix.mul_one]

public theorem preserves_passive (hu : (M.hidden E q).solution ∅ U)
    {G : Op α} (hg : M.passive E G) : G * M.reflection U = M.reflection U * G := by
  apply passive_commute hg.1
  intro y
  obtain ⟨A,ha,hA,he⟩ := hg.2 y
  exact ⟨A,ha,hu.2.2.2.2 A (viewed ha hA),he⟩

omit [DecidableEq α] in
public theorem preserves_parent {V A : Op β} (hv : (M.hidden E q).solution F V)
    (ha : A.IsHermitian) (hA : A ∈ E.seen F) :
    (∀ x, A *ᵥ x = 0 → A *ᵥ V *ᵥ x = 0) ∧
      (∀ x, A *ᵥ x = 0 → A *ᵥ Vᴴ *ᵥ x = 0) := by
  have he := hv.2.2.2.2 A (viewed ha hA)
  have he' := congrArg Matrix.conjTranspose he
  rw [Matrix.conjTranspose_mul,Matrix.conjTranspose_mul,ha.eq] at he'
  constructor
  · intro x hx
    rw [Matrix.mulVec_mulVec, he, ← Matrix.mulVec_mulVec, hx, Matrix.mulVec_zero]
  · intro x hx
    rw [Matrix.mulVec_mulVec, ← he', ← Matrix.mulVec_mulVec, hx, Matrix.mulVec_zero]

end Frame

end
end TruthMines.Results.DistributedReadoutBarrier
