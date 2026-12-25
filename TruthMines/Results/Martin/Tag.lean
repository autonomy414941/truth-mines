module

public import TruthMines.Results.Martin.Machines
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
/-! # Finite tags preserving the output degree -/

@[expose] public noncomputable section

open scoped Classical ENNReal NNReal
open Set Filter Topology MeasureTheory ProbabilityTheory
namespace TruthMines.Results.Martin

def tag (n : ℕ) (x y : X) : X := fun r i => if i < n then x r i else y r (i-n)

theorem measurable_tag (n : ℕ) {F : X → X} (hF : Measurable F) :
    Measurable (fun x => tag n x (F x)) := by
  apply Measurable.of_eval
  intro r
  apply Measurable.of_eval
  intro i
  by_cases h : i < n
  · simp only [tag,h,ite_true]
    exact (measurable_pi_apply i).comp (measurable_pi_apply r)
  · simp only [tag,h,ite_false]
    exact (measurable_pi_apply (i-n)).comp ((measurable_pi_apply r).comp hF)

theorem tag_degree (n : ℕ) (x y : X) : SameDegree (tag n x y) y := by
  induction n generalizing x with
  | zero => rw [show tag 0 x y = y by ext; simp [tag]]; exact same_equivalence.refl y
  | succ n ih =>
    have he : dropCol (tag (n+1) x y) = tag n (dropCol x) y := by
      ext r i
      simp [dropCol,dropBit,tag]
    have h := drop_degree (tag (n+1) x y)
    rw [he] at h
    exact h.symm.trans (ih _)


end TruthMines.Results.Martin
