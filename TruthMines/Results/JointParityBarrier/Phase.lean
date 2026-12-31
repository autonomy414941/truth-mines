module
public import TruthMines.Results.JointParityBarrier.Statement.Plan
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! A three-coordinate factorization of each binary sign. Only positions in the support contribute to its squared norm. -/

open scoped Matrix InnerProductSpace
open Finset

namespace TruthMines.Results.JointParityBarrier
noncomputable section

variable {σ : Type} [Fintype σ] [DecidableEq σ]

public theorem phase_comm (S T : Finset σ) : phase S T = phase T S := by
  simp only [phase, and_comm]

public theorem phase_join (S U T : Finset σ) :
    phase (symmDiff S U) T = phase S T * phase U T := by
  unfold phase
  rw [← prod_mul_distrib]
  apply prod_congr rfl
  intro i _
  by_cases hx : i ∈ S <;> by_cases hy : i ∈ U <;> by_cases ht : i ∈ T <;>
    norm_num [Finset.mem_symmDiff, hx, hy, ht]

public theorem phase_merge (S T V : Finset σ) :
    phase S (symmDiff T V) = phase S T * phase S V := by
  rw [phase_comm, phase_join, phase_comm T, phase_comm V]

public theorem phase_empty (S : Finset σ) : phase ∅ S = 1 := by simp [phase]

omit [Fintype σ] in
public theorem mark_size {k : ℕ} {S T : Finset σ} (hs : S.card ≤ k) (ht : T.card ≤ k) :
    (symmDiff S T).card ≤ 2*k := by
  exact (card_le_card symmDiff_subset_union).trans
    ((card_union_le S T).trans (by omega))

@[expose] public def signAt (b : Bool) (S : Finset σ) (i : σ) (a : Fin 3) : ℝ :=
  if a = 0 then 1 else if i ∈ S then (if b then -1 else 1) else 0

@[expose] public def feature (b : Bool) (S : Finset σ) (q : σ → Fin 3) : ℝ :=
  ∏ i, signAt b S i (q i)

private theorem pair (b c : Bool) (S T : Finset σ) :
    ∑ q, feature b S q * feature c T q =
      ∏ i, ∑ a, signAt b S i a * signAt c T i a := by
  simp only [feature, ← prod_mul_distrib]
  have hp := prod_univ_sum (fun _ : σ => (univ : Finset (Fin 3)))
    (fun i a => signAt b S i a * signAt c T i a)
  rw [Fintype.piFinset_univ] at hp
  exact hp.symm

public theorem feature_pair (S T : Finset σ) :
    ∑ q, feature false S q * feature true T q = phase S T := by
  rw [pair]
  refine prod_congr rfl fun i _ => ?_
  by_cases hs : i ∈ S <;> by_cases ht : i ∈ T <;>
    norm_num [Fin.sum_univ_three, signAt, hs, ht]

public theorem feature_sq (b : Bool) (S : Finset σ) :
    ∑ q, (feature b S q)^2 = 3^S.card := by
  simp only [sq]
  rw [pair]
  have he (i : σ) : ∑ a, signAt b S i a * signAt b S i a = if i ∈ S then 3 else 1 := by
    cases b <;> by_cases h : i ∈ S <;> norm_num [Fin.sum_univ_three, signAt, h]
  simp only [he, ← prod_filter, filter_mem_eq_inter, univ_inter, prod_const]

end
end TruthMines.Results.JointParityBarrier
