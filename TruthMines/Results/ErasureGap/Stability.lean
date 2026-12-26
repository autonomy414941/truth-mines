module

public import TruthMines.Results.ErasureGap.Concentration

/-!
# A linear bound for the probability of exceptions in terms of entropy loss
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.ErasureGap

open Finset Function Real
open scoped Classical

open ErasureMAC

variable {C : Type} [Fintype C] {a b : C → ℝ}

def agreement (a b : C → ℝ) :=
  negMulLog (1-∑ i, a i * b i) + ∑ i, negMulLog (a i*b i)

/-- The two marginals can be restricted to a common pair of letters
with total exception probability at most 31.25 times the entropy deficit. -/
theorem entropy_stability [Nontrivial C] (ha : IsLaw a) (hb : IsLaw b) :
    ∃ i j, i ≠ j ∧ 2 - (a i + b i) - (a j + b j) ≤ 31.25 * (ceiling - agreement a b) := by
  let g (i) := √(a i*b i)
  have hg (i) : 0 ≤ g i := sqrt_nonneg _
  have he (i) : g i ^ 2 = a i * b i := sq_sqrt (mul_nonneg (ha.1 i) (hb.1 i))
  have hl (i) : g i ≤ (a i+b i)/2 :=
    le_of_sq_le_sq (by nlinarith [he i,sq_nonneg (a i-b i)]) (by linarith [ha.1 i,hb.1 i])
  have hs : ∑ i, g i ≤ 1 := by
    refine (sum_le_sum (fun i _ ↦ hl i)).trans_eq ?_
    rw [← sum_div,sum_add_distrib,ha.2,hb.2]
    norm_num
  have hh : agreement a b = score 2 univ g := by simp only [agreement,score,he]
  obtain ⟨i,j,hij,ht⟩ := largest_two hg hs
  refine ⟨i,j,hij,?_⟩
  rw [hh]
  linarith [score_loss hg hs,hl i,hl j]

end TruthMines.Results.ErasureGap
