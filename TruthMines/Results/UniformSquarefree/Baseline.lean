module

public import TruthMines.Results.UniformSquarefree.Distribution

/-! # A positive comparison product depending only on the degree bound -/

@[expose] public section

open Real Finset SquarefreeBoxes Polynomial TruthMines.Core.NumberTheory.PowerFree
open scoped Classical
noncomputable section
namespace UniformSquarefree

def loss (d : ℕ) (p : Nat.Primes) : ℝ :=
  min (1/2) ((d + 1 : ℝ) / (p.val : ℝ)^2)

lemma loss_nonneg (d : ℕ) (p : Nat.Primes) : 0 ≤ loss d p :=
  le_min (by norm_num) (by positivity)

lemma loss_lt (d : ℕ) (p : Nat.Primes) : loss d p < 1 :=
  (min_le_left ..).trans_lt (by norm_num)

lemma baseline (d : ℕ) :
    ∃ c : ℝ, 0 < c ∧ HasProd (fun p : Nat.Primes => 1 - loss d p) c := by
  have ht := (Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2)).comp_injective
    (show Function.Injective (fun p : Nat.Primes => p.val) from fun _ _ he => Subtype.ext he)
  have hs : Summable (loss d) := by
    refine Summable.of_nonneg_of_le (loss_nonneg d) ?_ (ht.mul_left ((d : ℝ)+1))
    intro p
    simpa only [Function.comp_apply,← mul_div_assoc,mul_one] using
      (show loss d p ≤ (d + 1 : ℝ) / (p.val : ℝ)^2 from min_le_right ..)
  have hm : Multipliable (fun p => 1 - loss d p) := by
    simpa only [sub_eq_add_neg] using Real.multipliable_one_add_of_summable hs.neg
  have hl : Summable fun p => log (1 - loss d p) := by
    simpa only [sub_eq_add_neg] using Real.summable_log_one_add_of_summable hs.neg
  refine ⟨_,?_,hm.hasProd⟩
  rw [← Real.rexp_tsum_eq_tprod (fun p => sub_pos.mpr (loss_lt d p)) hl]
  exact exp_pos _

end UniformSquarefree
