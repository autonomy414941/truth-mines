module

public import TruthMines.StrongCancellation.Threshold
public import TruthMines.StrongCancellation.Distinct

/-!
# Average over the known member

Draw the threshold and the projected word independently and
uniformly from C. The distribution of a threshold letter is
therefore exactly the marginal distribution of the projected
letter before taking the maximum or minimum.
-/

@[expose] public section

noncomputable section

namespace TruthMines.StrongCancellation

open Finset Real
open scoped Classical
open TruthMines.Core.InformationTheory

variable {I : Type} [Fintype I] {m : I → ℕ} {C : Finset (∀ i, Fin (m i))}

theorem averaged (hm : ∀ i, 2 ≤ m i) (h : Strong C) (hc : C.Nonempty) :
    2*log C.card - 2*log 2/C.card ≤ ∑ i, cost (m i) := by
  let : Nonempty ↥C := hc.to_subtype
  let P := Law.uniform ↥C
  let g (x : ↥C) (i : I) := P.info (fun y ↦ x.val i ⊔ y.val i) +
    P.info (fun y ↦ x.val i ⊓ y.val i)
  have he (x : ↥C) : 2*log C.card - 2*log 2/C.card ≤ ∑ i, g x i := by
    refine (h.info x).trans ?_
    unfold g
    rw [sum_add_distrib]
    exact add_le_add (letters P (up x)) (letters P (down x))
  have hh := P.le_mean (f := fun x ↦ ∑ i, g x i) (fun x _ ↦ he x)
  rw [P.sum_mean] at hh
  exact hh.trans (sum_le_sum fun i _ ↦ for_symbol P (fun x ↦ x.val i) (hm i))

private theorem loss (n : ℕ) (hn : 2 ≤ n) :
    2*log ((n:ℝ)-1) ≤ 2*log n - 2*log 2/n := by
  have hp : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hn' : 0 < (n:ℝ) := by linarith
  have hl := log_le_sub_one_of_pos (show 0 < ((n:ℝ)-1)/n from
    div_pos (by linarith) hn')
  rw [log_div (by linarith) hn'.ne',sub_div,div_self hn'.ne'] at hl
  have ht := div_le_div_of_nonneg_right
    (show log 2 ≤ 1 by linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]) hn'.le
  rw [mul_div_assoc]
  linarith only [hl,ht]

/-- The alphabet-dependent bound and its comparison with the
universal estimate for possibly unequal chain sizes. -/
theorem bound (hm : ∀ i, 2 ≤ m i) (h : Strong C) (hc : 2 ≤ C.card) :
    2*log ((C.card:ℝ)-1) ≤ ∑ i, cost (m i) ∧
    ∑ i, cost (m i) ≤ ∑ i, (log (m i) + 1/2) :=
  ⟨(loss _ hc).trans (averaged hm h (card_pos.mp (by omega))),
    sum_le_sum fun i _ ↦ cost_upper (hm i)⟩


end TruthMines.StrongCancellation
