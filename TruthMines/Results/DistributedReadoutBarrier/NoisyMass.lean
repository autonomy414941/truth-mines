module
public import TruthMines.Results.DistributedReadoutBarrier.Statement.Noisy
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases

/-! A visible zero pattern has positive mass uniformly in the true trajectory. -/

open scoped Matrix
open Finset
open TruthMines.Core.OperatorTheory.ManyBody.Kitaev

namespace TruthMines.Results.DistributedReadoutBarrier
noncomputable section

variable {ι : Type} [Fintype ι] {b d c q : ℕ} {R : Run ι b d c q}
  {V : View b c q} {H : Op (Space b d c q)}


private def coin (R : Run ι b d c q) (i : ι) (S : Finset (Fin c)) (j : Fin c) (a : Fin 2) : ℝ :=
  if j ∈ S ∧ a ≠ 0 then 0 else if a = R.word i j then 1-R.noise else R.noise

private theorem coin_product (hR : R.valid) (i : ι) (S : Finset (Fin c)) (y : Data c) :
    (∏ j, coin R i S j (y j)) =
      if ∀ j ∈ S, y j = 0 then ‖R.read i y‖^2 else 0 := by
  split
  · next h =>
      rw [Run.read, norm_prod, ← prod_pow]
      apply prod_congr rfl
      intro j hj
      have hn : ¬ (j ∈ S ∧ y j ≠ 0) := fun hi => hi.2 (h j hi.1)
      rw [coin, ite_eq_right hn, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt]
      split
      · exact sub_nonneg.mpr hR.2.1.le
      · exact hR.1.le
  · next h =>
      push Not at h
      obtain ⟨j,hj,hy⟩ := h
      exact prod_eq_zero (mem_univ j) (ite_eq_left ⟨hj,hy⟩)

public theorem noisy_mass (hR : R.valid) (i : ι) (S : Finset (Fin c)) :
    (min R.noise (1-R.noise))^S.card ≤
      ∑ y : Data c, if ∀ j ∈ S, y j = 0 then ‖R.read i y‖^2 else 0 := by
  have hf (j : Fin c) : (∑ a, coin R i S j a) =
      if j ∈ S then (if R.word i j = 0 then 1-R.noise else R.noise) else 1 := by
    rw [Fin.sum_univ_two]
    unfold coin
    generalize R.word i j = v
    by_cases hj : j ∈ S <;> fin_cases v <;> simp [hj]
  simp_rw [← coin_product hR]
  rw [← Fintype.prod_sum (κ := fun _ : Fin c => Fin 2) (coin R i S)]
  simp_rw [hf]
  rw [prod_ite_mem, univ_inter, ← prod_const]
  apply prod_le_prod₀ (fun _ _ => le_min hR.1.le (sub_nonneg.mpr hR.2.1.le))
  intro j _
  split
  · exact min_le_right _ _
  · exact min_le_left _ _

end
end TruthMines.Results.DistributedReadoutBarrier
