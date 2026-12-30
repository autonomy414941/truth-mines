module
public import TruthMines.Results.DistributedReadoutBarrier.Statement.Readout
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases

/-! Marginal mass of a zero record and the support of noiseless amplitudes. -/

open scoped Matrix
open Finset
open TruthMines.Core.OperatorTheory.ManyBody.Kitaev

namespace TruthMines.Results.DistributedReadoutBarrier
noncomputable section

variable {n b d c q : ℕ}

variable {W : Network n b d c q} {A : Instance n}

public theorem deterministic_read (hz : W.noise = 0) (x : Input n) (y : Data c)
    (hy : W.readAmp A x y ≠ 0) : y = fun i => W.sent A x i := by
  funext i
  by_contra hi
  apply hy
  apply prod_eq_zero (mem_univ i)
  simp [hi, hz]

private def oneFactor (W : Network n b d c q) (A : Instance n)
    (x : Input n) (S : Finset (Fin c)) (i : Fin c) (j : Fin 2) : ℝ :=
  if i ∈ S ∧ j ≠ 0 then 0 else if j = W.sent A x i then 1-W.noise else W.noise

private theorem read_product (hW : W.realizes A) (x : Input n) (S : Finset (Fin c)) (y : Data c) :
    (∏ i, oneFactor W A x S i (y i)) =
      if ∀ i ∈ S, y i = 0 then ‖W.readAmp A x y‖^2 else 0 := by
  split
  · next h =>
      rw [Network.readAmp, norm_prod, ← prod_pow]
      apply prod_congr rfl
      intro i _
      have hn : ¬ (i ∈ S ∧ y i ≠ 0) := fun hi => hi.2 (h i hi.1)
      rw [oneFactor, ite_eq_right hn, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt]
      split
      · exact sub_nonneg.mpr hW.2.1.le
      · exact hW.1
  · next h =>
      push Not at h
      obtain ⟨i,hi,hy⟩ := h
      exact prod_eq_zero (mem_univ i) (ite_eq_left ⟨hi,hy⟩)

public theorem zero_record_mass (hW : W.realizes A) (x : Input n) (S : Finset (Fin c))
    (hx : ∀ i ∈ S, W.sent A x i = 0) :
    (∑ y : Data c, if ∀ i ∈ S, y i = 0 then ‖W.readAmp A x y‖^2 else 0) =
      (1 - W.noise)^S.card := by
  have hf (i : Fin c) : (∑ j, oneFactor W A x S i j) =
      if i ∈ S then 1-W.noise else 1 := by
    rw [Fin.sum_univ_two]
    by_cases hi : i ∈ S
    · simp [oneFactor, hi, hx i hi]
    · unfold oneFactor
      generalize W.sent A x i = v
      fin_cases v <;> simp [hi]
  simp_rw [← read_product hW]
  rw [← Fintype.prod_sum (κ := fun _ : Fin c => Fin 2) (oneFactor W A x S)]
  simp_rw [hf]
  rw [prod_ite_mem, univ_inter, prod_const]

end
end TruthMines.Results.DistributedReadoutBarrier
