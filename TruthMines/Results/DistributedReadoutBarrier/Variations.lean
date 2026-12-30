module
public import TruthMines.Results.DistributedReadoutBarrier.Trajectory
public import TruthMines.Results.DistributedReadoutBarrier.Odds
import Mathlib.Tactic.Ring

/-! Scale each clean component independently. Its norm and energy are both
diagonal, even when the local term reads coherent private and public data. -/

open scoped Matrix
open Finset
open TruthMines.Core.OperatorTheory.ManyBody.Kitaev

namespace TruthMines.Results.DistributedReadoutBarrier
noncomputable section

variable {ι : Type} [Fintype ι] {b d c q : ℕ} {R : Run ι b d c q}
  {V : View b c q} {H : Op (Space b d c q)}


@[expose] public def trial (R : Run ι b d c q) (V : View b c q) (a : Bias c)
    (g : ι × Data c → ℝ) : Space b d c q → ℂ :=
  ∑ i, ((g i : ℂ) * factor R V a i) • pin b d i.2 (R.code i)

variable {a : Bias c} {g : ι × Data c → ℝ}

public theorem trial_energy (hs : V.supports H) (hc : R.corrects V.qubits)
    (a : Bias c) (g : ι × Data c → ℝ) :
    energy H (trial R V a g) = ∑ i, R.mass V a i * (g i ^ 2 * R.charge H i) := by
  rw [trial, diagonal_sum _ _ _ (fun i j h _ _ => private_cross hs hc h i.2 j.2)]
  apply sum_congr rfl
  intro i _
  rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  change _ = ‖factor R V a i‖^2 * (g i ^ 2 * energy H (pin b d i.2 (R.code i)))
  ring

private theorem pin_disjoint (hR : R.valid) {i j : ι × Data c} (hij : i ≠ j) :
    overlap (pin b d i.2 (R.code i)) (1 *ᵥ pin b d j.2 (R.code j)) = 0 := by
  rw [Matrix.one_mulVec]
  have he := hR.2.2.2.2.2.2.1 i j hij
  by_cases h : i.2 = j.2
  · rw [h]
    simp [pin, overlap, dotProduct, Fintype.sum_prod_type, ite_and, apply_ite,
      ite_mul, sum_ite_irrel] at he ⊢
    exact he
  · simp [pin, overlap, dotProduct, Fintype.sum_prod_type, ite_and, apply_ite,
      ite_mul, sum_ite_irrel, Ne.symm h]

public theorem trial_norm (hR : R.valid) (V : View b c q) (a : Bias c)
    (g : ι × Data c → ℝ) :
    vectorNormSq (trial R V a g) = ∑ i, R.mass V a i * g i ^ 2 := by
  rw [← id_norm, trial, diagonal_sum _ _ _ (fun _ _ h _ _ => pin_disjoint hR h)]
  apply sum_congr rfl
  intro i _
  rw [id_norm, pin_norm, hR.2.2.2.2.2.1, norm_mul, mul_pow, Complex.norm_real,
    Real.norm_eq_abs, sq_abs, mul_one, mul_comm]
  rfl

public theorem trial_clean (hR : R.valid) (V : View b c q) (a : Bias c)
    (g : ι × Data c → ℝ) :
    trial R V a g + trial R V a (1-g) = R.clean V a := by
  rw [clean_sum hR, trial, trial, ← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  rw [← add_smul, ← add_mul, Pi.sub_apply, Pi.one_apply, Complex.ofReal_sub,
    Complex.ofReal_one, add_sub_cancel, one_mul]

public theorem trial_split (R : Run ι b d c q) (V : View b c q) (a : Bias c)
    (g : ι × Data c → ℝ) {w : Space b d c q → ℂ} (hz : ∀ z, w (0,z) = 0) :
    vectorNormSq (trial R V a g + w) =
      vectorNormSq (trial R V a g) + vectorNormSq w := by
  unfold vectorNormSq
  rw [← sum_add_distrib]
  apply sum_congr rfl
  rintro ⟨f,z⟩ _
  by_cases h : f = 0
  · subst f
    simp [hz]
  · simp [trial, Finset.sum_apply, pin, h]

end
end TruthMines.Results.DistributedReadoutBarrier
