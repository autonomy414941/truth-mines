module
public import TruthMines.Results.DistributedReadoutBarrier.PrivateSpace
public import TruthMines.Results.DistributedReadoutBarrier.NoisyMass

/-! Condition one honest history and expand its clean part into true and public words. -/

open scoped Matrix
open Finset
open TruthMines.Core.OperatorTheory.ManyBody.Kitaev

namespace TruthMines.Results.DistributedReadoutBarrier
noncomputable section

variable {ι : Type} [Fintype ι] {b d c q : ℕ} {R : Run ι b d c q}
  {V : View b c q} {H : Op (Space b d c q)}


@[expose] public def Run.clean (R : Run ι b d c q) (V : View b c q) (a : Bias c) :
    Space b d c q → ℂ :=
  fun p => if p.1 = 0 then tilt a V.reads p.2.1 * R.branch 0 p.2 else 0

public theorem run_upper (hR : R.valid) (he : effect H) (hs : V.supports H)
    {a : Bias c} (ha : ∀ i, a i ≠ 0) (hk : H *ᵥ R.history a = 0) :
    energy H (R.clean V a) ≤ (∏ j ∈ V.reads, max 1 (‖a j‖^2)) * R.tail V.groups := by
  -- Apply the input-independent conditioning lemma to a constant branch table.
  let W : Network 1 b d c q := ⟨fun _ => 0, ∅, R.noise, R.coeff, fun _ => R.branch,
    fun _ _ => 0⟩
  have hf : W.faultMass V.groups 0 = R.tail V.groups := by
    simp only [W, Network.faultMass, Run.tail, hR.2.2.2.2.1, mul_one]
  rw [← hf]
  exact clean_upper_general (W := W) hR.2.2.1 he hs ha 0 hk

private def factor (R : Run ι b d c q) (V : View b c q) (a : Bias c)
    (i : ι × Data c) : ℂ := tilt a V.reads i.2 * (R.amp i.1 * R.read i.1 i.2)

private theorem clean_sum (hR : R.valid) (V : View b c q) (a : Bias c) :
    R.clean V a = ∑ i : ι × Data c, factor R V a i • pin b d i.2 (R.code i) := by
  funext p
  rcases p with ⟨f,y,z⟩
  rw [Fintype.sum_prod_type]
  by_cases hf : f = 0
  · subst f
    simp [Run.clean, factor, Finset.sum_apply, pin, mul_ite, hR.2.2.2.2.2.2.2,
      mul_sum, mul_assoc]
  · simp [Run.clean, Finset.sum_apply, pin, hf]

private theorem fixed_true (hR : R.valid) (he : effect H) (hs : V.supports H)
    (hc : R.corrects V.qubits) (a : Bias c) (j : ι × Data c) (i : ι) :
    ‖R.amp i‖^2 * ((min R.noise (1-R.noise))^V.reads.card *
      energy H (pin b d (0 : Data c) (R.code j))) ≤
    ∑ y : Data c, ‖factor R V a (i,y)‖^2 * energy H (pin b d y (R.code (i,y))) := by
  apply le_trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (noisy_mass hR i V.reads) (he.2 _).1) (sq_nonneg _))
  rw [sum_mul, mul_sum]
  apply sum_le_sum
  intro y _
  split
  · next hy =>
      have ht : tilt a V.reads y = 1 := by
        apply prod_eq_one
        intro k hk
        rw [ite_eq_left (hy k hk)]
      unfold factor
      simp only [ht, one_mul, norm_mul, mul_pow]
      rw [private_diag hs hc (i,y) j hy, mul_assoc]
  · rw [zero_mul, mul_zero]
    exact mul_nonneg (sq_nonneg _) (he.2 _).1

public theorem run_lower (hR : R.valid) (he : effect H) (hs : V.supports H)
    (hc : R.corrects V.qubits) (a : Bias c) (j : ι × Data c) :
    (min R.noise (1-R.noise))^V.reads.card *
      energy H (pin b d (0 : Data c) (R.code j)) ≤ energy H (R.clean V a) := by
  rw [clean_sum hR, diagonal_sum _ _ _ (fun i k h _ _ => private_cross hs hc h i.2 k.2),
    Fintype.sum_prod_type]
  have hx := sum_le_sum (s := univ) (fun i _ => fixed_true hR he hs hc a j i)
  rw [← sum_mul, show (∑ i, ‖R.amp i‖^2) = 1 from hR.2.2.2.1, one_mul] at hx
  exact hx

end
end TruthMines.Results.DistributedReadoutBarrier
