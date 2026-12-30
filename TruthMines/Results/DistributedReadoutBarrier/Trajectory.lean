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

@[expose] public def factor (R : Run ι b d c q) (V : View b c q) (a : Bias c)
    (i : ι × Data c) : ℂ := tilt a V.reads i.2 * (R.amp i.1 * R.read i.1 i.2)

public theorem clean_sum (hR : R.valid) (V : View b c q) (a : Bias c) :
    R.clean V a = ∑ i : ι × Data c, factor R V a i • pin b d i.2 (R.code i) := by
  funext p
  rcases p with ⟨f,y,z⟩
  rw [Fintype.sum_prod_type]
  by_cases hf : f = 0
  · subst f
    simp [Run.clean, factor, Finset.sum_apply, pin, mul_ite, hR.2.2.2.2.2.2.2,
      mul_sum, mul_assoc]
  · simp [Run.clean, Finset.sum_apply, pin, hf]


end
end TruthMines.Results.DistributedReadoutBarrier
