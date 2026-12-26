/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.Geometry.EtaleMotives.ChernPolynomialLineFactor

/-! # The terminal coefficient of a linear Chern factor
The alternating evaluation isolates the last coefficient of the cofactor.
Both the projective completion of a cone and the exceptional divisor of
a blowup use this identity without a hypothesis on the dimension. -/
@[expose] public noncomputable section
open Function
namespace TruthMines.Core.Geometry.EtaleMotives.ProjectiveSpace.ChernPolynomial
universe v
private theorem truncated_step {A : Type v} [AddCommGroup A] (T : A →+ A) (b : ℕ → A) (n : ℕ) :
    ChernPolynomial.evaluate T (AddMonoidHom.id _) (n+1) b =
      T (ChernPolynomial.evaluate T (AddMonoidHom.id _) n b) + ((-1:ℤ)^(n+1)) • b (n+1) := by
  unfold ChernPolynomial.evaluate
  rw [Fin.sum_univ_castSucc,map_sum]
  congr 1
  · apply Finset.sum_congr rfl
    intro i _
    simp only [Fin.val_castSucc,map_zsmul,AddMonoidHom.id_apply,Columns.rep_apply]
    rw [show n+1-i.val=n-i.val+1 from by omega,Function.iterate_succ_apply']
  · simp [Columns.rep_apply]
/-- Recover the signed terminal Chern coefficient from a linear-factor recurrence. -/
theorem signed_last_coefficient {A : Type v} [AddCommGroup A] (T : A →+ A) (a b : ℕ → A)
    (hz : a 0=b 0) (hs : ∀ i, a (i+1)=b (i+1)+T (b i)) (n : ℕ) :
    ChernPolynomial.evaluate T (AddMonoidHom.id _) n a = ((-1:ℤ)^n) • b n := by
  induction n with
  | zero => simp [ChernPolynomial.evaluate,hz,Columns.rep]
  | succ n ih =>
    rw [truncated_step,ih,map_zsmul,hs,smul_add,pow_succ,mul_neg_one,neg_smul,neg_smul]
    abel

end TruthMines.Core.Geometry.EtaleMotives.ProjectiveSpace.ChernPolynomial
end
