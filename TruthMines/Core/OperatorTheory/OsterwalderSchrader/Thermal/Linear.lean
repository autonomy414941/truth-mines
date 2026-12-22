module

public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.Thermal.Connected

/-!
# Finite linear combinations of thermal insertions
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.Core.OperatorTheory.OsterwalderSchrader.ThermalTransfer

open scoped InnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (T : ThermalTransfer H)

theorem mean_sum {ι : Type*} [Fintype ι] {p w : ℕ} (h : w < p)
    (c : ι → ℂ) (A : ι → H →L[ℂ] H) :
    T.mean p w (∑ i, c i • A i) = ∑ i, c i * T.mean p w (A i) := by
  have hs := hasSum_sum (s := Finset.univ)
    (fun i _ => (T.hasSum_mean h (A i)).mul_left (c i))
  refine (T.hasSum_mean h _).unique (hs.congr_fun fun j => ?_)
  simp only [sum_apply, smul_apply, inner_sum, inner_smul_right, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => mul_left_comm _ _ _

theorem reflected_sum {ι : Type*} [Fintype ι] (c : ι → ℂ) (A : ι → H →L[ℂ] H)
    (R : H →L[ℂ] H) :
    ∑ ij : ι × ι, (star (c ij.1) * c ij.2) • (star (A ij.1) * R * A ij.2) =
      star (∑ i, c i • A i) * R * (∑ i, c i • A i) := by
  rw [Fintype.sum_prod_type, star_sum, Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl ?_
  intro i _
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro j _
  rw [star_smul, smul_mul_assoc, smul_mul_smul_comm]

end TruthMines.Core.OperatorTheory.OsterwalderSchrader.ThermalTransfer

