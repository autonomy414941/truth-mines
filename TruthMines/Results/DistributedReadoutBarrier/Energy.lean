module
public import TruthMines.Results.DistributedReadoutBarrier.Statement.Readout
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The source lower bound and two identities for unnormalized physical energy. -/

open scoped Matrix
open Finset
open TruthMines.Core.OperatorTheory.ManyBody.Kitaev

namespace TruthMines.Results.DistributedReadoutBarrier
noncomputable section

variable {n b d c q : ℕ}


public theorem source_lower (hn : 0 < n) (A : Instance n)
    (hA : ∀ x, n ≤ A.violations x) (ψ : Input n → ℂ) :
    vectorNormSq ψ / 16 ≤ energy (source A) ψ := by
  unfold vectorNormSq energy overlap source dotProduct
  rw [Complex.re_sum, Finset.sum_div]
  apply sum_le_sum
  intro x _
  rw [Pi.star_apply, Matrix.mulVec_diagonal, mul_left_comm, Complex.star_def,
    Complex.conj_mul', ← Complex.ofReal_pow]
  have he : (A.violations x : ℂ) / (16 * n : ℂ) =
      ((A.violations x / (16 * (n : ℝ)) : ℝ) : ℂ) := by push_cast; rfl
  rw [he, ← Complex.ofReal_mul, Complex.ofReal_re, div_mul_eq_mul_div]
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hv : (n : ℝ) ≤ A.violations x := by exact_mod_cast hA x
  field_simp
  exact mul_le_mul_of_nonneg_left hv (sq_nonneg _)

variable {ι : Type} [Fintype ι]

public theorem kernel_transfer {H : Op ι} (hh : H.IsHermitian) {u v : ι → ℂ}
    (hw : H *ᵥ (u + v) = 0) : energy H u = energy H v := by
  have h (w : ι → ℂ) (he : H *ᵥ w = 0) :
      energy H (w - v) = energy H v := by
    have hcross : star w ⬝ᵥ (H *ᵥ v) = 0 := by
      rw [Matrix.dotProduct_mulVec]
      have hz := Matrix.star_mulVec H w
      rw [hh.eq, he] at hz
      rw [← hz, star_zero, zero_dotProduct]
    unfold energy overlap
    rw [Matrix.mulVec_sub, he, zero_sub, star_sub, sub_dotProduct,
      dotProduct_neg, hcross, dotProduct_neg, neg_zero, zero_sub, neg_neg]
  simpa only [add_sub_cancel_right] using h _ hw

public theorem energy_weighted {m : ℕ} (H : Fin m → Op ι) (w : Fin m → ℝ) (v : ι → ℂ) :
    energy (∑ i, (w i : ℂ) • H i) v = ∑ i, w i * energy (H i) v := by
  unfold energy overlap
  rw [Matrix.sum_mulVec, dotProduct_sum, Complex.re_sum]
  apply sum_congr rfl
  intro i _
  rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

end
end TruthMines.Results.DistributedReadoutBarrier
