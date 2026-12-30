module
public import TruthMines.Results.DistributedReadoutBarrier.Statement.Widths
public import TruthMines.Results.DistributedReadoutBarrier.Rayleigh
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-!
# Local pure states from arbitrary entangled states

A component energy is a sum of unnormalized slice energies. At least one
nonzero slice has Rayleigh quotient no higher than the total.
-/

open scoped Matrix
open Finset
open TruthMines.Core.OperatorTheory.ManyBody.Kitaev

namespace TruthMines.Results.DistributedReadoutBarrier
noncomputable section

variable {α : Type} [Fintype α] {G H : Op α} {C : Dressed α} {ε μ ρ : ℝ}


public theorem norm_scalar (v : α → ℂ) (c : ℂ) :
    vectorNormSq (c • v) = ‖c‖^2 * vectorNormSq v := by
  simp only [vectorNormSq, Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow, mul_sum]

public theorem energy_scalar (H : Op α) (v : α → ℂ) (c : ℂ) :
    energy H (c • v) = ‖c‖^2 * energy H v := by
  unfold energy overlap
  rw [Matrix.mulVec_smul, star_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul,
    smul_eq_mul, ← mul_assoc, Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

variable {β γ : Type} [Fintype β] [Fintype γ]

public theorem norm_slices (e : β ≃ α × γ) (v : β → ℂ) :
    vectorNormSq v = ∑ y, vectorNormSq (fun x => v (e.symm (x,y))) := by
  unfold vectorNormSq
  rw [← e.symm.sum_comp (fun b => ‖v b‖^2), Fintype.sum_prod_type, sum_comm]

variable [DecidableEq γ]

private theorem apply_slices (e : β ≃ α × γ) (H : Op α) (v : β → ℂ) (x : α) (y : γ) :
    (inflate e H *ᵥ v) (e.symm (x,y)) = (H *ᵥ (fun a => v (e.symm (a,y)))) x := by
  change (∑ b, inflate e H (e.symm (x,y)) b * v b) = _
  rw [← e.symm.sum_comp (fun b => inflate e H (e.symm (x,y)) b * v b), Fintype.sum_prod_type]
  simp [inflate_apply, ite_mul, Matrix.mulVec, dotProduct]

public theorem energy_slices (e : β ≃ α × γ) (H : Op α) (v : β → ℂ) :
    energy (inflate e H) v = ∑ y, energy H (fun x => v (e.symm (x,y))) := by
  unfold energy overlap dotProduct
  rw [← e.symm.sum_comp (fun b => (star v) b * (inflate e H *ᵥ v) b),
    Fintype.sum_prod_type, sum_comm, Complex.re_sum]
  simp only [apply_slices, Pi.star_apply]

private theorem zero_of_vnorm {u : α → ℂ} (hu : vectorNormSq u ≤ 0) : u = 0 := by
  funext x
  have h : ‖u x‖^2 ≤ vectorNormSq u :=
    single_le_sum (f := fun x => ‖u x‖^2) (fun _ _ => sq_nonneg _) (mem_univ _)
  have h0 : ‖u x‖ = 0 := by nlinarith
  exact norm_eq_zero.mp h0

public theorem choose_slice (e : β ≃ α × γ) (H : Op α)
    (v : β → ℂ) (hv : vectorNormSq v = 1) :
    ∃ u : α → ℂ, vectorNormSq u = 1 ∧ energy H u ≤ energy (inflate e H) v := by
  let f (y : γ) := fun x => v (e.symm (x,y))
  let E := energy (inflate e H) v
  have he : E = ∑ y, energy H (f y) := energy_slices e H v
  have hn : ∑ y, vectorNormSq (f y) = 1 := (norm_slices e v).symm.trans hv
  by_contra! h
  have hlt (y : γ) (hy : 0 < vectorNormSq (f y)) :
      vectorNormSq (f y) * E < energy H (f y) := by
    let a : ℂ := ((Real.sqrt (vectorNormSq (f y)))⁻¹ : ℝ)
    have hsc : ‖a‖^2 = (vectorNormSq (f y))⁻¹ := by
      rw [show a = ((Real.sqrt (vectorNormSq (f y)))⁻¹ : ℝ) from rfl,
        Complex.norm_real, Real.norm_eq_abs, sq_abs, inv_pow, Real.sq_sqrt hy.le]
    have e1 : vectorNormSq (a • f y) = 1 := by
      rw [norm_scalar, hsc, inv_mul_cancel₀ hy.ne']
    have ht := h _ e1
    rw [energy_scalar, hsc] at ht
    exact (lt_inv_mul_iff₀ hy).mp ht
  have hp : ∃ y, 0 < vectorNormSq (f y) := by
    by_contra! hbad
    have h0 := sum_nonpos (s := univ) (fun y _ => hbad y)
    rw [hn] at h0
    exact one_pos.not_ge h0
  obtain ⟨y,hy⟩ := hp
  have hh : ∑ j, vectorNormSq (f j) * E < ∑ j, energy H (f j) := by
    refine sum_lt_sum ?_ ⟨y,mem_univ _,hlt y hy⟩
    intro j _
    by_cases hj : 0 < vectorNormSq (f j)
    · exact (hlt j hj).le
    · rw [zero_of_vnorm (le_of_not_gt hj)]
      simp [vectorNormSq, energy, overlap]
  rw [← sum_mul, hn, one_mul, ← he] at hh
  exact lt_irrefl E hh

end
end TruthMines.Results.DistributedReadoutBarrier
