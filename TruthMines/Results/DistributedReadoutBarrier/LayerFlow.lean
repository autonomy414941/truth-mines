module
public import TruthMines.Results.DistributedReadoutBarrier.LayerProduct
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Contractive evolution and splitting on the imaginary axis, in a complex Hilbert space. -/

open scoped Matrix InnerProductSpace
open TruthMines.Core.OperatorTheory.ManyBody.Kitaev

namespace TruthMines.Results.DistributedReadoutBarrier.Layer
noncomputable section

open NormedSpace
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
local notation "EndE" => E →L[ℂ] E


public theorem contraction {X : EndE}
    (hx : ∀ v : E, (⟪v, X v⟫_ℂ).re ≤ 0) : ‖exp X‖ ≤ 1 := by
  let := InnerProductSpace.complexToReal (G := E)
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro u
  let w := fun t : ℝ => (exp (t • X)) u
  have hd (t : ℝ) : HasDerivAt w (X (w t)) t := by
    let ev := (ContinuousLinearMap.apply ℂ E u).restrictScalars ℝ
    exact ev.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_exp_smul_const' X t)
  have ha : Antitone (fun t => ‖w t‖ ^ 2) := by
    apply antitone_of_deriv_nonpos (fun t => (hd t).norm_sq.differentiableAt)
    intro t
    rw [(hd t).norm_sq.deriv, real_inner_eq_re_inner ℂ]
    exact mul_nonpos_of_nonneg_of_nonpos (by norm_num) (hx _)
  have h := ha (zero_le_one : (0:ℝ) ≤ 1)
  apply le_of_sq_le_sq _ (by positivity)
  simpa [w] using h

public theorem damped {A : EndE}
    (hA : ∀ v : E, (⟪v, A v⟫_ℂ).im = 0)
    (hp : ∀ v : E, 0 ≤ (⟪v, A v⟫_ℂ).re) {z : ℂ} (hz : 0 ≤ z.re) :
    ‖exp (z • (-A))‖ ≤ 1 := by
  apply contraction
  intro v
  simp only [smul_apply, neg_apply, inner_smul_right,
    inner_neg_right, Complex.mul_re, Complex.neg_re, Complex.neg_im, hA, neg_zero, mul_zero, sub_zero]
  exact mul_nonpos_of_nonneg_of_nonpos hz (neg_nonpos.mpr (hp v))

public theorem oscillation {A : EndE}
    (hA : ∀ v : E, (⟪v, A v⟫_ℂ).im = 0) (s t : ℝ) :
    ‖exp (t • ((s * Complex.I) • (-A)))‖ ≤ 1 := by
  apply contraction
  intro v
  rw [smul_apply, ← Complex.coe_smul, inner_smul_right, smul_apply, inner_smul_right]
  simp [Complex.mul_re, Complex.mul_im, hA]

public theorem split {A B : EndE}
    (hA : ∀ v : E, (⟪v, A v⟫_ℂ).im = 0)
    (hB : ∀ v : E, (⟪v, B v⟫_ℂ).im = 0) (s : ℝ) :
    ‖exp ((s*Complex.I) • (-(A+B))) -
        exp ((s*Complex.I) • (-A)) * exp ((s*Complex.I) • (-B))‖ ≤
      s^2 * ‖A * B - B * A‖ / 2 := by
  have hab : ∀ v : E, (⟪v, (A+B) v⟫_ℂ).im = 0 := by
    intro v
    simp [inner_add_right, hA, hB]
  have h := product_bound (X := (s*Complex.I) • (-A)) (Y := (s*Complex.I) • (-B))
    (oscillation hA s) (oscillation hB s)
    (by simpa only [neg_add, smul_add] using oscillation hab s)
  rw [neg_add, smul_add]
  refine h.trans ?_
  rw [smul_mul_assoc, mul_smul_comm, smul_mul_assoc, mul_smul_comm, neg_mul_neg,
    neg_mul_neg, ← smul_sub, ← smul_sub, norm_smul, norm_smul, norm_mul,
    Complex.norm_I, Complex.norm_real, Real.norm_eq_abs, mul_one, ← mul_assoc, ← sq, sq_abs]

end
end TruthMines.Results.DistributedReadoutBarrier.Layer
