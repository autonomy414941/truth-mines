module
public import TruthMines.Results.WilsonAdjointEdge.Support
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A positive lower bound for the continuum constant by integration by parts. -/

open MeasureTheory Metric InnerProductSpace
open scoped ContDiff RealInnerProductSpace

namespace TruthMines.Results.WilsonAdjointEdge
@[expose] public section
noncomputable section

theorem unit_vector : ∃ e : X, ‖e‖ = 1 := by
  obtain ⟨x,h⟩ := exists_ne (0 : X)
  exact ⟨‖x‖⁻¹ • x, norm_smul_inv_norm (𝕜 := ℝ) h⟩

theorem ball_poincare {f : X → ℝ} (hf : ContDiff ℝ ∞ f) (hs : HasCompactSupport f)
    (ht : tsupport f ⊆ ball 0 1) : sqMass f ≤ 4 * gradEnergy f := by
  obtain ⟨e,he⟩ := unit_vector
  let A : X →L[ℝ] ℝ := toDual ℝ X e
  let g := fun x => f x * f x
  have hd : Differentiable ℝ f := hf.differentiable (by simp)
  have hg : ContDiff ℝ ∞ g := hf.mul hf
  have hgs : HasCompactSupport g := hs.mul_right
  have hgc : Continuous (fun x => fderiv ℝ g x e) :=
    (hg.continuous_fderiv (by simp)).clm_apply continuous_const
  have hi : Integrable (fun x => A x * fderiv ℝ g x e) :=
    (A.continuous.mul hgc).integrable_of_hasCompactSupport
      ((hgs.fderiv_apply ℝ e).mul_left (f := A))
  have hi' : Integrable (fun x => A x * g x) :=
    (A.continuous.mul hg.continuous).integrable_of_hasCompactSupport
      (hgs.mul_left (f := A))
  have hA (x : X) : (fderiv ℝ A x) e = 1 := by
    rw [A.hasFDerivAt.fderiv]
    change ⟪e,e⟫ = 1
    rw [real_inner_self_eq_norm_sq, he, one_pow]
  have hg' : Integrable g := hg.continuous.integrable_of_hasCompactSupport hgs
  have hint : Integrable (fun x => (fderiv ℝ A x) e * g x) := by
    simp_rw [hA, one_mul]
    exact hg'
  have hh := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable hint hi hi'
    (fun x _ => A.differentiableAt) (fun x _ => hg.differentiable (by simp) x)
  simp_rw [hA, one_mul] at hh
  have hdint : Integrable (fun x => ‖fderiv ℝ f x‖ ^ 2) :=
    (show Continuous (fun x => ‖fderiv ℝ f x‖^2) from
      (hf.continuous_fderiv (by simp)).norm.pow 2).integrable_of_hasCompactSupport
        ((hs.fderiv ℝ).comp_left (g := fun v : X →L[ℝ] ℝ => ‖v‖^2) (by simp))
  have contra : (∫ x, -(A x * fderiv ℝ g x e)) ≤
      ∫ x, (1/2:ℝ) * g x + 2 * ‖fderiv ℝ f x‖ ^ 2 := by
    apply integral_mono hi.neg ((hg'.const_mul _).add (hdint.const_mul _))
    intro x
    change -(A x * fderiv ℝ g x e) ≤ 1/2 * g x + 2 * ‖fderiv ℝ f x‖ ^ 2
    have hx : fderiv ℝ g x e = 2 * f x * fderiv ℝ f x e := by
      change fderiv ℝ (f * f) x e = _
      rw [fderiv_mul (hd x) (hd x)]
      simp only [add_apply, smul_apply, smul_eq_mul]
      ring
    rw [hx]
    unfold g
    by_cases hz : f x = 0
    · simp [hz]
    have hx' : ‖x‖ < 1 := by simpa using ht (subset_tsupport f (show x ∈ Function.support f from hz))
    have hbound : |A x * fderiv ℝ f x e| ≤ ‖fderiv ℝ f x‖ := by
      rw [abs_mul, ← Real.norm_eq_abs, ← Real.norm_eq_abs]
      have hn : ‖A‖ = 1 := by simp [A,he]
      have h1 := A.le_opNorm x
      have h2 := (fderiv ℝ f x).le_opNorm e
      rw [hn, one_mul] at h1
      rw [he, mul_one] at h2
      exact (mul_le_mul h1 h2 (norm_nonneg _) (norm_nonneg _)).trans
        (mul_le_of_le_one_left (norm_nonneg _) hx'.le)
    have hsq := sq_le_sq.mpr (hbound.trans (le_abs_self _))
    nlinarith [sq_nonneg (f x + 2 * (A x * fderiv ℝ f x e))]
  rw [integral_neg, hh, neg_neg, integral_add (hg'.const_mul _) (hdint.const_mul _),
      integral_const_mul, integral_const_mul] at contra
  have hmass : sqMass f = ∫ x, g x := by simp [sqMass,g,sq]
  rw [hmass, gradEnergy]
  linarith

theorem positive_mass {g : X → ℝ} (hc : Continuous g) (hs : HasCompactSupport g)
    (h0 : g 0 = 1) : 0 < sqMass g := by
  have hi := sq_int hc hs
  have hc' : Continuous (fun x => g x ^ 2) := by fun_prop
  exact integral_pos_of_integrable_nonneg_nonzero (x := 0) hc' hi
    (fun x => sq_nonneg _) (by simp [h0])

theorem ball_test_exists : ∃ f : X → ℝ, ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧
    tsupport f ⊆ ball 0 1 ∧ sqMass f = 1 := by
  let b : ContDiffBump (0:X) := ⟨1/4,1/2,by norm_num,by norm_num⟩
  have h0 : b 0 = 1 := b.one_of_mem_closedBall (mem_closedBall_self b.rIn_pos.le)
  have hm : 0 < sqMass b := positive_mass b.continuous b.hasCompactSupport h0
  let a := (Real.sqrt (sqMass b))⁻¹
  have hz : (fun v : ℝ => a * v) 0 = 0 := mul_zero _
  refine ⟨fun x => a * b x, contDiff_const.mul b.contDiff, b.hasCompactSupport.comp_left hz,
    (tsupport_comp_subset hz b).trans ?_, ?_⟩
  · rw [b.tsupport_eq]
    exact closedBall_subset_ball (show (1:ℝ)/2 < 1 by norm_num)
  · unfold sqMass
    simp_rw [mul_pow, integral_const_mul]
    change a^2 * sqMass b = 1
    unfold a
    rw [inv_pow, Real.sq_sqrt hm.le, inv_mul_cancel₀ hm.ne']

theorem ballEigenvalue_pos : 0 < ballEigenvalue := by
  apply lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1/4)
  apply le_csInf
  · obtain ⟨f,hf,hs,ht,hm⟩ := ball_test_exists
    exact ⟨gradEnergy f, f,hf,hs,ht,hm,rfl⟩
  · rintro _ ⟨f,hf,hs,ht,hm,rfl⟩
    have h := ball_poincare hf hs ht
    unfold sqMass gradEnergy at h
    linarith

theorem ballConstant_pos : 0 < ballConstant :=
  mul_pos (ENNReal.toReal_pos (measure_ball_pos volume _ zero_lt_one).ne'
    measure_ball_lt_top.ne) (pow_pos ballEigenvalue_pos _)

end
end
end TruthMines.Results.WilsonAdjointEdge
