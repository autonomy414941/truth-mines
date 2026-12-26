module
public import TruthMines.Results.WilsonAdjointEdge.Positive
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! Finite differences, directional energies and the sharp bound for C¹ functions. -/

open MeasureTheory Metric Filter Set
open scoped ENNReal ContDiff Topology RealInnerProductSpace

namespace TruthMines.Results.WilsonAdjointEdge
@[expose] public section
noncomputable section


theorem unit_jensen {g : ℝ → ℝ} (hg : Continuous g) :
    ENNReal.ofReal ((∫ t in Ioc (0:ℝ) 1, g t)^2) ≤
      ∫⁻ t in Ioc (0:ℝ) 1, ENNReal.ofReal (g t^2) := by
  let m := ∫ t in Ioc (0:ℝ) 1, g t
  have hi : IntegrableOn g (Ioc (0:ℝ) 1) := hg.integrableOn_Ioc
  have h2 : IntegrableOn (fun t => g t^2) (Ioc (0:ℝ) 1) := (hg.pow 2).integrableOn_Ioc
  have hc : IntegrableOn (fun _ => m^2) (Ioc (0:ℝ) 1) := continuous_const.integrableOn_Ioc
  have bound : (∫ t in Ioc (0:ℝ) 1, (2*m) * g t - m^2) ≤ ∫ t in Ioc (0:ℝ) 1, g t^2 := by
    apply integral_mono ((hi.const_mul _).sub hc) h2
    intro t
    change 2*m*g t - m^2 ≤ g t^2
    nlinarith [sq_nonneg (g t - m)]
  rw [integral_sub (hi.const_mul _) hc, integral_const_mul, setIntegral_const,
    Real.volume_real_Ioc, smul_eq_mul] at bound
  rw [← ofReal_integral_eq_lintegral_ofReal h2 (Eventually.of_forall fun _ => sq_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  unfold m at bound
  norm_num at bound
  linarith

variable {f : X → ℝ}

theorem segment_eq (hf : ContDiff ℝ 1 f) (x h : X) :
    (∫ t in Ioc (0:ℝ) 1, fderiv ℝ f (x + t • h) h) = f (x+h) - f x := by
  have hd (t : ℝ) : HasDerivAt (fun s : ℝ => f (x + s • h)) (fderiv ℝ f (x + t • h) h) t := by
    have ha : HasDerivAt (fun s : ℝ => x + s • h) h t := by
      simpa using ((hasDerivAt_id' t).smul_const h).const_add x
    exact ((hf.differentiable (by simp)) _).hasFDerivAt.comp_hasDerivAt t ha
  have hc : Continuous fun t : ℝ => fderiv ℝ f (x + t • h) h :=
    ((hf.continuous_fderiv (by simp)).comp (by fun_prop : Continuous fun t : ℝ =>
      x + t • h)).clm_apply continuous_const
  simpa [intervalIntegral.integral_of_le (zero_le_one : (0:ℝ) ≤ 1)] using
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
      (hc.intervalIntegrable (μ := volume) 0 1)

theorem directional_bound (hf : ContDiff ℝ 1 f) {c : ℝ} (hc : 0 < c) (h : X) :
    (∫⁻ x : X, quotient f c (x,h)) ≤ ∫⁻ x, ENNReal.ofReal ((fderiv ℝ f x h)^2) := by
  let G := fun (x : X) (t : ℝ) => fderiv ℝ f (x + t • (c⁻¹ • h)) h
  have hg : Continuous (Function.uncurry G) :=
    ((hf.continuous_fderiv (by simp)).comp (by fun_prop : Continuous fun z : X × ℝ =>
      z.1 + z.2 • (c⁻¹ • h))).clm_apply continuous_const
  have heq (x : X) : c * (f (x + c⁻¹ • h) - f x) = ∫ t in Ioc (0:ℝ) 1, G x t := by
    rw [← segment_eq hf, ← integral_const_mul]
    simp [G, map_smul, mul_inv_cancel_left₀ hc.ne']
  calc
    _ ≤ ∫⁻ x, ∫⁻ t in Ioc (0:ℝ) 1, ENNReal.ofReal ((G x t)^2) := by
      refine lintegral_mono fun x => ?_
      simp only [quotient, heq]
      exact unit_jensen (hg.comp (continuous_const.prodMk continuous_id))
    _ = _ := by
      rw [lintegral_lintegral_swap (show Measurable (Function.uncurry fun x t =>
        ENNReal.ofReal ((G x t)^2)) from (hg.pow 2).measurable.ennreal_ofReal).aemeasurable]
      have ht (t : ℝ) : (∫⁻ x, ENNReal.ofReal ((G x t)^2)) =
          ∫⁻ x, ENNReal.ofReal ((fderiv ℝ f x h)^2) :=
        lintegral_add_right_eq_self (fun x => ENNReal.ofReal ((fderiv ℝ f x h)^2)) _
      simp_rw [ht]
      simp [Real.volume_Ioc]

theorem average_le_grad (hf : ContDiff ℝ 1 f) (hs : HasCompactSupport f)
    {e : X} (he : ‖e‖ = 1) {c : ℝ} (hc : 0 < c) :
    average f c ≤ ENNReal.ofReal (gradEnergy f) * angular e := by
  have hdf := hf.continuous_fderiv (by simp)
  have hm : Measurable (Function.uncurry fun h x => ENNReal.ofReal ((fderiv ℝ f x h)^2)) := by
    unfold Function.uncurry
    fun_prop
  have hi : Integrable (fun x => ‖fderiv ℝ f x‖^2) :=
    sq_int (f := fun x => ‖fderiv ℝ f x‖) hdf.norm
      ((hs.fderiv ℝ).comp_left (g := fun v : X →L[ℝ] ℝ => ‖v‖) (by simp))
  rw [average, lintegral_prod_symm _ (quotient_meas hf.continuous c).aemeasurable,
    gradEnergy, ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall fun _ => sq_nonneg _)]
  refine le_trans (b := ∫⁻ h in closedBall (0 : X) 1, ∫⁻ x,
    ENNReal.ofReal ((fderiv ℝ f x h)^2)) (lintegral_mono fun h => directional_bound hf hc h) ?_
  rw [lintegral_lintegral_swap hm.aemeasurable]
  simp only [angular_functional he, lintegral_mul_const' _ _ (angular_lt_top e).ne, le_refl]

def basis (i : Fin 4) : X := EuclideanSpace.single i 1

theorem normSq_partials (A : X →L[ℝ] ℝ) : ‖A‖^2 = ∑ i : Fin 4, (A (basis i))^2 := by
  let v := (InnerProductSpace.toDual ℝ X).symm A
  have hv : ‖A‖ = ‖v‖ := by simp [v]
  rw [hv, EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hi : A (basis i) = inner ℝ v (basis i) :=
    (InnerProductSpace.toDual_symm_apply (𝕜 := ℝ) (E := X) (y := A)).symm
  rw [hi]
  rw [basis, EuclideanSpace.inner_single_right]
  simp [Real.norm_eq_abs]

theorem partial_int (hf : ContDiff ℝ 1 f) (hs : HasCompactSupport f) (i : Fin 4) :
    Integrable fun x => (fderiv ℝ f x (basis i))^2 :=
  sq_int (f := fun x => fderiv ℝ f x (basis i))
    ((hf.continuous_fderiv (by simp)).clm_apply continuous_const)
    (hs.fderiv_apply ℝ (basis i))

theorem grad_partials (hf : ContDiff ℝ 1 f) (hs : HasCompactSupport f) :
    gradEnergy f = ∑ i, ∫ x, (fderiv ℝ f x (basis i))^2 := by
  simp only [gradEnergy, normSq_partials]
  exact integral_finsetSum _ fun i _ => partial_int hf hs i

theorem sharp_c1 (hf : ContDiff ℝ 1 f) (hs : HasCompactSupport f)
    (hn : ∀ x, 0 ≤ f x) {Q : ℝ} (hq : 0 < Q) (hgrad : gradEnergy f ≤ Q) :
    ballConstant * sqMass f ^ 2 ≤ volume.real {x | 0 < f x} * Q^2 := by
  obtain ⟨K,hK⟩ := (hs.fderiv ℝ).exists_bound_of_continuous (hf.continuous_fderiv (by simp))
  obtain ⟨P,hP⟩ := hs.isBounded.subset_ball 0
  obtain ⟨e,he⟩ := unit_vector
  refine sharp_support hn (show 0 < max K 1 by positivity) (P := P) ?_ ?_ he hq ?_
  rotate_left 2
  · intro c hc
    exact (average_le_grad hf hs he hc).trans
      (mul_le_mul_left (ENNReal.ofReal_le_ofReal hgrad) _)
  · intro x y
    rw [dist_eq_norm]
    apply (le_abs_self _).trans
    exact Convex.norm_image_sub_le_of_norm_fderiv_le
      (fun z _ => hf.differentiable (by simp) z)
      (fun z _ => (hK z).trans (le_max_left _ _)) convex_univ (mem_univ y) (mem_univ x)
  · intro x hx
    by_contra hh
    have hxx := hP (subset_tsupport f (show x ∈ Function.support f from hh))
    rw [mem_ball, dist_zero_right] at hxx
    exact (not_lt_of_ge hx) hxx

end
end
end TruthMines.Results.WilsonAdjointEdge
