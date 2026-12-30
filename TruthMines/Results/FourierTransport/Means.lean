module

public import TruthMines.Results.FourierTransport.Order

/-!
# The order-two Fourier distance and common barycentres
-/

@[expose] public section

open Set Metric MeasureTheory Real Filter Topology
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace TruthMines.FourierTransport

open TruthMines.EvenSlicing TruthMines.Core.Analysis.SlicedTransport TruthMines.Core.MeasureTheory.OrthogonalHaar TruthMines.MomentSlicing
open scoped InnerProductSpace
open scoped FourierTransform SchwartzMap
open TruthMines.CramerWold


lemma small_wave (t : ℝ) :
    ‖Complex.exp (↑t * Complex.I) - 1 - ↑t * Complex.I‖ ≤ 3 * t^2 := by
  have hn : ‖(t:ℂ) * Complex.I‖ = |t| := by simp
  by_cases ht : |t| ≤ 1
  · have h := Complex.norm_exp_sub_one_sub_id_le (hn.trans_le ht)
    rw [hn,sq_abs] at h
    linarith [sq_nonneg t]
  have h := (norm_sub_le (Complex.exp (↑t * Complex.I) - 1) (↑t * Complex.I)).trans
    (add_le_add_left (norm_sub_le _ _) _)
  rw [Complex.norm_exp_ofReal_mul_I,norm_one,hn] at h
  nlinarith [sq_abs t]

variable {d : ℕ} {μ ν : Measure (Space d)} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

def Second (μ : Measure (Space d)) := Integrable (fun x => ‖x‖ ^ (2:ℕ)) μ

lemma Second.first (hμ : Second μ) : Integrable (fun x => x) μ := by
  refine Integrable.mono' ((integrable_const (1:ℝ)).add hμ) (by fun_prop) (ae_of_all _ fun x => ?_)
  change ‖x‖ ≤ 1 + ‖x‖^2
  nlinarith [sq_nonneg (‖x‖-1)]

def secondSize (μ : Measure (Space d)) := 3 * ∫ x, ‖x‖ ^ (2:ℕ) ∂μ

lemma Second.expansion (hμ : Second μ) (ξ : Space d) :
    ‖charFun μ ξ - 1 - ↑⟪ξ,∫ x, x ∂μ⟫ * Complex.I‖ ≤ secondSize μ * ‖ξ‖^2 := by
  have h := hμ.first
  have hi : Integrable (fun x => Complex.exp (↑⟪x,ξ⟫ * Complex.I)) μ := by
    exact Integrable.of_bound (by fun_prop) 1
      (ae_of_all _ fun x => (Complex.norm_exp_ofReal_mul_I _).le)
  have hj : Integrable (fun x => (⟪ξ,x⟫:ℂ) * Complex.I) μ :=
    ((h.const_inner (𝕜 := ℝ) ξ).ofReal).mul_const _
  rw [charFun_apply,← integral_inner (𝕜 := ℝ) h,← integral_complex_ofReal,← integral_mul_const,
    show (1:ℂ) = ∫ _ : Space d, (1:ℂ) ∂μ by simp,← integral_sub hi (integrable_const _),
    ← integral_sub (hi.sub' (integrable_const _)) hj]
  refine (norm_integral_le_of_norm_le ((Integrable.const_mul hμ 3).mul_const (‖ξ‖^2))
    (ae_of_all _ fun x => ?_)).trans_eq (by rw [integral_mul_const,integral_const_mul,secondSize])
  rw [real_inner_comm x ξ]
  refine (small_wave _).trans ?_
  rw [mul_assoc,← mul_pow]
  exact mul_le_mul_of_nonneg_left (sq_le_sq.mpr
    ((abs_real_inner_le_norm x ξ).trans (le_abs_self _))) (by norm_num)


omit [IsProbabilityMeasure μ] in
lemma secondSize_nn (μ : Measure (Space d)) : 0 ≤ secondSize μ :=
  mul_nonneg (by norm_num) (integral_nonneg (fun _ => sq_nonneg _))

lemma difference (hμ : Second μ) (hν : Second ν) (ξ : Space d) :
    ‖(charFun μ ξ - charFun ν ξ) - ↑⟪ξ,(∫ x, x ∂μ) - ∫ x, x ∂ν⟫ * Complex.I‖ ≤
      (secondSize μ + secondSize ν) * ‖ξ‖^2 := by
  rw [inner_sub_right,Complex.ofReal_sub,sub_mul,add_mul]
  refine le_trans (le_of_eq ?_) ((norm_sub_le ..).trans
    (add_le_add (hμ.expansion ξ) (hν.expansion ξ)))
  congr 1
  abel

lemma common_mean (hμ : Second μ) (hν : Second ν)
    (he : (∫ x, x ∂μ) = ∫ x, x ∂ν) :
    Uniform μ ν 2 (secondSize μ + secondSize ν) := by
  refine ⟨add_nonneg (secondSize_nn _) (secondSize_nn _),fun ξ => ?_⟩
  simpa [he,Real.rpow_two,error] using difference hμ hν ξ

lemma Uniform.same_mean {D : ℝ} (h : Uniform μ ν 2 D) (hμ : Second μ) (hν : Second ν) :
    (∫ x, x ∂μ) = ∫ x, x ∂ν := by
  let m := (∫ x, x ∂μ) - ∫ x, x ∂ν
  let C := secondSize μ + secondSize ν + D
  have hc : 0 ≤ C := add_nonneg (add_nonneg (secondSize_nn _) (secondSize_nn _)) h.1
  have hu (ξ : Space d) : |⟪ξ,m⟫| ≤ C * ‖ξ‖^2 := by
    have hh := difference hμ hν ξ
    have hg := h.2 ξ
    rw [Real.rpow_two] at hg
    conv_lhs => rw [← Real.norm_eq_abs,← Complex.norm_real,
      ← mul_one ‖(_ : ℂ)‖,← Complex.norm_I,← norm_mul]
    rw [show C = _ + D from rfl,add_mul]
    exact (norm_le_norm_sub_add _ _).trans (add_le_add (by rw [norm_sub_rev]; exact hh) hg)
  let r := (C+1)⁻¹
  have hr : 0 < r := by unfold r; positivity
  have hl := hu (r • m)
  rw [real_inner_smul_left,real_inner_self_eq_norm_sq,abs_of_nonneg (by positivity),
    norm_smul,Real.norm_of_nonneg hr.le,mul_pow] at hl
  have he : C*r < 1 := by rw [show r = (C+1)⁻¹ from rfl,← div_eq_mul_inv,div_lt_one (by positivity)]; linarith
  by_contra hn
  have hm : 0 < ‖m‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hn)
  nlinarith [mul_lt_mul_of_pos_right he (by positivity : 0 < r * ‖m‖^2)]

end TruthMines.FourierTransport
