/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.Analysis.EllipticRegularity.Schauder.HeatKernelDomination
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Convolution
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! # Positive-time heat convolution and its genuine spatial derivatives

For bounded continuous Banach-valued input, all spatial iterated
derivatives of the heat convolution are obtained by differentiating the
Gaussian kernel. Local Gaussian domination justifies the differentiation
under the Bochner integral.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

open Filter MeasureTheory Set
open scoped NNReal Topology

namespace TruthMines.Core.Analysis.EllipticRegularity.Schauder

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

/-- The heat convolution with the actual normalized Euclidean Gaussian. -/
def heatConvolve (t : ℝ) (f : E → F) (x : E) : F :=
  ∫ y : E, heatKernel t (x-y) • f y

omit [CompleteSpace F] in
/-- The kernel-centered expression is exactly Mathlib's native scalar
convolution, by its existing swap theorem. -/
theorem heatConvolve_eq_convolution (t : ℝ) (f : E → F) :
    heatConvolve t f = convolution (heatKernel t) f (ContinuousLinearMap.lsmul ℝ ℝ) volume := by
  funext x
  exact (convolution_lsmul_swap (f := heatKernel (E := E) t) (g := f) (μ := (volume : Measure E))).symm

/-- The integrand for an n-th spatial derivative of heat convolution. -/
def heatJetIntegrand (t : ℝ) (n : ℕ) (f : E → F) (x y : E) :
    E [×n]→L[ℝ] F :=
  (iteratedFDeriv ℝ n (heatKernel t) (x-y)).smulRight (f y)

/-- The kernel derivative convolution. Its identification with the
actual iterated Fréchet derivative is proved below. -/
def heatJet (t : ℝ) (n : ℕ) (f : E → F) (x : E) : E [×n]→L[ℝ] F :=
  ∫ y : E, heatJetIntegrand t n f x y

omit [MeasurableSpace E] [BorelSpace E] [CompleteSpace F] in
theorem heatJetIntegrand_continuous {f : E → F} (hf : Continuous f)
    (t : ℝ) (n : ℕ) (x : E) : Continuous (heatJetIntegrand t n f x) := by
  have hg := (heatKernel_contDiff (E := E) t).continuous_iteratedFDeriv (m := n) (by simp)
  let L := ContinuousMultilinearMap.smulRightL ℝ (fun _ : Fin n => E) F
  exact (L.continuous.comp (hg.comp (continuous_const.sub continuous_id))).clm_apply hf

omit [CompleteSpace F] in
theorem heatJetIntegrand_integrable {t : ℝ} (ht : 0 < t) (n : ℕ)
    {f : E → F} (hf : Continuous f) {M : ℝ} (_hM : 0 ≤ M)
    (hb : ∀ y, ‖f y‖ ≤ M) (x : E) :
    Integrable (heatJetIntegrand t n f x) := by
  obtain ⟨C,hC,hD⟩ := heatKernel_local_domination (E := E) ht le_rfl n x
  have hbase := TruthMines.Core.Analysis.GaussianIntegral.integrable_exp_neg_mul_norm_sub_sq
    (by positivity : 0 < (4*t)⁻¹/4) x
  have hd : Integrable (fun y : E => (C*M) * gaussian ((4*t)⁻¹/4) (y-x)) := by
    exact hbase.const_mul (C*M)
  apply hd.mono' (heatJetIntegrand_continuous hf t n x).aestronglyMeasurable
  filter_upwards [] with y
  rw [heatJetIntegrand, ContinuousMultilinearMap.norm_smulRight]
  exact (mul_le_mul (hD t ⟨le_rfl,le_rfl⟩ x (Metric.mem_ball_self zero_lt_one) y) (hb y)
    (norm_nonneg _) (mul_nonneg hC (Real.exp_nonneg _))).trans_eq (by ring)

omit [MeasurableSpace E] [BorelSpace E] [CompleteSpace F] in
private theorem heatJetIntegrand_hasFDerivAt (t : ℝ) (n : ℕ) (f : E → F)
    (x y : E) :
    HasFDerivAt (fun u => heatJetIntegrand t n f u y)
      (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (n+1) => E) F
        (heatJetIntegrand t (n+1) f x y)) x := by
  let C := continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (n+1) => E) ℝ
  have h0 := ((heatKernel_contDiff (E := E) t).differentiable_iteratedFDeriv (m := n)
    (by simp) (x-y)).hasFDerivAt
  rw [fderiv_iteratedFDeriv, Function.comp_apply] at h0
  have h1 := h0.comp x ((hasFDerivAt_id x).sub_const y)
  let L := (ContinuousMultilinearMap.smulRightL ℝ (fun _ : Fin n => E) F).flip (f y)
  have h2 := L.hasFDerivAt.comp x h1
  convert h2 using 1
  · rfl
  · apply ContinuousLinearMap.ext
    intro v
    apply ContinuousMultilinearMap.ext
    intro w
    rfl

/-- Differentiation under the kernel integral; the derivative is a curry
of the next derivative convolution. -/
theorem heatJet_hasFDerivAt {t : ℝ} (ht : 0 < t) (n : ℕ)
    {f : E → F} (hf : Continuous f) {M : ℝ} (hM : 0 ≤ M)
    (hb : ∀ y, ‖f y‖ ≤ M) (x : E) :
    HasFDerivAt (heatJet t n f)
      (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (n+1) => E) F
        (heatJet t (n+1) f x)) x := by
  let C := continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (n+1) => E) F
  obtain ⟨K,hK,hD⟩ := heatKernel_local_domination (E := E) ht le_rfl (n+1) x
  let g : E → ℝ := fun y => (K*M) * gaussian ((4*t)⁻¹/4) (y-x)
  have hg : Integrable g := by
    exact (TruthMines.Core.Analysis.GaussianIntegral.integrable_exp_neg_mul_norm_sub_sq
      (by positivity : 0 < (4*t)⁻¹/4) x).const_mul (K*M)
  have h := hasFDerivAt_integral_of_dominated_of_fderiv_le
    (Metric.ball_mem_nhds x zero_lt_one)
    (Eventually.of_forall fun z => (heatJetIntegrand_continuous hf t n z).aestronglyMeasurable)
    (heatJetIntegrand_integrable ht n hf hM hb x)
    (C.continuous.comp (heatJetIntegrand_continuous hf t (n+1) x)).aestronglyMeasurable
    (bound := g)
    (Eventually.of_forall fun y z hz => by
      rw [C.norm_map, heatJetIntegrand, ContinuousMultilinearMap.norm_smulRight]
      exact (mul_le_mul (hD t ⟨le_rfl,le_rfl⟩ z hz y) (hb y)
        (norm_nonneg _) (mul_nonneg hK (Real.exp_nonneg _))).trans_eq (by dsimp [g]; ring))
    hg
    (Eventually.of_forall fun y z _ => heatJetIntegrand_hasFDerivAt t n f z y)
  let L : (E [×(n+1)]→L[ℝ] F) →L[ℝ] (E →L[ℝ] E [×n]→L[ℝ] F) :=
    C.toContinuousLinearEquiv.toContinuousLinearMap
  have hc := ContinuousLinearMap.integral_comp_comm (𝕜 := ℝ)
    (E := E [×(n+1)]→L[ℝ] F) (Fₗ := E →L[ℝ] E [×n]→L[ℝ] F)
    L (heatJetIntegrand_integrable ht (n+1) hf hM hb x)
  change _ = C (heatJet t (n+1) f x) at hc
  rw [← hc]
  exact h

theorem heatConvolve_eq_jet_zero {t : ℝ} (ht : 0 < t)
    {f : E → F} (hf : Continuous f) {M : ℝ} (hM : 0 ≤ M)
    (hb : ∀ y, ‖f y‖ ≤ M) (x : E) :
    continuousMultilinearCurryFin0 ℝ E F (heatJet t 0 f x) = heatConvolve t f x := by
  rw [heatJet, heatConvolve]
  let C := (continuousMultilinearCurryFin0 ℝ E F).toContinuousLinearEquiv.toContinuousLinearMap
  rw [show continuousMultilinearCurryFin0 ℝ E F (∫ y, heatJetIntegrand t 0 f x y) =
      C (∫ y, heatJetIntegrand t 0 f x y) from rfl,
    ← C.integral_comp_comm (heatJetIntegrand_integrable ht 0 hf hM hb x)]
  congr 1

/-- The kernel derivative convolution is precisely the actual iterated
spatial Fréchet derivative. -/
theorem iteratedFDeriv_heatConvolve {t : ℝ} (ht : 0 < t)
    {f : E → F} (hf : Continuous f) {M : ℝ} (hM : 0 ≤ M)
    (hb : ∀ y, ‖f y‖ ≤ M) (n : ℕ) :
    iteratedFDeriv ℝ n (heatConvolve t f) = heatJet t n f := by
  induction n with
  | zero =>
    rw [iteratedFDeriv_zero_eq_comp]
    funext x
    exact (continuousMultilinearCurryFin0 ℝ E F).symm_apply_eq.mpr
      (heatConvolve_eq_jet_zero ht hf hM hb x).symm
  | succ n ih =>
    rw [iteratedFDeriv_succ_eq_comp_left, ih]
    funext x
    rw [Function.comp_apply, (heatJet_hasFDerivAt ht n hf hM hb x).fderiv,
      LinearIsometryEquiv.symm_apply_apply]

theorem heatJet_continuous {t : ℝ} (ht : 0 < t) (n : ℕ)
    {f : E → F} (hf : Continuous f) {M : ℝ} (hM : 0 ≤ M)
    (hb : ∀ y, ‖f y‖ ≤ M) : Continuous (heatJet t n f) :=
  continuous_iff_continuousAt.2 fun x =>
    (heatJet_hasFDerivAt ht n hf hM hb x).continuousAt

theorem heatConvolve_contDiff {t : ℝ} (ht : 0 < t)
    {f : E → F} (hf : Continuous f) {M : ℝ} (hM : 0 ≤ M)
    (hb : ∀ y, ‖f y‖ ≤ M) (n : ℕ) : ContDiff ℝ n (heatConvolve t f) := by
  apply contDiff_nat_iff_continuous_differentiable.2
  constructor
  · intro i hi
    rw [iteratedFDeriv_heatConvolve ht hf hM hb]
    exact heatJet_continuous ht i hf hM hb
  · intro i hi
    rw [iteratedFDeriv_heatConvolve ht hf hM hb]
    exact fun x => (heatJet_hasFDerivAt ht i hf hM hb x).differentiableAt

/-- The convolution preserves constants, by the unit Gaussian mass. -/
theorem heatConvolve_const {t : ℝ} (ht : 0 < t) (z : F) (x : E) :
    heatConvolve t (fun _ => z) x = z := by
  rw [heatConvolve, integral_smul_const, integral_sub_left_eq_self,
      integral_heatKernel ht, one_smul]

/-- The true higher spatial derivatives have zero total mass. -/
theorem heatJet_const_succ {t : ℝ} (ht : 0 < t) (n : ℕ) (z : F) (x : E) :
    heatJet t (n+1) (fun _ => z) x = 0 := by
  rw [← iteratedFDeriv_heatConvolve ht continuous_const (norm_nonneg z) (fun _ => le_rfl)]
  have he : heatConvolve t (fun _ => z) = fun _ : E => z := funext (heatConvolve_const ht z)
  rw [he, iteratedFDeriv_succ_const]
  rfl

end TruthMines.Core.Analysis.EllipticRegularity.Schauder
end
