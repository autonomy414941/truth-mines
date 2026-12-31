module

public import TruthMines.Results.YangMills4DPlaquetteCorrelationLength.Mesoscopic.ScalarComparison
public import TruthMines.Results.YangMills4DPlaquetteCorrelationLength.GaussianMomentsAndWick

/-!
# Mean square comparison of coupled curvature matrices

The coupling can depend on all the Gaussian coordinates. Only the noise
marginal is used to integrate the error incurred on changing rows.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.YangMills4DPlaquetteCorrelationLength.Mesoscopic

open MeasureTheory Filter
open scoped Topology

open TruthMines.Core
open TruthMines.Core.LinearAlgebra

variable {N D : ℕ} {ι Ω : Type} [Fintype ι] [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P]

/-- Normalized mean square error of a bounded matrix against a Gaussian
linear combination. -/
def matrixError (P : Measure Ω) (Z : Ω → ι × Fin D → ℝ)
    (Φ : (Fin D → ℝ) → Matrix (Fin N) (Fin N) ℂ)
    (u : Ω → Matrix (Fin N) (Fin N) ℂ) (v : ι → ℝ) : ℝ :=
  (1 / (N : ℝ)) * ∫ ω, hsNormSq (u ω - Φ (colorGaussianVec D v (Z ω))) ∂P

omit [IsProbabilityMeasure P] in
theorem matrixError_nonneg {Z : Ω → ι × Fin D → ℝ}
    {Φ : (Fin D → ℝ) → Matrix (Fin N) (Fin N) ℂ}
    {u : Ω → Matrix (Fin N) (Fin N) ℂ} {v : ι → ℝ} : 0 ≤ matrixError P Z Φ u v :=
  mul_nonneg (by positivity) (integral_nonneg fun _ => hsNormSq_nonneg _)

theorem integrable_matrix_difference {Z : Ω → ι × Fin D → ℝ}
    (hZ : MeasurePreserving Z P (stdNormalPi (ι × Fin D)))
    {Φ : (Fin D → ℝ) → Matrix (Fin N) (Fin N) ℂ}
    (hΦc : Continuous Φ) (hΦ : ∀ g, hsNormSq (Φ g) = N * ∑ a, (g a) ^ 2)
    {u : Ω → Matrix (Fin N) (Fin N) ℂ} (hu : ∀ i j, Measurable (fun ω => u ω i j))
    {M : ℝ} (hb : ∀ ω, hsNormSq (u ω) ≤ M) (v : ι → ℝ) :
    Integrable (fun ω => hsNormSq (u ω - Φ (colorGaussianVec D v (Z ω)))) P := by
  let G := fun ω => Φ (colorGaussianVec D v (Z ω))
  have hGc : Continuous (colorGaussianVec D v) := by unfold colorGaussianVec; fun_prop
  have hm (i j : Fin N) : Measurable fun ω => G ω i j := by
    have hc : Continuous fun z => Φ (colorGaussianVec D v z) i j :=
      (continuous_apply j).comp ((continuous_apply i).comp (hΦc.comp hGc))
    exact hc.measurable.comp hZ.measurable
  have hA : Integrable (fun ω => gaussianHalfNormSq D (colorGaussianVec D v (Z ω))) P :=
    hZ.integrable_comp_of_integrable (integrable_gaussianHalfNormSq D v)
  have hmeas := measurable_hsNormSq_of_entries (fun i j => (hu i j).sub (hm i j))
  refine ((integrable_const (2 * M)).add (hA.const_mul (4 * (N : ℝ)))).mono'
    hmeas.aestronglyMeasurable (Filter.Eventually.of_forall fun ω => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (hsNormSq_nonneg _)]
  refine (hsNormSq_sub_le_two_mul_add _ _).trans ?_
  simp only [Pi.add_apply, hΦ, gaussianHalfNormSq]
  linarith only [hb ω]

omit [IsProbabilityMeasure P] in
theorem transported_integral {α : Type} [MeasurableSpace α] {Q : Measure α}
    {Z : Ω → α} (hZ : MeasurePreserving Z P Q) {f : α → ℝ} (hf : Integrable f Q) :
    (∫ ω, f (Z ω) ∂P) = ∫ z, f z ∂Q := by
  rw [← hZ.map_eq] at hf ⊢
  exact (integral_map hZ.aemeasurable hf.aestronglyMeasurable).symm

/-- Changing the Gaussian rows costs their squared Euclidean distance times
the number of colours. No independence of the Wilson sample and the noise
is assumed. -/
theorem matrixError_change (hN : 1 ≤ N) {Z : Ω → ι × Fin D → ℝ}
    (hZ : MeasurePreserving Z P (stdNormalPi (ι × Fin D)))
    {Φ : (Fin D → ℝ) → Matrix (Fin N) (Fin N) ℂ}
    (hΦc : Continuous Φ) (hΦ : ∀ g, hsNormSq (Φ g) = N * ∑ a, (g a) ^ 2)
    (hsub : ∀ g f, Φ g - Φ f = Φ (g - f))
    {u : Ω → Matrix (Fin N) (Fin N) ℂ} (hu : ∀ i j, Measurable (fun ω => u ω i j))
    {M : ℝ} (hb : ∀ ω, hsNormSq (u ω) ≤ M) (v w : ι → ℝ) :
    matrixError P Z Φ u w ≤ 2 * matrixError P Z Φ u v +
      2 * (D : ℝ) * ∑ k, (v k - w k) ^ 2 := by
  let f := fun (r : ι → ℝ) (ω : Ω) => Φ (colorGaussianVec D r (Z ω))
  let a := fun z => gaussianHalfNormSq D (colorGaussianVec D (v - w) z)
  have hi := integrable_gaussianHalfNormSq D (v - w)
  have ha : Integrable (fun ω => a (Z ω)) P := hZ.integrable_comp_of_integrable hi
  have hnorm (ω : Ω) : hsNormSq (f v ω - f w ω) = 2 * N * a (Z ω) := by
    have hcg : colorGaussianVec D (v - w) (Z ω) =
        colorGaussianVec D v (Z ω) - colorGaussianVec D w (Z ω) := by
      ext
      simp only [colorGaussianVec, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]
    unfold f a gaussianHalfNormSq
    rw [hsub, ← hcg, hΦ]
    ring
  have hiw := integrable_matrix_difference hZ hΦc hΦ hu hb w
  have hiv := integrable_matrix_difference hZ hΦc hΦ hu hb v
  have hle : (∫ ω, hsNormSq (u ω - f w ω) ∂P) ≤
      ∫ ω, 2 * hsNormSq (u ω - f v ω) + (4 * N) * a (Z ω) ∂P := by
    apply integral_mono hiw ((hiv.const_mul 2).add (ha.const_mul (4 * N)))
    intro ω
    have h := hsNormSq_sub_le_two_mul_add (u ω - f v ω) (f w ω - f v ω)
    rw [sub_sub_sub_cancel_right] at h
    have hnorm' : hsNormSq (f w ω - f v ω) = hsNormSq (f v ω - f w ω) := by
      rw [← neg_sub, hsNormSq_neg]
    rw [hnorm', hnorm] at h
    change hsNormSq (u ω - f w ω) ≤ 2 * hsNormSq (u ω - f v ω) + (4 * N) * a (Z ω)
    linarith only [h]
  rw [integral_add (hiv.const_mul 2) (ha.const_mul (4 * N)),
    integral_const_mul, integral_const_mul, transported_integral hZ hi,
    integral_gaussianHalfNormSq] at hle
  have hN' : 0 < (N : ℝ) := Nat.cast_pos.mpr hN
  change 1 / (N : ℝ) * (∫ ω, hsNormSq (u ω - f w ω) ∂P) ≤
    2 * (1 / (N : ℝ) * (∫ ω, hsNormSq (u ω - f v ω) ∂P)) +
      2 * (D : ℝ) * ∑ k, (v k - w k) ^ 2
  simp only [Pi.sub_apply] at hle
  field_simp
  linarith only [hle]

end TruthMines.YangMills4DPlaquetteCorrelationLength.Mesoscopic
