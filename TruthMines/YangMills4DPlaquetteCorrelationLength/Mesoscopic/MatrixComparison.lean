module

public import TruthMines.YangMills4DPlaquetteCorrelationLength.Mesoscopic.ScalarComparison
public import TruthMines.YangMills4DPlaquetteCorrelationLength.GaussianMomentsAndWick

/-!
# Upper Wick estimate from a Gaussian curvature coupling

Young’s inequality converts the mean squared matrix error into a
one-sided product estimate using a tail bound for the original energies.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.YangMills4DPlaquetteCorrelationLength.Mesoscopic

open MeasureTheory Filter
open scoped Topology

open TruthMines.Core

variable {N D : ℕ} {ι Ω : Type} [Fintype ι] [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P]

private theorem young_energy (hN : 1 ≤ N) (U G : Matrix (Fin N) (Fin N) ℂ)
    {s : ℝ} (hs : 0 < s) (hs1 : s ≤ 1) :
    let X := (1 / (2 * (N : ℝ))) * hsNormSq U
    let A := (1 / (2 * (N : ℝ))) * hsNormSq G
    let d := ((1 / (N : ℝ)) * hsNormSq (U - G)) / s
    X ≤ (1 + s) * A + d ∧ A ≤ X + s * A + d := by
  intro X A d
  let g := (1 / (N : ℝ)) * hsNormSq G
  let e := (1 / (N : ℝ)) * hsNormSq (U - G)
  have hg : 0 ≤ g := mul_nonneg (by positivity) (hsNormSq_nonneg _)
  have he : 0 ≤ e := mul_nonneg (by positivity) (hsNormSq_nonneg _)
  have hgd : g = 2 * A := by unfold g A; ring
  have hed : e = s * d := by
    change e = s * (e / s)
    field_simp
  have hsd : e ≤ d := hed.trans_le (mul_le_of_le_one_left (div_nonneg he hs.le) hs1)
  have hy : Real.sqrt g * Real.sqrt e ≤ s * A + d / 2 := by
    have hsq := sq_nonneg (s * Real.sqrt g - Real.sqrt e)
    have haux : 0 ≤ s ^ 2 * g - 2 * s * (Real.sqrt g * Real.sqrt e) + e := by
      rw [sub_sq, mul_pow, Real.sq_sqrt hg, Real.sq_sqrt he] at hsq
      linarith only [hsq]
    rw [hgd, hed] at haux ⊢
    apply le_of_mul_le_mul_left _ hs
    linarith only [haux]
  have he2 : (1 / (2 * (N : ℝ))) * hsNormSq (U - G) = e / 2 := by unfold e; ring
  obtain ⟨h₁, h₂⟩ := scaled_hsNormSq_comparison hN U G
  change A - X ≤ Real.sqrt g * Real.sqrt e at h₁
  rw [he2] at h₂
  change X ≤ A + Real.sqrt g * Real.sqrt e + e / 2 at h₂
  constructor <;> linarith only [h₁, h₂, hy, hsd, he]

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

private theorem integrable_matrix_difference {Z : Ω → ι × Fin D → ℝ}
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

private theorem coupled_energy
    (hN : 1 ≤ N) {Z : Ω → ι × Fin D → ℝ}
    (hZ : MeasurePreserving Z P (stdNormalPi (ι × Fin D)))
    {Φ : (Fin D → ℝ) → Matrix (Fin N) (Fin N) ℂ}
    (hΦ : ∀ g, hsNormSq (Φ g) = N * ∑ a, (g a) ^ 2)
    {u : Ω → Matrix (Fin N) (Fin N) ℂ} (hu : ∀ i j, Measurable (fun ω => u ω i j))
    (hΦc : Continuous Φ) {v : ι → ℝ} (hv : ∑ i, (v i) ^ 2 ≤ 1)
    {β s t : ℝ} (hs : 0 < s) (hs1 : s ≤ 1) (hb : ∀ ω, hsNormSq (u ω) ≤ 4 * N * β)
    (herr : (1 / (N : ℝ)) * (∫ ω, hsNormSq (u ω - Φ (colorGaussianVec D v (Z ω))) ∂P) ≤
      t * s) :
    let X := fun ω => (1 / (2 * (N : ℝ))) * hsNormSq (u ω)
    let A := fun ω => gaussianHalfNormSq D (colorGaussianVec D v (Z ω))
    let d := fun ω => ((1 / (N : ℝ)) * hsNormSq (u ω - Φ (colorGaussianVec D v (Z ω)))) / s
    (∀ ω, 0 ≤ X ω) ∧ (∀ ω, X ω ≤ 2 * β) ∧ (∀ ω, 0 ≤ A ω) ∧ (∀ ω, 0 ≤ d ω) ∧
      (∀ ω, X ω ≤ (1 + s) * A ω + d ω) ∧ (∀ ω, A ω ≤ X ω + s * A ω + d ω) ∧
      Integrable X P ∧ Integrable A P ∧ Integrable d P ∧
      (∫ ω, A ω ∂P) ≤ D ∧ (∫ ω, d ω ∂P) ≤ t := by
  intro X A d
  have hn : 0 < (N : ℝ) := Nat.cast_pos.mpr hN
  let G := fun ω => Φ (colorGaussianVec D v (Z ω))
  have hga (ω : Ω) : (1 / (2 * (N : ℝ))) * hsNormSq (G ω) = A ω := by
    unfold G A gaussianHalfNormSq
    rw [hΦ]
    field_simp
  have hx (ω : Ω) : 0 ≤ X ω := mul_nonneg (by positivity) (hsNormSq_nonneg _)
  have hxb (ω : Ω) : X ω ≤ 2 * β := by
    unfold X
    rw [one_div, inv_mul_le_iff₀ (by positivity : 0 < 2 * (N : ℝ))]
    linarith only [hb ω]
  have ha (ω : Ω) : 0 ≤ A ω := by
    rw [← hga]
    exact mul_nonneg (by positivity) (hsNormSq_nonneg _)
  have hd (ω : Ω) : 0 ≤ d ω :=
    div_nonneg (mul_nonneg (by positivity) (hsNormSq_nonneg _)) hs.le
  have hy (ω : Ω) : X ω ≤ (1 + s) * A ω + d ω ∧ A ω ≤ X ω + s * A ω + d ω := by
    rw [← hga]
    exact young_energy hN _ _ hs hs1
  have hix : Integrable X P := by
    refine Integrable.of_bound (measurable_const.mul
      (measurable_hsNormSq_of_entries hu)).aestronglyMeasurable (2 * β) (Filter.Eventually.of_forall ?_)
    intro ω
    rw [Real.norm_eq_abs, abs_of_nonneg (hx ω)]
    exact hxb ω
  have hia : Integrable A P :=
    hZ.integrable_comp_of_integrable (integrable_gaussianHalfNormSq D v)
  refine ⟨hx, hxb, ha, hd, fun ω => (hy ω).1, fun ω => (hy ω).2, hix, hia, ?_, ?_, ?_⟩
  · exact ((integrable_matrix_difference hZ hΦc hΦ hu hb v).const_mul
      (1 / (N : ℝ))).div_const s
  · have hi := integrable_gaussianHalfNormSq D v
    have hm := hi.aestronglyMeasurable
    change (∫ ω, gaussianHalfNormSq D (colorGaussianVec D v (Z ω)) ∂P) ≤ D
    rw [← hZ.map_eq] at hm
    rw [← integral_map hZ.aemeasurable hm, hZ.map_eq, integral_gaussianHalfNormSq]
    have hD : 0 ≤ (D : ℝ) := Nat.cast_nonneg _
    nlinarith
  · unfold d
    rw [integral_div, integral_const_mul, div_le_iff₀ hs]
    exact herr

omit [IsProbabilityMeasure P] in
private theorem transported_integral {α : Type} [MeasurableSpace α] {Q : Measure α}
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

/-- First absolute moment of the energy discrepancy, in terms of the
matrix discrepancy. This form can be averaged across the whole box. -/
theorem energy_l1 (hN : 1 ≤ N) {Z : Ω → ι × Fin D → ℝ}
    (hZ : MeasurePreserving Z P (stdNormalPi (ι × Fin D)))
    {Φ : (Fin D → ℝ) → Matrix (Fin N) (Fin N) ℂ}
    (hΦc : Continuous Φ) (hΦ : ∀ g, hsNormSq (Φ g) = N * ∑ a, (g a) ^ 2)
    {u : Ω → Matrix (Fin N) (Fin N) ℂ} (hu : ∀ i j, Measurable (fun ω => u ω i j))
    {M s : ℝ} (hb : ∀ ω, hsNormSq (u ω) ≤ M)
    {v : ι → ℝ} (hv : ∑ k, (v k) ^ 2 ≤ 1) (hs : 0 < s) (hs1 : s ≤ 1) :
    (∫ ω, |1 / (2 * (N : ℝ)) * hsNormSq (u ω) -
      gaussianHalfNormSq D (colorGaussianVec D v (Z ω))| ∂P) ≤
        s * D + matrixError P Z Φ u v / s := by
  let a := fun z => gaussianHalfNormSq D (colorGaussianVec D v z)
  let f := fun ω => Φ (colorGaussianVec D v (Z ω))
  have hN' : 0 < (N : ℝ) := Nat.cast_pos.mpr hN
  have hi := integrable_gaussianHalfNormSq D v
  have ha : Integrable (fun ω => a (Z ω)) P := hZ.integrable_comp_of_integrable hi
  have hd := ((integrable_matrix_difference hZ hΦc hΦ hu hb v).const_mul
    (1 / (N : ℝ))).div_const s
  refine (integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => abs_nonneg _)
    ((ha.const_mul s).add hd) (Filter.Eventually.of_forall fun ω => ?_)).trans ?_
  · change |1 / (2 * (N : ℝ)) * hsNormSq (u ω) - a (Z ω)| ≤
      s * a (Z ω) + (1 / (N : ℝ)) * hsNormSq (u ω - f ω) / s
    have he : a (Z ω) = 1 / (2 * (N : ℝ)) * hsNormSq (f ω) := by
      unfold f a gaussianHalfNormSq
      rw [hΦ]
      field_simp
    rw [he, abs_le]
    obtain ⟨h₁, h₂⟩ := young_energy hN (u ω) (f ω) hs hs1
    constructor <;> linarith only [h₁, h₂]
  · simp only [Pi.add_apply]
    rw [integral_add (ha.const_mul s) hd, integral_const_mul, integral_div, integral_const_mul]
    unfold a
    rw [transported_integral hZ hi, integral_gaussianHalfNormSq]
    apply add_le_add_left
    apply mul_le_mul_of_nonneg_left _ hs.le
    have hD : (0 : ℝ) ≤ D := Nat.cast_nonneg _
    nlinarith only [hD, mul_le_mul_of_nonneg_left hv hD]

/-- The opposite direction to the existing lower Wick estimate. Only the
actual observations need a tail bound. The Gaussian inputs may be correlated
with the errors of the matrix coupling. -/
theorem wick_upper (hN : 1 ≤ N) {Z : Ω → ι × Fin D → ℝ}
    (hZ : MeasurePreserving Z P (stdNormalPi (ι × Fin D)))
    {Φ : (Fin D → ℝ) → Matrix (Fin N) (Fin N) ℂ}
    (hΦc : Continuous Φ) (hΦ : ∀ g, hsNormSq (Φ g) = N * ∑ a, (g a) ^ 2)
    {u w : Ω → Matrix (Fin N) (Fin N) ℂ}
    (hu : ∀ i j, Measurable (fun ω => u ω i j)) (hw : ∀ i j, Measurable (fun ω => w ω i j))
    {β s t K H : ℝ} (hs : 0 < s) (hs1 : s ≤ 1) (ht : t ≤ s) (hK : 0 ≤ K)
    (hbu : ∀ ω, hsNormSq (u ω) ≤ 4 * N * β)
    (hbw : ∀ ω, hsNormSq (w ω) ≤ 4 * N * β)
    {v z : ι → ℝ} (hv : ∑ i, (v i) ^ 2 ≤ 1) (hz : ∑ i, (z i) ^ 2 ≤ 1)
    (herru : (1 / (N : ℝ)) * (∫ ω, hsNormSq (u ω - Φ (colorGaussianVec D v (Z ω))) ∂P) ≤ t * s)
    (herrw : (1 / (N : ℝ)) * (∫ ω, hsNormSq (w ω - Φ (colorGaussianVec D z (Z ω))) ∂P) ≤ t * s) :
    let X := fun ω => (1 / (2 * (N : ℝ))) * hsNormSq (u ω)
    let Y := fun ω => (1 / (2 * (N : ℝ))) * hsNormSq (w ω)
    (∫ ω, Real.exp (X ω) ∂P) ≤ H → (∫ ω, Real.exp (Y ω) ∂P) ≤ H →
    (∫ ω, X ω * Y ω ∂P) - (∫ ω, X ω ∂P) * (∫ ω, Y ω ∂P) ≤
      ((D : ℝ) / 2) * (∑ i, v i * z i) ^ 2 +
        5 * ((D : ℝ) + 1) ^ 2 * s + 2 * K * t + (2 * β) ^ 2 * Real.exp (-K) * (2 * H) := by
  intro X Y hHX hHY
  let A := fun ω => gaussianHalfNormSq D (colorGaussianVec D v (Z ω))
  let B := fun ω => gaussianHalfNormSq D (colorGaussianVec D z (Z ω))
  obtain ⟨hx, hxm, ha, hd, hXA, hAX, hix, hia, hid, hma, hmd⟩ :=
    coupled_energy hN hZ hΦ hu hΦc hv hs hs1 hbu herru
  obtain ⟨hy, hym, hb, he, hYB, hBY, hiy, hib, hie, hmb, hme⟩ :=
    coupled_energy hN hZ hΦ hw hΦc hz hs hs1 hbw herrw
  have hmX : Measurable X := measurable_const.mul (measurable_hsNormSq_of_entries hu)
  have hmY : Measurable Y := measurable_const.mul (measurable_hsNormSq_of_entries hw)
  have hiXY : Integrable (fun ω => X ω * Y ω) P := by
    refine Integrable.of_bound (hmX.mul hmY).aestronglyMeasurable ((2 * β) ^ 2)
      (Filter.Eventually.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hx ω) (hy ω)), sq]
    exact mul_le_mul (hxm ω) (hym ω) (hy ω) ((hx ω).trans (hxm ω))
  have hiExp {f : Ω → ℝ} (h : Measurable f) (hm : ∀ ω, f ω ≤ 2 * β) :
      Integrable (fun ω => Real.exp (f ω)) P := by
    refine Integrable.of_bound (Real.continuous_exp.measurable.comp h).aestronglyMeasurable
      (Real.exp (2 * β)) (Filter.Eventually.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_exp.mpr (hm ω)
  have hiAB : Integrable (fun ω => A ω * B ω) P :=
    hZ.integrable_comp_of_integrable (integrable_gaussianHalfNormSq_mul D v z)
  have hcov : (∫ ω, A ω * B ω ∂P) - (∫ ω, A ω ∂P) * (∫ ω, B ω ∂P) =
      ((D : ℝ) / 2) * (∑ i, v i * z i) ^ 2 := by
    unfold A B
    rw [transported_integral hZ (integrable_gaussianHalfNormSq_mul D v z),
      transported_integral hZ (integrable_gaussianHalfNormSq D v),
      transported_integral hZ (integrable_gaussianHalfNormSq D z)]
    exact cov_gaussianHalfNormSq_eq_wick D v z
  have hmAB : (∫ ω, A ω * B ω ∂P) ≤ ((D : ℝ) + 1) ^ 2 := by
    have h1 : (∑ i, v i * z i) ^ 2 ≤ 1 := by
      apply (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ v z).trans
      exact (mul_le_mul hv hz (Finset.sum_nonneg fun i _ => sq_nonneg _) zero_le_one).trans
        (by norm_num)
    have hD : 0 ≤ (D : ℝ) := Nat.cast_nonneg _
    have hm : (∫ ω, A ω ∂P) * (∫ ω, B ω ∂P) ≤ D * (D : ℝ) :=
      mul_le_mul hma hmb (integral_nonneg hb) hD
    linarith only [hcov, hm, hD, mul_le_mul_of_nonneg_left h1 (div_nonneg hD (by norm_num : (0 : ℝ) ≤ 2))]
  rw [← hcov]
  exact covariance_upper hs.le hs1 ht hK (Nat.cast_nonneg D) hix hiy hiXY hia hib hiAB hid hie
    (hiExp hmX hxm) (hiExp hmY hym) hx hy ha hb hd he hxm hym hXA hYB hAX hBY hma hmb hmAB
    hmd hme hHX hHY

end TruthMines.YangMills4DPlaquetteCorrelationLength.Mesoscopic
