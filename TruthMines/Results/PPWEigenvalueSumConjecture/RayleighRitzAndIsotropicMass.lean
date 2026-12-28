module

public import TruthMines.Results.DirichletEigenvalueRatioBounds.BesselZeroRatio
public import TruthMines.Results.DirichletEigenvalueRatioBounds.YangInequality

/-!
# Isotropic-Mass Hersch–Rayleigh–Ritz Trace Reduction and Ground-State Jacobi Identity

This module establishes the variational foundation for the resolution of the planar
Payne–Pólya–Weinberger (PPW) eigenvalue sum conjecture

$$\frac{\lambda_2(\Omega) + \lambda_3(\Omega)}{\lambda_1(\Omega)} \le
  2 \, \frac{j_{1,1}^2}{j_{0,1}^2}$$

on an arbitrary bounded open planar domain `Ω ⊂ ℝ²`:

1. **`MemH1Zero.mul_contDiff`**: On any bounded `Ω ⊂ ℝ²`, multiplying `u ∈ H^1_0(Ω)` by an
   arbitrary `C¹(ℝ²)` function `f : Plane → ℝ` yields `f u ∈ H^1_0(Ω)` with weak gradient
   `u ∇f + f ∇u`.
2. **`DirichletFirst3Spectrum.rayleigh_lam2`**: The weak variational characterization of `λ₂(Ω)`
   on `u₁^⊥ ∩ H^1_0(Ω)`, deduced directly from `rayleigh_lam3_general` at `τ = λ₂`.
3. **`DirichletFirst3Spectrum.lam2_add_lam3_le_trace_of_isotropic_mass`**: Given any pair of
   `u₁`-orthogonal trial functions `ψ₁, ψ₂ ∈ H^1_0(Ω)` with isotropic `L²` Gram matrix `M · I₂`
   (`M > 0`), an explicit orthogonal rotation in `span{ψ₁, ψ₂}` makes the second vector
   `L²`-orthogonal to `u₂` while preserving `u₁`-orthogonality, both `L²` norms, and the Dirichlet
   energy trace, yielding `λ₂ + λ₃ ≤ (∫ |∇ψ₁|² + ∫ |∇ψ₂|²) / M`.
4. **`DirichletFirst3Spectrum.jacobi_energy_contDiff`**: The ground-state Jacobi identity
   `∫ |∇(f u₁)|² - λ₁ ∫ (f u₁)² = ∫ |∇f|² u₁²` for every `f ∈ C¹(ℝ²)`.
5. **`DirichletFirst3Spectrum.ppw_sum_ratio_le_of_isotropic_contDiff_trial`** and
   **`DirichletFirst3Spectrum.ppw_disk_sum_le_of_isotropic_contDiff_trial`**: Combines the
   isotropic-mass rotation and the Jacobi identity to reduce `(λ₂ + λ₃) / λ₁ ≤ 2 j_{1,1}² / j_{0,1}²`
   to the nonnegativity of the quadratic trial deficit
   `((j_{1,1}² - j_{0,1}²) / j_{0,1}²) λ₁ G - ∫ (|∇f₁|² + |∇f₂|²) u₁² ≥ 0`.
-/


@[expose] public section

set_option autoImplicit false

open scoped Topology
open Filter MeasureTheory ContinuousLinearMap
open TruthMines.DirichletEigenvalueRatioBounds

namespace TruthMines.PPWEigenvalueSumConjecture

noncomputable section

/-! ### `C¹(ℝ²)` multipliers on `H^1_0(Ω)` for bounded `Ω` -/

lemma continuous_planeGrad_fst {f : Plane → ℝ} (hf : ContDiff ℝ 1 f) :
    Continuous (fun p : Plane => (planeGrad f p).1) := by
  simpa [planeGrad] using (hf.continuous_fderiv one_ne_zero).clm_apply continuous_const

lemma continuous_planeGrad_snd {f : Plane → ℝ} (hf : ContDiff ℝ 1 f) :
    Continuous (fun p : Plane => (planeGrad f p).2) := by
  simpa [planeGrad] using (hf.continuous_fderiv one_ne_zero).clm_apply continuous_const

/-- Any `C¹(ℝ²)` function and its partial derivatives are uniformly bounded on a bounded set
`Ω ⊂ ℝ²`. -/
lemma contDiff_bound_on_bounded {Ω : Set Plane} (hbdd : Bornology.IsBounded Ω)
    {f : Plane → ℝ} (hf : ContDiff ℝ 1 f) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ p ∈ Ω,
      |f p| ≤ M ∧ |(planeGrad f p).1| ≤ M ∧ |(planeGrad f p).2| ≤ M := by
  obtain ⟨R, hR⟩ := hbdd.subset_closedBall (0 : Plane)
  let K : Set Plane := Metric.closedBall (0 : Plane) R
  have hK : IsCompact K := isCompact_closedBall (0 : Plane) R
  let g : Plane → ℝ := fun p =>
    max |f p| (max |(planeGrad f p).1| |(planeGrad f p).2|)
  have hg : Continuous g :=
    hf.continuous.abs.max
      ((continuous_planeGrad_fst hf).abs.max (continuous_planeGrad_snd hf).abs)
  obtain ⟨M₀, hM₀⟩ := hK.bddAbove_image hg.continuousOn
  refine ⟨max M₀ 0, le_max_right _ _, fun p hp => ?_⟩
  have hgp : g p ≤ max M₀ 0 := (hM₀ ⟨p, hR hp, rfl⟩).trans (le_max_left _ _)
  have h1 : |f p| ≤ g p := le_max_left _ _
  have h23 : max |(planeGrad f p).1| |(planeGrad f p).2| ≤ g p := le_max_right _ _
  exact ⟨h1.trans hgp, (le_max_left _ _).trans (h23.trans hgp),
    (le_max_right _ _).trans (h23.trans hgp)⟩

/-- Product weak gradient `(u ∂₁f + f ∂₁u, u ∂₂f + f ∂₂u)` of `f · u`. -/
def mulWeakGrad (f : Plane → ℝ) (u : Plane → ℝ) (du : Plane → Plane) (p : Plane) : Plane :=
  (u p * (planeGrad f p).1 + f p * (du p).1,
   u p * (planeGrad f p).2 + f p * (du p).2)

/-- On a bounded domain `Ω ⊂ ℝ²`, multiplying `u ∈ H^1_0(Ω)` by any `f ∈ C¹(ℝ²)` yields
`f · u ∈ H^1_0(Ω)` with weak gradient `mulWeakGrad f u du`. -/
theorem memH1Zero_mul_contDiff {Ω : Set Plane} (hbdd : Bornology.IsBounded Ω)
    {u : Plane → ℝ} {du : Plane → Plane} (hu : MemH1Zero Ω u du)
    {f : Plane → ℝ} (hf : ContDiff ℝ 1 f) :
    MemH1Zero Ω (fun p => f p * u p) (mulWeakGrad f u du) := by
  obtain ⟨M, hM0, hM⟩ := contDiff_bound_on_bounded hbdd hf
  rcases hu.approx with ⟨φ, hφ, hv, hg1, hg2⟩
  have hcf : AEStronglyMeasurable f volume := hf.continuous.aestronglyMeasurable
  have hcg1 : AEStronglyMeasurable (fun p => (planeGrad f p).1) volume :=
    (continuous_planeGrad_fst hf).aestronglyMeasurable
  have hcg2 : AEStronglyMeasurable (fun p => (planeGrad f p).2) volume :=
    (continuous_planeGrad_snd hf).aestronglyMeasurable
  have sq_diff_int {a b : Plane → ℝ}
      (ham : AEStronglyMeasurable a volume) (hbm : AEStronglyMeasurable b volume)
      (ha : Integrable (fun p => (a p) ^ 2)) (hb : Integrable (fun p => (b p) ^ 2)) :
      Integrable (fun p => (a p - b p) ^ 2) := by
    refine ((ha.const_mul 2).add (hb.const_mul 2)).mono' ((ham.sub hbm).pow 2)
      (ae_of_all _ (fun p => ?_))
    simp only [Pi.add_apply]
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    nlinarith [sq_nonneg (a p + b p)]
  have hint_fu : Integrable (fun p => (f p * u p) ^ 2) := by
    refine (hu.integrable_sq.const_mul (M ^ 2)).mono'
      ((hcf.mul hu.aestronglyMeasurable_val).pow 2)
      (ae_of_all _ (fun p => ?_))
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    by_cases hp : p ∈ Ω
    · have h1 := pow_le_pow_left₀ (abs_nonneg _) (hM p hp).1 2
      rw [sq_abs] at h1
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
    · rw [(hu.zero_outside p hp).1]
      simp
  have hint_g1 : Integrable (fun p => ((mulWeakGrad f u du p).1) ^ 2) := by
    refine ((hu.integrable_sq.const_mul (2 * M ^ 2)).add
      (hu.integrable_grad_fst_sq.const_mul (2 * M ^ 2))).mono'
      (((hu.aestronglyMeasurable_val.mul hcg1).add
        (hcf.mul hu.aestronglyMeasurable_grad_fst)).pow 2)
      (ae_of_all _ (fun p => ?_))
    simp only [Pi.add_apply, mulWeakGrad]
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    by_cases hp : p ∈ Ω
    · obtain ⟨hfm, hg1m, _⟩ := hM p hp
      have hf2 : (f p) ^ 2 ≤ M ^ 2 := by
        have h := pow_le_pow_left₀ (abs_nonneg _) hfm 2; rwa [sq_abs] at h
      have hg12 : ((planeGrad f p).1) ^ 2 ≤ M ^ 2 := by
        have h := pow_le_pow_left₀ (abs_nonneg _) hg1m 2; rwa [sq_abs] at h
      have hA : (u p * (planeGrad f p).1) ^ 2 ≤ M ^ 2 * (u p) ^ 2 := by
        rw [mul_pow, mul_comm ((u p) ^ 2)]
        exact mul_le_mul_of_nonneg_right hg12 (sq_nonneg _)
      have hB : (f p * (du p).1) ^ 2 ≤ M ^ 2 * ((du p).1) ^ 2 := by
        rw [mul_pow]
        exact mul_le_mul_of_nonneg_right hf2 (sq_nonneg _)
      nlinarith [sq_nonneg (u p * (planeGrad f p).1 - f p * (du p).1)]
    · obtain ⟨hu0, hdu0⟩ := hu.zero_outside p hp
      simp [hu0, hdu0]
  have hint_g2 : Integrable (fun p => ((mulWeakGrad f u du p).2) ^ 2) := by
    refine ((hu.integrable_sq.const_mul (2 * M ^ 2)).add
      (hu.integrable_grad_snd_sq.const_mul (2 * M ^ 2))).mono'
      (((hu.aestronglyMeasurable_val.mul hcg2).add
        (hcf.mul hu.aestronglyMeasurable_grad_snd)).pow 2)
      (ae_of_all _ (fun p => ?_))
    simp only [Pi.add_apply, mulWeakGrad]
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    by_cases hp : p ∈ Ω
    · obtain ⟨hfm, _, hg2m⟩ := hM p hp
      have hf2 : (f p) ^ 2 ≤ M ^ 2 := by
        have h := pow_le_pow_left₀ (abs_nonneg _) hfm 2; rwa [sq_abs] at h
      have hg22 : ((planeGrad f p).2) ^ 2 ≤ M ^ 2 := by
        have h := pow_le_pow_left₀ (abs_nonneg _) hg2m 2; rwa [sq_abs] at h
      have hA : (u p * (planeGrad f p).2) ^ 2 ≤ M ^ 2 * (u p) ^ 2 := by
        rw [mul_pow, mul_comm ((u p) ^ 2)]
        exact mul_le_mul_of_nonneg_right hg22 (sq_nonneg _)
      have hB : (f p * (du p).2) ^ 2 ≤ M ^ 2 * ((du p).2) ^ 2 := by
        rw [mul_pow]
        exact mul_le_mul_of_nonneg_right hf2 (sq_nonneg _)
      nlinarith [sq_nonneg (u p * (planeGrad f p).2 - f p * (du p).2)]
    · obtain ⟨hu0, hdu0⟩ := hu.zero_outside p hp
      simp [hu0, hdu0]
  have htest_n (n : ℕ) : IsTestFunction Ω (fun q => f q * φ n q) := by
    refine ⟨hf.mul (hφ n).1, (hφ n).2.1.mul_left, ?_⟩
    exact tsupport_mul_subset_right.trans (hφ n).2.2
  refine
    { aestronglyMeasurable_val := hcf.mul hu.aestronglyMeasurable_val
      aestronglyMeasurable_grad_fst :=
        (hu.aestronglyMeasurable_val.mul hcg1).add (hcf.mul hu.aestronglyMeasurable_grad_fst)
      aestronglyMeasurable_grad_snd :=
        (hu.aestronglyMeasurable_val.mul hcg2).add (hcf.mul hu.aestronglyMeasurable_grad_snd)
      integrable_sq := hint_fu
      integrable_grad_fst_sq := hint_g1
      integrable_grad_snd_sq := hint_g2
      zero_outside := fun p hp => by
        obtain ⟨hu0, hdu0⟩ := hu.zero_outside p hp
        simp [mulWeakGrad, hu0, hdu0]
      approx := ⟨fun n p => f p * φ n p, htest_n, ?_, ?_, ?_⟩ }
  · have hup : Tendsto (fun n => M ^ 2 * ∫ p : Plane, (φ n p - u p) ^ 2) atTop (𝓝 0) := by
      simpa using hv.const_mul (M ^ 2)
    refine squeeze_zero (fun _ => integral_nonneg (fun _ => sq_nonneg _)) (fun n => ?_) hup
    have hiu := sq_diff_int (hφ n).1.continuous.aestronglyMeasurable hu.aestronglyMeasurable_val
      (hφ n).integrable_sq hu.integrable_sq
    have hifu := sq_diff_int (htest_n n).1.continuous.aestronglyMeasurable
      (hcf.mul hu.aestronglyMeasurable_val) (htest_n n).integrable_sq hint_fu
    rw [← integral_const_mul]
    refine integral_mono hifu (hiu.const_mul (M ^ 2)) (fun p => ?_)
    dsimp only
    by_cases hp : p ∈ Ω
    · have hf2 : (f p) ^ 2 ≤ M ^ 2 := by
        have h := pow_le_pow_left₀ (abs_nonneg _) (hM p hp).1 2; rwa [sq_abs] at h
      have heq : (f p * φ n p - f p * u p) ^ 2 = (f p) ^ 2 * (φ n p - u p) ^ 2 := by ring
      rw [heq]
      exact mul_le_mul_of_nonneg_right hf2 (sq_nonneg _)
    · rw [((hφ n).zero_outside hp).1, (hu.zero_outside p hp).1]
      simp
  · have hup :
        Tendsto (fun n => 2 * M ^ 2 * (∫ p : Plane, (φ n p - u p) ^ 2) +
          2 * M ^ 2 * (∫ p : Plane, ((planeGrad (φ n) p).1 - (du p).1) ^ 2)) atTop (𝓝 0) := by
      simpa using (hv.const_mul (2 * M ^ 2)).add (hg1.const_mul (2 * M ^ 2))
    refine squeeze_zero (fun _ => integral_nonneg (fun _ => sq_nonneg _)) (fun n => ?_) hup
    have hiu := sq_diff_int (hφ n).1.continuous.aestronglyMeasurable hu.aestronglyMeasurable_val
      (hφ n).integrable_sq hu.integrable_sq
    have hig : Integrable (fun p => ((planeGrad (φ n) p).1 - (du p).1) ^ 2) :=
      sq_diff_int ((hφ n).continuous_fderiv_apply (1, 0)).aestronglyMeasurable
        hu.aestronglyMeasurable_grad_fst ((hφ n).integrable_fderiv_sq (1, 0))
        hu.integrable_grad_fst_sq
    have hilhs := sq_diff_int ((htest_n n).continuous_fderiv_apply (1, 0)).aestronglyMeasurable
      ((hu.aestronglyMeasurable_val.mul hcg1).add (hcf.mul hu.aestronglyMeasurable_grad_fst))
      ((htest_n n).integrable_fderiv_sq (1, 0)) hint_g1
    rw [← integral_const_mul, ← integral_const_mul,
      ← integral_add (hiu.const_mul (2 * M ^ 2)) (hig.const_mul (2 * M ^ 2))]
    refine integral_mono hilhs
      ((hiu.const_mul (2 * M ^ 2)).add (hig.const_mul (2 * M ^ 2))) (fun p => ?_)
    dsimp only [mulWeakGrad]
    have hprod :
        (planeGrad (fun q => f q * φ n q) p).1 =
          φ n p * (planeGrad f p).1 + f p * (planeGrad (φ n) p).1 := by
      change fderiv ℝ (f * φ n) p (1, 0) = _
      rw [fderiv_mul (hf.differentiable one_ne_zero p) ((hφ n).1.differentiable one_ne_zero p)]
      simp only [add_apply, smul_apply, smul_eq_mul, planeGrad]
      ring
    rw [hprod]
    by_cases hp : p ∈ Ω
    · obtain ⟨hfm, hg1m, _⟩ := hM p hp
      have hf2 : (f p) ^ 2 ≤ M ^ 2 := by
        have h := pow_le_pow_left₀ (abs_nonneg _) hfm 2; rwa [sq_abs] at h
      have hg12 : ((planeGrad f p).1) ^ 2 ≤ M ^ 2 := by
        have h := pow_le_pow_left₀ (abs_nonneg _) hg1m 2; rwa [sq_abs] at h
      have hA : ((φ n p - u p) * (planeGrad f p).1) ^ 2 ≤ M ^ 2 * (φ n p - u p) ^ 2 := by
        rw [mul_pow, mul_comm ((φ n p - u p) ^ 2)]
        exact mul_le_mul_of_nonneg_right hg12 (sq_nonneg _)
      have hB : (f p * ((planeGrad (φ n) p).1 - (du p).1)) ^ 2 ≤
          M ^ 2 * ((planeGrad (φ n) p).1 - (du p).1) ^ 2 := by
        rw [mul_pow]
        exact mul_le_mul_of_nonneg_right hf2 (sq_nonneg _)
      nlinarith [sq_nonneg ((φ n p - u p) * (planeGrad f p).1 -
        f p * ((planeGrad (φ n) p).1 - (du p).1))]
    · obtain ⟨hu0, hdu0⟩ := hu.zero_outside p hp
      obtain ⟨hφ0, hdφ0⟩ := (hφ n).zero_outside hp
      simp [hu0, hdu0, hφ0, hdφ0]
  · have hup :
        Tendsto (fun n => 2 * M ^ 2 * (∫ p : Plane, (φ n p - u p) ^ 2) +
          2 * M ^ 2 * (∫ p : Plane, ((planeGrad (φ n) p).2 - (du p).2) ^ 2)) atTop (𝓝 0) := by
      simpa using (hv.const_mul (2 * M ^ 2)).add (hg2.const_mul (2 * M ^ 2))
    refine squeeze_zero (fun _ => integral_nonneg (fun _ => sq_nonneg _)) (fun n => ?_) hup
    have hiu := sq_diff_int (hφ n).1.continuous.aestronglyMeasurable hu.aestronglyMeasurable_val
      (hφ n).integrable_sq hu.integrable_sq
    have hig : Integrable (fun p => ((planeGrad (φ n) p).2 - (du p).2) ^ 2) :=
      sq_diff_int ((hφ n).continuous_fderiv_apply (0, 1)).aestronglyMeasurable
        hu.aestronglyMeasurable_grad_snd ((hφ n).integrable_fderiv_sq (0, 1))
        hu.integrable_grad_snd_sq
    have hilhs := sq_diff_int ((htest_n n).continuous_fderiv_apply (0, 1)).aestronglyMeasurable
      ((hu.aestronglyMeasurable_val.mul hcg2).add (hcf.mul hu.aestronglyMeasurable_grad_snd))
      ((htest_n n).integrable_fderiv_sq (0, 1)) hint_g2
    rw [← integral_const_mul, ← integral_const_mul,
      ← integral_add (hiu.const_mul (2 * M ^ 2)) (hig.const_mul (2 * M ^ 2))]
    refine integral_mono hilhs
      ((hiu.const_mul (2 * M ^ 2)).add (hig.const_mul (2 * M ^ 2))) (fun p => ?_)
    dsimp only [mulWeakGrad]
    have hprod :
        (planeGrad (fun q => f q * φ n q) p).2 =
          φ n p * (planeGrad f p).2 + f p * (planeGrad (φ n) p).2 := by
      change fderiv ℝ (f * φ n) p (0, 1) = _
      rw [fderiv_mul (hf.differentiable one_ne_zero p) ((hφ n).1.differentiable one_ne_zero p)]
      simp only [add_apply, smul_apply, smul_eq_mul, planeGrad]
      ring
    rw [hprod]
    by_cases hp : p ∈ Ω
    · obtain ⟨hfm, _, hg2m⟩ := hM p hp
      have hf2 : (f p) ^ 2 ≤ M ^ 2 := by
        have h := pow_le_pow_left₀ (abs_nonneg _) hfm 2; rwa [sq_abs] at h
      have hg22 : ((planeGrad f p).2) ^ 2 ≤ M ^ 2 := by
        have h := pow_le_pow_left₀ (abs_nonneg _) hg2m 2; rwa [sq_abs] at h
      have hA : ((φ n p - u p) * (planeGrad f p).2) ^ 2 ≤ M ^ 2 * (φ n p - u p) ^ 2 := by
        rw [mul_pow, mul_comm ((φ n p - u p) ^ 2)]
        exact mul_le_mul_of_nonneg_right hg22 (sq_nonneg _)
      have hB : (f p * ((planeGrad (φ n) p).2 - (du p).2)) ^ 2 ≤
          M ^ 2 * ((planeGrad (φ n) p).2 - (du p).2) ^ 2 := by
        rw [mul_pow]
        exact mul_le_mul_of_nonneg_right hf2 (sq_nonneg _)
      nlinarith [sq_nonneg ((φ n p - u p) * (planeGrad f p).2 -
        f p * ((planeGrad (φ n) p).2 - (du p).2))]
    · obtain ⟨hu0, hdu0⟩ := hu.zero_outside p hp
      obtain ⟨hφ0, hdφ0⟩ := (hφ n).zero_outside hp
      simp [hu0, hdu0, hφ0, hdφ0]

/-! ### Variational `λ₂` inequality, 2D isotropic-mass rotation, and Jacobi identity -/

/-- Algebraic 2D orthogonal rotation lemma: for any `(α, β) ∈ ℝ²`, there exist `(c, s)` with
`c² + s² = 1` and `-s α + c β = 0`. -/
lemma exists_unit_rot_annihilating (α β : ℝ) :
    ∃ c s : ℝ, c ^ 2 + s ^ 2 = 1 ∧ -s * α + c * β = 0 := by
  by_cases h0 : α ^ 2 + β ^ 2 = 0
  · have hα : α = 0 := by nlinarith [sq_nonneg α, sq_nonneg β]
    have hβ : β = 0 := by nlinarith [sq_nonneg α, sq_nonneg β]
    refine ⟨1, 0, by norm_num, ?_⟩
    simp [hα, hβ]
  · have hpos : 0 < α ^ 2 + β ^ 2 := lt_of_le_of_ne (by positivity) (Ne.symm h0)
    let r : ℝ := Real.sqrt (α ^ 2 + β ^ 2)
    have hr_pos : 0 < r := Real.sqrt_pos.mpr hpos
    have hr_ne : r ≠ 0 := ne_of_gt hr_pos
    have hr_sq : r ^ 2 = α ^ 2 + β ^ 2 := Real.sq_sqrt hpos.le
    refine ⟨α / r, β / r, ?_, ?_⟩
    · field_simp [hr_ne]
      linarith [hr_sq]
    · field_simp [hr_ne]
      ring

section Spectrum

variable {Ω : Set Plane} (S : DirichletFirst3Spectrum Ω)

/-- Variational Rayleigh–Ritz inequality for `λ₂`: every `φ ∈ H^1_0(Ω)` with `∫ φ u₁ = 0`
satisfies `λ₂ ∫ φ² ≤ ∫ |∇φ|²`. Deduced directly from `S.rayleigh_lam3_general` at `τ = λ₂`. -/
theorem rayleigh_lam2 {φ : Plane → ℝ} {dφ : Plane → Plane}
    (hφ : MemH1Zero Ω φ dφ) (horth1 : ∫ p : Plane, φ p * S.u1 p = 0) :
    S.lam2 * ∫ p : Plane, (φ p) ^ 2 ≤ ∫ p : Plane, euclidDot (dφ p) (dφ p) := by
  have hgen := S.rayleigh_lam3_general hφ S.lam2_le_lam3
  rw [horth1] at hgen
  linarith

/-- **Isotropic-Mass Hersch–Rayleigh–Ritz Trace Theorem**:
If `(ψ₁, dψ₁), (ψ₂, dψ₂) ∈ H^1_0(Ω)` are `L²`-orthogonal to `u₁` and have isotropic `L²` Gram
matrix `M · I₂` (`∫ ψ₁² = M`, `∫ ψ₂² = M`, `∫ ψ₁ ψ₂ = 0`, `M > 0`), then
`λ₂ + λ₃ ≤ (∫ |∇ψ₁|² + ∫ |∇ψ₂|²) / M`. -/
theorem lam2_add_lam3_le_trace_of_isotropic_mass
    {ψ₁ ψ₂ : Plane → ℝ} {dψ₁ dψ₂ : Plane → Plane}
    (hψ₁ : MemH1Zero Ω ψ₁ dψ₁) (hψ₂ : MemH1Zero Ω ψ₂ dψ₂)
    (horth₁ : ∫ p : Plane, ψ₁ p * S.u1 p = 0)
    (horth₂ : ∫ p : Plane, ψ₂ p * S.u1 p = 0)
    {M : ℝ} (hM : 0 < M)
    (hnorm₁ : ∫ p : Plane, (ψ₁ p) ^ 2 = M)
    (hnorm₂ : ∫ p : Plane, (ψ₂ p) ^ 2 = M)
    (hgram₁₂ : ∫ p : Plane, ψ₁ p * ψ₂ p = 0) :
    S.lam2 + S.lam3 ≤
      ((∫ p : Plane, euclidDot (dψ₁ p) (dψ₁ p)) +
       (∫ p : Plane, euclidDot (dψ₂ p) (dψ₂ p))) / M := by
  obtain ⟨c, s, hcs, hann⟩ := exists_unit_rot_annihilating
    (∫ p : Plane, ψ₁ p * S.u2 p) (∫ p : Plane, ψ₂ p * S.u2 p)
  let φ₁ : Plane → ℝ := fun p => c * ψ₁ p + s * ψ₂ p
  let dφ₁ : Plane → Plane :=
    fun p => (c * (dψ₁ p).1 + s * (dψ₂ p).1, c * (dψ₁ p).2 + s * (dψ₂ p).2)
  let φ₂ : Plane → ℝ := fun p => (-s) * ψ₁ p + c * ψ₂ p
  let dφ₂ : Plane → Plane :=
    fun p => ((-s) * (dψ₁ p).1 + c * (dψ₂ p).1, (-s) * (dψ₁ p).2 + c * (dψ₂ p).2)
  have hφ₁ : MemH1Zero Ω φ₁ dφ₁ := (hψ₁.smul c).add (hψ₂.smul s)
  have hφ₂ : MemH1Zero Ω φ₂ dφ₂ := (hψ₁.smul (-s)).add (hψ₂.smul c)
  have hi_1u1 : Integrable (fun p => ψ₁ p * S.u1 p) := hψ₁.integrable_mul S.memH1_u1
  have hi_2u1 : Integrable (fun p => ψ₂ p * S.u1 p) := hψ₂.integrable_mul S.memH1_u1
  have hi_1u2 : Integrable (fun p => ψ₁ p * S.u2 p) := hψ₁.integrable_mul S.memH1_u2
  have hi_2u2 : Integrable (fun p => ψ₂ p * S.u2 p) := hψ₂.integrable_mul S.memH1_u2
  have hi_12 : Integrable (fun p => ψ₁ p * ψ₂ p) := hψ₁.integrable_mul hψ₂
  have hφ₁_u1 : ∫ p : Plane, φ₁ p * S.u1 p = 0 := by
    have heq : (fun p : Plane => φ₁ p * S.u1 p) =
        fun p => c * (ψ₁ p * S.u1 p) + s * (ψ₂ p * S.u1 p) := by
      ext p; dsimp only [φ₁]; ring
    rw [heq, integral_add_fn (hi_1u1.const_mul c) (hi_2u1.const_mul s),
      integral_const_mul, integral_const_mul, horth₁, horth₂]
    ring
  have hφ₂_u1 : ∫ p : Plane, φ₂ p * S.u1 p = 0 := by
    have heq : (fun p : Plane => φ₂ p * S.u1 p) =
        fun p => (-s) * (ψ₁ p * S.u1 p) + c * (ψ₂ p * S.u1 p) := by
      ext p; dsimp only [φ₂]; ring
    rw [heq, integral_add_fn (hi_1u1.const_mul (-s)) (hi_2u1.const_mul c),
      integral_const_mul, integral_const_mul, horth₁, horth₂]
    ring
  have hφ₂_u2 : ∫ p : Plane, φ₂ p * S.u2 p = 0 := by
    have heq : (fun p : Plane => φ₂ p * S.u2 p) =
        fun p => (-s) * (ψ₁ p * S.u2 p) + c * (ψ₂ p * S.u2 p) := by
      ext p; dsimp only [φ₂]; ring
    rw [heq, integral_add_fn (hi_1u2.const_mul (-s)) (hi_2u2.const_mul c),
      integral_const_mul, integral_const_mul]
    linarith [hann]
  have hφ₁_sq : ∫ p : Plane, (φ₁ p) ^ 2 = M := by
    have heq : (fun p : Plane => (φ₁ p) ^ 2) =
        fun p => (c ^ 2 * (ψ₁ p) ^ 2 + s ^ 2 * (ψ₂ p) ^ 2) + (2 * c * s) * (ψ₁ p * ψ₂ p) := by
      ext p; dsimp only [φ₁]; ring
    rw [heq,
      integral_add_fn
        (integrable_add_fn (hψ₁.integrable_sq.const_mul (c ^ 2))
          (hψ₂.integrable_sq.const_mul (s ^ 2)))
        (hi_12.const_mul (2 * c * s)),
      integral_add_fn (hψ₁.integrable_sq.const_mul (c ^ 2))
        (hψ₂.integrable_sq.const_mul (s ^ 2)),
      integral_const_mul, integral_const_mul, integral_const_mul,
      hnorm₁, hnorm₂, hgram₁₂]
    nlinarith [hcs]
  have hφ₂_sq : ∫ p : Plane, (φ₂ p) ^ 2 = M := by
    have heq : (fun p : Plane => (φ₂ p) ^ 2) =
        fun p => (s ^ 2 * (ψ₁ p) ^ 2 + c ^ 2 * (ψ₂ p) ^ 2) + (-2 * c * s) * (ψ₁ p * ψ₂ p) := by
      ext p; dsimp only [φ₂]; ring
    rw [heq,
      integral_add_fn
        (integrable_add_fn (hψ₁.integrable_sq.const_mul (s ^ 2))
          (hψ₂.integrable_sq.const_mul (c ^ 2)))
        (hi_12.const_mul (-2 * c * s)),
      integral_add_fn (hψ₁.integrable_sq.const_mul (s ^ 2))
        (hψ₂.integrable_sq.const_mul (c ^ 2)),
      integral_const_mul, integral_const_mul, integral_const_mul,
      hnorm₁, hnorm₂, hgram₁₂]
    nlinarith [hcs]
  have hrr2 : S.lam2 * M ≤ ∫ p : Plane, euclidDot (dφ₁ p) (dφ₁ p) := by
    rw [← hφ₁_sq]
    exact rayleigh_lam2 S hφ₁ hφ₁_u1
  have hrr3 : S.lam3 * M ≤ ∫ p : Plane, euclidDot (dφ₂ p) (dφ₂ p) := by
    rw [← hφ₂_sq]
    exact S.rayleigh_lam3 φ₂ dφ₂ hφ₂ hφ₂_u1 hφ₂_u2
  have htrace :
      (∫ p : Plane, euclidDot (dφ₁ p) (dφ₁ p)) + (∫ p : Plane, euclidDot (dφ₂ p) (dφ₂ p)) =
      (∫ p : Plane, euclidDot (dψ₁ p) (dψ₁ p)) + (∫ p : Plane, euclidDot (dψ₂ p) (dψ₂ p)) := by
    have hi_d1 : Integrable (fun p => euclidDot (dψ₁ p) (dψ₁ p)) :=
      hψ₁.integrable_grad_dot hψ₁
    have hi_d2 : Integrable (fun p => euclidDot (dψ₂ p) (dψ₂ p)) :=
      hψ₂.integrable_grad_dot hψ₂
    have hi_f1 : Integrable (fun p => euclidDot (dφ₁ p) (dφ₁ p)) :=
      hφ₁.integrable_grad_dot hφ₁
    have hi_f2 : Integrable (fun p => euclidDot (dφ₂ p) (dφ₂ p)) :=
      hφ₂.integrable_grad_dot hφ₂
    rw [← integral_add_fn hi_f1 hi_f2, ← integral_add_fn hi_d1 hi_d2]
    congr 1
    ext p
    dsimp only [dφ₁, dφ₂, euclidDot]
    calc
      (c * (dψ₁ p).1 + s * (dψ₂ p).1) * (c * (dψ₁ p).1 + s * (dψ₂ p).1) +
          (c * (dψ₁ p).2 + s * (dψ₂ p).2) * (c * (dψ₁ p).2 + s * (dψ₂ p).2) +
        ((-s * (dψ₁ p).1 + c * (dψ₂ p).1) * (-s * (dψ₁ p).1 + c * (dψ₂ p).1) +
          (-s * (dψ₁ p).2 + c * (dψ₂ p).2) * (-s * (dψ₁ p).2 + c * (dψ₂ p).2))
        = (c ^ 2 + s ^ 2) * (((dψ₁ p).1 ^ 2 + (dψ₁ p).2 ^ 2) +
            ((dψ₂ p).1 ^ 2 + (dψ₂ p).2 ^ 2)) := by ring
      _ = ((dψ₁ p).1 * (dψ₁ p).1 + (dψ₁ p).2 * (dψ₁ p).2) +
            ((dψ₂ p).1 * (dψ₂ p).1 + (dψ₂ p).2 * (dψ₂ p).2) := by
          rw [hcs]; ring
  rw [le_div_iff₀ hM]
  linarith [hrr2, hrr3, htrace]

lemma planeGrad_sq_fn {f : Plane → ℝ} (hf : ContDiff ℝ 1 f) (p : Plane) :
    planeGrad (fun q => f q * f q) p =
      (2 * f p * (planeGrad f p).1, 2 * f p * (planeGrad f p).2) := by
  have hdf := hf.differentiable one_ne_zero p
  have h1 : fderiv ℝ (f * f) p (1, 0) = 2 * f p * (planeGrad f p).1 := by
    rw [fderiv_mul hdf hdf]
    simp only [add_apply, smul_apply, smul_eq_mul, planeGrad]
    ring
  have h2 : fderiv ℝ (f * f) p (0, 1) = 2 * f p * (planeGrad f p).2 := by
    rw [fderiv_mul hdf hdf]
    simp only [add_apply, smul_apply, smul_eq_mul, planeGrad]
    ring
  exact Prod.ext h1 h2

/-- **Ground-State Jacobi Identity** for `C¹(ℝ²)` multipliers on `H^1_0(Ω)`:
for every `f ∈ C¹(ℝ²)`, testing the weak eigenfunction equation `-Δu₁ = λ₁ u₁` against `f² u₁`
gives `∫ |∇(f u₁)|² - λ₁ ∫ (f u₁)² = ∫ |∇f|² u₁²`. -/
theorem jacobi_energy_contDiff {f : Plane → ℝ} (hf : ContDiff ℝ 1 f) :
    (∫ p : Plane, euclidDot (mulWeakGrad f S.u1 S.du1 p) (mulWeakGrad f S.u1 S.du1 p)) -
      S.lam1 * (∫ p : Plane, (f p * S.u1 p) ^ 2) =
      ∫ p : Plane, euclidDot (planeGrad f p) (planeGrad f p) * (S.u1 p) ^ 2 := by
  have hψ : MemH1Zero Ω (fun p => f p * S.u1 p) (mulWeakGrad f S.u1 S.du1) :=
    memH1Zero_mul_contDiff S.isBounded_domain S.memH1_u1 hf
  have hf2 : ContDiff ℝ 1 (fun q => f q * f q) := hf.mul hf
  have hη : MemH1Zero Ω (fun p => (f p * f p) * S.u1 p)
      (mulWeakGrad (fun q => f q * f q) S.u1 S.du1) :=
    memH1Zero_mul_contDiff S.isBounded_domain S.memH1_u1 hf2
  have hweak := S.weak_eigen_u1 (fun p => (f p * f p) * S.u1 p)
    (mulWeakGrad (fun q => f q * f q) S.u1 S.du1) hη
  have hrhs_eq :
      (fun p : Plane => S.u1 p * ((f p * f p) * S.u1 p)) =
        fun p => (f p * S.u1 p) ^ 2 := by
    ext p; ring
  rw [hrhs_eq] at hweak
  have hi_ψ : Integrable (fun p =>
      euclidDot (mulWeakGrad f S.u1 S.du1 p) (mulWeakGrad f S.u1 S.du1 p)) :=
    hψ.integrable_grad_dot hψ
  have hi_cross : Integrable (fun p =>
      euclidDot (S.du1 p) (mulWeakGrad (fun q => f q * f q) S.u1 S.du1 p)) :=
    S.memH1_u1.integrable_grad_dot hη
  rw [← hweak, ← integral_sub_fn hi_ψ hi_cross]
  congr 1
  ext p
  have hpg := planeGrad_sq_fn hf p
  have hpg1 : (planeGrad (fun q => f q * f q) p).1 = 2 * f p * (planeGrad f p).1 :=
    congrArg Prod.fst hpg
  have hpg2 : (planeGrad (fun q => f q * f q) p).2 = 2 * f p * (planeGrad f p).2 :=
    congrArg Prod.snd hpg
  dsimp only [mulWeakGrad, euclidDot]
  rw [hpg1, hpg2]
  ring

/-- **General Isotropic-Mass Trial Reduction**:
If `f₁, f₂ ∈ C¹(ℝ²)` have `u₁²`-weighted mean zero, isotropic `u₁²`-weighted covariance
`(G / 2) I₂` (`G > 0`), and `∫ (|∇f₁|² + |∇f₂|²) u₁² ≤ (K - 1) λ₁ G`, then
`(λ₂ + λ₃) / λ₁ ≤ 2 K`. -/
theorem ppw_sum_ratio_le_of_isotropic_contDiff_trial
    {f₁ f₂ : Plane → ℝ} (hf₁ : ContDiff ℝ 1 f₁) (hf₂ : ContDiff ℝ 1 f₂)
    {G K : ℝ} (hG : 0 < G)
    (hmean₁ : ∫ p : Plane, f₁ p * (S.u1 p) ^ 2 = 0)
    (hmean₂ : ∫ p : Plane, f₂ p * (S.u1 p) ^ 2 = 0)
    (hmass₁ : ∫ p : Plane, (f₁ p) ^ 2 * (S.u1 p) ^ 2 = G / 2)
    (hmass₂ : ∫ p : Plane, (f₂ p) ^ 2 * (S.u1 p) ^ 2 = G / 2)
    (hmass₁₂ : ∫ p : Plane, (f₁ p * f₂ p) * (S.u1 p) ^ 2 = 0)
    (hdeficit :
      (∫ p : Plane,
        (euclidDot (planeGrad f₁ p) (planeGrad f₁ p) +
         euclidDot (planeGrad f₂ p) (planeGrad f₂ p)) * (S.u1 p) ^ 2) ≤
        (K - 1) * S.lam1 * G) :
    (S.lam2 + S.lam3) / S.lam1 ≤ 2 * K := by
  have hψ₁ : MemH1Zero Ω (fun p => f₁ p * S.u1 p) (mulWeakGrad f₁ S.u1 S.du1) :=
    memH1Zero_mul_contDiff S.isBounded_domain S.memH1_u1 hf₁
  have hψ₂ : MemH1Zero Ω (fun p => f₂ p * S.u1 p) (mulWeakGrad f₂ S.u1 S.du1) :=
    memH1Zero_mul_contDiff S.isBounded_domain S.memH1_u1 hf₂
  have horth₁ : ∫ p : Plane, (f₁ p * S.u1 p) * S.u1 p = 0 := by
    have heq : (fun p : Plane => (f₁ p * S.u1 p) * S.u1 p) =
        fun p => f₁ p * (S.u1 p) ^ 2 := by ext p; ring
    rw [heq, hmean₁]
  have horth₂ : ∫ p : Plane, (f₂ p * S.u1 p) * S.u1 p = 0 := by
    have heq : (fun p : Plane => (f₂ p * S.u1 p) * S.u1 p) =
        fun p => f₂ p * (S.u1 p) ^ 2 := by ext p; ring
    rw [heq, hmean₂]
  have hnorm₁ : ∫ p : Plane, (f₁ p * S.u1 p) ^ 2 = G / 2 := by
    have heq : (fun p : Plane => (f₁ p * S.u1 p) ^ 2) =
        fun p => (f₁ p) ^ 2 * (S.u1 p) ^ 2 := by ext p; ring
    rw [heq, hmass₁]
  have hnorm₂ : ∫ p : Plane, (f₂ p * S.u1 p) ^ 2 = G / 2 := by
    have heq : (fun p : Plane => (f₂ p * S.u1 p) ^ 2) =
        fun p => (f₂ p) ^ 2 * (S.u1 p) ^ 2 := by ext p; ring
    rw [heq, hmass₂]
  have hgram₁₂ : ∫ p : Plane, (f₁ p * S.u1 p) * (f₂ p * S.u1 p) = 0 := by
    have heq : (fun p : Plane => (f₁ p * S.u1 p) * (f₂ p * S.u1 p)) =
        fun p => (f₁ p * f₂ p) * (S.u1 p) ^ 2 := by ext p; ring
    rw [heq, hmass₁₂]
  have htrace := lam2_add_lam3_le_trace_of_isotropic_mass S hψ₁ hψ₂ horth₁ horth₂
    (half_pos hG) hnorm₁ hnorm₂ hgram₁₂
  have hjac₁ := jacobi_energy_contDiff S hf₁
  have hjac₂ := jacobi_energy_contDiff S hf₂
  rw [hnorm₁] at hjac₁
  rw [hnorm₂] at hjac₂
  have hi_j1 : Integrable (fun p => euclidDot (planeGrad f₁ p) (planeGrad f₁ p) * (S.u1 p) ^ 2) := by
    have heq : (fun p : Plane => euclidDot (planeGrad f₁ p) (planeGrad f₁ p) * (S.u1 p) ^ 2) =
        fun p => euclidDot (mulWeakGrad f₁ S.u1 S.du1 p) (mulWeakGrad f₁ S.u1 S.du1 p) -
          euclidDot (S.du1 p) (mulWeakGrad (fun q => f₁ q * f₁ q) S.u1 S.du1 p) := by
      ext p
      have hpg := planeGrad_sq_fn hf₁ p
      dsimp only [mulWeakGrad, euclidDot]
      rw [congrArg Prod.fst hpg, congrArg Prod.snd hpg]
      ring
    rw [heq]
    exact (hψ₁.integrable_grad_dot hψ₁).sub
      (S.memH1_u1.integrable_grad_dot
        (memH1Zero_mul_contDiff S.isBounded_domain S.memH1_u1 (hf₁.mul hf₁)))
  have hi_j2 : Integrable (fun p => euclidDot (planeGrad f₂ p) (planeGrad f₂ p) * (S.u1 p) ^ 2) := by
    have heq : (fun p : Plane => euclidDot (planeGrad f₂ p) (planeGrad f₂ p) * (S.u1 p) ^ 2) =
        fun p => euclidDot (mulWeakGrad f₂ S.u1 S.du1 p) (mulWeakGrad f₂ S.u1 S.du1 p) -
          euclidDot (S.du1 p) (mulWeakGrad (fun q => f₂ q * f₂ q) S.u1 S.du1 p) := by
      ext p
      have hpg := planeGrad_sq_fn hf₂ p
      dsimp only [mulWeakGrad, euclidDot]
      rw [congrArg Prod.fst hpg, congrArg Prod.snd hpg]
      ring
    rw [heq]
    exact (hψ₂.integrable_grad_dot hψ₂).sub
      (S.memH1_u1.integrable_grad_dot
        (memH1Zero_mul_contDiff S.isBounded_domain S.memH1_u1 (hf₂.mul hf₂)))
  have hsum_jac :
      (∫ p : Plane, euclidDot (planeGrad f₁ p) (planeGrad f₁ p) * (S.u1 p) ^ 2) +
      (∫ p : Plane, euclidDot (planeGrad f₂ p) (planeGrad f₂ p) * (S.u1 p) ^ 2) =
      ∫ p : Plane,
        (euclidDot (planeGrad f₁ p) (planeGrad f₁ p) +
         euclidDot (planeGrad f₂ p) (planeGrad f₂ p)) * (S.u1 p) ^ 2 := by
    rw [← integral_add_fn hi_j1 hi_j2]
    congr 1
    ext p
    ring
  have henergy_le :
      (∫ p : Plane, euclidDot (mulWeakGrad f₁ S.u1 S.du1 p) (mulWeakGrad f₁ S.u1 S.du1 p)) +
      (∫ p : Plane, euclidDot (mulWeakGrad f₂ S.u1 S.du1 p) (mulWeakGrad f₂ S.u1 S.du1 p)) ≤
      K * S.lam1 * G := by
    linarith [hjac₁, hjac₂, hsum_jac, hdeficit]
  have hlam23 : S.lam2 + S.lam3 ≤ 2 * K * S.lam1 := by
    have hdiv :
        ((∫ p : Plane, euclidDot (mulWeakGrad f₁ S.u1 S.du1 p) (mulWeakGrad f₁ S.u1 S.du1 p)) +
         (∫ p : Plane, euclidDot (mulWeakGrad f₂ S.u1 S.du1 p) (mulWeakGrad f₂ S.u1 S.du1 p))) /
          (G / 2) ≤ 2 * K * S.lam1 := by
      rw [div_le_iff₀ (half_pos hG)]
      linarith [henergy_le]
    exact htrace.trans hdiv
  rw [div_le_iff₀ S.lam1_pos]
  linarith [hlam23]

/-- **Disk-Sharp PPW Sum Reduction**: specialization of
`ppw_sum_ratio_le_of_isotropic_contDiff_trial` to `K = ashbaughBenguriaConstant = (j_{1,1} / j_{0,1})²`,
reducing `(λ₂ + λ₃) / λ₁ ≤ 2 (j_{1,1} / j_{0,1})²` to
`∫ (|∇f₁|² + |∇f₂|²) u₁² ≤ ((j_{1,1}² - j_{0,1}²) / j_{0,1}²) λ₁ G`. -/
theorem ppw_disk_sum_le_of_isotropic_contDiff_trial
    {f₁ f₂ : Plane → ℝ} (hf₁ : ContDiff ℝ 1 f₁) (hf₂ : ContDiff ℝ 1 f₂)
    {G : ℝ} (hG : 0 < G)
    (hmean₁ : ∫ p : Plane, f₁ p * (S.u1 p) ^ 2 = 0)
    (hmean₂ : ∫ p : Plane, f₂ p * (S.u1 p) ^ 2 = 0)
    (hmass₁ : ∫ p : Plane, (f₁ p) ^ 2 * (S.u1 p) ^ 2 = G / 2)
    (hmass₂ : ∫ p : Plane, (f₂ p) ^ 2 * (S.u1 p) ^ 2 = G / 2)
    (hmass₁₂ : ∫ p : Plane, (f₁ p * f₂ p) * (S.u1 p) ^ 2 = 0)
    (hdeficit :
      (∫ p : Plane,
        (euclidDot (planeGrad f₁ p) (planeGrad f₁ p) +
         euclidDot (planeGrad f₂ p) (planeGrad f₂ p)) * (S.u1 p) ^ 2) ≤
        ((firstZeroBesselJ1 ^ 2 - firstZeroBesselJ0 ^ 2) / firstZeroBesselJ0 ^ 2) * S.lam1 * G) :
    (S.lam2 + S.lam3) / S.lam1 ≤ 2 * ashbaughBenguriaConstant := by
  refine ppw_sum_ratio_le_of_isotropic_contDiff_trial S hf₁ hf₂ hG
    hmean₁ hmean₂ hmass₁ hmass₂ hmass₁₂ ?_
  have hj0_ne : firstZeroBesselJ0 ≠ 0 := ne_of_gt firstZeroBesselJ0_mem_and_bounds.1
  have hK :
      ashbaughBenguriaConstant - 1 =
        (firstZeroBesselJ1 ^ 2 - firstZeroBesselJ0 ^ 2) / firstZeroBesselJ0 ^ 2 := by
    unfold ashbaughBenguriaConstant
    field_simp [hj0_ne]
  rwa [hK]

end Spectrum

end

end TruthMines.PPWEigenvalueSumConjecture
