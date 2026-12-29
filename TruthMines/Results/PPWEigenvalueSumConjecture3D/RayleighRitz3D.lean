module

public import TruthMines.Results.ThreeDimDirichletEigenvalueRatios.BesselZeroRatio3D
public import TruthMines.Results.ThreeDimDirichletEigenvalueRatios.YangInequalities3D

/-!
# Three-Dimensional Isotropic-Mass Rayleigh–Ritz Trace Reduction and Ground-State Jacobi Identity

This module establishes the variational foundation for the three-dimensional
Payne–Pólya–Weinberger (PPW) eigenvalue sum conjecture

$$\frac{\lambda_2(\Omega) + \lambda_3(\Omega) + \lambda_4(\Omega)}{\lambda_1(\Omega)} \le
  3 \, \frac{j_{3/2, 1}^2}{j_{1/2, 1}^2} = \frac{3 \, j_{3/2, 1}^2}{\pi^2}$$

on an arbitrary bounded open domain `Ω ⊂ ℝ³` equipped with `S : DirichletFirst4Spectrum3D Ω`:

1. **`memH1Zero3_mul_contDiff`**: On any bounded `Ω ⊂ ℝ³`, multiplying `u ∈ MemH1Zero3 Ω` by an
   arbitrary `C¹(ℝ³)` function `f : Space3 → ℝ` yields `f · u ∈ MemH1Zero3 Ω` with weak gradient
   `u ∇f + f ∇u`.
2. **`lam2_add_lam3_add_lam4_le_trace_of_isotropic_mass`**: Given three
   `u₁`-orthogonal trial functions `ψ₁, ψ₂, ψ₃ ∈ MemH1Zero3 Ω` with isotropic `3 × 3` `L²` Gram
   matrix `M · I₃` (`M > 0`), an explicit `O(3)` QR-flag rotation via
   `exists_qr_flag_orthonormal_triple3` aligns the rotated triple against `u₂` and `u₃` while
   preserving `u₁`-orthogonality, all three `L²` norms, and the Dirichlet energy trace, yielding
   `λ₂ + λ₃ + λ₄ ≤ (∫ |∇ψ₁|² + ∫ |∇ψ₂|² + ∫ |∇ψ₃|²) / M`.
3. **`jacobi_energy3_contDiff`**: The 3D ground-state Jacobi identity
   `∫ |∇(f u₁)|² - λ₁ ∫ (f u₁)² = ∫ |∇f|² u₁²` for every `f ∈ C¹(ℝ³)`.
4. **`ppw3d_ball_sum_le_of_isotropic_contDiff_trial`**: Combines the
   isotropic-mass 3D rotation and Jacobi identity to reduce
   `(λ₂ + λ₃ + λ₄) / λ₁ ≤ 3 ashbaughBenguriaConstant3D` to the quadratic trial energy bound
   `∫ (|∇f₁|² + |∇f₂|² + |∇f₃|²) u₁² ≤ ((j_{3/2,1}² - π²) / π²) λ₁ G`.
-/


@[expose] public section

set_option autoImplicit false

open scoped Topology
open Filter MeasureTheory ContinuousLinearMap
open TruthMines.ThreeDimDirichletEigenvalueRatios

namespace TruthMines.PPWEigenvalueSumConjecture3D

noncomputable section

/-! ### `C¹(ℝ³)` multipliers on `MemH1Zero3 Ω` for bounded `Ω ⊂ ℝ³` -/

lemma continuous_coord3_spaceGrad {f : Space3 → ℝ} (hf : ContDiff ℝ 1 f) (a : Fin 3) :
    Continuous (fun p : Space3 => coord3 a (spaceGrad f p)) := by
  have h : (fun p : Space3 => coord3 a (spaceGrad f p)) =
      fun p => fderiv ℝ f p (unitAxis3 a) := by
    ext p; exact coord3_spaceGrad f p a
  rw [h]
  exact (hf.continuous_fderiv one_ne_zero).clm_apply continuous_const

/-- Any `C¹(ℝ³)` function and its three partial derivatives are uniformly bounded on a bounded set
`Ω ⊂ ℝ³`. -/
lemma contDiff3_bound_on_bounded {Ω : Set Space3} (hbdd : Bornology.IsBounded Ω)
    {f : Space3 → ℝ} (hf : ContDiff ℝ 1 f) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ p ∈ Ω,
      |f p| ≤ M ∧ ∀ a : Fin 3, |coord3 a (spaceGrad f p)| ≤ M := by
  obtain ⟨R, hR⟩ := hbdd.subset_closedBall (zero3 : Space3)
  let K : Set Space3 := Metric.closedBall (zero3 : Space3) R
  have hK : IsCompact K := isCompact_closedBall (zero3 : Space3) R
  let a0 : Fin 3 := ⟨0, by decide⟩
  let a1 : Fin 3 := ⟨1, by decide⟩
  let a2 : Fin 3 := ⟨2, by decide⟩
  let g : Space3 → ℝ := fun p =>
    max |f p| (max |coord3 a0 (spaceGrad f p)|
      (max |coord3 a1 (spaceGrad f p)| |coord3 a2 (spaceGrad f p)|))
  have hg : Continuous g :=
    hf.continuous.abs.max
      ((continuous_coord3_spaceGrad hf a0).abs.max
        ((continuous_coord3_spaceGrad hf a1).abs.max
          (continuous_coord3_spaceGrad hf a2).abs))
  obtain ⟨M₀, hM₀⟩ := hK.bddAbove_image hg.continuousOn
  refine ⟨max M₀ 0, le_max_right _ _, fun p hp => ?_⟩
  have hgp : g p ≤ max M₀ 0 := (hM₀ ⟨p, hR hp, rfl⟩).trans (le_max_left _ _)
  have hf_le : |f p| ≤ max M₀ 0 := (le_max_left _ _).trans hgp
  have hgrad_le : max |coord3 a0 (spaceGrad f p)|
      (max |coord3 a1 (spaceGrad f p)| |coord3 a2 (spaceGrad f p)|) ≤ max M₀ 0 :=
    (le_max_right _ _).trans hgp
  refine ⟨hf_le, fun a => ?_⟩
  fin_cases a
  · exact (le_max_left _ _).trans hgrad_le
  · exact (le_max_left _ _).trans ((le_max_right _ _).trans hgrad_le)
  · exact (le_max_right _ _).trans ((le_max_right _ _).trans hgrad_le)

/-- Product weak gradient `u ∇f + f du` on `Space3`. -/
def mulWeakGrad3 (f : Space3 → ℝ) (u : Space3 → ℝ) (du : Space3 → Space3) (p : Space3) : Space3 :=
  (u p * (spaceGrad f p).1 + f p * (du p).1,
   u p * (spaceGrad f p).2.1 + f p * (du p).2.1,
   u p * (spaceGrad f p).2.2 + f p * (du p).2.2)

lemma coord3_mulWeakGrad3 (f u : Space3 → ℝ) (du : Space3 → Space3) (p : Space3) (a : Fin 3) :
    coord3 a (mulWeakGrad3 f u du p) =
      u p * coord3 a (spaceGrad f p) + f p * coord3 a (du p) := by
  fin_cases a <;> rfl

/-- On a bounded domain `Ω ⊂ ℝ³`, multiplying `u ∈ MemH1Zero3 Ω` by any `f ∈ C¹(ℝ³)` yields
`f · u ∈ MemH1Zero3 Ω` with weak gradient `mulWeakGrad3 f u du`. -/
theorem memH1Zero3_mul_contDiff {Ω : Set Space3} (hbdd : Bornology.IsBounded Ω)
    {u : Space3 → ℝ} {du : Space3 → Space3} (hu : MemH1Zero3 Ω u du)
    {f : Space3 → ℝ} (hf : ContDiff ℝ 1 f) :
    MemH1Zero3 Ω (fun p => f p * u p) (mulWeakGrad3 f u du) := by
  obtain ⟨M, _, hM⟩ := contDiff3_bound_on_bounded hbdd hf
  rcases hu.approx with ⟨φ, hφ, hv, hg⟩
  have hcf : AEStronglyMeasurable f volume := hf.continuous.aestronglyMeasurable
  have hcg (a : Fin 3) : AEStronglyMeasurable (fun p => coord3 a (spaceGrad f p)) volume :=
    (continuous_coord3_spaceGrad hf a).aestronglyMeasurable
  have sq_diff_int {g₁ g₂ : Space3 → ℝ}
      (ham : AEStronglyMeasurable g₁ volume) (hbm : AEStronglyMeasurable g₂ volume)
      (ha : Integrable (fun p => (g₁ p) ^ 2)) (hb : Integrable (fun p => (g₂ p) ^ 2)) :
      Integrable (fun p => (g₁ p - g₂ p) ^ 2) := by
    refine ((ha.const_mul 2).add (hb.const_mul 2)).mono' ((ham.sub hbm).pow 2)
      (ae_of_all _ (fun p => ?_))
    simp only [Pi.add_apply]
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    nlinarith [sq_nonneg (g₁ p + g₂ p)]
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
    · rw [(hu.zero_outside p hp).1]; simp
  have ham_g (a : Fin 3) :
      AEStronglyMeasurable (fun p => coord3 a (mulWeakGrad3 f u du p)) volume := by
    have heq : (fun p => coord3 a (mulWeakGrad3 f u du p)) =
        fun p => u p * coord3 a (spaceGrad f p) + f p * coord3 a (du p) := by
      ext p; exact coord3_mulWeakGrad3 f u du p a
    rw [heq]
    exact (hu.aestronglyMeasurable_val.mul (hcg a)).add (hcf.mul (hu.aestronglyMeasurable_grad a))
  have hint_g (a : Fin 3) :
      Integrable (fun p => (coord3 a (mulWeakGrad3 f u du p)) ^ 2) := by
    refine ((hu.integrable_sq.const_mul (2 * M ^ 2)).add
      ((hu.integrable_grad_sq a).const_mul (2 * M ^ 2))).mono'
      ((ham_g a).pow 2)
      (ae_of_all _ (fun p => ?_))
    simp only [Pi.add_apply, coord3_mulWeakGrad3]
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    by_cases hp : p ∈ Ω
    · have hf2 : (f p) ^ 2 ≤ M ^ 2 := by
        have h := pow_le_pow_left₀ (abs_nonneg _) (hM p hp).1 2; rwa [sq_abs] at h
      have hga2 : (coord3 a (spaceGrad f p)) ^ 2 ≤ M ^ 2 := by
        have h := pow_le_pow_left₀ (abs_nonneg _) ((hM p hp).2 a) 2; rwa [sq_abs] at h
      have hA : (u p * coord3 a (spaceGrad f p)) ^ 2 ≤ M ^ 2 * (u p) ^ 2 := by
        rw [mul_pow, mul_comm ((u p) ^ 2)]
        exact mul_le_mul_of_nonneg_right hga2 (sq_nonneg _)
      have hB : (f p * coord3 a (du p)) ^ 2 ≤ M ^ 2 * (coord3 a (du p)) ^ 2 := by
        rw [mul_pow]
        exact mul_le_mul_of_nonneg_right hf2 (sq_nonneg _)
      nlinarith [sq_nonneg (u p * coord3 a (spaceGrad f p) - f p * coord3 a (du p))]
    · obtain ⟨hu0, hdu0⟩ := hu.zero_outside p hp
      simp [hu0, hdu0]
  have htest_n (n : ℕ) : IsTestFunction3 Ω (fun q => f q * φ n q) :=
    ⟨hf.mul (hφ n).1, (hφ n).2.1.mul_left, tsupport_mul_subset_right.trans (hφ n).2.2⟩
  have htest_zero_out {ψ : Space3 → ℝ} (hψ : IsTestFunction3 Ω ψ) {p : Space3} (hp : p ∉ Ω) :
      ψ p = 0 ∧ ∀ a : Fin 3, coord3 a (spaceGrad ψ p) = 0 := by
    have hnot : p ∉ tsupport ψ := fun hmem => hp (hψ.2.2 hmem)
    have hp0 : ψ p = 0 := image_eq_zero_of_notMem_tsupport hnot
    refine ⟨hp0, fun a => ?_⟩
    rw [coord3_spaceGrad]
    have hev : ψ =ᶠ[𝓝 p] 0 := by
      filter_upwards [(isClosed_tsupport ψ).isOpen_compl.mem_nhds hnot] with q hq
      exact image_eq_zero_of_notMem_tsupport hq
    rw [hev.fderiv_eq]; simp
  refine
    { aestronglyMeasurable_val := hcf.mul hu.aestronglyMeasurable_val
      aestronglyMeasurable_grad := ham_g
      integrable_sq := hint_fu
      integrable_grad_sq := hint_g
      zero_outside := fun p hp => by
        obtain ⟨hu0, hdu0⟩ := hu.zero_outside p hp
        simp [mulWeakGrad3, zero3, hu0, hdu0]
      approx := ⟨fun n p => f p * φ n p, htest_n, ?_, ?_⟩ }
  · have hup : Tendsto (fun n => M ^ 2 * ∫ p : Space3, (φ n p - u p) ^ 2) atTop (𝓝 0) := by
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
    · rw [(htest_zero_out (hφ n) hp).1, (hu.zero_outside p hp).1]; simp
  · intro a
    have hup :
        Tendsto (fun n => 2 * M ^ 2 * (∫ p : Space3, (φ n p - u p) ^ 2) +
          2 * M ^ 2 * (∫ p : Space3,
            (coord3 a (spaceGrad (φ n) p) - coord3 a (du p)) ^ 2)) atTop (𝓝 0) := by
      simpa using (hv.const_mul (2 * M ^ 2)).add ((hg a).const_mul (2 * M ^ 2))
    refine squeeze_zero (fun _ => integral_nonneg (fun _ => sq_nonneg _)) (fun n => ?_) hup
    have hiu := sq_diff_int (hφ n).1.continuous.aestronglyMeasurable hu.aestronglyMeasurable_val
      (hφ n).integrable_sq hu.integrable_sq
    have hφa_meas : AEStronglyMeasurable (fun p => coord3 a (spaceGrad (φ n) p)) volume := by
      simpa [coord3_spaceGrad] using ((hφ n).continuous_fderiv_apply (unitAxis3 a)).aestronglyMeasurable
    have hφa_int : Integrable (fun p => (coord3 a (spaceGrad (φ n) p)) ^ 2) := by
      simpa [coord3_spaceGrad] using (hφ n).integrable_fderiv_sq (unitAxis3 a)
    have hta_meas : AEStronglyMeasurable (fun p => coord3 a (spaceGrad (fun q => f q * φ n q) p)) volume := by
      simpa [coord3_spaceGrad] using
        ((htest_n n).continuous_fderiv_apply (unitAxis3 a)).aestronglyMeasurable
    have hta_int : Integrable (fun p => (coord3 a (spaceGrad (fun q => f q * φ n q) p)) ^ 2) := by
      simpa [coord3_spaceGrad] using (htest_n n).integrable_fderiv_sq (unitAxis3 a)
    have hig := sq_diff_int hφa_meas (hu.aestronglyMeasurable_grad a) hφa_int (hu.integrable_grad_sq a)
    have hilhs := sq_diff_int hta_meas (ham_g a) hta_int (hint_g a)
    rw [← integral_const_mul, ← integral_const_mul,
      ← integral_add (hiu.const_mul (2 * M ^ 2)) (hig.const_mul (2 * M ^ 2))]
    refine integral_mono hilhs ((hiu.const_mul (2 * M ^ 2)).add (hig.const_mul (2 * M ^ 2)))
      (fun p => ?_)
    dsimp only
    rw [coord3_mulWeakGrad3]
    have hprod :
        coord3 a (spaceGrad (fun q => f q * φ n q) p) =
          φ n p * coord3 a (spaceGrad f p) + f p * coord3 a (spaceGrad (φ n) p) := by
      rw [coord3_spaceGrad, coord3_spaceGrad, coord3_spaceGrad]
      change fderiv ℝ (f * φ n) p (unitAxis3 a) = _
      rw [fderiv_mul (hf.differentiable one_ne_zero p) ((hφ n).1.differentiable one_ne_zero p)]
      simp only [add_apply, smul_apply, smul_eq_mul]
      ring
    rw [hprod]
    by_cases hp : p ∈ Ω
    · have hf2 : (f p) ^ 2 ≤ M ^ 2 := by
        have h := pow_le_pow_left₀ (abs_nonneg _) (hM p hp).1 2; rwa [sq_abs] at h
      have hga2 : (coord3 a (spaceGrad f p)) ^ 2 ≤ M ^ 2 := by
        have h := pow_le_pow_left₀ (abs_nonneg _) ((hM p hp).2 a) 2; rwa [sq_abs] at h
      have hA : ((φ n p - u p) * coord3 a (spaceGrad f p)) ^ 2 ≤ M ^ 2 * (φ n p - u p) ^ 2 := by
        rw [mul_pow, mul_comm ((φ n p - u p) ^ 2)]
        exact mul_le_mul_of_nonneg_right hga2 (sq_nonneg _)
      have hB : (f p * (coord3 a (spaceGrad (φ n) p) - coord3 a (du p))) ^ 2 ≤
          M ^ 2 * (coord3 a (spaceGrad (φ n) p) - coord3 a (du p)) ^ 2 := by
        rw [mul_pow]
        exact mul_le_mul_of_nonneg_right hf2 (sq_nonneg _)
      nlinarith [sq_nonneg ((φ n p - u p) * coord3 a (spaceGrad f p) -
        f p * (coord3 a (spaceGrad (φ n) p) - coord3 a (du p)))]
    · obtain ⟨hu0, hdu0⟩ := hu.zero_outside p hp
      obtain ⟨hφ0, hdφ0⟩ := htest_zero_out (hφ n) hp
      simp [hu0, hdu0, hφ0, hdφ0 a]

/-! ### 3D Isotropic-Mass Rotation, Ground-State Jacobi Identity, and Ball-Sum Reduction -/

section Spectrum3D

variable {Ω : Set Space3} (S : DirichletFirst4Spectrum3D Ω)

private def linCombVal3 (c : Space3) (ψ₁ ψ₂ ψ₃ : Space3 → ℝ) (p : Space3) : ℝ :=
  (c.1 * ψ₁ p + c.2.1 * ψ₂ p) + c.2.2 * ψ₃ p

private def linCombGrad3 (c : Space3) (dψ₁ dψ₂ dψ₃ : Space3 → Space3) (p : Space3) : Space3 :=
  add3 (add3 (smul3 c.1 (dψ₁ p)) (smul3 c.2.1 (dψ₂ p))) (smul3 c.2.2 (dψ₃ p))

private lemma memH1Zero3_linComb3 (c : Space3)
    {ψ₁ ψ₂ ψ₃ : Space3 → ℝ} {dψ₁ dψ₂ dψ₃ : Space3 → Space3}
    (h₁ : MemH1Zero3 Ω ψ₁ dψ₁) (h₂ : MemH1Zero3 Ω ψ₂ dψ₂) (h₃ : MemH1Zero3 Ω ψ₃ dψ₃) :
    MemH1Zero3 Ω (linCombVal3 c ψ₁ ψ₂ ψ₃) (linCombGrad3 c dψ₁ dψ₂ dψ₃) :=
  ((h₁.smul c.1).add (h₂.smul c.2.1)).add (h₃.smul c.2.2)

private lemma linCombVal3_orth {c : Space3} {ψ₁ ψ₂ ψ₃ w : Space3 → ℝ}
    (hi₁ : Integrable (fun p => ψ₁ p * w p))
    (hi₂ : Integrable (fun p => ψ₂ p * w p))
    (hi₃ : Integrable (fun p => ψ₃ p * w p)) :
    ∫ p : Space3, linCombVal3 c ψ₁ ψ₂ ψ₃ p * w p =
      euclidDot3 c (∫ p : Space3, ψ₁ p * w p, ∫ p : Space3, ψ₂ p * w p, ∫ p : Space3, ψ₃ p * w p) := by
  have heq : (fun p : Space3 => linCombVal3 c ψ₁ ψ₂ ψ₃ p * w p) =
      fun p => (c.1 * (ψ₁ p * w p) + c.2.1 * (ψ₂ p * w p)) + c.2.2 * (ψ₃ p * w p) := by
    ext p; dsimp only [linCombVal3]; ring
  rw [heq,
    integral3_add_fn (integrable3_add_fn (hi₁.const_mul c.1) (hi₂.const_mul c.2.1))
      (hi₃.const_mul c.2.2),
    integral3_add_fn (hi₁.const_mul c.1) (hi₂.const_mul c.2.1),
    integral_const_mul, integral_const_mul, integral_const_mul]
  unfold euclidDot3
  ring

private lemma linCombVal3_norm_sq_of_isotropic {c : Space3} (hc : euclidDot3 c c = 1)
    {ψ₁ ψ₂ ψ₃ : Space3 → ℝ} {dψ₁ dψ₂ dψ₃ : Space3 → Space3}
    (h₁ : MemH1Zero3 Ω ψ₁ dψ₁) (h₂ : MemH1Zero3 Ω ψ₂ dψ₂) (h₃ : MemH1Zero3 Ω ψ₃ dψ₃)
    {M : ℝ}
    (hnorm₁ : ∫ p : Space3, (ψ₁ p) ^ 2 = M)
    (hnorm₂ : ∫ p : Space3, (ψ₂ p) ^ 2 = M)
    (hnorm₃ : ∫ p : Space3, (ψ₃ p) ^ 2 = M)
    (hgram₁₂ : ∫ p : Space3, ψ₁ p * ψ₂ p = 0)
    (hgram₁₃ : ∫ p : Space3, ψ₁ p * ψ₃ p = 0)
    (hgram₂₃ : ∫ p : Space3, ψ₂ p * ψ₃ p = 0) :
    ∫ p : Space3, (linCombVal3 c ψ₁ ψ₂ ψ₃ p) ^ 2 = M := by
  have hi11 := h₁.integrable_sq.const_mul (c.1 ^ 2)
  have hi22 := h₂.integrable_sq.const_mul (c.2.1 ^ 2)
  have hi33 := h₃.integrable_sq.const_mul (c.2.2 ^ 2)
  have hi12 := (h₁.integrable_mul h₂).const_mul (2 * c.1 * c.2.1)
  have hi13 := (h₁.integrable_mul h₃).const_mul (2 * c.1 * c.2.2)
  have hi23 := (h₂.integrable_mul h₃).const_mul (2 * c.2.1 * c.2.2)
  have heq : (fun p : Space3 => (linCombVal3 c ψ₁ ψ₂ ψ₃ p) ^ 2) =
      fun p => (((c.1 ^ 2 * (ψ₁ p) ^ 2 + c.2.1 ^ 2 * (ψ₂ p) ^ 2) + c.2.2 ^ 2 * (ψ₃ p) ^ 2) +
        ((2 * c.1 * c.2.1) * (ψ₁ p * ψ₂ p) + (2 * c.1 * c.2.2) * (ψ₁ p * ψ₃ p))) +
        (2 * c.2.1 * c.2.2) * (ψ₂ p * ψ₃ p) := by
    ext p; dsimp only [linCombVal3]; ring
  have hdiag := integrable3_add_fn (integrable3_add_fn hi11 hi22) hi33
  have hoff12 := integrable3_add_fn hi12 hi13
  rw [heq,
    integral3_add_fn (integrable3_add_fn hdiag hoff12) hi23,
    integral3_add_fn hdiag hoff12,
    integral3_add_fn (integrable3_add_fn hi11 hi22) hi33,
    integral3_add_fn hi11 hi22,
    integral3_add_fn hi12 hi13,
    integral_const_mul, integral_const_mul, integral_const_mul,
    integral_const_mul, integral_const_mul, integral_const_mul,
    hnorm₁, hnorm₂, hnorm₃, hgram₁₂, hgram₁₃, hgram₂₃]
  unfold euclidDot3 at hc
  have hcsq : c.1 ^ 2 + c.2.1 ^ 2 + c.2.2 ^ 2 = 1 := by linear_combination hc
  linear_combination M * hcsq

/-- **3D Isotropic-Mass Hersch–Rayleigh–Ritz Trace Theorem**:
If `(ψ₁, dψ₁), (ψ₂, dψ₂), (ψ₃, dψ₃) ∈ MemH1Zero3 Ω` are `L²`-orthogonal to `u₁` and have
isotropic `3 × 3` `L²` Gram matrix `M · I₃` (`M > 0`), then
`λ₂ + λ₃ + λ₄ ≤ (∫ |∇ψ₁|² + ∫ |∇ψ₂|² + ∫ |∇ψ₃|²) / M`. -/
theorem lam2_add_lam3_add_lam4_le_trace_of_isotropic_mass
    {ψ₁ ψ₂ ψ₃ : Space3 → ℝ} {dψ₁ dψ₂ dψ₃ : Space3 → Space3}
    (hψ₁ : MemH1Zero3 Ω ψ₁ dψ₁) (hψ₂ : MemH1Zero3 Ω ψ₂ dψ₂) (hψ₃ : MemH1Zero3 Ω ψ₃ dψ₃)
    (horth₁ : ∫ p : Space3, ψ₁ p * S.u1 p = 0)
    (horth₂ : ∫ p : Space3, ψ₂ p * S.u1 p = 0)
    (horth₃ : ∫ p : Space3, ψ₃ p * S.u1 p = 0)
    {M : ℝ} (hM : 0 < M)
    (hnorm₁ : ∫ p : Space3, (ψ₁ p) ^ 2 = M)
    (hnorm₂ : ∫ p : Space3, (ψ₂ p) ^ 2 = M)
    (hnorm₃ : ∫ p : Space3, (ψ₃ p) ^ 2 = M)
    (hgram₁₂ : ∫ p : Space3, ψ₁ p * ψ₂ p = 0)
    (hgram₁₃ : ∫ p : Space3, ψ₁ p * ψ₃ p = 0)
    (hgram₂₃ : ∫ p : Space3, ψ₂ p * ψ₃ p = 0) :
    S.lam2 + S.lam3 + S.lam4 ≤
      ((∫ p : Space3, euclidDot3 (dψ₁ p) (dψ₁ p)) +
       (∫ p : Space3, euclidDot3 (dψ₂ p) (dψ₂ p)) +
       (∫ p : Space3, euclidDot3 (dψ₃ p) (dψ₃ p))) / M := by
  let v2 : Space3 :=
    (∫ p : Space3, ψ₁ p * S.u2 p, ∫ p : Space3, ψ₂ p * S.u2 p, ∫ p : Space3, ψ₃ p * S.u2 p)
  let v3 : Space3 :=
    (∫ p : Space3, ψ₁ p * S.u3 p, ∫ p : Space3, ψ₂ p * S.u3 p, ∫ p : Space3, ψ₃ p * S.u3 p)
  obtain ⟨eX, eY, eZ, horth, hZ2, hZ3, hY2⟩ := exists_qr_flag_orthonormal_triple3 v2 v3 v2
  let φX := linCombVal3 eX ψ₁ ψ₂ ψ₃
  let dφX := linCombGrad3 eX dψ₁ dψ₂ dψ₃
  let φY := linCombVal3 eY ψ₁ ψ₂ ψ₃
  let dφY := linCombGrad3 eY dψ₁ dψ₂ dψ₃
  let φZ := linCombVal3 eZ ψ₁ ψ₂ ψ₃
  let dφZ := linCombGrad3 eZ dψ₁ dψ₂ dψ₃
  have hφX : MemH1Zero3 Ω φX dφX := memH1Zero3_linComb3 eX hψ₁ hψ₂ hψ₃
  have hφY : MemH1Zero3 Ω φY dφY := memH1Zero3_linComb3 eY hψ₁ hψ₂ hψ₃
  have hφZ : MemH1Zero3 Ω φZ dφZ := memH1Zero3_linComb3 eZ hψ₁ hψ₂ hψ₃
  have hi_1u1 := hψ₁.integrable_mul S.memH1_u1
  have hi_2u1 := hψ₂.integrable_mul S.memH1_u1
  have hi_3u1 := hψ₃.integrable_mul S.memH1_u1
  have hi_1u2 := hψ₁.integrable_mul S.memH1_u2
  have hi_2u2 := hψ₂.integrable_mul S.memH1_u2
  have hi_3u2 := hψ₃.integrable_mul S.memH1_u2
  have hi_1u3 := hψ₁.integrable_mul S.memH1_u3
  have hi_2u3 := hψ₂.integrable_mul S.memH1_u3
  have hi_3u3 := hψ₃.integrable_mul S.memH1_u3
  have hXu1 : ∫ p : Space3, φX p * S.u1 p = 0 := by
    rw [linCombVal3_orth hi_1u1 hi_2u1 hi_3u1, horth₁, horth₂, horth₃]
    simp [euclidDot3]
  have hYu1 : ∫ p : Space3, φY p * S.u1 p = 0 := by
    rw [linCombVal3_orth hi_1u1 hi_2u1 hi_3u1, horth₁, horth₂, horth₃]
    simp [euclidDot3]
  have hZu1 : ∫ p : Space3, φZ p * S.u1 p = 0 := by
    rw [linCombVal3_orth hi_1u1 hi_2u1 hi_3u1, horth₁, horth₂, horth₃]
    simp [euclidDot3]
  have hYu2 : ∫ p : Space3, φY p * S.u2 p = 0 := by
    rw [linCombVal3_orth hi_1u2 hi_2u2 hi_3u2]; exact hY2
  have hZu2 : ∫ p : Space3, φZ p * S.u2 p = 0 := by
    rw [linCombVal3_orth hi_1u2 hi_2u2 hi_3u2]; exact hZ2
  have hZu3 : ∫ p : Space3, φZ p * S.u3 p = 0 := by
    rw [linCombVal3_orth hi_1u3 hi_2u3 hi_3u3]; exact hZ3
  have hX_sq : ∫ p : Space3, (φX p) ^ 2 = M :=
    linCombVal3_norm_sq_of_isotropic horth.1 hψ₁ hψ₂ hψ₃ hnorm₁ hnorm₂ hnorm₃
      hgram₁₂ hgram₁₃ hgram₂₃
  have hY_sq : ∫ p : Space3, (φY p) ^ 2 = M :=
    linCombVal3_norm_sq_of_isotropic horth.2.1 hψ₁ hψ₂ hψ₃ hnorm₁ hnorm₂ hnorm₃
      hgram₁₂ hgram₁₃ hgram₂₃
  have hZ_sq : ∫ p : Space3, (φZ p) ^ 2 = M :=
    linCombVal3_norm_sq_of_isotropic horth.2.2.1 hψ₁ hψ₂ hψ₃ hnorm₁ hnorm₂ hnorm₃
      hgram₁₂ hgram₁₃ hgram₂₃
  have hrr2 : S.lam2 * M ≤ ∫ p : Space3, euclidDot3 (dφX p) (dφX p) := by
    rw [← hX_sq]; exact S.rayleigh_lam2 φX dφX hφX hXu1
  have hrr3 : S.lam3 * M ≤ ∫ p : Space3, euclidDot3 (dφY p) (dφY p) := by
    rw [← hY_sq]; exact S.rayleigh_lam3 φY dφY hφY hYu1 hYu2
  have hrr4 : S.lam4 * M ≤ ∫ p : Space3, euclidDot3 (dφZ p) (dφZ p) := by
    rw [← hZ_sq]; exact S.rayleigh_lam4 φZ dφZ hφZ hZu1 hZu2 hZu3
  have htrace :
      (∫ p : Space3, euclidDot3 (dφX p) (dφX p)) +
      (∫ p : Space3, euclidDot3 (dφY p) (dφY p)) +
      (∫ p : Space3, euclidDot3 (dφZ p) (dφZ p)) =
      (∫ p : Space3, euclidDot3 (dψ₁ p) (dψ₁ p)) +
      (∫ p : Space3, euclidDot3 (dψ₂ p) (dψ₂ p)) +
      (∫ p : Space3, euclidDot3 (dψ₃ p) (dψ₃ p)) := by
    have hi_d1 := hψ₁.integrable_grad_dot hψ₁
    have hi_d2 := hψ₂.integrable_grad_dot hψ₂
    have hi_d3 := hψ₃.integrable_grad_dot hψ₃
    have hi_fX := hφX.integrable_grad_dot hφX
    have hi_fY := hφY.integrable_grad_dot hφY
    have hi_fZ := hφZ.integrable_grad_dot hφZ
    rw [← integral3_add_fn hi_fX hi_fY,
        ← integral3_add_fn (integrable3_add_fn hi_fX hi_fY) hi_fZ,
        ← integral3_add_fn hi_d1 hi_d2,
        ← integral3_add_fn (integrable3_add_fn hi_d1 hi_d2) hi_d3]
    congr 1
    ext p
    let g1 : Space3 := ((dψ₁ p).1, (dψ₂ p).1, (dψ₃ p).1)
    let g2 : Space3 := ((dψ₁ p).2.1, (dψ₂ p).2.1, (dψ₃ p).2.1)
    let g3 : Space3 := ((dψ₁ p).2.2, (dψ₂ p).2.2, (dψ₃ p).2.2)
    have hp1 := horth.parseval g1 g1
    have hp2 := horth.parseval g2 g2
    have hp3 := horth.parseval g3 g3
    dsimp only [dφX, dφY, dφZ, linCombGrad3, add3, smul3, euclidDot3, g1, g2, g3] at hp1 hp2 hp3 ⊢
    linarith [hp1, hp2, hp3]
  rw [le_div_iff₀ hM]
  linarith [hrr2, hrr3, hrr4, htrace]

lemma spaceGrad_sq_fn {f : Space3 → ℝ} (hf : ContDiff ℝ 1 f) (p : Space3) :
    spaceGrad (fun q => f q * f q) p =
      (2 * f p * (spaceGrad f p).1,
       2 * f p * (spaceGrad f p).2.1,
       2 * f p * (spaceGrad f p).2.2) := by
  have hdf := hf.differentiable one_ne_zero p
  have hdir (v : Space3) :
      fderiv ℝ (f * f) p v = 2 * f p * fderiv ℝ f p v := by
    rw [fderiv_mul hdf hdf]
    simp only [add_apply, smul_apply, smul_eq_mul]
    ring
  exact Prod.ext (hdir (1, 0, 0)) (Prod.ext (hdir (0, 1, 0)) (hdir (0, 0, 1)))

/-- **3D Ground-State Jacobi Identity** for `C¹(ℝ³)` multipliers on `MemH1Zero3 Ω`:
for every `f ∈ C¹(ℝ³)`, testing `-Δu₁ = λ₁ u₁` against `f² u₁` gives
`∫ |∇(f u₁)|² - λ₁ ∫ (f u₁)² = ∫ |∇f|² u₁²`. -/
theorem jacobi_energy3_contDiff
    {f : Space3 → ℝ} (hf : ContDiff ℝ 1 f) :
    (∫ p : Space3, euclidDot3 (mulWeakGrad3 f S.u1 S.du1 p) (mulWeakGrad3 f S.u1 S.du1 p)) -
      S.lam1 * (∫ p : Space3, (f p * S.u1 p) ^ 2) =
      ∫ p : Space3, euclidDot3 (spaceGrad f p) (spaceGrad f p) * (S.u1 p) ^ 2 := by
  have hψ : MemH1Zero3 Ω (fun p => f p * S.u1 p) (mulWeakGrad3 f S.u1 S.du1) :=
    memH1Zero3_mul_contDiff S.isBounded_domain S.memH1_u1 hf
  have hf2 : ContDiff ℝ 1 (fun q => f q * f q) := hf.mul hf
  have hη : MemH1Zero3 Ω (fun p => (f p * f p) * S.u1 p)
      (mulWeakGrad3 (fun q => f q * f q) S.u1 S.du1) :=
    memH1Zero3_mul_contDiff S.isBounded_domain S.memH1_u1 hf2
  have hweak := S.weak_eigen_u1 (fun p => (f p * f p) * S.u1 p)
    (mulWeakGrad3 (fun q => f q * f q) S.u1 S.du1) hη
  have hrhs_eq : (fun p : Space3 => S.u1 p * ((f p * f p) * S.u1 p)) =
      fun p => (f p * S.u1 p) ^ 2 := by
    ext p; ring
  rw [hrhs_eq] at hweak
  have hi_ψ := hψ.integrable_grad_dot hψ
  have hi_cross := S.memH1_u1.integrable_grad_dot hη
  rw [← hweak, ← integral3_sub_fn hi_ψ hi_cross]
  congr 1
  ext p
  have hsg := spaceGrad_sq_fn hf p
  have h1 : (spaceGrad (fun q => f q * f q) p).1 = 2 * f p * (spaceGrad f p).1 :=
    congrArg Prod.fst hsg
  have h2 : (spaceGrad (fun q => f q * f q) p).2.1 = 2 * f p * (spaceGrad f p).2.1 :=
    congrArg (fun q => q.2.1) hsg
  have h3 : (spaceGrad (fun q => f q * f q) p).2.2 = 2 * f p * (spaceGrad f p).2.2 :=
    congrArg (fun q => q.2.2) hsg
  dsimp only [mulWeakGrad3, euclidDot3]
  rw [h1, h2, h3]
  ring

/-- **General 3D Isotropic-Mass Trial Reduction**:
If `f₁, f₂, f₃ ∈ C¹(ℝ³)` have `u₁²`-weighted mean zero, isotropic `u₁²`-weighted covariance
`(G / 3) I₃` (`G > 0`), and `∫ (|∇f₁|² + |∇f₂|² + |∇f₃|²) u₁² ≤ (K - 1) λ₁ G`, then
`(λ₂ + λ₃ + λ₄) / λ₁ ≤ 3 K`. -/
theorem ppw3d_sum_ratio_le_of_isotropic_contDiff_trial
    {f₁ f₂ f₃ : Space3 → ℝ}
    (hf₁ : ContDiff ℝ 1 f₁) (hf₂ : ContDiff ℝ 1 f₂) (hf₃ : ContDiff ℝ 1 f₃)
    {G K : ℝ} (hG : 0 < G)
    (hmean₁ : ∫ p : Space3, f₁ p * (S.u1 p) ^ 2 = 0)
    (hmean₂ : ∫ p : Space3, f₂ p * (S.u1 p) ^ 2 = 0)
    (hmean₃ : ∫ p : Space3, f₃ p * (S.u1 p) ^ 2 = 0)
    (hmass₁ : ∫ p : Space3, (f₁ p) ^ 2 * (S.u1 p) ^ 2 = G / 3)
    (hmass₂ : ∫ p : Space3, (f₂ p) ^ 2 * (S.u1 p) ^ 2 = G / 3)
    (hmass₃ : ∫ p : Space3, (f₃ p) ^ 2 * (S.u1 p) ^ 2 = G / 3)
    (hmass₁₂ : ∫ p : Space3, (f₁ p * f₂ p) * (S.u1 p) ^ 2 = 0)
    (hmass₁₃ : ∫ p : Space3, (f₁ p * f₃ p) * (S.u1 p) ^ 2 = 0)
    (hmass₂₃ : ∫ p : Space3, (f₂ p * f₃ p) * (S.u1 p) ^ 2 = 0)
    (hdeficit :
      (∫ p : Space3,
        (euclidDot3 (spaceGrad f₁ p) (spaceGrad f₁ p) +
         euclidDot3 (spaceGrad f₂ p) (spaceGrad f₂ p) +
         euclidDot3 (spaceGrad f₃ p) (spaceGrad f₃ p)) * (S.u1 p) ^ 2) ≤
        (K - 1) * S.lam1 * G) :
    (S.lam2 + S.lam3 + S.lam4) / S.lam1 ≤ 3 * K := by
  have hψ₁ := memH1Zero3_mul_contDiff S.isBounded_domain S.memH1_u1 hf₁
  have hψ₂ := memH1Zero3_mul_contDiff S.isBounded_domain S.memH1_u1 hf₂
  have hψ₃ := memH1Zero3_mul_contDiff S.isBounded_domain S.memH1_u1 hf₃
  have horth_fn {f : Space3 → ℝ} (hm : ∫ p : Space3, f p * (S.u1 p) ^ 2 = 0) :
      ∫ p : Space3, (f p * S.u1 p) * S.u1 p = 0 := by
    have heq : (fun p : Space3 => (f p * S.u1 p) * S.u1 p) = fun p => f p * (S.u1 p) ^ 2 := by
      ext p; ring
    rw [heq, hm]
  have hnorm_fn {f : Space3 → ℝ} (hm : ∫ p : Space3, (f p) ^ 2 * (S.u1 p) ^ 2 = G / 3) :
      ∫ p : Space3, (f p * S.u1 p) ^ 2 = G / 3 := by
    have heq : (fun p : Space3 => (f p * S.u1 p) ^ 2) = fun p => (f p) ^ 2 * (S.u1 p) ^ 2 := by
      ext p; ring
    rw [heq, hm]
  have hgram_fn {g₁ g₂ : Space3 → ℝ}
      (hm : ∫ p : Space3, (g₁ p * g₂ p) * (S.u1 p) ^ 2 = 0) :
      ∫ p : Space3, (g₁ p * S.u1 p) * (g₂ p * S.u1 p) = 0 := by
    have heq : (fun p : Space3 => (g₁ p * S.u1 p) * (g₂ p * S.u1 p)) =
        fun p => (g₁ p * g₂ p) * (S.u1 p) ^ 2 := by
      ext p; ring
    rw [heq, hm]
  have hG3 : 0 < G / 3 := by positivity
  have htrace := lam2_add_lam3_add_lam4_le_trace_of_isotropic_mass S hψ₁ hψ₂ hψ₃
    (horth_fn hmean₁) (horth_fn hmean₂) (horth_fn hmean₃) hG3
    (hnorm_fn hmass₁) (hnorm_fn hmass₂) (hnorm_fn hmass₃)
    (hgram_fn hmass₁₂) (hgram_fn hmass₁₃) (hgram_fn hmass₂₃)
  have hjac₁ := jacobi_energy3_contDiff S hf₁
  have hjac₂ := jacobi_energy3_contDiff S hf₂
  have hjac₃ := jacobi_energy3_contDiff S hf₃
  rw [hnorm_fn hmass₁] at hjac₁
  rw [hnorm_fn hmass₂] at hjac₂
  rw [hnorm_fn hmass₃] at hjac₃
  have hi_j {f : Space3 → ℝ} (hf : ContDiff ℝ 1 f) :
      Integrable (fun p => euclidDot3 (spaceGrad f p) (spaceGrad f p) * (S.u1 p) ^ 2) := by
    have hψ := memH1Zero3_mul_contDiff S.isBounded_domain S.memH1_u1 hf
    have hη := memH1Zero3_mul_contDiff S.isBounded_domain S.memH1_u1 (hf.mul hf)
    have heq : (fun p : Space3 => euclidDot3 (spaceGrad f p) (spaceGrad f p) * (S.u1 p) ^ 2) =
        fun p => euclidDot3 (mulWeakGrad3 f S.u1 S.du1 p) (mulWeakGrad3 f S.u1 S.du1 p) -
          euclidDot3 (S.du1 p) (mulWeakGrad3 (fun q => f q * f q) S.u1 S.du1 p) := by
      ext p
      have hsg := spaceGrad_sq_fn hf p
      dsimp only [mulWeakGrad3, euclidDot3]
      rw [congrArg Prod.fst hsg, congrArg (fun q => q.2.1) hsg, congrArg (fun q => q.2.2) hsg]
      ring
    rw [heq]
    exact (hψ.integrable_grad_dot hψ).sub (S.memH1_u1.integrable_grad_dot hη)
  have hi1 := hi_j hf₁
  have hi2 := hi_j hf₂
  have hi3 := hi_j hf₃
  have hsum_jac :
      (∫ p : Space3, euclidDot3 (spaceGrad f₁ p) (spaceGrad f₁ p) * (S.u1 p) ^ 2) +
      (∫ p : Space3, euclidDot3 (spaceGrad f₂ p) (spaceGrad f₂ p) * (S.u1 p) ^ 2) +
      (∫ p : Space3, euclidDot3 (spaceGrad f₃ p) (spaceGrad f₃ p) * (S.u1 p) ^ 2) =
      ∫ p : Space3,
        (euclidDot3 (spaceGrad f₁ p) (spaceGrad f₁ p) +
         euclidDot3 (spaceGrad f₂ p) (spaceGrad f₂ p) +
         euclidDot3 (spaceGrad f₃ p) (spaceGrad f₃ p)) * (S.u1 p) ^ 2 := by
    rw [← integral3_add_fn hi1 hi2,
        ← integral3_add_fn (integrable3_add_fn hi1 hi2) hi3]
    congr 1; ext p; ring
  have henergy_le :
      (∫ p : Space3, euclidDot3 (mulWeakGrad3 f₁ S.u1 S.du1 p) (mulWeakGrad3 f₁ S.u1 S.du1 p)) +
      (∫ p : Space3, euclidDot3 (mulWeakGrad3 f₂ S.u1 S.du1 p) (mulWeakGrad3 f₂ S.u1 S.du1 p)) +
      (∫ p : Space3, euclidDot3 (mulWeakGrad3 f₃ S.u1 S.du1 p) (mulWeakGrad3 f₃ S.u1 S.du1 p)) ≤
      K * S.lam1 * G := by
    linarith [hjac₁, hjac₂, hjac₃, hsum_jac, hdeficit]
  have hlam234 : S.lam2 + S.lam3 + S.lam4 ≤ 3 * K * S.lam1 := by
    have hdiv :
        ((∫ p : Space3, euclidDot3 (mulWeakGrad3 f₁ S.u1 S.du1 p) (mulWeakGrad3 f₁ S.u1 S.du1 p)) +
         (∫ p : Space3, euclidDot3 (mulWeakGrad3 f₂ S.u1 S.du1 p) (mulWeakGrad3 f₂ S.u1 S.du1 p)) +
         (∫ p : Space3, euclidDot3 (mulWeakGrad3 f₃ S.u1 S.du1 p) (mulWeakGrad3 f₃ S.u1 S.du1 p))) /
          (G / 3) ≤ 3 * K * S.lam1 := by
      rw [div_le_iff₀ hG3]
      linarith [henergy_le]
    exact htrace.trans hdiv
  rw [div_le_iff₀ S.lam1_pos]
  linarith [hlam234]

/-- **3D Ball-Sharp PPW Sum Reduction**: specialization of
`ppw3d_sum_ratio_le_of_isotropic_contDiff_trial` to
`K = ashbaughBenguriaConstant3D = (j_{3/2, 1} / π)²`, reducing
`(λ₂ + λ₃ + λ₄) / λ₁ ≤ 3 ashbaughBenguriaConstant3D` to
`∫ (|∇f₁|² + |∇f₂|² + |∇f₃|²) u₁² ≤ ((j_{3/2, 1}² - π²) / π²) λ₁ G`. -/
theorem ppw3d_ball_sum_le_of_isotropic_contDiff_trial
    {f₁ f₂ f₃ : Space3 → ℝ}
    (hf₁ : ContDiff ℝ 1 f₁) (hf₂ : ContDiff ℝ 1 f₂) (hf₃ : ContDiff ℝ 1 f₃)
    {G : ℝ} (hG : 0 < G)
    (hmean₁ : ∫ p : Space3, f₁ p * (S.u1 p) ^ 2 = 0)
    (hmean₂ : ∫ p : Space3, f₂ p * (S.u1 p) ^ 2 = 0)
    (hmean₃ : ∫ p : Space3, f₃ p * (S.u1 p) ^ 2 = 0)
    (hmass₁ : ∫ p : Space3, (f₁ p) ^ 2 * (S.u1 p) ^ 2 = G / 3)
    (hmass₂ : ∫ p : Space3, (f₂ p) ^ 2 * (S.u1 p) ^ 2 = G / 3)
    (hmass₃ : ∫ p : Space3, (f₃ p) ^ 2 * (S.u1 p) ^ 2 = G / 3)
    (hmass₁₂ : ∫ p : Space3, (f₁ p * f₂ p) * (S.u1 p) ^ 2 = 0)
    (hmass₁₃ : ∫ p : Space3, (f₁ p * f₃ p) * (S.u1 p) ^ 2 = 0)
    (hmass₂₃ : ∫ p : Space3, (f₂ p * f₃ p) * (S.u1 p) ^ 2 = 0)
    (hdeficit :
      (∫ p : Space3,
        (euclidDot3 (spaceGrad f₁ p) (spaceGrad f₁ p) +
         euclidDot3 (spaceGrad f₂ p) (spaceGrad f₂ p) +
         euclidDot3 (spaceGrad f₃ p) (spaceGrad f₃ p)) * (S.u1 p) ^ 2) ≤
        ((firstZeroBesselJ3Over2 ^ 2 - Real.pi ^ 2) / Real.pi ^ 2) * S.lam1 * G) :
    (S.lam2 + S.lam3 + S.lam4) / S.lam1 ≤ 3 * ashbaughBenguriaConstant3D := by
  refine ppw3d_sum_ratio_le_of_isotropic_contDiff_trial S hf₁ hf₂ hf₃ hG
    hmean₁ hmean₂ hmean₃ hmass₁ hmass₂ hmass₃ hmass₁₂ hmass₁₃ hmass₂₃ ?_
  have hpi_ne : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
  have heq := ashbaughBenguriaConstant3D_bounds.1
  have hK :
      ashbaughBenguriaConstant3D - 1 =
        (firstZeroBesselJ3Over2 ^ 2 - Real.pi ^ 2) / Real.pi ^ 2 := by
    rw [heq]
    field_simp [hpi_ne]
  rwa [hK]

end Spectrum3D

end

end TruthMines.PPWEigenvalueSumConjecture3D
