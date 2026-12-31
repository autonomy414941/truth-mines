module

public import TruthMines.Results.VacuumBlackLensNonexistence.Reduction.GlobalWeylMap.GlobalDiffeo
public import TruthMines.Results.VacuumBlackLensNonexistence.WeylMap.OpenRods
public import TruthMines.Core.Analysis.ODE.LocalFlow
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Shared Boundary Tools for Axis Rods, Axis Corners, and Horizons

Provides modular analytic and geometric primitives reused across `AxisBoundary.lean`,
`HorizonBoundary.lean`, and `GlobalWeylMap.lean`:

1. **Universal rod factorization algebra** (`rodDiag_change_dual`,
   `rodFactorization_of_dual_scaled`, `rodFactorization_transform`) turning any adapted
   rank-1 degeneration `B_raw * (1 + ((y α)² - 1) n wᵀ)` into `WeylMap.RodFactorization`
   and transporting it under `(y, x) ↦ (y, τ x + x₀)` and Killing basis changes.
2. **Smooth 2D parametric interval integrals & `C^∞` Hadamard division**
   (`hasFDerivAt_paramIntegral`, `contDiffOn_paramIntegral`, `hadamard_div_fst_smooth`,
   `hadamard_div_fst_sq_smooth`, `hadamard_div_snd_smooth`).
3. **Closedness of circularity shift forms** (`schur_shift_closed`), **5×5 block-Schur
   determinant identity** (`det_fromBlocks_schur`), and **connected-slice Hodge conjugacy &
   parity extension** (`section_hodge_const_sign`, `even_odd_hodgeStar_extend`,
   `quadrant_hodgeStar_extend`).
4. **Global continuous slice projection** `projSlice : S.M → S.M` (via the global
   diffeomorphism `ℝ × S.SliceInt ≃ₘ^∞ S.exterior` from `S.slice_T_transverse`) and
   disjoint `ℝ × U(1)²`-invariant open neighborhoods in `S.exterior`.
-/

@[expose] public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace TruthMines.Results.VacuumBlackLensNonexistence.Reduction.GlobalWeylMap

open Filter Finset Matrix MeasureTheory Set Topology
open scoped ContDiff Manifold Matrix
open TruthMines.Core.Analysis.MatrixSmoothness
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Results.VacuumLens
open TruthMines.Results.WeylBlackLens
open TruthMines.Results.VacuumBlackLensNonexistence

noncomputable section

/-! ## 1. Universal Rod Factorization Algebra -/

/-- Matrix multiplication identity for two rank-1 outer products:
`(vecMulVec u₁ v₁) * (vecMulVec u₂ v₂) = (v₁ ⬝ᵥ u₂) • vecMulVec u₁ v₂`. -/
lemma vecMulVec_mul_vecMulVec (u₁ v₁ u₂ v₂ : Vec) :
    Matrix.vecMulVec u₁ v₁ * Matrix.vecMulVec u₂ v₂ =
      (v₁ ⬝ᵥ u₂) • Matrix.vecMulVec u₁ v₂ := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.smul_apply, smul_eq_mul, dotProduct]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => by ring

/-- Matrix conjugation of a rank-1 outer product:
`A * vecMulVec u v * B = vecMulVec (A *ᵥ u) (Bᵀ *ᵥ v)`. -/
lemma mul_vecMulVec_mul (A B : Mat) (u v : Vec) :
    A * Matrix.vecMulVec u v * B = Matrix.vecMulVec (A *ᵥ u) (Bᵀ *ᵥ v) := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.mulVec, dotProduct,
    Matrix.transpose_apply, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring

/-- **Universal right-factorization identity**: for any nonzero `n : Vec` and dual vector `w`
with `w ⬝ᵥ n = 1`, `1 + (r² - 1) n wᵀ` right-factors through `WeylMap.rodDiag n r` with a
unimodular (determinant-1) smooth left factor. -/
theorem rodDiag_change_dual {n w : Vec} (hn : n ≠ 0) (hw : w ⬝ᵥ n = 1) (r : ℝ) :
    1 + (r ^ 2 - 1) • Matrix.vecMulVec n w =
      (1 + (r ^ 2 - 1) • Matrix.vecMulVec n (w - dualVector n)) * WeylMap.rodDiag n r ∧
    (1 + (r ^ 2 - 1) • Matrix.vecMulVec n (w - dualVector n)).det = 1 := by
  have hdn : dualVector n ⬝ᵥ n = 1 := WeylMap.dualVector_dot hn
  have horth : (w - dualVector n) ⬝ᵥ n = 0 := by
    rw [sub_dotProduct, hw, hdn, sub_self]
  have hdiag : WeylMap.rodDiag n r =
      1 + (r ^ 2 - 1) • Matrix.vecMulVec n (dualVector n) := by
    unfold WeylMap.rodDiag WeylMap.rodProj
    ext i j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  constructor
  · rw [hdiag, add_mul, mul_add, mul_add, Matrix.one_mul, Matrix.mul_one]
    simp only [Matrix.smul_mul, Matrix.mul_smul, vecMulVec_mul_vecMulVec, horth, zero_smul,
      smul_zero, add_zero]
    rw [add_assoc, ← smul_add]
    congr 2
    rw [Matrix.one_mul]
    ext i j
    simp only [Matrix.add_apply, Matrix.vecMulVec_apply, Pi.sub_apply]
    ring
  · rw [WeylMap.det_one_add_smul_vecMulVec, horth, mul_zero, add_zero]

/-- **Universal dual-vector rod factorization**: upgrades any factorization
`G p = B_raw p * (1 + ((p.1 * α p)² - 1) • n wᵀ)` with `w ⬝ᵥ n = 1` and `B_raw, α` of class `C²`
and nonsingular at `(0, x₀)` to `WeylMap.RodFactorization G n x₀`. -/
theorem rodFactorization_of_dual_scaled {G B_raw : Plane → Mat} {α : Plane → ℝ}
    {n w : Vec} {x₀ : ℝ}
    (hn : n ≠ 0) (hw : w ⬝ᵥ n = 1)
    (hsym : ∀ᶠ p in 𝓝 ((0 : ℝ), x₀), (G p)ᵀ = G p)
    (hB : ∀ i j, ContDiffAt ℝ 2 (fun p => B_raw p i j) (0, x₀))
    (hB_det : (B_raw (0, x₀)).det ≠ 0)
    (hα : ContDiffAt ℝ 2 α (0, x₀))
    (hα_ne : α (0, x₀) ≠ 0)
    (hfac : ∀ᶠ p in 𝓝 ((0 : ℝ), x₀),
      G p = B_raw p * (1 + ((p.1 * α p) ^ 2 - 1) • Matrix.vecMulVec n w)) :
    WeylMap.RodFactorization G n x₀ := by
  let L : Plane → Mat := fun p =>
    1 + ((p.1 * α p) ^ 2 - 1) • Matrix.vecMulVec n (w - dualVector n)
  let B₀ : Plane → Mat := fun p => B_raw p * L p
  have hL_cd : ∀ i j, ContDiffAt ℝ 2 (fun p => L p i j) (0, x₀) := fun i j => by
    have hfn : (fun p : Plane => L p i j) =
        fun p => (1 : Mat) i j + ((p.1 * α p) ^ 2 - 1) * (n i * (w j - dualVector n j)) := by
      funext p; simp [L, Matrix.vecMulVec_apply]
    rw [hfn]
    exact contDiffAt_const.add
      ((((contDiffAt_fst.mul hα).pow 2).sub contDiffAt_const).mul contDiffAt_const)
  have hB₀_cd : ∀ i j, ContDiffAt ℝ 2 (fun p => B₀ p i j) (0, x₀) := fun i j => by
    have hfn : (fun p : Plane => B₀ p i j) = fun p => ∑ k : Fin 3, B_raw p i k * L p k j := by
      funext p; simp [B₀, Matrix.mul_apply]
    rw [hfn]
    exact ContDiffAt.sum fun k _ => (hB i k).mul (hL_cd k j)
  have hL_det : (L (0, x₀)).det = 1 := (rodDiag_change_dual hn hw _).2
  have hB₀_det : (B₀ (0, x₀)).det ≠ 0 := by
    simp only [B₀, Matrix.det_mul, hL_det, mul_one]; exact hB_det
  refine WeylMap.rodFactorization_of_scaled hn hsym hB₀_cd hB₀_det hα hα_ne ?_
  filter_upwards [hfac] with p hp
  rw [hp, (rodDiag_change_dual hn hw (p.1 * α p)).1, Matrix.mul_assoc]

/-- Transport of `WeylMap.RodFactorization` under affine/reflection coordinate change
`(y, x) ↦ (y, τ * x + x₀)` (`τ = ±1`), invertible Killing basis change `K`, and nonzero
scaling `c` of the kernel generator. -/
theorem rodFactorization_transform {G_raw : Plane → Mat} {n_raw : Vec} {x_raw : ℝ}
    (hrod : WeylMap.RodFactorization G_raw n_raw x_raw)
    {τ x₀ c : ℝ} (hτ : τ = 1 ∨ τ = -1) (hc : c ≠ 0)
    {K : Mat} (hK : K.det ≠ 0) :
    let G' : Plane → Mat := fun p => Kᵀ * G_raw (p.1, τ * (p.2 - x₀)) * K
    let n' : Vec := c • (K⁻¹ *ᵥ n_raw)
    let x' : ℝ := τ * x_raw + x₀
    WeylMap.RodFactorization G' n' x' := by
  intro G' n' x'
  have hτ_sq : τ * τ = 1 := by rcases hτ with rfl | rfl <;> norm_num
  obtain ⟨B, hB_cd, hB_det, hB_fac⟩ := hrod.exists_factor
  let Tinv : Plane → Plane := fun p => (p.1, τ * (p.2 - x₀))
  have hTinv_at : Tinv (0, x') = (0, x_raw) := by
    refine Prod.ext rfl ?_
    change τ * (τ * x_raw + x₀ - x₀) = x_raw
    calc τ * (τ * x_raw + x₀ - x₀) = (τ * τ) * x_raw := by ring
      _ = x_raw := by rw [hτ_sq, one_mul]
  have hTinv_cd : ContDiffAt ℝ 2 Tinv (0, x') :=
    contDiffAt_fst.prodMk (contDiffAt_const.mul (contDiffAt_snd.sub contDiffAt_const))
  have hTinv_tend : Tendsto Tinv (𝓝 ((0 : ℝ), x')) (𝓝 ((0 : ℝ), x_raw)) := by
    rw [← hTinv_at]; exact hTinv_cd.continuousAt.tendsto
  have hKu : IsUnit K.det := isUnit_iff_ne_zero.mpr hK
  have hKinv_K : K⁻¹ * K = 1 := Matrix.nonsing_inv_mul K hKu
  have hK_Kinv : K * K⁻¹ = 1 := Matrix.mul_nonsing_inv K hKu
  have hn'_ne : n' ≠ 0 := by
    intro h0
    have h1 : K⁻¹ *ᵥ n_raw = 0 := (smul_eq_zero.mp h0).resolve_left hc
    have h2 : n_raw = 0 := by
      have := congrArg (K *ᵥ ·) h1
      rw [Matrix.mulVec_mulVec, hK_Kinv, Matrix.one_mulVec, Matrix.mulVec_zero] at this
      exact this
    exact hrod.nonzero h2
  let w' : Vec := c⁻¹ • (Kᵀ *ᵥ dualVector n_raw)
  have hw' : w' ⬝ᵥ n' = 1 := by
    simp only [w', n', smul_dotProduct, dotProduct_smul, smul_eq_mul]
    have hdot : (Kᵀ *ᵥ dualVector n_raw) ⬝ᵥ (K⁻¹ *ᵥ n_raw) = dualVector n_raw ⬝ᵥ n_raw := by
      rw [Matrix.mulVec_transpose, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec,
        hK_Kinv, Matrix.one_mulVec]
    rw [hdot, WeylMap.dualVector_dot hrod.nonzero, mul_one, mul_inv_cancel₀ hc]
  have hsym' : ∀ᶠ p in 𝓝 ((0 : ℝ), x'), (G' p)ᵀ = G' p := by
    filter_upwards [hTinv_tend.eventually hrod.symm] with p hp
    change (G_raw (p.1, τ * (p.2 - x₀)))ᵀ = G_raw (p.1, τ * (p.2 - x₀)) at hp
    simp only [G', Matrix.transpose_mul, Matrix.transpose_transpose, hp, Matrix.mul_assoc]
  let B_raw : Plane → Mat := fun p => Kᵀ * B (Tinv p) * K
  have hB_raw_cd : ∀ i j, ContDiffAt ℝ 2 (fun p => B_raw p i j) (0, x') := fun i j => by
    have hfn : (fun p : Plane => B_raw p i j) =
        fun p => ∑ b : Fin 3, (∑ a : Fin 3, K a i * B (Tinv p) a b) * K b j := by
      funext p; simp [B_raw, Matrix.mul_apply, Matrix.transpose_apply]
    rw [hfn]
    refine ContDiffAt.sum fun b _ => (ContDiffAt.sum fun a _ => ?_).mul contDiffAt_const
    have hg : ContDiffAt ℝ 2 (fun q : Plane => B q a b) (Tinv (0, x')) := by
      rw [hTinv_at]; exact hB_cd a b
    exact contDiffAt_const.mul (hg.comp (0, x') hTinv_cd)
  have hB_raw_det : (B_raw (0, x')).det ≠ 0 := by
    simp only [B_raw, hTinv_at, Matrix.det_mul, Matrix.det_transpose]
    exact mul_ne_zero (mul_ne_zero hK hB_det) hK
  refine rodFactorization_of_dual_scaled (α := fun _ => 1) hn'_ne hw' hsym' hB_raw_cd hB_raw_det
    contDiffAt_const one_ne_zero ?_
  filter_upwards [hTinv_tend.eventually hB_fac] with p hp
  have hdiag : WeylMap.rodDiag n_raw p.1 =
      1 + (p.1 ^ 2 - 1) • Matrix.vecMulVec n_raw (dualVector n_raw) := by
    unfold WeylMap.rodDiag WeylMap.rodProj
    ext i j; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring
  have hvec : Matrix.vecMulVec n' w' = Matrix.vecMulVec (K⁻¹ *ᵥ n_raw) (Kᵀ *ᵥ dualVector n_raw) := by
    ext i j
    simp only [n', w', Matrix.vecMulVec_apply, Pi.smul_apply, smul_eq_mul]
    rw [show c * (K⁻¹ *ᵥ n_raw) i * (c⁻¹ * (Kᵀ *ᵥ dualVector n_raw) j) =
      (c * c⁻¹) * ((K⁻¹ *ᵥ n_raw) i * (Kᵀ *ᵥ dualVector n_raw) j) by ring,
      mul_inv_cancel₀ hc, one_mul]
  have hconj : K⁻¹ * (1 + (p.1 ^ 2 - 1) • Matrix.vecMulVec n_raw (dualVector n_raw)) * K =
      1 + (p.1 ^ 2 - 1) • Matrix.vecMulVec n' w' := by
    rw [mul_add, add_mul, Matrix.mul_one, hKinv_K, Matrix.mul_smul, Matrix.smul_mul,
      mul_vecMulVec_mul, hvec]
  show Kᵀ * G_raw (Tinv p) * K = B_raw p * (1 + ((p.1 * 1) ^ 2 - 1) • Matrix.vecMulVec n' w')
  rw [mul_one, hp]
  change Kᵀ * (B (Tinv p) * WeylMap.rodDiag n_raw p.1) * K = _
  rw [hdiag, ← hconj]
  simp only [B_raw, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc K K⁻¹, hK_Kinv, Matrix.one_mul]

/-! ## 2. Smooth 2D Parametric Interval Integrals & `C^∞` Hadamard Division -/

/-- Differentiation under the interval integral `p ↦ ∫ t in 0..1, F (t, p)` for `C¹` `F` on
`(-1/2, 3/2) × U`. -/
theorem hasFDerivAt_paramIntegral {U : Set Plane} (hU : IsOpen U)
    {F : ℝ × Plane → ℝ}
    (hF : ContDiffOn ℝ 1 F (Ioo (-(1 / 2 : ℝ)) (3 / 2) ×ˢ U))
    {z : Plane} (hz : z ∈ U) :
    HasFDerivAt (fun w => ∫ t in (0 : ℝ)..1, F (t, w))
      (Bridges.planeCovector fun a =>
        ∫ t in (0 : ℝ)..1, WeylMap.partialP a (fun u => F (t, u)) z) z := by
  let I₀ : Set ℝ := Ioo (-(1 / 2 : ℝ)) (3 / 2)
  have hI₀_open : IsOpen I₀ := isOpen_Ioo
  have hIcc_sub : Icc (0 : ℝ) 1 ⊆ I₀ := fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩
  obtain ⟨r, hr_pos, hball_sub⟩ := Metric.isOpen_iff.mp hU z hz
  let r₂ : ℝ := r / 2
  have hr₂_pos : 0 < r₂ := half_pos hr_pos
  have hcb_sub : Metric.closedBall z r₂ ⊆ U := fun w hw =>
    hball_sub (lt_of_le_of_lt (Metric.mem_closedBall.mp hw) (by dsimp [r₂]; linarith))
  have hcyl_sub : Icc (0 : ℝ) 1 ×ˢ Metric.closedBall z r₂ ⊆ I₀ ×ˢ U :=
    Set.prod_mono hIcc_sub hcb_sub
  let Φ' : Plane → ℝ → Plane →L[ℝ] ℝ := fun w t =>
    (fderiv ℝ F (t, w)).comp (ContinuousLinearMap.inr ℝ ℝ Plane)
  have hdiff_Φ : ∀ w ∈ Metric.closedBall z r₂, ∀ t ∈ Icc (0 : ℝ) 1,
      HasFDerivAt (fun u => F (t, u)) (Φ' w t) w := fun w hw t ht => by
    have hmem : (t, w) ∈ I₀ ×ˢ U := hcyl_sub ⟨ht, hw⟩
    have hFd : HasFDerivAt F (fderiv ℝ F (t, w)) (t, w) :=
      ((hF.contDiffAt ((hI₀_open.prod hU).mem_nhds hmem)).differentiableAt one_ne_zero).hasFDerivAt
    exact hFd.comp w (hasFDerivAt_prodMk_right t w)
  have hfd_cont : ContinuousOn (fderiv ℝ F) (I₀ ×ˢ U) :=
    hF.continuousOn_fderiv_of_isOpen (hI₀_open.prod hU) le_rfl
  have hΦ'_cont : ContinuousOn (fun p : ℝ × Plane => Φ' p.2 p.1)
      (Icc (0 : ℝ) 1 ×ˢ Metric.closedBall z r₂) := by
    have hclm : Continuous (fun L : (ℝ × Plane) →L[ℝ] ℝ =>
        L.comp (ContinuousLinearMap.inr ℝ ℝ Plane)) :=
      ((ContinuousLinearMap.compL ℝ Plane (ℝ × Plane) ℝ).flip
        (ContinuousLinearMap.inr ℝ ℝ Plane)).continuous
    exact hclm.comp_continuousOn (hfd_cont.mono hcyl_sub)
  have hcomp_cyl : IsCompact (Icc (0 : ℝ) 1 ×ˢ Metric.closedBall z r₂) :=
    isCompact_Icc.prod (isCompact_closedBall z r₂)
  obtain ⟨M, hM⟩ := hcomp_cyl.exists_bound_of_continuousOn hΦ'_cont
  have hF_cont_t : ∀ w ∈ Metric.ball z r₂, ContinuousOn (fun t => F (t, w)) (Icc (0 : ℝ) 1) := by
    intro w hw
    exact hF.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn
      (fun t ht => hcyl_sub ⟨ht, Metric.ball_subset_closedBall hw⟩)
  have hΦ'_cont_z : ContinuousOn (fun t => Φ' z t) (Icc (0 : ℝ) 1) :=
    hΦ'_cont.comp (continuous_id.prodMk continuous_const).continuousOn
      (fun t ht => ⟨ht, Metric.mem_closedBall_self hr₂_pos.le⟩)
  have hF_meas : ∀ᶠ w in 𝓝 z,
      AEStronglyMeasurable (fun t => F (t, w)) (volume.restrict (Set.uIoc (0 : ℝ) 1)) := by
    filter_upwards [Metric.ball_mem_nhds z hr₂_pos] with w hw
    have hsub : Set.uIoc (0 : ℝ) 1 ⊆ Icc (0 : ℝ) 1 := by
      rw [Set.uIoc_of_le zero_le_one]; exact Set.Ioc_subset_Icc_self
    exact ((hF_cont_t w hw).mono hsub).aestronglyMeasurable measurableSet_uIoc
  have hF_int : IntervalIntegrable (fun t => F (t, z)) volume 0 1 :=
    (hF_cont_t z (Metric.mem_ball_self hr₂_pos)).intervalIntegrable_of_Icc zero_le_one
  have hΦ'_meas : AEStronglyMeasurable (fun t => Φ' z t) (volume.restrict (Set.uIoc (0 : ℝ) 1)) := by
    have hsub : Set.uIoc (0 : ℝ) 1 ⊆ Icc (0 : ℝ) 1 := by
      rw [Set.uIoc_of_le zero_le_one]; exact Set.Ioc_subset_Icc_self
    exact (hΦ'_cont_z.mono hsub).aestronglyMeasurable measurableSet_uIoc
  have h_bound : ∀ᵐ t ∂volume, t ∈ Set.uIoc (0 : ℝ) 1 → ∀ w ∈ Metric.ball z r₂, ‖Φ' w t‖ ≤ M := by
    filter_upwards with t ht w hw
    rw [Set.uIoc_of_le zero_le_one] at ht
    exact hM (t, w) ⟨Set.Ioc_subset_Icc_self ht, Metric.ball_subset_closedBall hw⟩
  have h_diff : ∀ᵐ t ∂volume, t ∈ Set.uIoc (0 : ℝ) 1 → ∀ w ∈ Metric.ball z r₂,
      HasFDerivAt (fun u => F (t, u)) (Φ' w t) w := by
    filter_upwards with t ht w hw
    rw [Set.uIoc_of_le zero_le_one] at ht
    exact hdiff_Φ w (Metric.ball_subset_closedBall hw) t (Set.Ioc_subset_Icc_self ht)
  have hderiv := intervalIntegral.hasFDerivAt_integral_of_dominated_of_fderiv_le
    (𝕜 := ℝ) (Metric.ball_mem_nhds z hr₂_pos) hF_meas hF_int hΦ'_meas h_bound
    intervalIntegrable_const h_diff
  suffices heq : (∫ t in (0 : ℝ)..1, Φ' z t) =
      Bridges.planeCovector (fun a => ∫ t in (0 : ℝ)..1, WeylMap.partialP a (fun u => F (t, u)) z) by
    rwa [heq] at hderiv
  refine ContinuousLinearMap.ext fun v => ?_
  have hΦ'_int : IntervalIntegrable (fun t => Φ' z t) volume 0 1 :=
    hΦ'_cont_z.intervalIntegrable_of_Icc zero_le_one
  have happly : (∫ t in (0 : ℝ)..1, Φ' z t) v = ∫ t in (0 : ℝ)..1, (Φ' z t) v := by
    simpa [Function.comp_def] using ((ContinuousLinearMap.apply ℝ ℝ v).intervalIntegral_comp_comm hΦ'_int).symm
  rw [happly, Bridges.planeCovector_apply]
  have hpt : ∀ t ∈ Icc (0 : ℝ) 1,
      (Φ' z t) v = v.1 * WeylMap.partialP 0 (fun u => F (t, u)) z +
        v.2 * WeylMap.partialP 1 (fun u => F (t, u)) z := fun t ht => by
    have hv : v = v.1 • dir 0 + v.2 • dir 1 := by ext <;> simp [dir]
    have hfd_eq : fderiv ℝ (fun u => F (t, u)) z = Φ' z t :=
      (hdiff_Φ z (Metric.mem_closedBall_self hr₂_pos.le) t ht).fderiv
    conv_lhs => rw [hv]
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, ← hfd_eq]
    rfl
  have hint_a : ∀ a : Fin 2,
      IntervalIntegrable (fun t => WeylMap.partialP a (fun u => F (t, u)) z) volume 0 1 := by
    intro a
    have heq_a : EqOn (fun t => WeylMap.partialP a (fun u => F (t, u)) z)
        (fun t => Φ' z t (dir a)) (Icc (0 : ℝ) 1) := fun t ht => by
      have hfd_eq : fderiv ℝ (fun u => F (t, u)) z = Φ' z t :=
        (hdiff_Φ z (Metric.mem_closedBall_self hr₂_pos.le) t ht).fderiv
      dsimp only
      unfold WeylMap.partialP
      rw [hfd_eq]
    exact (((ContinuousLinearMap.apply ℝ ℝ (dir a)).continuous.comp_continuousOn hΦ'_cont_z).congr
      heq_a).intervalIntegrable_of_Icc zero_le_one
  have hcongr_int : ∫ t in (0 : ℝ)..1, (Φ' z t) v =
      ∫ t in (0 : ℝ)..1, (v.1 * WeylMap.partialP 0 (fun u => F (t, u)) z +
        v.2 * WeylMap.partialP 1 (fun u => F (t, u)) z) := by
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [Set.uIcc_of_le zero_le_one] at ht
    exact hpt t ht
  rw [hcongr_int, intervalIntegral.integral_add ((hint_a 0).const_mul v.1) ((hint_a 1).const_mul v.2),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]

/-- Smoothness (`C^∞`) of a parametric interval integral `p ↦ ∫ t in 0..1, F (t, p)` on open `U`
when `F` is `C^∞` on `(-1/2, 3/2) × U`. -/
theorem contDiffOn_paramIntegral {U : Set Plane} (hU : IsOpen U)
    {F : ℝ × Plane → ℝ}
    (hF : ContDiffOn ℝ ∞ F (Ioo (-(1 / 2 : ℝ)) (3 / 2) ×ˢ U)) :
    ContDiffOn ℝ ∞ (fun w => ∫ t in (0 : ℝ)..1, F (t, w)) U := by
  let I₀ : Set ℝ := Ioo (-(1 / 2 : ℝ)) (3 / 2)
  have hI₀_open : IsOpen I₀ := isOpen_Ioo
  have hstep : ∀ k : ℕ, ∀ (G : ℝ × Plane → ℝ),
      ContDiffOn ℝ ∞ G (I₀ ×ˢ U) →
      ContDiffOn ℝ (k : WithTop ℕ∞) (fun w => ∫ t in (0 : ℝ)..1, G (t, w)) U := by
    intro k
    induction k with
    | zero =>
      intro G hG z hz
      have hd := hasFDerivAt_paramIntegral hU (hG.of_le (by simp)) hz
      exact (contDiffAt_zero.mpr ⟨U, hU.mem_nhds hz, fun w hw =>
        (hasFDerivAt_paramIntegral hU (hG.of_le (by simp)) hw).continuousAt.continuousWithinAt⟩).contDiffWithinAt
    | succ k ih =>
      intro G hG
      have hG_part : ∀ a : Fin 2, ContDiffOn ℝ ∞
          (fun p : ℝ × Plane => WeylMap.partialP a (fun u => G (p.1, u)) p.2) (I₀ ×ˢ U) := by
        intro a p hp
        have hG_at : ContDiffAt ℝ ∞ G p := hG.contDiffAt ((hI₀_open.prod hU).mem_nhds hp)
        have hfd_at : ContDiffAt ℝ ∞ (fun q : ℝ × Plane => fderiv ℝ G q (0, dir a)) p :=
          (hG_at.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const
        have hev : (fun q : ℝ × Plane => WeylMap.partialP a (fun u => G (q.1, u)) q.2) =ᶠ[𝓝 p]
            (fun q : ℝ × Plane => fderiv ℝ G q (0, dir a)) := by
          filter_upwards [(hI₀_open.prod hU).mem_nhds hp] with q hq
          have hGd : DifferentiableAt ℝ G q :=
            (hG.contDiffAt ((hI₀_open.prod hU).mem_nhds hq)).differentiableAt (by simp)
          have hpair : HasFDerivAt (fun u : Plane => (q.1, u))
              ((0 : Plane →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ Plane)) q.2 :=
            (hasFDerivAt_const q.1 q.2).prodMk (hasFDerivAt_id q.2)
          have hcomp := (hGd.hasFDerivAt.comp q.2 hpair).fderiv
          unfold WeylMap.partialP
          change fderiv ℝ (G ∘ fun u : Plane => (q.1, u)) q.2 (dir a) = _
          rw [hcomp, ContinuousLinearMap.comp_apply]
          rfl
        exact (hfd_at.congr_of_eventuallyEq hev).contDiffWithinAt
      exact Bridges.contDiffOn_succ_of_hasFDerivAt_planeCovector (k := k) hU
        (fun z hz => hasFDerivAt_paramIntegral hU (hG.of_le (by simp)) hz)
        (fun a => ih _ (hG_part a))
  intro z hz
  have hAt : ContDiffAt ℝ ∞ (fun w => ∫ t in (0 : ℝ)..1, F (t, w)) z := by
    rw [contDiffAt_infty]
    intro k
    exact (hstep k F hF).contDiffAt (hU.mem_nhds hz)
  exact hAt.contDiffWithinAt

/-- **`C^∞` 2D Hadamard first division in `p.1`**: if `H` is `C^∞` on `(-δ, δ) × (z₀ - δ, z₀ + δ)`
and vanishes on `{p.1 = 0}`, then `g(p) := ∫₀¹ ∂_0 H(t p.1, p.2) dt` is `C^∞` on
`(-δ/2, δ/2) × (z₀ - δ/2, z₀ + δ/2)`, satisfies `H p = p.1 * g p`, and `g(0, z) = ∂_0 H(0, z)`. -/
theorem hadamard_div_fst_smooth {H : Plane → ℝ} {δ z₀ : ℝ} (hδ : 0 < δ)
    (hH : ContDiffOn ℝ ∞ H (Ioo (-δ) δ ×ˢ Ioo (z₀ - δ) (z₀ + δ)))
    (h0 : ∀ z ∈ Ioo (z₀ - δ) (z₀ + δ), H (0, z) = 0) :
    let U : Set Plane := Ioo (-(δ / 2)) (δ / 2) ×ˢ Ioo (z₀ - δ / 2) (z₀ + δ / 2)
    let g : Plane → ℝ := fun p => ∫ t in (0 : ℝ)..1, WeylMap.partialP 0 H (t * p.1, p.2)
    ContDiffOn ℝ ∞ g U ∧
    (∀ p ∈ U, H p = p.1 * g p) ∧
    (∀ z ∈ Ioo (z₀ - δ / 2) (z₀ + δ / 2), g (0, z) = WeylMap.partialP 0 H (0, z)) := by
  intro U g
  let Q : Set Plane := Ioo (-δ) δ ×ˢ Ioo (z₀ - δ) (z₀ + δ)
  have hQ_open : IsOpen Q := isOpen_Ioo.prod isOpen_Ioo
  have hU_open : IsOpen U := isOpen_Ioo.prod isOpen_Ioo
  have hP0_sm : ContDiffOn ℝ ∞ (WeylMap.partialP 0 H) Q := fun p hp =>
    (((hH.contDiffAt (hQ_open.mem_nhds hp)).fderiv_right (m := ∞) (by simp)).clm_apply
      contDiffAt_const).contDiffWithinAt
  let φ : ℝ × Plane → Plane := fun q => (q.1 * q.2.1, q.2.2)
  have hφ_sm : ContDiff ℝ ∞ φ :=
    (contDiff_fst.mul (contDiff_fst.comp contDiff_snd)).prodMk (contDiff_snd.comp contDiff_snd)
  have hφ_maps : MapsTo φ (Ioo (-(1 / 2 : ℝ)) (3 / 2) ×ˢ U) Q := by
    rintro ⟨t, r, z⟩ ⟨ht, hr, hz⟩
    have ht_abs : |t| < 3 / 2 := abs_lt.mpr ⟨by linarith [ht.1], ht.2⟩
    have hr_abs : |r| < δ / 2 := abs_lt.mpr hr
    have htr : |t * r| < δ := by
      rw [abs_mul]
      calc |t| * |r| ≤ (3 / 2) * (δ / 2) :=
            mul_le_mul ht_abs.le hr_abs.le (abs_nonneg r) (by norm_num)
        _ < δ := by linarith
    exact ⟨abs_lt.mp htr, by linarith [hz.1], by linarith [hz.2]⟩
  have hg_sm : ContDiffOn ℝ ∞ g U :=
    contDiffOn_paramIntegral hU_open (hP0_sm.comp hφ_sm.contDiffOn hφ_maps)
  refine ⟨hg_sm, fun p hp => ?_, fun z hz => ?_⟩
  · have hderiv : ∀ t ∈ uIcc (0 : ℝ) 1,
        HasDerivAt (fun s => H (s * p.1, p.2)) (p.1 * WeylMap.partialP 0 H (t * p.1, p.2)) t := by
      intro t ht
      rw [Set.uIcc_of_le zero_le_one] at ht
      have ht_mem : t ∈ Ioo (-(1 / 2 : ℝ)) (3 / 2) := ⟨by linarith [ht.1], by linarith [ht.2]⟩
      have hmem : (t * p.1, p.2) ∈ Q := hφ_maps (show (t, p) ∈ Ioo (-(1 / 2 : ℝ)) (3 / 2) ×ˢ U from ⟨ht_mem, hp⟩)
      have hHd : HasFDerivAt H (fderiv ℝ H (t * p.1, p.2)) (t * p.1, p.2) :=
        ((hH.contDiffAt (hQ_open.mem_nhds hmem)).differentiableAt (by simp)).hasFDerivAt
      have hline : HasDerivAt (fun s : ℝ => (s * p.1, p.2)) (p.1, 0) t :=
        ((hasDerivAt_id t).mul_const p.1 |>.congr_deriv (one_mul p.1)).prodMk (hasDerivAt_const t p.2)
      have hcomp := hHd.comp_hasDerivAt t hline
      have hv : (p.1, (0 : ℝ)) = p.1 • dir 0 := by ext <;> simp [dir]
      rw [hv, map_smul, smul_eq_mul] at hcomp
      exact hcomp
    have hcont : ContinuousOn (fun t => p.1 * WeylMap.partialP 0 H (t * p.1, p.2)) (Icc (0 : ℝ) 1) :=
      continuousOn_const.mul ((hP0_sm.continuousOn.comp
        ((continuous_id.mul continuous_const).prodMk continuous_const).continuousOn
        (fun t ht => hφ_maps (show (t, p) ∈ Ioo (-(1 / 2 : ℝ)) (3 / 2) ×ˢ U from
          ⟨⟨by linarith [ht.1], by linarith [ht.2]⟩, hp⟩))))
    have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (hcont.intervalIntegrable_of_Icc zero_le_one)
    rw [intervalIntegral.integral_const_mul] at hint
    have h0z : H (0, p.2) = 0 := h0 p.2 ⟨by linarith [hp.2.1], by linarith [hp.2.2]⟩
    simp only [one_mul, zero_mul, h0z, sub_zero] at hint
    exact hint.symm
  · simp [g]

/-- **`C^∞` 2D Hadamard second division in `p.1`**: if `H` is `C^∞` on `(-δ, δ) × (z₀ - δ, z₀ + δ)`
with `H(0, z) = 0` and `∂_0 H(0, z) = 0`, applying `hadamard_div_fst_smooth` twice yields a `C^∞`
quotient `h` on `(-δ/4, δ/4) × (z₀ - δ/4, z₀ + δ/4)` with `H p = p.1 ^ 2 * h p`. -/
theorem hadamard_div_fst_sq_smooth {H : Plane → ℝ} {δ z₀ : ℝ} (hδ : 0 < δ)
    (hH : ContDiffOn ℝ ∞ H (Ioo (-δ) δ ×ˢ Ioo (z₀ - δ) (z₀ + δ)))
    (h0 : ∀ z ∈ Ioo (z₀ - δ) (z₀ + δ), H (0, z) = 0)
    (hd0 : ∀ z ∈ Ioo (z₀ - δ) (z₀ + δ), WeylMap.partialP 0 H (0, z) = 0) :
    let U₂ : Set Plane := Ioo (-(δ / 4)) (δ / 4) ×ˢ Ioo (z₀ - δ / 4) (z₀ + δ / 4)
    ∃ h : Plane → ℝ, ContDiffOn ℝ ∞ h U₂ ∧ ∀ p ∈ U₂, H p = p.1 ^ 2 * h p := by
  intro U₂
  obtain ⟨hg_sm, hg_eq, hg_0⟩ := hadamard_div_fst_smooth hδ hH h0
  let g : Plane → ℝ := fun p => ∫ t in (0 : ℝ)..1, WeylMap.partialP 0 H (t * p.1, p.2)
  have hg_zero : ∀ z ∈ Ioo (z₀ - δ / 2) (z₀ + δ / 2), g (0, z) = 0 := fun z hz => by
    change (fun p : Plane => ∫ t in (0 : ℝ)..1, WeylMap.partialP 0 H (t * p.1, p.2)) (0, z) = 0
    rw [hg_0 z hz]
    exact hd0 z ⟨by linarith [hz.1], by linarith [hz.2]⟩
  obtain ⟨hh_sm, hh_eq, _⟩ := hadamard_div_fst_smooth (half_pos hδ) hg_sm hg_zero
  let h : Plane → ℝ := fun p => ∫ t in (0 : ℝ)..1, WeylMap.partialP 0 g (t * p.1, p.2)
  have hU₂_eq : Ioo (-((δ / 2) / 2)) ((δ / 2) / 2) ×ˢ
      Ioo (z₀ - (δ / 2) / 2) (z₀ + (δ / 2) / 2) = U₂ := by
    ext ⟨r, z⟩; simp only [U₂, mem_prod, Set.mem_Ioo]; constructor <;> rintro ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ <;>
      exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  rw [hU₂_eq] at hh_sm hh_eq
  refine ⟨h, hh_sm, fun p hp => ?_⟩
  have hp1 : p ∈ Ioo (-(δ / 2)) (δ / 2) ×ˢ Ioo (z₀ - δ / 2) (z₀ + δ / 2) :=
    ⟨⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩, ⟨by linarith [hp.2.1], by linarith [hp.2.2]⟩⟩
  rw [hg_eq p hp1]
  have hgp : g p = p.1 * h p := hh_eq p hp
  change p.1 * g p = p.1 ^ 2 * h p
  rw [hgp]; ring

/-- **`C^∞` 2D Hadamard first division in `p.2`** (obtained by swapping coordinates). -/
theorem hadamard_div_snd_smooth {H : Plane → ℝ} {δ r₀ : ℝ} (hδ : 0 < δ)
    (hH : ContDiffOn ℝ ∞ H (Ioo (r₀ - δ) (r₀ + δ) ×ˢ Ioo (-δ) δ))
    (h0 : ∀ r ∈ Ioo (r₀ - δ) (r₀ + δ), H (r, 0) = 0) :
    let U : Set Plane := Ioo (r₀ - δ / 2) (r₀ + δ / 2) ×ˢ Ioo (-(δ / 2)) (δ / 2)
    ∃ g : Plane → ℝ, ContDiffOn ℝ ∞ g U ∧ (∀ p ∈ U, H p = p.2 * g p) ∧
      (∀ r ∈ Ioo (r₀ - δ / 2) (r₀ + δ / 2), g (r, 0) = WeylMap.partialP 1 H (r, 0)) := by
  intro U
  let H' : Plane → ℝ := fun q => H (q.2, q.1)
  have hswap : ContDiff ℝ ∞ (fun q : Plane => (q.2, q.1)) := contDiff_snd.prodMk contDiff_fst
  have hH'_sm : ContDiffOn ℝ ∞ H' (Ioo (-δ) δ ×ˢ Ioo (r₀ - δ) (r₀ + δ)) :=
    hH.comp hswap.contDiffOn (fun q hq => ⟨hq.2, hq.1⟩)
  obtain ⟨hg'_sm, hg'_eq, hg'_0⟩ := hadamard_div_fst_smooth hδ hH'_sm h0
  let g' : Plane → ℝ := fun q => ∫ t in (0 : ℝ)..1, WeylMap.partialP 0 H' (t * q.1, q.2)
  refine ⟨fun p => g' (p.2, p.1), hg'_sm.comp hswap.contDiffOn (fun p hp => ⟨hp.2, hp.1⟩),
    fun p hp => hg'_eq (p.2, p.1) ⟨hp.2, hp.1⟩, fun r hr => ?_⟩
  rw [hg'_0 r hr]
  have hQ_open : IsOpen (Ioo (r₀ - δ) (r₀ + δ) ×ˢ Ioo (-δ) δ) := isOpen_Ioo.prod isOpen_Ioo
  have hHd : DifferentiableAt ℝ H (r, 0) :=
    (hH.contDiffAt (hQ_open.mem_nhds ⟨⟨by linarith [hr.1], by linarith [hr.2]⟩,
      ⟨by linarith, hδ⟩⟩)).differentiableAt (by simp)
  have hcomp := (hHd.hasFDerivAt.comp (0, r)
    ((ContinuousLinearMap.snd ℝ ℝ ℝ).prod (ContinuousLinearMap.fst ℝ ℝ ℝ)).hasFDerivAt).fderiv
  unfold WeylMap.partialP
  change fderiv ℝ (H ∘ (ContinuousLinearMap.snd ℝ ℝ ℝ).prod (ContinuousLinearMap.fst ℝ ℝ ℝ)) (0, r) (1, 0) =
    fderiv ℝ H (r, 0) (0, 1)
  rw [hcomp]; rfl

/-! ## 3. Closedness of Shift Forms, Block-Schur Determinant, and Connected-Slice Hodge Extension -/

/-- **Exact closedness of circularity shift 1-forms** on any smooth regular 2D section `σ`:
`∂_0 ((G⁻¹ g_mix) i 1) = ∂_1 ((G⁻¹ g_mix) i 0)` everywhere on `V`. -/
theorem schur_shift_closed (S : SmoothVacuumBlackHoleExterior) (c1 : OrbitManifoldData S)
    {V : Set Plane} (hV : IsOpen V) {σ : Plane → S.M}
    (hσ_sm : ContMDiffOn 𝓘(ℝ, Plane) 𝓘(ℝ, Coord5) ∞ σ V)
    (hσ_reg : ∀ z ∈ V, σ z ∈ regularExterior S)
    {z₀ : Plane} (hz₀ : z₀ ∈ V) (i : Fin 3) :
    let g_mix : Plane → Matrix (Fin 3) (Fin 2) ℝ := fun z => Matrix.of fun k a =>
      S.g.form (σ z) (killingVec S k (σ z))
        (mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Coord5) σ z (planeBasis a))
    WeylMap.partialP 0 (fun z => ((S.killingGram (σ z))⁻¹ * g_mix z) i 1) z₀ =
    WeylMap.partialP 1 (fun z => ((S.killingGram (σ z))⁻¹ * g_mix z) i 0) z₀ := by
  intro g_mix
  obtain ⟨lc, hmem⟩ := c1.atlas (c1.proj (σ z₀))
  let φ : Plane → Plane := fun z => lc.chart (c1.proj (σ z))
  have hσ_at : ContMDiffAt 𝓘(ℝ, Plane) 𝓘(ℝ, Coord5) ∞ σ z₀ := hσ_sm.contMDiffAt (hV.mem_nhds hz₀)
  have hsec_proj : c1.proj (lc.sec (φ z₀)) = c1.proj (σ z₀) := by
    rw [lc.proj_sec (φ z₀) (lc.chart.map_source hmem), lc.chart.left_inv hmem]
  obtain ⟨s₀, θ₁₀, θ₂₀, horb⟩ :=
    (c1.proj_fiber_eq (lc.sec (φ z₀)) (lc.sec_mem _ (lc.chart.map_source hmem))
      (σ z₀) (hσ_reg z₀ hz₀)).mp hsec_proj
  let v₀ : Slot → ℝ := fun s => match s with
    | .inl 0 => (φ z₀).1 | .inl 1 => (φ z₀).2
    | .inr 0 => s₀ | .inr 1 => θ₁₀ | .inr 2 => θ₂₀
  let x₀ : Coord5 := slotToCoord5 v₀
  let F : Coord5 → S.M := fun x => circularChartMap S lc.sec (slotToCoord5.symm x)
  let U₅ : Set Coord5 := (WeylMap.liftPlane ∘ slotToCoord5.symm) ⁻¹' lc.chart.target
  have hU₅_open : IsOpen U₅ :=
    lc.chart.open_target.preimage (WeylMap.liftPlane.continuous.comp slotToCoord5.symm.continuous)
  have hv₀_lift : WeylMap.liftPlane v₀ = φ z₀ := by ext <;> rfl
  have hx₀_U₅ : x₀ ∈ U₅ := by
    change WeylMap.liftPlane (slotToCoord5.symm (slotToCoord5 v₀)) ∈ lc.chart.target
    rw [slotToCoord5.symm_apply_apply, hv₀_lift]; exact lc.chart.map_source hmem
  have hFx₀ : F x₀ = σ z₀ := by
    change circularChartMap S lc.sec (slotToCoord5.symm (slotToCoord5 v₀)) = σ z₀
    rw [slotToCoord5.symm_apply_apply]; exact horb
  have hF_sm : ContMDiffOn 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) ∞ F U₅ :=
    (circularChartMap_smooth S lc.sec_smooth).comp
      slotToCoord5.symm.contDiff.contMDiff.contMDiffOn (fun _ hx => hx)
  have hF_bij : Function.Bijective (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) F x₀) := by
    have hcomp := mfderiv_comp x₀
      (((circularChartMap_smooth S lc.sec_smooth).contMDiffAt
        ((lc.chart.open_target.preimage WeylMap.liftPlane.continuous).mem_nhds
          (show WeylMap.liftPlane (slotToCoord5.symm x₀) ∈ lc.chart.target by
            rw [slotToCoord5.symm_apply_apply, hv₀_lift]; exact lc.chart.map_source hmem))).mdifferentiableAt (by simp))
      (slotToCoord5.symm.contDiff.contMDiff (n := ∞) |>.mdifferentiableAt (by simp))
    have hF_eq : F = circularChartMap S lc.sec ∘ slotToCoord5.symm := rfl
    rw [hF_eq, hcomp]
    have h1 : Function.Bijective (mfderiv 𝓘(ℝ, Slot → ℝ) 𝓘(ℝ, Coord5)
        (circularChartMap S lc.sec) (slotToCoord5.symm x₀)) := by
      rw [slotToCoord5.symm_apply_apply]
      exact lc.local_diffeo (φ z₀) (lc.chart.map_source hmem) s₀ θ₁₀ θ₂₀
    have h2 : Function.Bijective (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Slot → ℝ) slotToCoord5.symm x₀) := by
      have hfun : (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Slot → ℝ) slotToCoord5.symm x₀ : Coord5 → Slot → ℝ) =
          (slotToCoord5.symm : Coord5 → Slot → ℝ) := by
        ext w; rw [mfderiv_eq_fderiv]; exact DFunLike.congr_fun slotToCoord5.symm.fderiv w
      rw [hfun]; exact slotToCoord5.symm.bijective
    exact h1.comp h2
  obtain ⟨c, hc_atlas, hFx₀_src, _, hc_sub, hc_symm⟩ :=
    exists_chart_of_local_diffeo hU₅_open hF_sm hx₀_U₅ hF_bij
  rw [hFx₀] at hFx₀_src
  let ψ : Plane → Slot → ℝ := fun z => slotToCoord5.symm (c (σ z))
  let W : Set Plane := V ∩ σ ⁻¹' c.source
  have hW_open : IsOpen W := hσ_sm.continuousOn.isOpen_inter_preimage hV c.open_source
  have hz₀_W : z₀ ∈ W := ⟨hz₀, hFx₀_src⟩
  have hψ_sm : ContDiffOn ℝ ∞ ψ W := fun z hz => by
    have h1 : ContMDiffAt 𝓘(ℝ, Plane) 𝓘(ℝ, Coord5) ∞ (c ∘ σ) z :=
      (contMDiffAt_of_mem_maximalAtlas hc_atlas hz.2).comp z (hσ_sm.contMDiffAt (hV.mem_nhds hz.1))
    exact (slotToCoord5.symm.contDiff.contDiffAt.comp z (contMDiffAt_iff_contDiffAt.mp h1)).contDiffWithinAt
  -- On `W`, `σ z = circularChartMap S lc.sec (ψ z)` so `∂_a (ψ · (.inr i)) = (G⁻¹ g_mix) i a`!
  have hshift_eq : ∀ z ∈ W, ∀ a : Fin 2,
      ((S.killingGram (σ z))⁻¹ * g_mix z) i a =
        WeylMap.partialP a (fun u => ψ u (.inr i)) z := by
    intro z hz a
    have hσ_ev : σ =ᶠ[𝓝 z] fun u => circularChartMap S lc.sec (ψ u) := by
      filter_upwards [hW_open.mem_nhds hz] with u hu
      have h1 := hc_symm (c (σ u)) (c.map_source hu.2)
      rw [c.left_inv hu.2] at h1
      exact h1
    have hσ_z : σ z = circularChartMap S lc.sec (ψ z) := hσ_ev.self_of_nhds
    have hψ_tgt : WeylMap.liftPlane (ψ z) ∈ lc.chart.target := hc_sub (c.map_source hz.2)
    have hψ_at : ContDiffAt ℝ ∞ ψ z := hψ_sm.contDiffAt (hW_open.mem_nhds hz)
    have hcirc_d : MDifferentiableAt 𝓘(ℝ, Slot → ℝ) 𝓘(ℝ, Coord5)
        (circularChartMap S lc.sec) (ψ z) :=
      ((circularChartMap_smooth S lc.sec_smooth).contMDiffAt
        ((lc.chart.open_target.preimage WeylMap.liftPlane.continuous).mem_nhds hψ_tgt)).mdifferentiableAt (by simp)
    let Dψ : Plane →L[ℝ] (Slot → ℝ) := fderiv ℝ ψ z
    have hderiv_σ : ∀ b : Fin 2,
        mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Coord5) σ z (planeBasis b) =
          ∑ s : Slot, Dψ (planeBasis b) s •
            mfderiv 𝓘(ℝ, Slot → ℝ) 𝓘(ℝ, Coord5) (circularChartMap S lc.sec) (ψ z) (Pi.single s 1) := by
      intro b
      rw [hσ_ev.mfderiv_eq]
      have hcomp := mfderiv_comp z hcirc_d ((contMDiffAt_iff_contDiffAt.mpr hψ_at).mdifferentiableAt (by simp))
      have hval := DFunLike.congr_fun hcomp (planeBasis b)
      change mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Coord5) (fun u => circularChartMap S lc.sec (ψ u)) z (planeBasis b) =
        mfderiv 𝓘(ℝ, Slot → ℝ) 𝓘(ℝ, Coord5) (circularChartMap S lc.sec) (ψ z)
          (mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Slot → ℝ) ψ z (planeBasis b)) at hval
      change mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Coord5) (fun u => circularChartMap S lc.sec (ψ u)) z (planeBasis b) = _
      rw [hval, mfderiv_eq_fderiv]
      change mfderiv 𝓘(ℝ, Slot → ℝ) 𝓘(ℝ, Coord5) (circularChartMap S lc.sec) (ψ z) (Dψ (planeBasis b)) = _
      conv_lhs => rw [WeylMap.slotFrame (Dψ (planeBasis b))]
      rw [map_sum]
      refine Finset.sum_congr rfl fun s _ => ?_; rw [map_smul]; rfl
    have hpair_circ : ∀ s t : Slot,
        S.g.form (σ z)
          (mfderiv 𝓘(ℝ, Slot → ℝ) 𝓘(ℝ, Coord5) (circularChartMap S lc.sec) (ψ z) (Pi.single s 1))
          (mfderiv 𝓘(ℝ, Slot → ℝ) 𝓘(ℝ, Coord5) (circularChartMap S lc.sec) (ψ z) (Pi.single t 1)) =
        WeylMap.blockMetric lc.q (fun u => S.killingGram (lc.sec u)) (WeylMap.liftPlane (ψ z)) s t := by
      intro s t
      have hpb := lc_metric_pullback_v S c1 lc (v := ψ z) hψ_tgt s t
      rwa [← hσ_z] at hpb
    have hG_eq : S.killingGram (σ z) = S.killingGram (lc.sec (WeylMap.liftPlane (ψ z))) := by
      rw [hσ_z]; unfold circularChartMap
      rw [killingGram_station, killingGram_axial]; rfl
    let α_mat : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of fun k b => Dψ (planeBasis b) (.inr k)
    have hg_mix_eq : g_mix z = S.killingGram (σ z) * α_mat := by
      ext k b
      simp only [g_mix, Matrix.of_apply, Matrix.mul_apply, α_mat, hderiv_σ b]
      have hkill : killingVec S k (σ z) =
          mfderiv 𝓘(ℝ, Slot → ℝ) 𝓘(ℝ, Coord5) (circularChartMap S lc.sec) (ψ z) (Pi.single (.inr k) 1) := by
        have h1 := circularChartMap_deriv_inr S lc.chart.open_target lc.sec_smooth hψ_tgt k
        rw [← hσ_z] at h1
        exact h1.symm
      rw [hkill, map_sum]
      simp_rw [map_smul, hpair_circ]
      rw [Fintype.sum_sum_type]
      simp only [smul_eq_mul]
      have h0 : ∑ c : Fin 2, Dψ (planeBasis b) (.inl c) *
          WeylMap.blockMetric lc.q (fun u => S.killingGram (lc.sec u)) (WeylMap.liftPlane (ψ z)) (.inr k) (.inl c) = 0 := by
        simp [WeylMap.blockMetric, Matrix.fromBlocks_apply₂₁]
      rw [h0, zero_add]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [WeylMap.blockMetric, Matrix.fromBlocks_apply₂₂, ← hG_eq, mul_comm]
    have hG_unit : IsUnit (S.killingGram (σ z)).det :=
      isUnit_iff_ne_zero.mpr (killingGram_det_neg_of_regular S (hσ_reg z hz.1)).ne
    rw [hg_mix_eq, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hG_unit, Matrix.one_mul]
    change Dψ (planeBasis a) (.inr i) = WeylMap.partialP a (fun u => ψ u (.inr i)) z
    let ev : (Slot → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (.inr i)
    have hcomp_ev := (ev.hasFDerivAt.comp z (hψ_at.differentiableAt (by simp)).hasFDerivAt).fderiv
    have hev_a := DFunLike.congr_fun hcomp_ev (planeBasis a)
    change fderiv ℝ (fun u => ψ u (.inr i)) z (planeBasis a) = Dψ (planeBasis a) (.inr i) at hev_a
    rw [← hev_a]; fin_cases a <;> rfl
  have hev0 : (fun z => ((S.killingGram (σ z))⁻¹ * g_mix z) i 0) =ᶠ[𝓝 z₀]
      WeylMap.partialP 0 (fun u => ψ u (.inr i)) := by
    filter_upwards [hW_open.mem_nhds hz₀_W] with z hz using hshift_eq z hz 0
  have hev1 : (fun z => ((S.killingGram (σ z))⁻¹ * g_mix z) i 1) =ᶠ[𝓝 z₀]
      WeylMap.partialP 1 (fun u => ψ u (.inr i)) := by
    filter_upwards [hW_open.mem_nhds hz₀_W] with z hz using hshift_eq z hz 1
  rw [WeylMap.partialP_congr hev1, WeylMap.partialP_congr hev0]
  have hf_c2 : ContDiffAt ℝ 2 (fun u => ψ u (.inr i)) z₀ :=
    ((ContinuousLinearMap.proj (R := ℝ) (.inr i)).contDiff.contDiffAt.comp z₀
      (hψ_sm.contDiffAt (hW_open.mem_nhds hz₀_W))).of_le (by simp)
  exact WeylMap.partialP_comm hf_c2 0 1

/-- Block-Schur determinant identity for a `3 + 2` block matrix `fromBlocks H P Pᵀ B`:
when `H.det ≠ 0`, `det (fromBlocks H P Pᵀ B) = H.det * det (B - Pᵀ * H⁻¹ * P)`. -/
theorem det_fromBlocks_schur (H : Mat) (P : Matrix (Fin 3) (Fin 2) ℝ)
    (B : WeylMap.BaseMat) (hH : H.det ≠ 0) :
    (Matrix.fromBlocks H P Pᵀ B).det = H.det * (B - Pᵀ * H⁻¹ * P).det := by
  have hHu : IsUnit H.det := isUnit_iff_ne_zero.mpr hH
  have hfac : Matrix.fromBlocks H P Pᵀ B =
      Matrix.fromBlocks (1 : Mat) (0 : Matrix (Fin 3) (Fin 2) ℝ) (Pᵀ * H⁻¹) (1 : WeylMap.BaseMat) *
      Matrix.fromBlocks H P (0 : Matrix (Fin 2) (Fin 3) ℝ) (B - Pᵀ * H⁻¹ * P) := by
    rw [Matrix.fromBlocks_multiply]
    congr 1 <;> simp [Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hHu]
  rw [hfac, Matrix.det_mul, Matrix.det_fromBlocks_zero₁₂, Matrix.det_fromBlocks_zero₂₁,
    Matrix.det_one, Matrix.det_one, mul_one, one_mul]

/-- Permuting a `5 × 5` matrix by an equivalence `e : Fin 3 ⊕ Fin 2 ≃ Fin 5` preserves determinant
up to a sign `±1` (so `(M.submatrix e e).det = M.det` or `-M.det`, hence nonzero iff `M.det ≠ 0`). -/
lemma det_submatrix_equiv_ne_zero {n m : Type*} [Fintype n] [Fintype m]
    [DecidableEq n] [DecidableEq m] (M : Matrix m m ℝ) (e : n ≃ m) :
    (M.submatrix e e).det ≠ 0 ↔ M.det ≠ 0 := by
  rw [Matrix.det_submatrix_equiv_self e M]

/-- **Connected-slice Hodge conjugacy with constant sign**: on any connected open `V_reg ⊆ Plane`
with smooth `σ : V_reg → regularExterior S` whose Schur-complement metric `q` is smooth and
`IsPosDef2`, `raw.nhc.xB ∘ c1.proj ∘ σ` satisfies `dx = τ *_q dy` with constant `τ ∈ {1, -1}`,
so `hodgeStar q y` is closed on `V_reg`. -/
theorem section_hodge_const_sign {S : SmoothVacuumBlackHoleExterior} {c1 : OrbitManifoldData S}
    (raw : RawGlobalWeylDiffeo S c1)
    {V_reg : Set Plane} (hV_open : IsOpen V_reg) (hV_conn : IsConnected V_reg)
    {σ : Plane → S.M} (hσ_sm : ContMDiffOn 𝓘(ℝ, Plane) 𝓘(ℝ, Coord5) ∞ σ V_reg)
    (hσ_reg : ∀ z ∈ V_reg, σ z ∈ regularExterior S)
    {q : Plane → WeylMap.BaseMat}
    (hq_sm : ∀ a b, ContDiffOn ℝ ∞ (fun z => q z a b) V_reg)
    (hq_pos : ∀ z ∈ V_reg, WeylMap.IsPosDef2 (q z))
    (hq_schur : ∀ z ∈ V_reg, q z =
      (Matrix.of fun a b =>
        S.g.form (σ z)
          (mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Coord5) σ z (planeBasis a))
          (mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Coord5) σ z (planeBasis b))) -
      (Matrix.of fun i a =>
        S.g.form (σ z) (killingVec S i (σ z))
          (mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Coord5) σ z (planeBasis a)))ᵀ *
        (S.killingGram (σ z))⁻¹ *
        (Matrix.of fun i a =>
          S.g.form (σ z) (killingVec S i (σ z))
            (mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Coord5) σ z (planeBasis a)))) :
    let yσ : Plane → ℝ := fun u => yB S c1 (c1.proj (σ u))
    let xσ : Plane → ℝ := fun u => raw.nhc.xB (c1.proj (σ u))
    ContDiffOn ℝ ∞ yσ V_reg ∧
    ContDiffOn ℝ ∞ xσ V_reg ∧
    ∃ τ : ℝ, (τ = 1 ∨ τ = -1) ∧
      (∀ z ∈ V_reg, ∀ a : Fin 2, WeylMap.partialP a xσ z = τ * WeylMap.hodgeStar q yσ z a) ∧
      (∀ z ∈ V_reg,
        WeylMap.partialP 0 (fun w => WeylMap.hodgeStar q yσ w 1) z =
        WeylMap.partialP 1 (fun w => WeylMap.hodgeStar q yσ w 0) z) := by
  intro yσ xσ
  have hproj_σ : ContMDiffOn 𝓘(ℝ, Plane) 𝓘(ℝ, Plane) ∞ (fun u => c1.proj (σ u)) V_reg :=
    c1.proj_smooth.comp hσ_sm hσ_reg
  have hyσ_sm : ContDiffOn ℝ ∞ yσ V_reg :=
    contMDiffOn_iff_contDiffOn.mp ((yB_smooth S c1).comp_contMDiffOn hproj_σ)
  have hxσ_sm : ContDiffOn ℝ ∞ xσ V_reg :=
    contMDiffOn_iff_contDiffOn.mp (raw.nhc.xB_smooth.comp_contMDiffOn hproj_σ)
  -- At every `z ∈ V_reg`, `dxσ = ± *_q dyσ` and `*_q dyσ ≠ 0`
  have hpoint : ∀ z ∈ V_reg,
      (∃ τz : ℝ, (τz = 1 ∨ τz = -1) ∧ ∀ a : Fin 2, WeylMap.partialP a xσ z = τz * WeylMap.hodgeStar q yσ z a) ∧
      ∃ a : Fin 2, WeylMap.hodgeStar q yσ z a ≠ 0 := by
    intro z hz
    obtain ⟨lc, hlc⟩ := c1.atlas (c1.proj (σ z))
    let φ : Plane → Plane := fun u => lc.chart (c1.proj (σ u))
    obtain ⟨hφ_sm, hschur⟩ := schur_pullback_eq S c1 hV_open hσ_sm hσ_reg lc hz hlc
    rw [← hq_schur z hz] at hschur
    change (planeJac φ z)ᵀ * lc.q (φ z) * planeJac φ z = q z at hschur
    have hq_det_pos : 0 < (q z).det := (hq_pos z hz).det_pos
    have hdetφ : (planeJac φ z).det ≠ 0 := by
      intro h0
      have hd := congrArg Matrix.det hschur
      simp only [Matrix.det_mul, Matrix.det_transpose, h0, zero_mul, mul_zero] at hd
      linarith only [hq_det_pos, hd]
    have hφ_z : φ z ∈ lc.chart.target := lc.chart.map_source hlc
    have hW_open : IsOpen (V_reg ∩ (fun u => c1.proj (σ u)) ⁻¹' lc.chart.source) :=
      hproj_σ.continuousOn.isOpen_inter_preimage hV_open lc.chart.open_source
    have hy_ev : yσ =ᶠ[𝓝 z] (fun u => yB S c1 (lc.chart.symm u)) ∘ φ := by
      filter_upwards [hW_open.mem_nhds ⟨hz, hlc⟩] with u hu
      simp only [yσ, Function.comp_def, φ, lc.chart.left_inv hu.2]
    have hx_ev : xσ =ᶠ[𝓝 z] (fun u => raw.nhc.xB (lc.chart.symm u)) ∘ φ := by
      filter_upwards [hW_open.mem_nhds ⟨hz, hlc⟩] with u hu
      simp only [xσ, Function.comp_def, φ, lc.chart.left_inv hu.2]
    have hpb := hodgeStar_pullback_eq (lc.q_pos (φ z) hφ_z) hschur hdetφ
      (hφ_sm.differentiableAt (by simp))
      (((yB_comp_chart_symm_smooth S c1 lc).contDiffAt (lc.chart.open_target.mem_nhds hφ_z)).differentiableAt (by simp))
      (((xB_comp_chart_symm_smooth raw.nhc lc).contDiffAt (lc.chart.open_target.mem_nhds hφ_z)).differentiableAt (by simp))
      hy_ev hx_ev (raw.nhc.xB_hodge lc (φ z) hφ_z)
    refine ⟨⟨raw.nhc.chartSign lc * (if 0 < (planeJac φ z).det then 1 else -1), ?_, hpb⟩, ?_⟩
    · rcases raw.nhc.chartSign_pm lc with h | h <;> rw [h] <;> split_ifs <;> norm_num
    · -- Nonvanishing of `*_q dyσ` follows from `raw.nhc` having no critical points!
      have hnoCrit := no_interior_critical_points raw.nhc (c1.proj (σ z))
      have hgrad_lc : 0 < WeylMap.gradNormSq lc.q (fun u => yB S c1 (lc.chart.symm u)) (φ z) :=
        (not_isCritB_iff_gradNormSq_pos S c1 lc hlc).mp hnoCrit
      by_contra hall0
      push Not at hall0
      -- `*_q dyσ = 0` ⇒ `q⁻¹ dyσ = 0` ⇒ `dyσ = 0` ⇒ `dy_lc (φ z) = 0` (since `planeJac φ z` invertible!)
      have hsqrt_pos : 0 < Real.sqrt (q z).det := Real.sqrt_pos.mpr hq_det_pos
      have hqinv_dy : (q z)⁻¹ *ᵥ (fun b => WeylMap.partialP b yσ z) = 0 := by
        ext a; fin_cases a
        · have h1 := hall0 1
          simp only [WeylMap.hodgeStar, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h1 ⊢
          exact (mul_eq_zero.mp h1).resolve_left hsqrt_pos.ne'
        · have h0 := hall0 0
          simp only [WeylMap.hodgeStar, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h0 ⊢
          exact (mul_eq_zero.mp h0).resolve_left (neg_ne_zero.mpr hsqrt_pos.ne')
      have hdyσ0 : (fun b => WeylMap.partialP b yσ z) = 0 := by
        have h := congrArg ((q z) *ᵥ ·) hqinv_dy
        rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hq_det_pos.ne'),
          Matrix.one_mulVec, Matrix.mulVec_zero] at h
        exact h
      -- Pull back `dyσ = (planeJac φ z)ᵀ *ᵥ dy_lc(φ z) = 0`
      have hdy_lc0 : (fun c => WeylMap.partialP c (fun u => yB S c1 (lc.chart.symm u)) (φ z)) = 0 := by
        have hchain : (planeJac φ z)ᵀ *ᵥ (fun c => WeylMap.partialP c (fun u => yB S c1 (lc.chart.symm u)) (φ z)) = 0 := by
          ext a
          have h1 : WeylMap.partialP a yσ z = 0 := congrFun hdyσ0 a
          simp only [Pi.zero_apply]
          rw [← h1, WeylMap.partialP_congr hy_ev]
          have hcomp := ((((yB_comp_chart_symm_smooth S c1 lc).contDiffAt
            (lc.chart.open_target.mem_nhds hφ_z)).differentiableAt (by simp)).hasFDerivAt.comp z
            (hφ_sm.differentiableAt (by simp)).hasFDerivAt).fderiv
          have hpa : WeylMap.partialP a ((fun u => yB S c1 (lc.chart.symm u)) ∘ φ) z =
              fderiv ℝ ((fun u => yB S c1 (lc.chart.symm u)) ∘ φ) z (planeBasis a) := by
            fin_cases a <;> rfl
          rw [hpa, hcomp, ContinuousLinearMap.comp_apply,
            fderiv_plane_eq_planeJac (hφ_sm.differentiableAt (by simp)) a]
          have hsp : (planeJac φ z 0 a, planeJac φ z 1 a) =
              planeJac φ z 0 a • planeBasis 0 + planeJac φ z 1 a • planeBasis 1 := by
            ext <;> simp [planeBasis]
          rw [hsp, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
          simp [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Fin.sum_univ_two]
          rfl
        have htu : IsUnit (planeJac φ z)ᵀ.det := isUnit_iff_ne_zero.mpr (by rwa [Matrix.det_transpose])
        have h := congrArg (((planeJac φ z)ᵀ)⁻¹ *ᵥ ·) hchain
        rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ htu, Matrix.one_mulVec, Matrix.mulVec_zero] at h
        exact h
      have hg0 : WeylMap.gradNormSq lc.q (fun u => yB S c1 (lc.chart.symm u)) (φ z) = 0 := by
        unfold WeylMap.gradNormSq
        simp [congrFun hdy_lc0 0, congrFun hdy_lc0 1]
      linarith only [hgrad_lc, hg0]
  -- Continuity of `partialP a xσ` and `hodgeStar q yσ a` on `V_reg` makes the sign locally constant!
  have hdxσ_cont : ∀ a : Fin 2, ContinuousOn (WeylMap.partialP a xσ) V_reg := fun a z hz =>
    (((hxσ_sm.contDiffAt (hV_open.mem_nhds hz)).fderiv_right (m := 0) (by simp)).clm_apply
      contDiffAt_const).continuousAt.continuousWithinAt
  have hω_cont : ∀ a : Fin 2, ContinuousOn (fun z => WeylMap.hodgeStar q yσ z a) V_reg := by
    intro a z hz
    have hq_at : ∀ r c, ContDiffAt ℝ ∞ (fun w => q w r c) z := fun r c =>
      (hq_sm r c).contDiffAt (hV_open.mem_nhds hz)
    have hqdet_at : ContDiffAt ℝ ∞ (fun w => (q w).det) z := contDiffAt_det hq_at
    have hqinv_at : ∀ r c, ContDiffAt ℝ ∞ (fun w => (q w)⁻¹ r c) z := fun r c =>
      contDiffAt_inv_entry hq_at (hq_pos z hz).det_ne_zero r c
    have hdy_at : ∀ c : Fin 2, ContDiffAt ℝ ∞ (WeylMap.partialP c yσ) z := fun c =>
      ((hyσ_sm.contDiffAt (hV_open.mem_nhds hz)).fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const
    have hsqrt_at : ContinuousAt (fun w => Real.sqrt (q w).det) z :=
      Real.continuous_sqrt.continuousAt.comp hqdet_at.continuousAt
    fin_cases a
    · change ContinuousWithinAt (fun w =>
        -Real.sqrt (q w).det * ((q w)⁻¹ 1 0 * WeylMap.partialP 0 yσ w +
          (q w)⁻¹ 1 1 * WeylMap.partialP 1 yσ w)) V_reg z
      exact ((hsqrt_at.neg.mul (((hqinv_at 1 0).continuousAt.mul (hdy_at 0).continuousAt).add
        ((hqinv_at 1 1).continuousAt.mul (hdy_at 1).continuousAt)))).continuousWithinAt
    · change ContinuousWithinAt (fun w =>
        Real.sqrt (q w).det * ((q w)⁻¹ 0 0 * WeylMap.partialP 0 yσ w +
          (q w)⁻¹ 0 1 * WeylMap.partialP 1 yσ w)) V_reg z
      exact (hsqrt_at.mul (((hqinv_at 0 0).continuousAt.mul (hdy_at 0).continuousAt).add
        ((hqinv_at 0 1).continuousAt.mul (hdy_at 1).continuousAt))).continuousWithinAt
  let U_pos : Set Plane := {z ∈ V_reg | ∀ a : Fin 2, WeylMap.partialP a xσ z = WeylMap.hodgeStar q yσ z a}
  let U_neg : Set Plane := {z ∈ V_reg | ∀ a : Fin 2, WeylMap.partialP a xσ z = -WeylMap.hodgeStar q yσ z a}
  have hdisj : Disjoint U_pos U_neg := by
    rw [Set.disjoint_left]
    intro z hp hn
    obtain ⟨a, ha⟩ := (hpoint z hp.1).2
    have h1 := hp.2 a; have h2 := hn.2 a
    exact ha (by linarith)
  have hcov : V_reg ⊆ U_pos ∪ U_neg := fun z hz => by
    obtain ⟨⟨τz, hτz, heq⟩, _⟩ := hpoint z hz
    rcases hτz with rfl | rfl
    · exact Or.inl ⟨hz, fun a => by simpa using heq a⟩
    · exact Or.inr ⟨hz, fun a => by simpa using heq a⟩
  have hpos_open : IsOpen U_pos := by
    rw [isOpen_iff_forall_mem_open]
    intro z hz
    obtain ⟨a, ha⟩ := (hpoint z hz.1).2
    let W := V_reg ∩ (fun w => WeylMap.partialP a xσ w + WeylMap.hodgeStar q yσ w a) ⁻¹' {0}ᶜ
    have hW_open : IsOpen W :=
      ((hdxσ_cont a).add (hω_cont a)).isOpen_inter_preimage hV_open isClosed_singleton.isOpen_compl
    refine ⟨W, fun w hw => ?_, hW_open, ⟨hz.1, ?_⟩⟩
    · rcases hcov hw.1 with h | h
      · exact h
      · exfalso; apply hw.2; show WeylMap.partialP a xσ w + WeylMap.hodgeStar q yσ w a = 0
        rw [h.2 a]; ring
    · show WeylMap.partialP a xσ z + WeylMap.hodgeStar q yσ z a ≠ 0
      rw [hz.2 a]; intro h0; exact ha (by linarith)
  have hneg_open : IsOpen U_neg := by
    rw [isOpen_iff_forall_mem_open]
    intro z hz
    obtain ⟨a, ha⟩ := (hpoint z hz.1).2
    let W := V_reg ∩ (fun w => WeylMap.partialP a xσ w - WeylMap.hodgeStar q yσ w a) ⁻¹' {0}ᶜ
    have hW_open : IsOpen W :=
      ((hdxσ_cont a).sub (hω_cont a)).isOpen_inter_preimage hV_open isClosed_singleton.isOpen_compl
    refine ⟨W, fun w hw => ?_, hW_open, ⟨hz.1, ?_⟩⟩
    · rcases hcov hw.1 with h | h
      · exfalso; apply hw.2; show WeylMap.partialP a xσ w - WeylMap.hodgeStar q yσ w a = 0
        rw [h.2 a]; ring
      · exact h
    · show WeylMap.partialP a xσ z - WeylMap.hodgeStar q yσ z a ≠ 0
      rw [hz.2 a]; intro h0; exact ha (by linarith)
  have hsplit := hV_conn.isPreconnected U_pos U_neg hpos_open hneg_open hcov
  have hconst_τ : ∃ τ : ℝ, (τ = 1 ∨ τ = -1) ∧
      ∀ z ∈ V_reg, ∀ a : Fin 2, WeylMap.partialP a xσ z = τ * WeylMap.hodgeStar q yσ z a := by
    by_cases hne : (V_reg ∩ U_pos).Nonempty
    · have hne_neg : ¬ (V_reg ∩ U_neg).Nonempty := fun h2 => by
        obtain ⟨w, _, hwp, hwn⟩ := hsplit hne h2
        exact Set.disjoint_left.mp hdisj hwp hwn
      refine ⟨1, Or.inl rfl, fun z hz a => ?_⟩
      rcases hcov hz with h | h
      · simpa using h.2 a
      · exact absurd ⟨z, hz, h⟩ hne_neg
    · refine ⟨-1, Or.inr rfl, fun z hz a => ?_⟩
      rcases hcov hz with h | h
      · exact absurd ⟨z, hz, h⟩ hne
      · simpa using h.2 a
  obtain ⟨τ, hτ, hdx⟩ := hconst_τ
  have hτ_sq : τ * τ = 1 := by rcases hτ with rfl | rfl <;> norm_num
  refine ⟨hyσ_sm, hxσ_sm, τ, hτ, hdx, fun z hz => ?_⟩
  have hev_ω : ∀ a : Fin 2, (fun w => WeylMap.hodgeStar q yσ w a) =ᶠ[𝓝 z]
      fun w => τ * WeylMap.partialP a xσ w := fun a => by
    filter_upwards [hV_open.mem_nhds hz] with w hw
    rw [hdx w hw a, ← mul_assoc, hτ_sq, one_mul]
  have hxσ_at : ContDiffAt ℝ ∞ xσ z := hxσ_sm.contDiffAt (hV_open.mem_nhds hz)
  have hdx_diff : ∀ a : Fin 2, DifferentiableAt ℝ (WeylMap.partialP a xσ) z := fun a =>
    ((hxσ_at.fderiv_right (m := 1) (by simp)).clm_apply contDiffAt_const).differentiableAt one_ne_zero
  rw [WeylMap.partialP_congr (hev_ω 1), WeylMap.partialP_congr (hev_ω 0),
    WeylMap.partialP_const_mul 0 τ (hdx_diff 1), WeylMap.partialP_const_mul 1 τ (hdx_diff 0),
    WeylMap.partialP_comm (hxσ_at.of_le (by simp))]

/-- A continuous function on `(-a, a) × (c, d)` that vanishes on `{r > 0}` and satisfies
`F(-r, z) = σ * F(r, z)` vanishes identically on `(-a, a) × (c, d)`. -/
theorem vanish_of_refl_fst {a c d σ : ℝ} (ha : 0 < a) {F : Plane → ℝ}
    (hcont : ContinuousOn F (Ioo (-a) a ×ˢ Ioo c d))
    (hpos : ∀ r z, 0 < r → r < a → c < z → z < d → F (r, z) = 0)
    (hrefl : ∀ r z, -a < r → r < a → c < z → z < d → F (-r, z) = σ * F (r, z)) :
    ∀ p ∈ Ioo (-a) a ×ˢ Ioo c d, F p = 0 := by
  rintro ⟨r, z⟩ ⟨hr, hz⟩
  rcases lt_trichotomy r 0 with hneg | rfl | hgt
  · have h1 := hrefl (-r) z (by linarith [hr.2]) (by linarith [hr.1]) hz.1 hz.2
    rw [neg_neg, hpos (-r) z (by linarith) (by linarith [hr.1]) hz.1 hz.2, mul_zero] at h1
    exact h1
  · have htend : Tendsto (fun t : ℝ => F (t, z)) (𝓝[>] 0) (𝓝 (F (0, z))) :=
      (hcont.continuousAt ((isOpen_Ioo.prod isOpen_Ioo).mem_nhds ⟨hr, hz⟩)).tendsto.comp
        ((tendsto_id.mono_left nhdsWithin_le_nhds).prodMk_nhds tendsto_const_nhds)
    have hev : (fun t : ℝ => F (t, z)) =ᶠ[𝓝[>] 0] fun _ => 0 := by
      filter_upwards [Ioo_mem_nhdsGT ha] with t ht
      exact hpos t z ht.1 ht.2 hz.1 hz.2
    exact tendsto_nhds_unique htend (tendsto_const_nhds.congr' hev.symm)
  · exact hpos r z hgt hr.2 hz.1 hz.2

/-- Smoothness of `hodgeStar q y` on an open set `Q` when `q` is smooth `IsPosDef2` and `y` is smooth. -/
theorem contDiffOn_hodgeStar {Q : Set Plane} (hQ : IsOpen Q)
    {q : Plane → WeylMap.BaseMat} {y : Plane → ℝ}
    (hq_sm : ∀ a b, ContDiffOn ℝ ∞ (fun z => q z a b) Q)
    (hq_pos : ∀ z ∈ Q, WeylMap.IsPosDef2 (q z))
    (hy_sm : ContDiffOn ℝ ∞ y Q) (a : Fin 2) :
    ContDiffOn ℝ ∞ (fun z => WeylMap.hodgeStar q y z a) Q := by
  intro z hz
  have hq_at : ∀ r c, ContDiffAt ℝ ∞ (fun w => q w r c) z := fun r c =>
    (hq_sm r c).contDiffAt (hQ.mem_nhds hz)
  have hqdet_at : ContDiffAt ℝ ∞ (fun w => (q w).det) z := contDiffAt_det hq_at
  have hqinv_at : ∀ r c, ContDiffAt ℝ ∞ (fun w => (q w)⁻¹ r c) z := fun r c =>
    contDiffAt_inv_entry hq_at (hq_pos z hz).det_ne_zero r c
  have hdy_at : ∀ c : Fin 2, ContDiffAt ℝ ∞ (WeylMap.partialP c y) z := fun c =>
    ((hy_sm.contDiffAt (hQ.mem_nhds hz)).fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const
  have hsqrt_at : ContDiffAt ℝ ∞ (fun w => Real.sqrt (q w).det) z :=
    (ContDiffAt.sqrt (n := ∞) hqdet_at (hq_pos z hz).det_ne_zero)
  fin_cases a
  · change ContDiffWithinAt ℝ ∞ (fun w =>
      -Real.sqrt (q w).det * ((q w)⁻¹ 1 0 * WeylMap.partialP 0 y w +
        (q w)⁻¹ 1 1 * WeylMap.partialP 1 y w)) Q z
    exact ((hsqrt_at.neg.mul (((hqinv_at 1 0).mul (hdy_at 0)).add
      ((hqinv_at 1 1).mul (hdy_at 1))))).contDiffWithinAt
  · change ContDiffWithinAt ℝ ∞ (fun w =>
      Real.sqrt (q w).det * ((q w)⁻¹ 0 0 * WeylMap.partialP 0 y w +
        (q w)⁻¹ 0 1 * WeylMap.partialP 1 y w)) Q z
    exact (hsqrt_at.mul (((hqinv_at 0 0).mul (hdy_at 0)).add
      ((hqinv_at 0 1).mul (hdy_at 1)))).contDiffWithinAt

/-- Derivative reflection parity for `partialP` under `(r, z) ↦ (-r, z)`. -/
lemma partialP_refl_fst {f : Plane → ℝ} {r z c : ℝ} {Q : Set Plane} (hQ : IsOpen Q)
    (hrz : (r, z) ∈ Q)
    (hf_neg : DifferentiableAt ℝ f (-r, z)) (hf : DifferentiableAt ℝ f (r, z))
    (hrefl : ∀ p ∈ Q, f (-p.1, p.2) = c * f p) :
    WeylMap.partialP 0 f (-r, z) = -c * WeylMap.partialP 0 f (r, z) ∧
    WeylMap.partialP 1 f (-r, z) = c * WeylMap.partialP 1 f (r, z) := by
  let R : Plane →L[ℝ] Plane := (-(ContinuousLinearMap.fst ℝ ℝ ℝ)).prod (ContinuousLinearMap.snd ℝ ℝ ℝ)
  have hev : (fun p => f (R p)) =ᶠ[𝓝 (r, z)] fun p => c * f p := by
    filter_upwards [hQ.mem_nhds hrz] with p hp using hrefl p hp
  have hcomp := (hf_neg.hasFDerivAt.comp (r, z) R.hasFDerivAt).congr_of_eventuallyEq hev.symm
  have hmul := (hf.hasFDerivAt.const_mul c)
  have hEq := hcomp.unique hmul
  have h0 := DFunLike.congr_fun hEq (dir 0)
  have h1 := DFunLike.congr_fun hEq (dir 1)
  simp only [ContinuousLinearMap.comp_apply, _root_.smul_apply, smul_eq_mul] at h0 h1
  have hR0 : R (dir 0) = -dir 0 := by ext <;> simp [R, dir]
  have hR1 : R (dir 1) = dir 1 := by ext <;> simp [R, dir]
  rw [hR0, map_neg] at h0
  rw [hR1] at h1
  exact ⟨by unfold WeylMap.partialP; linarith, by unfold WeylMap.partialP; exact h1⟩

/-- Derivative reflection parity for `partialP` under `(r, z) ↦ (r, -z)`. -/
lemma partialP_refl_snd {f : Plane → ℝ} {r z c : ℝ} {Q : Set Plane} (hQ : IsOpen Q)
    (hrz : (r, z) ∈ Q)
    (hf_neg : DifferentiableAt ℝ f (r, -z)) (hf : DifferentiableAt ℝ f (r, z))
    (hrefl : ∀ p ∈ Q, f (p.1, -p.2) = c * f p) :
    WeylMap.partialP 0 f (r, -z) = c * WeylMap.partialP 0 f (r, z) ∧
    WeylMap.partialP 1 f (r, -z) = -c * WeylMap.partialP 1 f (r, z) := by
  let R : Plane →L[ℝ] Plane := (ContinuousLinearMap.fst ℝ ℝ ℝ).prod (-(ContinuousLinearMap.snd ℝ ℝ ℝ))
  have hev : (fun p => f (R p)) =ᶠ[𝓝 (r, z)] fun p => c * f p := by
    filter_upwards [hQ.mem_nhds hrz] with p hp using hrefl p hp
  have hcomp := (hf_neg.hasFDerivAt.comp (r, z) R.hasFDerivAt).congr_of_eventuallyEq hev.symm
  have hmul := (hf.hasFDerivAt.const_mul c)
  have hEq := hcomp.unique hmul
  have h0 := DFunLike.congr_fun hEq (dir 0)
  have h1 := DFunLike.congr_fun hEq (dir 1)
  simp only [ContinuousLinearMap.comp_apply, _root_.smul_apply, smul_eq_mul] at h0 h1
  have hR0 : R (dir 0) = dir 0 := by ext <;> simp [R, dir]
  have hR1 : R (dir 1) = -dir 1 := by ext <;> simp [R, dir]
  rw [hR0] at h0
  rw [hR1, map_neg] at h1
  exact ⟨by unfold WeylMap.partialP; exact h0, by unfold WeylMap.partialP; linarith⟩

/-- **1-Reflection Smooth Conjugate Extension (Open Axis Rod & Open Nondegenerate Horizon)**:
on an open rectangle `Q = (-a, a) × (c, d)`, if `q` is smooth `IsPosDef2` with `(0,0),(1,1)` even
and `(0,1)` odd in `r`, `y_ext` is smooth odd in `r` matching `yB ∘ proj ∘ σ` on `{r > 0}`, and
`q` matches the Schur-complement metric on `{r > 0}`, then there exist `τ ∈ {±1}` and a `C^∞`
function `x_ext` on `Q` that is EVEN in `r`, matches `raw.nhc.xB ∘ proj ∘ σ` on `{r > 0}`,
satisfies `partialP a x_ext = τ * hodgeStar q y_ext a` everywhere on `Q`, and satisfies
`partialP 0 x_ext (0, z) = 0`, `partialP 1 x_ext (0, z) = τ * √(q 1 1 / q 0 0) * ∂_0 y_ext (0, z)`. -/
theorem even_odd_hodgeStar_extend {S : SmoothVacuumBlackHoleExterior} {c1 : OrbitManifoldData S}
    (raw : RawGlobalWeylDiffeo S c1)
    {a c d : ℝ} (ha : 0 < a) (hcd : c < d)
    {σ : Plane → S.M} {q : Plane → WeylMap.BaseMat} {y_ext : Plane → ℝ}
    (hσ_sm : ContMDiffOn 𝓘(ℝ, Plane) 𝓘(ℝ, Coord5) ∞ σ (Ioo 0 a ×ˢ Ioo c d))
    (hσ_reg : ∀ z ∈ Ioo 0 a ×ˢ Ioo c d, σ z ∈ regularExterior S)
    (hq_sm : ∀ i j, ContDiffOn ℝ ∞ (fun z => q z i j) (Ioo (-a) a ×ˢ Ioo c d))
    (hq_pos : ∀ z ∈ Ioo (-a) a ×ˢ Ioo c d, WeylMap.IsPosDef2 (q z))
    (hq_even00 : ∀ p ∈ Ioo (-a) a ×ˢ Ioo c d, q (-p.1, p.2) 0 0 = q p 0 0)
    (hq_even11 : ∀ p ∈ Ioo (-a) a ×ˢ Ioo c d, q (-p.1, p.2) 1 1 = q p 1 1)
    (hq_odd01 : ∀ p ∈ Ioo (-a) a ×ˢ Ioo c d, q (-p.1, p.2) 0 1 = -q p 0 1)
    (hq_schur : ∀ z ∈ Ioo 0 a ×ˢ Ioo c d, q z =
      (Matrix.of fun r s =>
        S.g.form (σ z)
          (mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Coord5) σ z (planeBasis r))
          (mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Coord5) σ z (planeBasis s))) -
      (Matrix.of fun i r =>
        S.g.form (σ z) (killingVec S i (σ z))
          (mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Coord5) σ z (planeBasis r)))ᵀ *
        (S.killingGram (σ z))⁻¹ *
        (Matrix.of fun i r =>
          S.g.form (σ z) (killingVec S i (σ z))
            (mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Coord5) σ z (planeBasis r))))
    (hy_sm : ContDiffOn ℝ ∞ y_ext (Ioo (-a) a ×ˢ Ioo c d))
    (hy_odd : ∀ p ∈ Ioo (-a) a ×ˢ Ioo c d, y_ext (-p.1, p.2) = -y_ext p)
    (hy_eq : ∀ p ∈ Ioo 0 a ×ˢ Ioo c d, y_ext p = yB S c1 (c1.proj (σ p))) :
    ∃ (τ : ℝ) (x_ext : Plane → ℝ), (τ = 1 ∨ τ = -1) ∧
      ContDiffOn ℝ ∞ x_ext (Ioo (-a) a ×ˢ Ioo c d) ∧
      (∀ p ∈ Ioo (-a) a ×ˢ Ioo c d, x_ext (-p.1, p.2) = x_ext p) ∧
      (∀ p ∈ Ioo 0 a ×ˢ Ioo c d, x_ext p = raw.nhc.xB (c1.proj (σ p))) ∧
      (∀ p ∈ Ioo (-a) a ×ˢ Ioo c d, ∀ k : Fin 2,
        WeylMap.partialP k x_ext p = τ * WeylMap.hodgeStar q y_ext p k) ∧
      (∀ z ∈ Ioo c d, WeylMap.partialP 0 x_ext (0, z) = 0 ∧
        WeylMap.partialP 1 x_ext (0, z) =
          τ * Real.sqrt (q (0, z) 1 1 / q (0, z) 0 0) * WeylMap.partialP 0 y_ext (0, z)) := by
  let Q : Set Plane := Ioo (-a) a ×ˢ Ioo c d
  let V : Set Plane := Ioo 0 a ×ˢ Ioo c d
  have hQ_open : IsOpen Q := isOpen_Ioo.prod isOpen_Ioo
  have hV_open : IsOpen V := isOpen_Ioo.prod isOpen_Ioo
  have hV_sub : V ⊆ Q := fun p hp => ⟨⟨by linarith [hp.1.1, ha], hp.1.2⟩, hp.2⟩
  have hV_conn : IsConnected V := (convex_Ioo 0 a |>.prod (convex_Ioo c d)).isConnected
    ⟨(a / 2, (c + d) / 2), ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  obtain ⟨_, hxσ_sm, τ, hτ, hdx_V, hcl_V⟩ := section_hodge_const_sign raw hV_open hV_conn
    hσ_sm hσ_reg (fun i j => (hq_sm i j).mono hV_sub) (fun z hz => hq_pos z (hV_sub hz)) hq_schur
  let η : Plane → Fin 2 → ℝ := WeylMap.hodgeStar q y_ext
  have hη_sm : ∀ k : Fin 2, ContDiffOn ℝ ∞ (fun p => η p k) Q :=
    fun k => contDiffOn_hodgeStar hQ_open hq_sm hq_pos hy_sm k
  -- Parity of `η`: `η · 0` is ODD in `r`, `η · 1` is EVEN in `r`!
  have hη_parity : ∀ p ∈ Q, η (-p.1, p.2) 0 = -η p 0 ∧ η (-p.1, p.2) 1 = η p 1 := by
    rintro ⟨r, z⟩ hp
    have hpm : (-r, z) ∈ Q := ⟨⟨by linarith [hp.1.2], by linarith [hp.1.1]⟩, hp.2⟩
    have hQp := hq_pos (r, z) hp
    have hQm := hq_pos (-r, z) hpm
    have h00 := hq_even00 (r, z) hp
    have h11 := hq_even11 (r, z) hp
    have h01 := hq_odd01 (r, z) hp
    have h10 : q (-r, z) 1 0 = -q (r, z) 1 0 := by rw [hQm.entry_symm, hQp.entry_symm, h01]
    have hdet : (q (-r, z)).det = (q (r, z)).det := by
      simp only [Matrix.det_fin_two, h00, h11, h01, h10]; ring
    have hinv00 : (q (-r, z))⁻¹ 0 0 = (q (r, z))⁻¹ 0 0 := by
      rw [hQm.inv_entry_00, hQp.inv_entry_00, h11, hdet]
    have hinv11 : (q (-r, z))⁻¹ 1 1 = (q (r, z))⁻¹ 1 1 := by
      rw [hQm.inv_entry_11, hQp.inv_entry_11, h00, hdet]
    have hinv01 : (q (-r, z))⁻¹ 0 1 = -(q (r, z))⁻¹ 0 1 := by
      rw [hQm.inv_entry_01, hQp.inv_entry_01, h01, hdet]; ring
    have hinv10 : (q (-r, z))⁻¹ 1 0 = -(q (r, z))⁻¹ 1 0 := by
      rw [hQm.inv_entry_10, hQp.inv_entry_10, h01, hdet]; ring
    have hdy := partialP_refl_fst (c := -1) hQ_open hp
      ((hy_sm.contDiffAt (hQ_open.mem_nhds hpm)).differentiableAt (by simp))
      ((hy_sm.contDiffAt (hQ_open.mem_nhds hp)).differentiableAt (by simp))
      (fun u hu => by simpa using hy_odd u hu)
    constructor
    · simp only [η, WeylMap.hodgeStar, hdet, hinv10, hinv11, hdy.1, hdy.2]; ring
    · simp only [η, WeylMap.hodgeStar, hdet, hinv00, hinv01, hdy.1, hdy.2]; ring
  -- Closedness `∂_0 η₁ - ∂_1 η₀ = 0` on ALL of `Q`
  let Fcl : Plane → ℝ := fun p =>
    WeylMap.partialP 0 (fun w => η w 1) p - WeylMap.partialP 1 (fun w => η w 0) p
  have hFcl_cont : ContinuousOn Fcl Q := by
    have h1 : ContinuousOn (WeylMap.partialP 0 (fun w => η w 1)) Q := fun p hp =>
      ((((hη_sm 1).contDiffAt (hQ_open.mem_nhds hp)).fderiv_right (m := 0) (by simp)).clm_apply
        contDiffAt_const).continuousAt.continuousWithinAt
    have h2 : ContinuousOn (WeylMap.partialP 1 (fun w => η w 0)) Q := fun p hp =>
      ((((hη_sm 0).contDiffAt (hQ_open.mem_nhds hp)).fderiv_right (m := 0) (by simp)).clm_apply
        contDiffAt_const).continuousAt.continuousWithinAt
    exact h1.sub h2
  have hFcl_pos : ∀ r z, 0 < r → r < a → c < z → z < d → Fcl (r, z) = 0 := by
    intro r z hr1 hr2 hz1 hz2
    have hzV : (r, z) ∈ V := ⟨⟨hr1, hr2⟩, ⟨hz1, hz2⟩⟩
    have hη_ev : ∀ k : Fin 2, (fun w => η w k) =ᶠ[𝓝 (r, z)]
        fun w => WeylMap.hodgeStar q (fun u => yB S c1 (c1.proj (σ u))) w k := fun k => by
      filter_upwards [hV_open.mem_nhds hzV] with w hw
      have hy_ev_w : y_ext =ᶠ[𝓝 w] fun u => yB S c1 (c1.proj (σ u)) := by
        filter_upwards [hV_open.mem_nhds hw] with u hu using hy_eq u hu
      fin_cases k <;> simp only [η, WeylMap.hodgeStar, WeylMap.partialP_congr hy_ev_w]
    dsimp only [Fcl]
    rw [WeylMap.partialP_congr (hη_ev 1), WeylMap.partialP_congr (hη_ev 0), hcl_V (r, z) hzV, sub_self]
  have hFcl_odd : ∀ r z, -a < r → r < a → c < z → z < d → Fcl (-r, z) = (-1) * Fcl (r, z) := by
    intro r z hr1 hr2 hz1 hz2
    have hp : (r, z) ∈ Q := ⟨⟨hr1, hr2⟩, ⟨hz1, hz2⟩⟩
    have hpm : (-r, z) ∈ Q := ⟨⟨by linarith, by linarith⟩, ⟨hz1, hz2⟩⟩
    have hd1 := partialP_refl_fst (c := 1) hQ_open hp
      (((hη_sm 1).contDiffAt (hQ_open.mem_nhds hpm)).differentiableAt (by simp))
      (((hη_sm 1).contDiffAt (hQ_open.mem_nhds hp)).differentiableAt (by simp))
      (fun u hu => by simpa using (hη_parity u hu).2)
    have hd0 := partialP_refl_fst (c := -1) hQ_open hp
      (((hη_sm 0).contDiffAt (hQ_open.mem_nhds hpm)).differentiableAt (by simp))
      (((hη_sm 0).contDiffAt (hQ_open.mem_nhds hp)).differentiableAt (by simp))
      (fun u hu => by simpa using (hη_parity u hu).1)
    dsimp only [Fcl]
    rw [hd1.1, hd0.2]; ring
  have hη_closed : ∀ p ∈ Q, WeylMap.partialP 0 (fun w => η w 1) p = WeylMap.partialP 1 (fun w => η w 0) p :=
    fun p hp => sub_eq_zero.mp (vanish_of_refl_fst ha hFcl_cont hFcl_pos hFcl_odd p hp)
  -- Star-shaped Poincaré lemma on convex `Q` centered at `(0, (c + d) / 2)`
  let z₀ : Plane := (0, (c + d) / 2)
  have hz₀_Q : z₀ ∈ Q := by
    dsimp only [z₀, Q]; exact ⟨⟨by linarith, ha⟩, ⟨by linarith, by linarith⟩⟩
  have hQ_conv : Convex ℝ Q := (convex_Ioo (-a) a).prod (convex_Ioo c d)
  have hQ_star : ∀ p ∈ Q, ∀ t ∈ Icc (0 : ℝ) 1, z₀ + t • (p - z₀) ∈ Q := fun p hp t ht => by
    have heq : z₀ + t • (p - z₀) = (1 - t) • z₀ + t • p := by ext <;> simp <;> ring
    rw [heq]; exact hQ_conv hz₀_Q hp (sub_nonneg.mpr ht.2) ht.1 (by ring)
  obtain ⟨F, hF_sm, hF_deriv, hF_part⟩ :=
    Bridges.poincare_starShaped_smooth hQ_open hQ_star hη_sm hη_closed
  -- Match `xσ` with `τ * F + c₀` on convex `V`
  let p_ref : Plane := (a / 2, (c + d) / 2)
  have hp_ref_V : p_ref ∈ V := by
    dsimp only [p_ref, V]; exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  let c₀ : ℝ := raw.nhc.xB (c1.proj (σ p_ref)) - τ * F p_ref
  let x_ext : Plane → ℝ := fun p => τ * F p + c₀
  have hx_ext_sm : ContDiffOn ℝ ∞ x_ext Q := (contDiffOn_const.mul hF_sm).add contDiffOn_const
  have hx_ext_part : ∀ p ∈ Q, ∀ k : Fin 2, WeylMap.partialP k x_ext p = τ * η p k := fun p hp k => by
    have hFd : DifferentiableAt ℝ F p := (hF_sm.contDiffAt (hQ_open.mem_nhds hp)).differentiableAt (by simp)
    dsimp only [x_ext]
    rw [WeylMap.partialP_add k (hFd.const_mul τ) (differentiableAt_const c₀),
      WeylMap.partialP_const, add_zero, WeylMap.partialP_const_mul k τ hFd, hF_part p hp k]
  have hx_ext_V : ∀ p ∈ V, x_ext p = raw.nhc.xB (c1.proj (σ p)) := by
    intro p hp
    let g : Plane → ℝ := fun u => x_ext u - raw.nhc.xB (c1.proj (σ u))
    have hg_deriv : ∀ u ∈ V, HasFDerivAt g 0 u := fun u hu => by
      have hx_at : HasFDerivAt x_ext (Bridges.planeCovector (fun k => τ * η u k)) u := by
        have hd := ((hx_ext_sm.contDiffAt (hQ_open.mem_nhds (hV_sub hu))).differentiableAt (by simp)).hasFDerivAt
        convert hd using 1
        refine ContinuousLinearMap.ext fun v => ?_
        rw [Bridges.fderiv_apply_plane, Bridges.planeCovector_apply,
          hx_ext_part u (hV_sub hu) 0, hx_ext_part u (hV_sub hu) 1]
      have hy_ev_u : y_ext =ᶠ[𝓝 u] fun w => yB S c1 (c1.proj (σ w)) := by
        filter_upwards [hV_open.mem_nhds hu] with w hw using hy_eq w hw
      have hη_eq_u : ∀ k : Fin 2, η u k =
          WeylMap.hodgeStar q (fun w => yB S c1 (c1.proj (σ w))) u k := fun k => by
        fin_cases k <;> simp only [η, WeylMap.hodgeStar, WeylMap.partialP_congr hy_ev_u]
      have hxσ_at : HasFDerivAt (fun w => raw.nhc.xB (c1.proj (σ w)))
          (Bridges.planeCovector (fun k => τ * η u k)) u := by
        have hd := ((hxσ_sm.contDiffAt (hV_open.mem_nhds hu)).differentiableAt (by simp)).hasFDerivAt
        convert hd using 1
        refine ContinuousLinearMap.ext fun v => ?_
        rw [Bridges.fderiv_apply_plane, Bridges.planeCovector_apply,
          hdx_V u hu 0, hdx_V u hu 1, hη_eq_u 0, hη_eq_u 1]
      have hsub := hx_at.sub hxσ_at
      rwa [sub_self] at hsub
    have hseg : ∀ t ∈ uIcc (0 : ℝ) 1,
        HasDerivAt (fun s : ℝ => g (p_ref + s • (p - p_ref))) 0 t := fun t ht => by
      rw [Set.uIcc_of_le zero_le_one] at ht
      have hmem : p_ref + t • (p - p_ref) ∈ V := by
        have heq : p_ref + t • (p - p_ref) = (1 - t) • p_ref + t • p := by ext <;> simp <;> ring
        rw [heq]; exact (convex_Ioo 0 a |>.prod (convex_Ioo c d)) hp_ref_V hp (sub_nonneg.mpr ht.2) ht.1 (by ring)
      have hline : HasDerivAt (fun s : ℝ => p_ref + s • (p - p_ref)) (p - p_ref) t := by
        simpa using ((hasDerivAt_id t).smul_const (p - p_ref)).const_add p_ref
      have hcomp := (hg_deriv _ hmem).comp_hasDerivAt t hline
      rw [_root_.zero_apply] at hcomp
      exact hcomp
    have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt hseg intervalIntegrable_const
    rw [intervalIntegral.integral_zero, one_smul, add_sub_cancel, zero_smul, add_zero] at hint
    have hconst : g p = g p_ref := sub_eq_zero.mp hint.symm
    have href0 : g p_ref = 0 := by simp [g, x_ext, c₀]
    rw [href0] at hconst
    exact sub_eq_zero.mp hconst
  -- Evenness `x_ext (-r, z) = x_ext (r, z)` on `Q` via 1D zero-derivative along `t ↦ x_ext (-t, z) - x_ext (t, z)`
  have hx_even : ∀ p ∈ Q, x_ext (-p.1, p.2) = x_ext p := by
    rintro ⟨r, z⟩ ⟨hr, hz⟩
    let h : ℝ → ℝ := fun t => x_ext (-t, z) - x_ext (t, z)
    have hh_d : ∀ t ∈ Ioo (-a) a, HasDerivAt h 0 t := fun t ht => by
      have hp1 : (t, z) ∈ Q := ⟨ht, hz⟩
      have hp2 : (-t, z) ∈ Q := ⟨⟨by linarith [ht.2], by linarith [ht.1]⟩, hz⟩
      have hd1 := ((hx_ext_sm.contDiffAt (hQ_open.mem_nhds hp1)).differentiableAt (by simp)).hasFDerivAt
      have hd2 := ((hx_ext_sm.contDiffAt (hQ_open.mem_nhds hp2)).differentiableAt (by simp)).hasFDerivAt
      have hl1 : HasDerivAt (fun u : ℝ => (u, z)) ((1 : ℝ), (0 : ℝ)) t :=
        (hasDerivAt_id t).prodMk (hasDerivAt_const t z)
      have hl2 : HasDerivAt (fun u : ℝ => (-u, z)) ((-1 : ℝ), (0 : ℝ)) t :=
        (hasDerivAt_neg t).prodMk (hasDerivAt_const t z)
      have hc1 := hd1.comp_hasDerivAt t hl1
      have hc2 := hd2.comp_hasDerivAt t hl2
      have hv1 : ((1 : ℝ), (0 : ℝ)) = dir 0 := rfl
      have hv2 : ((-1 : ℝ), (0 : ℝ)) = -dir 0 := by ext <;> simp [dir]
      have hsub : HasDerivAt h
          (fderiv ℝ x_ext (-t, z) ((-1 : ℝ), (0 : ℝ)) - fderiv ℝ x_ext (t, z) ((1 : ℝ), (0 : ℝ))) t :=
        hc2.fun_sub hc1
      convert hsub using 1
      rw [hv1, hv2, map_neg]
      change 0 = -WeylMap.partialP 0 x_ext (-t, z) - WeylMap.partialP 0 x_ext (t, z)
      rw [hx_ext_part (-t, z) hp2 0, hx_ext_part (t, z) hp1 0, (hη_parity (t, z) hp1).1]
      ring
    have hseg : ∀ t ∈ uIcc (0 : ℝ) r, HasDerivAt h 0 t := fun t ht => by
      have ht_mem : t ∈ Ioo (-a) a := by
        rcases Set.mem_uIcc.mp ht with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact ⟨by linarith, by linarith [hr.2]⟩
        · exact ⟨by linarith [hr.1], by linarith⟩
      exact hh_d t ht_mem
    have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt hseg intervalIntegrable_const
    rw [intervalIntegral.integral_zero] at hint
    have hconst : h r = h 0 := sub_eq_zero.mp hint.symm
    have h0 : h 0 = 0 := by simp [h]
    rw [h0] at hconst
    exact sub_eq_zero.mp hconst
  refine ⟨τ, x_ext, hτ, hx_ext_sm, hx_even, hx_ext_V, hx_ext_part, fun z hz => ?_⟩
  have h0z : (0, z) ∈ Q := ⟨⟨by linarith, ha⟩, hz⟩
  have hη0_zero : η (0, z) 0 = 0 := by
    have h := (hη_parity (0, z) h0z).1; rw [neg_zero] at h; linarith
  have hq01_zero : q (0, z) 0 1 = 0 := by
    have h := hq_odd01 (0, z) h0z; rw [neg_zero] at h; linarith
  have hQ0 := hq_pos (0, z) h0z
  have hq10_zero : q (0, z) 1 0 = 0 := by rw [hQ0.entry_symm, hq01_zero]
  have hdet0 : (q (0, z)).det = q (0, z) 0 0 * q (0, z) 1 1 := by
    simp [Matrix.det_fin_two, hq01_zero, hq10_zero]
  have hq00_pos : 0 < q (0, z) 0 0 := hQ0.pos00
  have hq11_pos : 0 < q (0, z) 1 1 := hQ0.pos11
  constructor
  · rw [hx_ext_part (0, z) h0z 0, hη0_zero, mul_zero]
  · rw [hx_ext_part (0, z) h0z 1]
    simp only [η, WeylMap.hodgeStar, hQ0.inv_entry_00, hQ0.inv_entry_01, hq01_zero, neg_zero,
      zero_div, zero_mul, add_zero, hdet0]
    have hsqrt : Real.sqrt (q (0, z) 0 0 * q (0, z) 1 1) * (q (0, z) 1 1 / (q (0, z) 0 0 * q (0, z) 1 1)) =
        Real.sqrt (q (0, z) 1 1 / q (0, z) 0 0) := by
      rw [Real.sqrt_mul hq00_pos.le, Real.sqrt_div hq11_pos.le]
      have hsq0 : Real.sqrt (q (0, z) 0 0) ^ 2 = q (0, z) 0 0 := Real.sq_sqrt hq00_pos.le
      have h0ne : Real.sqrt (q (0, z) 0 0) ≠ 0 := (Real.sqrt_pos.mpr hq00_pos).ne'
      have h1ne : q (0, z) 1 1 ≠ 0 := hq11_pos.ne'
      field_simp [hq00_pos.ne', h1ne, h0ne]
      exact hsq0
    rw [← mul_assoc (Real.sqrt _), hsqrt, mul_assoc]

/-- **2-Reflection Smooth Conjugate Extension (Axis-Axis Corner & Nondegenerate Horizon Pole)**:
on `Q = (-a, a) × (-b, b)`, if `q` is smooth `IsPosDef2` with `(0,0),(1,1)` even and `(0,1)` odd
in BOTH variables, `y_ext` is smooth odd in BOTH variables matching `yB ∘ proj ∘ σ` on
`(0, a) × (0, b)`, and `q` matches the Schur-complement metric on `(0, a) × (0, b)`, then there
exist `τ ∈ {±1}` and a `C^∞` function `x_ext` on `Q` that is EVEN in BOTH variables, matches
`raw.nhc.xB ∘ proj ∘ σ` on `(0, a) × (0, b)`, and has STRICT OPPOSITE derivative signs along the
two positive half-axes:
- along `{r ∈ (0, a), s = 0}`: `∂_0 x_ext (r, 0) = -τ * √(q 0 0 / q 1 1) * ∂_1 y_ext (r, 0)`,
- along `{r = 0, s ∈ (0, b)}`: `∂_1 x_ext (0, s) = +τ * √(q 1 1 / q 0 0) * ∂_0 y_ext (0, s)`. -/
theorem quadrant_hodgeStar_extend {S : SmoothVacuumBlackHoleExterior} {c1 : OrbitManifoldData S}
    (raw : RawGlobalWeylDiffeo S c1)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    {σ : Plane → S.M} {q : Plane → WeylMap.BaseMat} {y_ext : Plane → ℝ}
    (hσ_sm : ContMDiffOn 𝓘(ℝ, Plane) 𝓘(ℝ, Coord5) ∞ σ (Ioo 0 a ×ˢ Ioo 0 b))
    (hσ_reg : ∀ z ∈ Ioo 0 a ×ˢ Ioo 0 b, σ z ∈ regularExterior S)
    (hq_sm : ∀ i j, ContDiffOn ℝ ∞ (fun z => q z i j) (Ioo (-a) a ×ˢ Ioo (-b) b))
    (hq_pos : ∀ z ∈ Ioo (-a) a ×ˢ Ioo (-b) b, WeylMap.IsPosDef2 (q z))
    (hq_r : ∀ p ∈ Ioo (-a) a ×ˢ Ioo (-b) b,
      q (-p.1, p.2) 0 0 = q p 0 0 ∧ q (-p.1, p.2) 1 1 = q p 1 1 ∧ q (-p.1, p.2) 0 1 = -q p 0 1)
    (hq_s : ∀ p ∈ Ioo (-a) a ×ˢ Ioo (-b) b,
      q (p.1, -p.2) 0 0 = q p 0 0 ∧ q (p.1, -p.2) 1 1 = q p 1 1 ∧ q (p.1, -p.2) 0 1 = -q p 0 1)
    (hq_schur : ∀ z ∈ Ioo 0 a ×ˢ Ioo 0 b, q z =
      (Matrix.of fun r s =>
        S.g.form (σ z)
          (mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Coord5) σ z (planeBasis r))
          (mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Coord5) σ z (planeBasis s))) -
      (Matrix.of fun i r =>
        S.g.form (σ z) (killingVec S i (σ z))
          (mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Coord5) σ z (planeBasis r)))ᵀ *
        (S.killingGram (σ z))⁻¹ *
        (Matrix.of fun i r =>
          S.g.form (σ z) (killingVec S i (σ z))
            (mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Coord5) σ z (planeBasis r))))
    (hy_sm : ContDiffOn ℝ ∞ y_ext (Ioo (-a) a ×ˢ Ioo (-b) b))
    (hy_r : ∀ p ∈ Ioo (-a) a ×ˢ Ioo (-b) b, y_ext (-p.1, p.2) = -y_ext p)
    (hy_s : ∀ p ∈ Ioo (-a) a ×ˢ Ioo (-b) b, y_ext (p.1, -p.2) = -y_ext p)
    (hy_eq : ∀ p ∈ Ioo 0 a ×ˢ Ioo 0 b, y_ext p = yB S c1 (c1.proj (σ p))) :
    ∃ (τ : ℝ) (x_ext : Plane → ℝ), (τ = 1 ∨ τ = -1) ∧
      ContDiffOn ℝ ∞ x_ext (Ioo (-a) a ×ˢ Ioo (-b) b) ∧
      (∀ p ∈ Ioo (-a) a ×ˢ Ioo (-b) b, x_ext (-p.1, p.2) = x_ext p ∧ x_ext (p.1, -p.2) = x_ext p) ∧
      (∀ p ∈ Ioo 0 a ×ˢ Ioo 0 b, x_ext p = raw.nhc.xB (c1.proj (σ p))) ∧
      (∀ p ∈ Ioo (-a) a ×ˢ Ioo (-b) b, ∀ k : Fin 2,
        WeylMap.partialP k x_ext p = τ * WeylMap.hodgeStar q y_ext p k) ∧
      (∀ r ∈ Ioo (-a) a, WeylMap.partialP 0 x_ext (r, 0) =
        -τ * Real.sqrt (q (r, 0) 0 0 / q (r, 0) 1 1) * WeylMap.partialP 1 y_ext (r, 0)) ∧
      (∀ s ∈ Ioo (-b) b, WeylMap.partialP 1 x_ext (0, s) =
        τ * Real.sqrt (q (0, s) 1 1 / q (0, s) 0 0) * WeylMap.partialP 0 y_ext (0, s)) := by
  let Q : Set Plane := Ioo (-a) a ×ˢ Ioo (-b) b
  let V : Set Plane := Ioo 0 a ×ˢ Ioo 0 b
  have hQ_open : IsOpen Q := isOpen_Ioo.prod isOpen_Ioo
  have hV_open : IsOpen V := isOpen_Ioo.prod isOpen_Ioo
  have hV_sub : V ⊆ Q := fun p hp =>
    ⟨⟨by linarith [hp.1.1, ha], hp.1.2⟩, ⟨by linarith [hp.2.1, hb], hp.2.2⟩⟩
  have hV_conn : IsConnected V := (convex_Ioo 0 a |>.prod (convex_Ioo 0 b)).isConnected
    ⟨(a / 2, b / 2), ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  obtain ⟨_, hxσ_sm, τ, hτ, hdx_V, hcl_V⟩ := section_hodge_const_sign raw hV_open hV_conn
    hσ_sm hσ_reg (fun i j => (hq_sm i j).mono hV_sub) (fun z hz => hq_pos z (hV_sub hz)) hq_schur
  let η : Plane → Fin 2 → ℝ := WeylMap.hodgeStar q y_ext
  have hη_sm : ∀ k : Fin 2, ContDiffOn ℝ ∞ (fun p => η p k) Q :=
    fun k => contDiffOn_hodgeStar hQ_open hq_sm hq_pos hy_sm k
  -- Parity of `η` in `r` and `s`
  have hη_r : ∀ p ∈ Q, η (-p.1, p.2) 0 = -η p 0 ∧ η (-p.1, p.2) 1 = η p 1 := by
    rintro ⟨r, s⟩ hp
    have hpm : (-r, s) ∈ Q := ⟨⟨by linarith [hp.1.2], by linarith [hp.1.1]⟩, hp.2⟩
    have hQp := hq_pos (r, s) hp; have hQm := hq_pos (-r, s) hpm
    obtain ⟨h00, h11, h01⟩ := hq_r (r, s) hp
    have h10 : q (-r, s) 1 0 = -q (r, s) 1 0 := by rw [hQm.entry_symm, hQp.entry_symm, h01]
    have hdet : (q (-r, s)).det = (q (r, s)).det := by
      simp only [Matrix.det_fin_two, h00, h11, h01, h10]; ring
    have hdy := partialP_refl_fst (c := -1) hQ_open hp
      ((hy_sm.contDiffAt (hQ_open.mem_nhds hpm)).differentiableAt (by simp))
      ((hy_sm.contDiffAt (hQ_open.mem_nhds hp)).differentiableAt (by simp))
      (fun u hu => by simpa using hy_r u hu)
    constructor
    · simp only [η, WeylMap.hodgeStar, hQm.inv_entry_10, hQm.inv_entry_11,
        hQp.inv_entry_10, hQp.inv_entry_11, hdet, h00, h01, hdy.1, hdy.2]; ring
    · simp only [η, WeylMap.hodgeStar, hQm.inv_entry_00, hQm.inv_entry_01,
        hQp.inv_entry_00, hQp.inv_entry_01, hdet, h11, h01, hdy.1, hdy.2]; ring
  have hη_s : ∀ p ∈ Q, η (p.1, -p.2) 0 = η p 0 ∧ η (p.1, -p.2) 1 = -η p 1 := by
    rintro ⟨r, s⟩ hp
    have hpm : (r, -s) ∈ Q := ⟨hp.1, ⟨by linarith [hp.2.2], by linarith [hp.2.1]⟩⟩
    have hQp := hq_pos (r, s) hp; have hQm := hq_pos (r, -s) hpm
    obtain ⟨h00, h11, h01⟩ := hq_s (r, s) hp
    have h10 : q (r, -s) 1 0 = -q (r, s) 1 0 := by rw [hQm.entry_symm, hQp.entry_symm, h01]
    have hdet : (q (r, -s)).det = (q (r, s)).det := by
      simp only [Matrix.det_fin_two, h00, h11, h01, h10]; ring
    have hdy := partialP_refl_snd (c := -1) hQ_open hp
      ((hy_sm.contDiffAt (hQ_open.mem_nhds hpm)).differentiableAt (by simp))
      ((hy_sm.contDiffAt (hQ_open.mem_nhds hp)).differentiableAt (by simp))
      (fun u hu => by simpa using hy_s u hu)
    constructor
    · simp only [η, WeylMap.hodgeStar, hQm.inv_entry_10, hQm.inv_entry_11,
        hQp.inv_entry_10, hQp.inv_entry_11, hdet, h00, h01, hdy.1, hdy.2]; ring
    · simp only [η, WeylMap.hodgeStar, hQm.inv_entry_00, hQm.inv_entry_01,
        hQp.inv_entry_00, hQp.inv_entry_01, hdet, h11, h01, hdy.1, hdy.2]; ring
  -- Closedness on ALL of `Q` via 2-step reflection (first `s`, then `r`)
  let Fcl : Plane → ℝ := fun p =>
    WeylMap.partialP 0 (fun w => η w 1) p - WeylMap.partialP 1 (fun w => η w 0) p
  have hFcl_cont : ContinuousOn Fcl Q := by
    have h1 : ContinuousOn (WeylMap.partialP 0 (fun w => η w 1)) Q := fun p hp =>
      ((((hη_sm 1).contDiffAt (hQ_open.mem_nhds hp)).fderiv_right (m := 0) (by simp)).clm_apply
        contDiffAt_const).continuousAt.continuousWithinAt
    have h2 : ContinuousOn (WeylMap.partialP 1 (fun w => η w 0)) Q := fun p hp =>
      ((((hη_sm 0).contDiffAt (hQ_open.mem_nhds hp)).fderiv_right (m := 0) (by simp)).clm_apply
        contDiffAt_const).continuousAt.continuousWithinAt
    exact h1.sub h2
  have hFcl_V : ∀ r s, 0 < r → r < a → 0 < s → s < b → Fcl (r, s) = 0 := by
    intro r s hr1 hr2 hs1 hs2
    have hzV : (r, s) ∈ V := ⟨⟨hr1, hr2⟩, ⟨hs1, hs2⟩⟩
    have hη_ev : ∀ k : Fin 2, (fun w => η w k) =ᶠ[𝓝 (r, s)]
        fun w => WeylMap.hodgeStar q (fun u => yB S c1 (c1.proj (σ u))) w k := fun k => by
      filter_upwards [hV_open.mem_nhds hzV] with w hw
      have hy_ev_w : y_ext =ᶠ[𝓝 w] fun u => yB S c1 (c1.proj (σ u)) := by
        filter_upwards [hV_open.mem_nhds hw] with u hu using hy_eq u hu
      fin_cases k <;> simp only [η, WeylMap.hodgeStar, WeylMap.partialP_congr hy_ev_w]
    dsimp only [Fcl]
    rw [WeylMap.partialP_congr (hη_ev 1), WeylMap.partialP_congr (hη_ev 0), hcl_V (r, s) hzV, sub_self]
  have hFcl_odd_s : ∀ r s, -a < r → r < a → -b < s → s < b → Fcl (r, -s) = (-1) * Fcl (r, s) := by
    intro r s hr1 hr2 hs1 hs2
    have hp : (r, s) ∈ Q := ⟨⟨hr1, hr2⟩, ⟨hs1, hs2⟩⟩
    have hpm : (r, -s) ∈ Q := ⟨⟨hr1, hr2⟩, ⟨by linarith, by linarith⟩⟩
    have hd1 := partialP_refl_snd (c := -1) hQ_open hp
      (((hη_sm 1).contDiffAt (hQ_open.mem_nhds hpm)).differentiableAt (by simp))
      (((hη_sm 1).contDiffAt (hQ_open.mem_nhds hp)).differentiableAt (by simp))
      (fun u hu => by simpa using (hη_s u hu).2)
    have hd0 := partialP_refl_snd (c := 1) hQ_open hp
      (((hη_sm 0).contDiffAt (hQ_open.mem_nhds hpm)).differentiableAt (by simp))
      (((hη_sm 0).contDiffAt (hQ_open.mem_nhds hp)).differentiableAt (by simp))
      (fun u hu => by simpa using (hη_s u hu).1)
    dsimp only [Fcl]; rw [hd1.1, hd0.2]; ring
  have hFcl_odd_r : ∀ r s, -a < r → r < a → -b < s → s < b → Fcl (-r, s) = (-1) * Fcl (r, s) := by
    intro r s hr1 hr2 hs1 hs2
    have hp : (r, s) ∈ Q := ⟨⟨hr1, hr2⟩, ⟨hs1, hs2⟩⟩
    have hpm : (-r, s) ∈ Q := ⟨⟨by linarith, by linarith⟩, ⟨hs1, hs2⟩⟩
    have hd1 := partialP_refl_fst (c := 1) hQ_open hp
      (((hη_sm 1).contDiffAt (hQ_open.mem_nhds hpm)).differentiableAt (by simp))
      (((hη_sm 1).contDiffAt (hQ_open.mem_nhds hp)).differentiableAt (by simp))
      (fun u hu => by simpa using (hη_r u hu).2)
    have hd0 := partialP_refl_fst (c := -1) hQ_open hp
      (((hη_sm 0).contDiffAt (hQ_open.mem_nhds hpm)).differentiableAt (by simp))
      (((hη_sm 0).contDiffAt (hQ_open.mem_nhds hp)).differentiableAt (by simp))
      (fun u hu => by simpa using (hη_r u hu).1)
    dsimp only [Fcl]; rw [hd1.1, hd0.2]; ring
  have hFcl_rpos : ∀ r s, 0 < r → r < a → -b < s → s < b → Fcl (r, s) = 0 := by
    intro r s hr1 hr2 hs1 hs2
    have hsw := vanish_of_refl_fst (a := b) (c := 0) (d := a) (σ := -1) hb
      (F := fun p => Fcl (p.2, p.1))
      (hFcl_cont.comp (continuous_snd.prodMk continuous_fst).continuousOn
        (fun p hp => ⟨⟨by linarith [hp.2.1, ha], hp.2.2⟩, hp.1⟩))
      (fun u v hu1 hu2 hv1 hv2 => hFcl_V v u hv1 hv2 hu1 hu2)
      (fun u v hu1 hu2 hv1 hv2 => hFcl_odd_s v u (by linarith) hv2 hu1 hu2)
      (s, r) ⟨⟨hs1, hs2⟩, ⟨hr1, hr2⟩⟩
    exact hsw
  have hη_closed : ∀ p ∈ Q, WeylMap.partialP 0 (fun w => η w 1) p = WeylMap.partialP 1 (fun w => η w 0) p :=
    fun p hp => sub_eq_zero.mp (vanish_of_refl_fst ha hFcl_cont hFcl_rpos hFcl_odd_r p hp)
  -- Star-shaped Poincaré lemma on `Q` centered at `(0, 0)`
  have hQ_conv : Convex ℝ Q := (convex_Ioo (-a) a).prod (convex_Ioo (-b) b)
  have h0_Q : ((0 : ℝ), (0 : ℝ)) ∈ Q := ⟨⟨by linarith, ha⟩, ⟨by linarith, hb⟩⟩
  have hQ_star : ∀ p ∈ Q, ∀ t ∈ Icc (0 : ℝ) 1, ((0 : ℝ), (0 : ℝ)) + t • (p - (0, 0)) ∈ Q := fun p hp t ht => by
    have heq : ((0 : ℝ), (0 : ℝ)) + t • (p - (0, 0)) = (1 - t) • ((0 : ℝ), (0 : ℝ)) + t • p := by
      ext <;> simp
    rw [heq]; exact hQ_conv h0_Q hp (sub_nonneg.mpr ht.2) ht.1 (by ring)
  obtain ⟨F, hF_sm, _, hF_part⟩ :=
    Bridges.poincare_starShaped_smooth hQ_open hQ_star hη_sm hη_closed
  let p_ref : Plane := (a / 2, b / 2)
  have hp_ref_V : p_ref ∈ V := by
    dsimp only [p_ref, V]; exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  let c₀ : ℝ := raw.nhc.xB (c1.proj (σ p_ref)) - τ * F p_ref
  let x_ext : Plane → ℝ := fun p => τ * F p + c₀
  have hx_ext_sm : ContDiffOn ℝ ∞ x_ext Q := (contDiffOn_const.mul hF_sm).add contDiffOn_const
  have hx_ext_part : ∀ p ∈ Q, ∀ k : Fin 2, WeylMap.partialP k x_ext p = τ * η p k := fun p hp k => by
    have hFd : DifferentiableAt ℝ F p := (hF_sm.contDiffAt (hQ_open.mem_nhds hp)).differentiableAt (by simp)
    dsimp only [x_ext]
    rw [WeylMap.partialP_add k (hFd.const_mul τ) (differentiableAt_const c₀),
      WeylMap.partialP_const, add_zero, WeylMap.partialP_const_mul k τ hFd, hF_part p hp k]
  have hx_ext_V : ∀ p ∈ V, x_ext p = raw.nhc.xB (c1.proj (σ p)) := by
    intro p hp
    let g : Plane → ℝ := fun u => x_ext u - raw.nhc.xB (c1.proj (σ u))
    have hg_deriv : ∀ u ∈ V, HasFDerivAt g 0 u := fun u hu => by
      have hx_at : HasFDerivAt x_ext (Bridges.planeCovector (fun k => τ * η u k)) u := by
        have hd := ((hx_ext_sm.contDiffAt (hQ_open.mem_nhds (hV_sub hu))).differentiableAt (by simp)).hasFDerivAt
        convert hd using 1
        refine ContinuousLinearMap.ext fun v => ?_
        rw [Bridges.fderiv_apply_plane, Bridges.planeCovector_apply,
          hx_ext_part u (hV_sub hu) 0, hx_ext_part u (hV_sub hu) 1]
      have hy_ev_u : y_ext =ᶠ[𝓝 u] fun w => yB S c1 (c1.proj (σ w)) := by
        filter_upwards [hV_open.mem_nhds hu] with w hw using hy_eq w hw
      have hη_eq_u : ∀ k : Fin 2, η u k =
          WeylMap.hodgeStar q (fun w => yB S c1 (c1.proj (σ w))) u k := fun k => by
        fin_cases k <;> simp only [η, WeylMap.hodgeStar, WeylMap.partialP_congr hy_ev_u]
      have hxσ_at : HasFDerivAt (fun w => raw.nhc.xB (c1.proj (σ w)))
          (Bridges.planeCovector (fun k => τ * η u k)) u := by
        have hd := ((hxσ_sm.contDiffAt (hV_open.mem_nhds hu)).differentiableAt (by simp)).hasFDerivAt
        convert hd using 1
        refine ContinuousLinearMap.ext fun v => ?_
        rw [Bridges.fderiv_apply_plane, Bridges.planeCovector_apply,
          hdx_V u hu 0, hdx_V u hu 1, hη_eq_u 0, hη_eq_u 1]
      have hsub := hx_at.sub hxσ_at
      rwa [sub_self] at hsub
    have hseg : ∀ t ∈ uIcc (0 : ℝ) 1,
        HasDerivAt (fun s : ℝ => g (p_ref + s • (p - p_ref))) 0 t := fun t ht => by
      rw [Set.uIcc_of_le zero_le_one] at ht
      have hmem : p_ref + t • (p - p_ref) ∈ V := by
        have heq : p_ref + t • (p - p_ref) = (1 - t) • p_ref + t • p := by ext <;> simp <;> ring
        rw [heq]; exact (convex_Ioo 0 a |>.prod (convex_Ioo 0 b)) hp_ref_V hp (sub_nonneg.mpr ht.2) ht.1 (by ring)
      have hline : HasDerivAt (fun s : ℝ => p_ref + s • (p - p_ref)) (p - p_ref) t := by
        simpa using ((hasDerivAt_id t).smul_const (p - p_ref)).const_add p_ref
      have hcomp := (hg_deriv _ hmem).comp_hasDerivAt t hline
      rw [_root_.zero_apply] at hcomp
      exact hcomp
    have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt hseg intervalIntegrable_const
    rw [intervalIntegral.integral_zero, one_smul, add_sub_cancel, zero_smul, add_zero] at hint
    have hconst : g p = g p_ref := sub_eq_zero.mp hint.symm
    have href0 : g p_ref = 0 := by simp [g, x_ext, c₀]
    rw [href0] at hconst
    exact sub_eq_zero.mp hconst
  -- Evenness in both `r` and `s`
  have hx_even : ∀ p ∈ Q, x_ext (-p.1, p.2) = x_ext p ∧ x_ext (p.1, -p.2) = x_ext p := by
    rintro ⟨r, s⟩ ⟨hr, hs⟩
    constructor
    · let h : ℝ → ℝ := fun t => x_ext (-t, s) - x_ext (t, s)
      have hh_d : ∀ t ∈ Ioo (-a) a, HasDerivAt h 0 t := fun t ht => by
        have hp1 : (t, s) ∈ Q := ⟨ht, hs⟩
        have hp2 : (-t, s) ∈ Q := ⟨⟨by linarith [ht.2], by linarith [ht.1]⟩, hs⟩
        have hl1 : HasDerivAt (fun u : ℝ => (u, s)) ((1 : ℝ), (0 : ℝ)) t :=
          (hasDerivAt_id t).prodMk (hasDerivAt_const t s)
        have hl2 : HasDerivAt (fun u : ℝ => (-u, s)) ((-1 : ℝ), (0 : ℝ)) t :=
          (hasDerivAt_neg t).prodMk (hasDerivAt_const t s)
        have hc1 := ((hx_ext_sm.contDiffAt (hQ_open.mem_nhds hp1)).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt
          t hl1
        have hc2 := ((hx_ext_sm.contDiffAt (hQ_open.mem_nhds hp2)).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt
          t hl2
        have hsub : HasDerivAt h
            (fderiv ℝ x_ext (-t, s) ((-1 : ℝ), (0 : ℝ)) - fderiv ℝ x_ext (t, s) ((1 : ℝ), (0 : ℝ))) t :=
          hc2.fun_sub hc1
        convert hsub using 1
        have hv1 : ((1 : ℝ), (0 : ℝ)) = dir 0 := rfl
        have hv2 : ((-1 : ℝ), (0 : ℝ)) = -dir 0 := by ext <;> simp [dir]
        rw [hv1, hv2, map_neg]
        change 0 = -WeylMap.partialP 0 x_ext (-t, s) - WeylMap.partialP 0 x_ext (t, s)
        rw [hx_ext_part (-t, s) hp2 0, hx_ext_part (t, s) hp1 0, (hη_r (t, s) hp1).1]; ring
      have hseg : ∀ t ∈ uIcc (0 : ℝ) r, HasDerivAt h 0 t := fun t ht => by
        have ht_mem : t ∈ Ioo (-a) a := by
          rcases Set.mem_uIcc.mp ht with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact ⟨by linarith, by linarith [hr.2]⟩
          · exact ⟨by linarith [hr.1], by linarith⟩
        exact hh_d t ht_mem
      have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt hseg intervalIntegrable_const
      rw [intervalIntegral.integral_zero] at hint
      have hconst : h r = h 0 := sub_eq_zero.mp hint.symm
      have h0 : h 0 = 0 := by simp [h]
      rw [h0] at hconst; exact sub_eq_zero.mp hconst
    · let h : ℝ → ℝ := fun t => x_ext (r, -t) - x_ext (r, t)
      have hh_d : ∀ t ∈ Ioo (-b) b, HasDerivAt h 0 t := fun t ht => by
        have hp1 : (r, t) ∈ Q := ⟨hr, ht⟩
        have hp2 : (r, -t) ∈ Q := ⟨hr, ⟨by linarith [ht.2], by linarith [ht.1]⟩⟩
        have hl1 : HasDerivAt (fun u : ℝ => (r, u)) ((0 : ℝ), (1 : ℝ)) t :=
          (hasDerivAt_const t r).prodMk (hasDerivAt_id t)
        have hl2 : HasDerivAt (fun u : ℝ => (r, -u)) ((0 : ℝ), (-1 : ℝ)) t :=
          (hasDerivAt_const t r).prodMk (hasDerivAt_neg t)
        have hc1 := ((hx_ext_sm.contDiffAt (hQ_open.mem_nhds hp1)).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt
          t hl1
        have hc2 := ((hx_ext_sm.contDiffAt (hQ_open.mem_nhds hp2)).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt
          t hl2
        have hsub : HasDerivAt h
            (fderiv ℝ x_ext (r, -t) ((0 : ℝ), (-1 : ℝ)) - fderiv ℝ x_ext (r, t) ((0 : ℝ), (1 : ℝ))) t :=
          hc2.fun_sub hc1
        convert hsub using 1
        have hv1 : ((0 : ℝ), (1 : ℝ)) = dir 1 := rfl
        have hv2 : ((0 : ℝ), (-1 : ℝ)) = -dir 1 := by ext <;> simp [dir]
        rw [hv1, hv2, map_neg]
        change 0 = -WeylMap.partialP 1 x_ext (r, -t) - WeylMap.partialP 1 x_ext (r, t)
        rw [hx_ext_part (r, -t) hp2 1, hx_ext_part (r, t) hp1 1, (hη_s (r, t) hp1).2]; ring
      have hseg : ∀ t ∈ uIcc (0 : ℝ) s, HasDerivAt h 0 t := fun t ht => by
        have ht_mem : t ∈ Ioo (-b) b := by
          rcases Set.mem_uIcc.mp ht with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact ⟨by linarith, by linarith [hs.2]⟩
          · exact ⟨by linarith [hs.1], by linarith⟩
        exact hh_d t ht_mem
      have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt hseg intervalIntegrable_const
      rw [intervalIntegral.integral_zero] at hint
      have hconst : h s = h 0 := sub_eq_zero.mp hint.symm
      have h0 : h 0 = 0 := by simp [h]
      rw [h0] at hconst; exact sub_eq_zero.mp hconst
  refine ⟨τ, x_ext, hτ, hx_ext_sm, hx_even, hx_ext_V, hx_ext_part, ?_, ?_⟩
  · intro r hr
    have hr0 : (r, (0 : ℝ)) ∈ Q := ⟨hr, ⟨by linarith, hb⟩⟩
    have hq01 : q (r, 0) 0 1 = 0 := by
      have h := (hq_s (r, 0) hr0).2.2; rw [neg_zero] at h; linarith
    have hQr := hq_pos (r, 0) hr0
    have hq10 : q (r, 0) 1 0 = 0 := by rw [hQr.entry_symm, hq01]
    have hdet : (q (r, 0)).det = q (r, 0) 0 0 * q (r, 0) 1 1 := by
      simp [Matrix.det_fin_two, hq01, hq10]
    have h00_pos : 0 < q (r, 0) 0 0 := hQr.pos00
    have h11_pos : 0 < q (r, 0) 1 1 := hQr.pos11
    rw [hx_ext_part (r, 0) hr0 0]
    simp only [η, WeylMap.hodgeStar, hQr.inv_entry_10, hQr.inv_entry_11, hq01, neg_zero, zero_div,
      zero_mul, zero_add, hdet]
    have hsqrt : Real.sqrt (q (r, 0) 0 0 * q (r, 0) 1 1) * (q (r, 0) 0 0 / (q (r, 0) 0 0 * q (r, 0) 1 1)) =
        Real.sqrt (q (r, 0) 0 0 / q (r, 0) 1 1) := by
      rw [Real.sqrt_mul h00_pos.le, Real.sqrt_div h00_pos.le]
      have hsq1 : Real.sqrt (q (r, 0) 1 1) ^ 2 = q (r, 0) 1 1 := Real.sq_sqrt h11_pos.le
      have h1ne : Real.sqrt (q (r, 0) 1 1) ≠ 0 := (Real.sqrt_pos.mpr h11_pos).ne'
      field_simp [h00_pos.ne', h11_pos.ne', h1ne]
      exact hsq1
    rw [neg_mul, mul_neg, ← mul_assoc (Real.sqrt _), hsqrt]; ring
  · intro s hs
    have h0s : ((0 : ℝ), s) ∈ Q := ⟨⟨by linarith, ha⟩, hs⟩
    have hq01 : q (0, s) 0 1 = 0 := by
      have h := (hq_r (0, s) h0s).2.2; rw [neg_zero] at h; linarith
    have hQs := hq_pos (0, s) h0s
    have hq10 : q (0, s) 1 0 = 0 := by rw [hQs.entry_symm, hq01]
    have hdet : (q (0, s)).det = q (0, s) 0 0 * q (0, s) 1 1 := by
      simp [Matrix.det_fin_two, hq01, hq10]
    have h00_pos : 0 < q (0, s) 0 0 := hQs.pos00
    have h11_pos : 0 < q (0, s) 1 1 := hQs.pos11
    rw [hx_ext_part (0, s) h0s 1]
    simp only [η, WeylMap.hodgeStar, hQs.inv_entry_00, hQs.inv_entry_01, hq01, neg_zero, zero_div,
      zero_mul, add_zero, hdet]
    have hsqrt : Real.sqrt (q (0, s) 0 0 * q (0, s) 1 1) * (q (0, s) 1 1 / (q (0, s) 0 0 * q (0, s) 1 1)) =
        Real.sqrt (q (0, s) 1 1 / q (0, s) 0 0) := by
      rw [Real.sqrt_mul h00_pos.le, Real.sqrt_div h11_pos.le]
      have hsq0 : Real.sqrt (q (0, s) 0 0) ^ 2 = q (0, s) 0 0 := Real.sq_sqrt h00_pos.le
      have h0ne : Real.sqrt (q (0, s) 0 0) ≠ 0 := (Real.sqrt_pos.mpr h00_pos).ne'
      field_simp [h00_pos.ne', h11_pos.ne', h0ne]
      exact hsq0
    rw [← mul_assoc (Real.sqrt _), hsqrt, mul_assoc]

/-! ## 4. Global Continuous Slice Projection `projSlice` & Disjoint Invariant Neighborhoods -/

/-- Canonical stationary-orbit projection onto `S.slice ∩ S.exterior`, defined on all of `S.M`
(taking `p` to the unique `stationFlow s p ∈ S.slice` when `p ∈ S.exterior`, and `p` otherwise). -/
def projSlice (S : SmoothVacuumBlackHoleExterior) (p : S.M) : S.M := by
  classical
  exact if hp : p ∈ S.exterior then
    S.stationFlow (S.slice_meets_orbits p hp).exists.choose p
  else p

theorem projSlice_mem_slice (S : SmoothVacuumBlackHoleExterior) {p : S.M} (hp : p ∈ S.exterior) :
    projSlice S p ∈ S.slice ∧ projSlice S p ∈ S.exterior := by
  unfold projSlice; rw [dite_eq_left_of_eq_true (eq_true hp)]
  exact ⟨(S.slice_meets_orbits p hp).exists.choose_spec, stationFlow_mem_exterior S _ hp⟩

theorem projSlice_eq_of_station (S : SmoothVacuumBlackHoleExterior) {p : S.M}
    (hp : p ∈ S.exterior) {s : ℝ} (hs : S.stationFlow s p ∈ S.slice) :
    projSlice S p = S.stationFlow s p := by
  unfold projSlice; rw [dite_eq_left_of_eq_true (eq_true hp)]
  congr 1
  exact (S.slice_meets_orbits p hp).unique (S.slice_meets_orbits p hp).exists.choose_spec hs

theorem projSlice_of_mem_slice (S : SmoothVacuumBlackHoleExterior) {p : S.M}
    (hp_slice : p ∈ S.slice) (hp_ext : p ∈ S.exterior) :
    projSlice S p = p := by
  rw [projSlice_eq_of_station S hp_ext (s := 0) (by rwa [S.station_zero]), S.station_zero]

theorem projSlice_station (S : SmoothVacuumBlackHoleExterior) (s : ℝ) {p : S.M}
    (hp : p ∈ S.exterior) :
    projSlice S (S.stationFlow s p) = projSlice S p := by
  have hp' : S.stationFlow s p ∈ S.exterior := stationFlow_mem_exterior S s hp
  set t := (S.slice_meets_orbits p hp).exists.choose
  have ht : S.stationFlow t p ∈ S.slice := (S.slice_meets_orbits p hp).exists.choose_spec
  have hts : S.stationFlow (t - s) (S.stationFlow s p) ∈ S.slice := by
    rw [← S.station_add, sub_add_cancel]; exact ht
  rw [projSlice_eq_of_station S hp' hts, ← S.station_add, sub_add_cancel]
  unfold projSlice; rw [dite_eq_left_of_eq_true (eq_true hp)]

theorem projSlice_axial (S : SmoothVacuumBlackHoleExterior) (θ₁ θ₂ : ℝ) {p : S.M}
    (hp : p ∈ S.exterior) :
    projSlice S (S.axialFlow θ₁ θ₂ p) = S.axialFlow θ₁ θ₂ (projSlice S p) := by
  have hp' : S.axialFlow θ₁ θ₂ p ∈ S.exterior := axialFlow_mem_exterior S θ₁ θ₂ hp
  set t := (S.slice_meets_orbits p hp).exists.choose
  have ht : S.stationFlow t p ∈ S.slice := (S.slice_meets_orbits p hp).exists.choose_spec
  have hax : S.stationFlow t (S.axialFlow θ₁ θ₂ p) ∈ S.slice := by
    rw [S.flow_comm]; exact S.slice_axial θ₁ θ₂ _ ht
  rw [projSlice_eq_of_station S hp' hax, S.flow_comm]
  unfold projSlice; rw [dite_eq_left_of_eq_true (eq_true hp)]

/-- Continuity of `projSlice` on `S.exterior`, proved via the local diffeomorphism
`(s, q) ↦ S.stationFlow s (S.sliceMarking.map q)` from `S.slice_T_transverse` and
`S.sliceMarking.spacelike`. -/
theorem projSlice_continuousOn (S : SmoothVacuumBlackHoleExterior) :
    ContinuousOn (projSlice S) S.exterior := by
  intro p₀ hp₀
  have hps_mem := projSlice_mem_slice S hp₀
  have hps_rng : projSlice S p₀ ∈ Set.range S.sliceMarking.map := by
    rw [S.sliceMarking_range]; exact hps_mem
  obtain ⟨q₀, hq₀⟩ := hps_rng
  set s₀ : ℝ := -(S.slice_meets_orbits p₀ hp₀).exists.choose
  have hp₀_eq : S.stationFlow s₀ (S.sliceMarking.map q₀) = p₀ := by
    rw [hq₀]
    unfold projSlice; rw [dite_eq_left_of_eq_true (eq_true hp₀)]
    rw [← S.station_add, neg_add_cancel, S.station_zero]
  let u := chartAt Coord4 q₀
  have hu_atlas : u ∈ IsManifold.maximalAtlas 𝓘(ℝ, Coord4) ∞ S.SliceInt :=
    IsManifold.chart_mem_maximalAtlas q₀
  have hq₀_src : q₀ ∈ u.source := mem_chart_source Coord4 q₀
  let split5 : Coord5 →L[ℝ] Coord4 :=
    ContinuousLinearMap.pi fun i : Fin 4 => ContinuousLinearMap.proj (R := ℝ) i.succ
  let U₅ : Set Coord5 := split5 ⁻¹' u.target
  have hU₅_open : IsOpen U₅ := u.open_target.preimage split5.continuous
  let F : Coord5 → S.M := fun x => S.stationFlow (x 0) (S.sliceMarking.map (u.symm (split5 x)))
  let x₀ : Coord5 := ![s₀, u q₀ 0, u q₀ 1, u q₀ 2, u q₀ 3]
  have hsplit_x₀ : split5 x₀ = u q₀ := by ext i; fin_cases i <;> rfl
  have hx₀_U₅ : x₀ ∈ U₅ := by
    change split5 x₀ ∈ u.target; rw [hsplit_x₀]; exact u.map_source hq₀_src
  have hFx₀ : F x₀ = p₀ := by
    simp only [F, hsplit_x₀, u.left_inv hq₀_src]
    simpa [x₀] using hp₀_eq
  have hF_sm : ContMDiffOn 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) ∞ F U₅ := by
    have h0 : ContMDiffOn 𝓘(ℝ, Coord5) 𝓘(ℝ, ℝ) ∞ (fun x : Coord5 => x 0) U₅ :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 5 => ℝ) (0 : Fin 5)).contDiff.contMDiff.contMDiffOn
    have hu_symm : ContMDiffOn 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord4) ∞ (fun x => u.symm (split5 x)) U₅ :=
      (contMDiffOn_symm_of_mem_maximalAtlas hu_atlas).comp split5.contDiff.contMDiff.contMDiffOn
        (fun _ hx => hx)
    exact S.station_smooth.comp_contMDiffOn
      (h0.prodMk (S.sliceMarking.embedded.contMDiff.comp_contMDiffOn hu_symm))
  -- Prove `mfderiv F x₀` is bijective via injectivity on 5D spaces
  have hF_bij : Function.Bijective (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) F x₀) := by
    have hG_sm : ContMDiffOn 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) ∞
        (fun x : Coord5 => S.stationFlow (x 0 - s₀) (S.sliceMarking.map (u.symm (split5 x)))) U₅ := by
      have h0 : ContMDiffOn 𝓘(ℝ, Coord5) 𝓘(ℝ, ℝ) ∞ (fun x : Coord5 => x 0 - s₀) U₅ :=
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 5 => ℝ) (0 : Fin 5)).contDiff.sub
          contDiff_const).contMDiff.contMDiffOn
      have hu_symm : ContMDiffOn 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord4) ∞ (fun x => u.symm (split5 x)) U₅ :=
        (contMDiffOn_symm_of_mem_maximalAtlas hu_atlas).comp split5.contDiff.contMDiff.contMDiffOn
          (fun _ hx => hx)
      exact S.station_smooth.comp_contMDiffOn
        (h0.prodMk (S.sliceMarking.embedded.contMDiff.comp_contMDiffOn hu_symm))
    let G : Coord5 → S.M := fun x =>
      S.stationFlow (x 0 - s₀) (S.sliceMarking.map (u.symm (split5 x)))
    have hF_eq_st : F = fun x => S.stationFlow s₀ (G x) := by
      funext x; simp only [F, G, ← S.station_add, add_sub_cancel]
    have hGx₀ : G x₀ = S.sliceMarking.map q₀ := by
      simp only [G, hsplit_x₀, u.left_inv hq₀_src, x₀, Matrix.cons_val_zero, sub_self, S.station_zero]
    have hst_bij : Function.Bijective
        (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (S.stationFlow s₀) (G x₀)) := by
      have hst_sm : ∀ t : ℝ, ContMDiff 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) ∞ (S.stationFlow t) :=
        fun t => S.station_smooth.comp (contMDiff_const.prodMk contMDiff_id)
      have hinvL : (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (S.stationFlow (-s₀)) (S.stationFlow s₀ (G x₀))).comp
          (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (S.stationFlow s₀) (G x₀)) =
          ContinuousLinearMap.id ℝ _ := by
        rw [← mfderiv_comp (G x₀) ((hst_sm (-s₀)) _ |>.mdifferentiableAt (by simp))
          ((hst_sm s₀) _ |>.mdifferentiableAt (by simp))]
        have hid : S.stationFlow (-s₀) ∘ S.stationFlow s₀ = id := by
          funext p; simp [← S.station_add, S.station_zero]
        rw [hid, mfderiv_id]
      have hinj : Function.Injective (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (S.stationFlow s₀) (G x₀)) :=
        Function.LeftInverse.injective (g := mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (S.stationFlow (-s₀)) _)
          (fun v => DFunLike.congr_fun hinvL v)
      exact ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
    have hst_d : MDifferentiableAt 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (S.stationFlow s₀) (G x₀) :=
      (S.station_smooth.comp ((contMDiff_const (c := s₀)).prodMk contMDiff_id) (G x₀)).mdifferentiableAt (by simp)
    have hcomp := mfderiv_comp x₀ hst_d
      ((hG_sm.contMDiffAt (hU₅_open.mem_nhds hx₀_U₅)).mdifferentiableAt (by simp))
    rw [hF_eq_st]
    change Function.Bijective (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (S.stationFlow s₀ ∘ G) x₀)
    rw [hcomp]
    refine hst_bij.comp ?_
    -- Show `mfderiv G x₀` is injective (hence bijective on `Coord5`)
    suffices hinj : Function.Injective (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) G x₀) from
      ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
    have hG_eval : ∀ v : Coord5,
        (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) G x₀ v : Coord5) =
          (v 0 • S.T (S.sliceMarking.map q₀) +
            mfderiv 𝓘(ℝ, Coord4) 𝓘(ℝ, Coord5) S.sliceMarking.map q₀
              (mfderiv 𝓘(ℝ, Coord4) 𝓘(ℝ, Coord4) u.symm (u q₀) (split5 v)) :
            TangentSpace 𝓘(ℝ, Coord5) (S.sliceMarking.map q₀)) := by
      intro v
      let β₁ : Coord5 → ℝ := fun x => x 0 - s₀
      let β₂ : Coord5 → S.M := fun x => S.sliceMarking.map (u.symm (split5 x))
      have hβ₁_d : MDifferentiableAt 𝓘(ℝ, Coord5) 𝓘(ℝ, ℝ) β₁ x₀ :=
        (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 5 => ℝ) (0 : Fin 5)).hasFDerivAt.sub_const s₀).differentiableAt).mdifferentiableAt
      have hβ₂_sm : ContMDiffAt 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) ∞ β₂ x₀ :=
        (S.sliceMarking.embedded.contMDiff _).comp x₀
          ((contMDiffAt_symm_of_mem_maximalAtlas hu_atlas (by rw [hsplit_x₀]; exact u.map_source hq₀_src)).comp x₀
            (split5.contDiff.contMDiff x₀))
      have hpair_d : MDifferentiableAt 𝓘(ℝ, Coord5) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Coord5))
          (fun x => (β₁ x, β₂ x)) x₀ := hβ₁_d.prodMk (hβ₂_sm.mdifferentiableAt (by simp))
      have hc := mfderiv_comp x₀
        ((S.station_smooth (β₁ x₀, β₂ x₀)).mdifferentiableAt (by simp)) hpair_d
      have hval := DFunLike.congr_fun hc v
      have hβ₁0 : β₁ x₀ = 0 := by simp [β₁, x₀]
      have hβ₂q₀ : β₂ x₀ = S.sliceMarking.map q₀ := by simp [β₂, hsplit_x₀, u.left_inv hq₀_src]
      have hpr := DFunLike.congr_fun
        (mfderiv_prodMk (I := 𝓘(ℝ, Coord5)) (I' := 𝓘(ℝ, ℝ)) (I'' := 𝓘(ℝ, Coord5))
          hβ₁_d (hβ₂_sm.mdifferentiableAt (by simp))) v
      have hdβ₁ : mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, ℝ) β₁ x₀ v = v 0 := by
        rw [mfderiv_eq_fderiv]
        have hfd := ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 5 => ℝ) (0 : Fin 5)).hasFDerivAt
          (x := x₀)).sub_const s₀
        exact DFunLike.congr_fun hfd.fderiv v
      have hdβ₂ : (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) β₂ x₀ v : Coord5) =
          (mfderiv 𝓘(ℝ, Coord4) 𝓘(ℝ, Coord5) S.sliceMarking.map q₀
            (mfderiv 𝓘(ℝ, Coord4) 𝓘(ℝ, Coord4) u.symm (u q₀) (split5 v)) : Coord5) := by
        have hc1 := mfderiv_comp x₀
          ((S.sliceMarking.embedded.contMDiff (u.symm (split5 x₀))).mdifferentiableAt (by simp))
          (((contMDiffAt_symm_of_mem_maximalAtlas hu_atlas
            (by rw [hsplit_x₀]; exact u.map_source hq₀_src)).comp x₀
            (split5.contDiff.contMDiff x₀)).mdifferentiableAt (by simp))
        have hc2 := mfderiv_comp x₀
          ((contMDiffAt_symm_of_mem_maximalAtlas hu_atlas
            (by rw [hsplit_x₀]; exact u.map_source hq₀_src)).mdifferentiableAt (by simp))
          ((split5.contDiff.contMDiff (n := ∞) x₀).mdifferentiableAt (by simp))
        have h1 : mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (S.sliceMarking.map ∘ (fun x => u.symm (split5 x))) x₀ v =
            mfderiv 𝓘(ℝ, Coord4) 𝓘(ℝ, Coord5) S.sliceMarking.map (u.symm (split5 x₀))
              (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord4) (fun x => u.symm (split5 x)) x₀ v) :=
          DFunLike.congr_fun hc1 v
        have h2 : mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord4) (fun x => u.symm (split5 x)) x₀ v =
            mfderiv 𝓘(ℝ, Coord4) 𝓘(ℝ, Coord4) u.symm (split5 x₀)
              (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord4) split5 x₀ v) :=
          DFunLike.congr_fun hc2 v
        have hsp_d : mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord4) split5 x₀ v = split5 v := by
          rw [mfderiv_eq_fderiv, split5.fderiv]; rfl
        have huq : u.symm (u q₀) = q₀ := u.left_inv hq₀_src
        have htr : ∀ (q' : S.SliceInt) (_ : q' = q₀) (w : Coord4),
            (mfderiv 𝓘(ℝ, Coord4) 𝓘(ℝ, Coord5) S.sliceMarking.map q' w : Coord5) =
            (mfderiv 𝓘(ℝ, Coord4) 𝓘(ℝ, Coord5) S.sliceMarking.map q₀ w : Coord5) := by
          rintro _ rfl _; rfl
        have hcomp_eq : (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) β₂ x₀ v : Coord5) =
            (mfderiv 𝓘(ℝ, Coord4) 𝓘(ℝ, Coord5) S.sliceMarking.map (u.symm (split5 x₀))
              (mfderiv 𝓘(ℝ, Coord4) 𝓘(ℝ, Coord4) u.symm (split5 x₀) (split5 v)) : Coord5) := by
          change (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (S.sliceMarking.map ∘ (fun x => u.symm (split5 x))) x₀ v : Coord5) = _
          rw [h1, h2, hsp_d]
        rw [hcomp_eq]
        have htr_u : ∀ (y : Coord4) (_ : y = u q₀),
            (mfderiv 𝓘(ℝ, Coord4) 𝓘(ℝ, Coord5) S.sliceMarking.map (u.symm y)
              (mfderiv 𝓘(ℝ, Coord4) 𝓘(ℝ, Coord4) u.symm y (split5 v)) : Coord5) =
            (mfderiv 𝓘(ℝ, Coord4) 𝓘(ℝ, Coord5) S.sliceMarking.map (u.symm (u q₀))
              (mfderiv 𝓘(ℝ, Coord4) 𝓘(ℝ, Coord4) u.symm (u q₀) (split5 v)) : Coord5) := by
          rintro _ rfl; rfl
        rw [htr_u (split5 x₀) hsplit_x₀]
        exact htr (u.symm (u q₀)) huq _
      -- Split `(v 0, dβ₂ v) = (v 0, 0) + (0, dβ₂ v)` under `mfderiv S.station_smooth (0, β₂ x₀)`
      have hsplit : (v 0, mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) β₂ x₀ v) =
          (v 0, (0 : TangentSpace 𝓘(ℝ, Coord5) (β₂ x₀))) +
          ((0 : ℝ), mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) β₂ x₀ v) := by ext <;> simp
      have hst_left : mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Coord5)) 𝓘(ℝ, Coord5)
          (fun p : ℝ × S.M => S.stationFlow p.1 p.2) (0, β₂ x₀) (v 0, 0) = v 0 • S.T (β₂ x₀) := by
        have hline : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Coord5))
            (fun t : ℝ => (t, β₂ x₀)) (0 : ℝ) := mdifferentiableAt_id.prodMk mdifferentiableAt_const
        have hcl := mfderiv_comp (0 : ℝ) ((S.station_smooth (0, β₂ x₀)).mdifferentiableAt (by simp)) hline
        have hvl : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5) (fun t : ℝ => S.stationFlow t (β₂ x₀)) (0 : ℝ)
            ((1 : ℝ) : TangentSpace 𝓘(ℝ, ℝ) (0 : ℝ)) =
            mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Coord5)) 𝓘(ℝ, Coord5) (fun p : ℝ × S.M => S.stationFlow p.1 p.2) (0, β₂ x₀)
              (mfderiv 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Coord5)) (fun t : ℝ => (t, β₂ x₀)) (0 : ℝ)
                ((1 : ℝ) : TangentSpace 𝓘(ℝ, ℝ) (0 : ℝ))) :=
          DFunLike.congr_fun hcl ((1 : ℝ) : TangentSpace 𝓘(ℝ, ℝ) (0 : ℝ))
        have hld : mfderiv 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Coord5)) (fun t : ℝ => (t, β₂ x₀)) (0 : ℝ)
            ((1 : ℝ) : TangentSpace 𝓘(ℝ, ℝ) (0 : ℝ)) = ((1 : ℝ), 0) := by
          have hp := DFunLike.congr_fun (mfderiv_prodMk (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, ℝ)) (I'' := 𝓘(ℝ, Coord5))
            (f := (id : ℝ → ℝ)) (g := fun _ : ℝ => β₂ x₀) (x := (0 : ℝ))
            mdifferentiableAt_id mdifferentiableAt_const) ((1 : ℝ) : TangentSpace 𝓘(ℝ, ℝ) (0 : ℝ))
          have h1 : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) id (0 : ℝ) ((1 : ℝ) : TangentSpace 𝓘(ℝ, ℝ) (0 : ℝ)) = (1 : ℝ) := by
            rw [mfderiv_id]; rfl
          have h2 : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5) (fun _ : ℝ => β₂ x₀) (0 : ℝ)
              ((1 : ℝ) : TangentSpace 𝓘(ℝ, ℝ) (0 : ℝ)) = 0 := by rw [mfderiv_const]; rfl
          exact hp.trans (Prod.ext h1 h2)
        rw [hld] at hvl
        have hT : mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Coord5)) 𝓘(ℝ, Coord5)
            (fun p : ℝ × S.M => S.stationFlow p.1 p.2) (0, β₂ x₀) ((1 : ℝ), 0) = S.T (β₂ x₀) := by
          rw [S.T_gen (β₂ x₀)]; exact hvl.symm
        have hsm : (v 0, (0 : TangentSpace 𝓘(ℝ, Coord5) (β₂ x₀))) =
            v 0 • ((1 : ℝ), (0 : TangentSpace 𝓘(ℝ, Coord5) (β₂ x₀))) := by ext <;> simp
        rw [hsm, map_smul, hT]
      have hst_right : ∀ w : TangentSpace 𝓘(ℝ, Coord5) (β₂ x₀),
          mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Coord5)) 𝓘(ℝ, Coord5)
            (fun p : ℝ × S.M => S.stationFlow p.1 p.2) (0, β₂ x₀) (0, w) = w := by
        intro w
        have hinc : MDifferentiableAt 𝓘(ℝ, Coord5) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Coord5))
            (fun p : S.M => ((0 : ℝ), p)) (β₂ x₀) := mdifferentiableAt_const.prodMk mdifferentiableAt_id
        have hcr := mfderiv_comp (β₂ x₀) ((S.station_smooth (0, β₂ x₀)).mdifferentiableAt (by simp)) hinc
        have hvr : mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) ((fun p : ℝ × S.M => S.stationFlow p.1 p.2) ∘ fun p : S.M => ((0 : ℝ), p)) (β₂ x₀) w =
            mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Coord5)) 𝓘(ℝ, Coord5) (fun p : ℝ × S.M => S.stationFlow p.1 p.2) (0, β₂ x₀)
              (mfderiv 𝓘(ℝ, Coord5) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Coord5)) (fun p : S.M => ((0 : ℝ), p)) (β₂ x₀) w) :=
          DFunLike.congr_fun hcr w
        have hcomp_id : (fun p : ℝ × S.M => S.stationFlow p.1 p.2) ∘ (fun p : S.M => ((0 : ℝ), p)) = id := by
          funext p; exact S.station_zero p
        rw [hcomp_id, mfderiv_id] at hvr
        have hrd : mfderiv 𝓘(ℝ, Coord5) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Coord5)) (fun p : S.M => ((0 : ℝ), p)) (β₂ x₀) w =
            (0, w) := by
          have hp := DFunLike.congr_fun (mfderiv_prodMk (I := 𝓘(ℝ, Coord5)) (I' := 𝓘(ℝ, ℝ)) (I'' := 𝓘(ℝ, Coord5))
            (f := fun _ : S.M => (0 : ℝ)) (g := (id : S.M → S.M)) (x := β₂ x₀)
            mdifferentiableAt_const mdifferentiableAt_id) w
          have h1 : mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, ℝ) (fun _ : S.M => (0 : ℝ)) (β₂ x₀) w = 0 := by
            rw [mfderiv_const]; rfl
          have h2 : mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) id (β₂ x₀) w = w := by rw [mfderiv_id]; rfl
          exact hp.trans (Prod.ext h1 h2)
        rw [hrd] at hvr
        exact hvr.symm
      have hG_step : (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) G x₀ v : Coord5) =
          (v 0 • S.T (β₂ x₀) + mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) β₂ x₀ v : Coord5) := by
        have hval' : (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) G x₀ v : Coord5) =
            (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Coord5)) 𝓘(ℝ, Coord5)
              (fun p : ℝ × S.M => S.stationFlow p.1 p.2) (β₁ x₀, β₂ x₀)
              (v 0, mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) β₂ x₀ v) : Coord5) := by
          have hval_c : mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) G x₀ v =
              mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Coord5)) 𝓘(ℝ, Coord5)
                (fun p : ℝ × S.M => S.stationFlow p.1 p.2) (β₁ x₀, β₂ x₀)
                (mfderiv 𝓘(ℝ, Coord5) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Coord5)) (fun x => (β₁ x, β₂ x)) x₀ v) :=
            hval
          rw [hval_c, hpr]
          change (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Coord5)) 𝓘(ℝ, Coord5)
              (fun p : ℝ × S.M => S.stationFlow p.1 p.2) (β₁ x₀, β₂ x₀)
              (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, ℝ) β₁ x₀ v, mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) β₂ x₀ v) : Coord5) = _
          rw [hdβ₁]
        have htr0 : ∀ (t : ℝ), t = 0 →
            (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Coord5)) 𝓘(ℝ, Coord5)
              (fun p : ℝ × S.M => S.stationFlow p.1 p.2) (t, β₂ x₀)
              (v 0, mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) β₂ x₀ v) : Coord5) =
            (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Coord5)) 𝓘(ℝ, Coord5)
              (fun p : ℝ × S.M => S.stationFlow p.1 p.2) (0, β₂ x₀)
              (v 0, mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) β₂ x₀ v) : Coord5) := by
          rintro _ rfl; rfl
        rw [hval', htr0 (β₁ x₀) hβ₁0, hsplit, map_add, hst_left, hst_right]
      have hT_tr : ∀ (p₁ : S.M), p₁ = S.sliceMarking.map q₀ →
          (S.T p₁ : Coord5) = (S.T (S.sliceMarking.map q₀) : Coord5) := by rintro _ rfl; rfl
      rw [hG_step]
      change v 0 • (S.T (β₂ x₀) : Coord5) + (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) β₂ x₀ v : Coord5) =
        v 0 • (S.T (S.sliceMarking.map q₀) : Coord5) +
          (mfderiv 𝓘(ℝ, Coord4) 𝓘(ℝ, Coord5) S.sliceMarking.map q₀
            (mfderiv 𝓘(ℝ, Coord4) 𝓘(ℝ, Coord4) u.symm (u q₀) (split5 v)) : Coord5)
      rw [hT_tr (β₂ x₀) hβ₂q₀, hdβ₂]
    intro v₁ v₂ hv
    have hsub : (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) G x₀ (v₁ - v₂) : Coord5) = 0 := by
      rw [map_sub, hv, sub_self]
    set v := v₁ - v₂
    have hev : (0 : TangentSpace 𝓘(ℝ, Coord5) (S.sliceMarking.map q₀)) =
        v 0 • S.T (S.sliceMarking.map q₀) +
        mfderiv 𝓘(ℝ, Coord4) 𝓘(ℝ, Coord5) S.sliceMarking.map q₀
          (mfderiv 𝓘(ℝ, Coord4) 𝓘(ℝ, Coord4) u.symm (u q₀) (split5 v)) := by
      have h := hG_eval v
      rw [hsub] at h
      exact h
    have hnorm := congrArg (fun w => S.g.form (S.sliceMarking.map q₀) (S.sliceMarking.normal q₀) w) hev
    rw [map_add, map_smul, S.sliceMarking.orth q₀, add_zero, map_zero, smul_eq_mul] at hnorm
    have hv0 : v 0 = 0 := (mul_eq_zero.mp hnorm.symm).resolve_right (S.slice_T_transverse q₀)
    rw [hv0, zero_smul, zero_add] at hev
    have hu_w : (mfderiv 𝓘(ℝ, Coord4) 𝓘(ℝ, Coord4) u.symm (u q₀) (split5 v) : Coord4) = 0 := by
      by_contra hne
      have hpos := S.sliceMarking.spacelike q₀ _ hne
      unfold LorentzianMetric.sliceFlat at hpos
      rw [← hev, map_zero] at hpos
      exact lt_irrefl 0 hpos
    have hsp0 : split5 v = 0 := by
      have hinv := inverse_chart_derivative u hu_atlas (u.map_source hq₀_src) (split5 v)
      have hhu : mfderiv 𝓘(ℝ, Coord4) 𝓘(ℝ, Coord4) u.symm (u q₀) (split5 v) = 0 := hu_w
      rw [hhu, map_zero] at hinv
      exact hinv.symm
    apply sub_eq_zero.mp
    refine funext fun i => ?_
    fin_cases i
    · exact hv0
    · exact congrFun hsp0 0
    · exact congrFun hsp0 1
    · exact congrFun hsp0 2
    · exact congrFun hsp0 3
  -- Local chart inverse for `F` gives `projSlice p = S.sliceMarking.map (u.symm (split5 (c p)))` on `c.source`!
  obtain ⟨c, hc_atlas, hFx₀_src, _, hc_sub, hc_symm⟩ :=
    exists_chart_of_local_diffeo hU₅_open hF_sm hx₀_U₅ hF_bij
  rw [hFx₀] at hFx₀_src
  have hagree : projSlice S =ᶠ[𝓝 p₀] fun p => S.sliceMarking.map (u.symm (split5 (c p))) := by
    filter_upwards [(c.open_source.inter (isOpen_exterior S)).mem_nhds ⟨hFx₀_src, hp₀⟩] with p ⟨hpc, hp_ext⟩
    have hcp : c p ∈ U₅ := hc_sub (c.map_source hpc)
    have hFp : F (c p) = p := by
      have h1 := hc_symm (c p) (c.map_source hpc)
      rw [c.left_inv hpc] at h1
      exact h1.symm
    have hst : S.stationFlow (-(c p 0)) p = S.sliceMarking.map (u.symm (split5 (c p))) := by
      calc S.stationFlow (-(c p 0)) p
          = S.stationFlow (-(c p 0)) (F (c p)) := by rw [hFp]
        _ = S.sliceMarking.map (u.symm (split5 (c p))) := by
            simp only [F, ← S.station_add, neg_add_cancel, S.station_zero]
    have hmem_slice : S.stationFlow (-(c p 0)) p ∈ S.slice := by
      rw [hst]
      have hmem_rng : S.sliceMarking.map (u.symm (split5 (c p))) ∈ Set.range S.sliceMarking.map :=
        ⟨_, rfl⟩
      rw [S.sliceMarking_range] at hmem_rng
      exact hmem_rng.1
    rw [projSlice_eq_of_station S hp_ext hmem_slice, hst]
  have hcont_rhs : ContinuousAt (fun p => S.sliceMarking.map (u.symm (split5 (c p)))) p₀ := by
    have hc_cont : ContinuousAt c p₀ := c.continuousOn_toFun.continuousAt (c.open_source.mem_nhds hFx₀_src)
    have hcp₀ : c p₀ ∈ U₅ := hc_sub (c.map_source hFx₀_src)
    have hus_cont : ContinuousAt u.symm (split5 (c p₀)) :=
      u.continuousOn_invFun.continuousAt (u.open_target.mem_nhds hcp₀)
    exact (S.sliceMarking.embedded.isEmbedding.continuous.continuousAt.comp
      ((hus_cont.comp (split5.continuous.continuousAt (x := c p₀))).comp hc_cont))
  exact (hcont_rhs.congr hagree.symm).continuousWithinAt

/-- Compactness of a `U(1)²`-orbit `{S.axialFlow θ₁ θ₂ p | θ₁, θ₂ ∈ ℝ}`. -/
theorem isCompact_axialOrbit (S : SmoothVacuumBlackHoleExterior) (p : S.M) :
    IsCompact {q : S.M | ∃ θ₁ θ₂ : ℝ, S.axialFlow θ₁ θ₂ p = q} := by
  let f : ℝ × ℝ → S.M := fun θ => S.axialFlow θ.1 θ.2 p
  have hf_cont : Continuous f :=
    S.axial_smooth.continuous.comp (continuous_id.prodMk continuous_const)
  have himg : {q : S.M | ∃ θ₁ θ₂ : ℝ, S.axialFlow θ₁ θ₂ p = q} =
      f '' (Icc (0 : ℝ) (2 * Real.pi) ×ˢ Icc (0 : ℝ) (2 * Real.pi)) := by
    ext q; constructor
    · rintro ⟨θ₁, θ₂, rfl⟩
      have h2pi : 0 < 2 * Real.pi := by positivity
      let k₁ : ℤ := ⌊θ₁ / (2 * Real.pi)⌋
      let k₂ : ℤ := ⌊θ₂ / (2 * Real.pi)⌋
      let α₁ : ℝ := θ₁ - (k₁ : ℝ) * (2 * Real.pi)
      let α₂ : ℝ := θ₂ - (k₂ : ℝ) * (2 * Real.pi)
      have hα₁ : α₁ ∈ Icc 0 (2 * Real.pi) := by
        have h1 := Int.floor_le (θ₁ / (2 * Real.pi))
        have h2 := Int.lt_floor_add_one (θ₁ / (2 * Real.pi))
        rw [le_div_iff₀ h2pi] at h1; rw [div_lt_iff₀ h2pi] at h2
        exact ⟨by dsimp [α₁, k₁]; linarith, by dsimp [α₁, k₁]; linarith⟩
      have hα₂ : α₂ ∈ Icc 0 (2 * Real.pi) := by
        have h1 := Int.floor_le (θ₂ / (2 * Real.pi))
        have h2 := Int.lt_floor_add_one (θ₂ / (2 * Real.pi))
        rw [le_div_iff₀ h2pi] at h1; rw [div_lt_iff₀ h2pi] at h2
        exact ⟨by dsimp [α₂, k₂]; linarith, by dsimp [α₂, k₂]; linarith⟩
      have hper₁ : ∀ (n : ℤ) (a b : ℝ),
          S.axialFlow (a + (n : ℝ) * (2 * Real.pi)) b p = S.axialFlow a b p := by
        intro n a b
        induction n using Int.induction_on with
        | zero => simp
        | succ m ih =>
          push_cast at ih ⊢
          rw [show a + ((m : ℝ) + 1) * (2 * Real.pi) = (a + (m : ℝ) * (2 * Real.pi)) + 2 * Real.pi by ring,
            S.axial_period₁, ih]
        | pred m ih =>
          push_cast at ih ⊢
          have h := S.axial_period₁ (a + (-(m : ℝ) - 1) * (2 * Real.pi)) b p
          rw [show a + (-(m : ℝ) - 1) * (2 * Real.pi) + 2 * Real.pi =
            a + (-(m : ℝ)) * (2 * Real.pi) by ring] at h
          rw [← h]; simpa using ih
      have hper₂ : ∀ (n : ℤ) (a b : ℝ),
          S.axialFlow a (b + (n : ℝ) * (2 * Real.pi)) p = S.axialFlow a b p := by
        intro n a b
        induction n using Int.induction_on with
        | zero => simp
        | succ m ih =>
          push_cast at ih ⊢
          rw [show b + ((m : ℝ) + 1) * (2 * Real.pi) = (b + (m : ℝ) * (2 * Real.pi)) + 2 * Real.pi by ring,
            S.axial_period₂, ih]
        | pred m ih =>
          push_cast at ih ⊢
          have h := S.axial_period₂ a (b + (-(m : ℝ) - 1) * (2 * Real.pi)) p
          rw [show b + (-(m : ℝ) - 1) * (2 * Real.pi) + 2 * Real.pi =
            b + (-(m : ℝ)) * (2 * Real.pi) by ring] at h
          rw [← h]; simpa using ih
      refine ⟨(α₁, α₂), ⟨hα₁, hα₂⟩, ?_⟩
      dsimp only [f]
      have h1 : θ₁ = α₁ + (k₁ : ℝ) * (2 * Real.pi) := by dsimp [α₁]; ring
      have h2 : θ₂ = α₂ + (k₂ : ℝ) * (2 * Real.pi) := by dsimp [α₂]; ring
      rw [h1, h2, hper₁, hper₂]
    · rintro ⟨⟨θ₁, θ₂⟩, _, rfl⟩; exact ⟨θ₁, θ₂, rfl⟩
  rw [himg]
  exact (isCompact_Icc.prod isCompact_Icc).image hf_cont

/-- Tube-lemma `U(1)²`-invariant open shrinking: any open neighborhood `V` of a `U(1)²`-orbit
`O(p)` contains a `U(1)²`-invariant open neighborhood `W ⊆ V` of `O(p)`. -/
theorem exists_axialInvariant_open_nhd (S : SmoothVacuumBlackHoleExterior) (p : S.M)
    {V : Set S.M} (hV_open : IsOpen V)
    (hV_orb : ∀ θ₁ θ₂ : ℝ, S.axialFlow θ₁ θ₂ p ∈ V) :
    ∃ W : Set S.M, IsOpen W ∧ p ∈ W ∧ W ⊆ V ∧
      ∀ θ₁ θ₂ : ℝ, ∀ q ∈ W, S.axialFlow θ₁ θ₂ q ∈ W := by
  let K : Set (ℝ × ℝ) := Icc (0 : ℝ) (2 * Real.pi) ×ˢ Icc (0 : ℝ) (2 * Real.pi)
  have hK_comp : IsCompact K := isCompact_Icc.prod isCompact_Icc
  let Φ : (ℝ × ℝ) × S.M → S.M := fun u => S.axialFlow u.1.1 u.1.2 u.2
  have hpre_open : IsOpen (Φ ⁻¹' V) := hV_open.preimage S.axial_smooth.continuous
  have hKp : K ×ˢ ({p} : Set S.M) ⊆ Φ ⁻¹' V := by
    rintro ⟨⟨θ₁, θ₂⟩, q⟩ ⟨_, rfl⟩; exact hV_orb θ₁ θ₂
  obtain ⟨U₁, U, _, hU_open, hK_U₁, hp_U, hKU⟩ :=
    generalized_tube_lemma hK_comp isCompact_singleton hpre_open hKp
  let W' : Set S.M := ⋃ (θ₁ : ℝ) (θ₂ : ℝ), (S.axialFlow (-θ₁) (-θ₂)) ⁻¹' U
  have hW'_open : IsOpen W' :=
    isOpen_iUnion fun θ₁ => isOpen_iUnion fun θ₂ =>
      hU_open.preimage (show Continuous (S.axialFlow (-θ₁) (-θ₂)) from
        S.axial_smooth.continuous.comp ((continuous_const (y := (-θ₁, -θ₂))).prodMk continuous_id))
  have hp_W' : p ∈ W' := Set.mem_iUnion.mpr ⟨0, Set.mem_iUnion.mpr ⟨0, by simpa [S.axial_zero] using hp_U rfl⟩⟩
  have hW'_inv : ∀ θ₁ θ₂ : ℝ, ∀ q ∈ W', S.axialFlow θ₁ θ₂ q ∈ W' := by
    intro θ₁ θ₂ q hq
    obtain ⟨α₁, hq1⟩ := Set.mem_iUnion.mp hq
    obtain ⟨α₂, hq2⟩ := Set.mem_iUnion.mp hq1
    refine Set.mem_iUnion.mpr ⟨α₁ + θ₁, Set.mem_iUnion.mpr ⟨α₂ + θ₂, ?_⟩⟩
    change S.axialFlow (-(α₁ + θ₁)) (-(α₂ + θ₂)) (S.axialFlow θ₁ θ₂ q) ∈ U
    rw [← S.axial_add]
    have h1 : -(α₁ + θ₁) + θ₁ = -α₁ := by ring
    have h2 : -(α₂ + θ₂) + θ₂ = -α₂ := by ring
    rw [h1, h2]; exact hq2
  have hW'_sub : W' ⊆ V := by
    intro q hq
    obtain ⟨α₁, hq1⟩ := Set.mem_iUnion.mp hq
    obtain ⟨α₂, hq2⟩ := Set.mem_iUnion.mp hq1
    -- Express `q = S.axialFlow α₁ α₂ (S.axialFlow (-α₁) (-α₂) q)` and reduce `(α₁, α₂)` mod `2π` into `K`!
    set r := S.axialFlow (-α₁) (-α₂) q
    have hr_U : r ∈ U := hq2
    have hq_eq : q = S.axialFlow α₁ α₂ r := by
      simp only [r, ← S.axial_add, add_neg_cancel, S.axial_zero]
    have h2pi : 0 < 2 * Real.pi := by positivity
    let k₁ : ℤ := ⌊α₁ / (2 * Real.pi)⌋
    let k₂ : ℤ := ⌊α₂ / (2 * Real.pi)⌋
    let β₁ : ℝ := α₁ - (k₁ : ℝ) * (2 * Real.pi)
    let β₂ : ℝ := α₂ - (k₂ : ℝ) * (2 * Real.pi)
    have hβ_K : (β₁, β₂) ∈ K := by
      have h1a := Int.floor_le (α₁ / (2 * Real.pi)); have h1b := Int.lt_floor_add_one (α₁ / (2 * Real.pi))
      have h2a := Int.floor_le (α₂ / (2 * Real.pi)); have h2b := Int.lt_floor_add_one (α₂ / (2 * Real.pi))
      rw [le_div_iff₀ h2pi] at h1a h2a; rw [div_lt_iff₀ h2pi] at h1b h2b
      exact ⟨⟨by dsimp [β₁, k₁]; linarith, by dsimp [β₁, k₁]; linarith⟩,
             ⟨by dsimp [β₂, k₂]; linarith, by dsimp [β₂, k₂]; linarith⟩⟩
    have hper₁ : ∀ (n : ℤ) (a b : ℝ),
        S.axialFlow (a + (n : ℝ) * (2 * Real.pi)) b r = S.axialFlow a b r := by
      intro n a b
      induction n using Int.induction_on with
      | zero => simp
      | succ m ih =>
        push_cast at ih ⊢
        rw [show a + ((m : ℝ) + 1) * (2 * Real.pi) = (a + (m : ℝ) * (2 * Real.pi)) + 2 * Real.pi by ring,
          S.axial_period₁, ih]
      | pred m ih =>
        push_cast at ih ⊢
        have h := S.axial_period₁ (a + (-(m : ℝ) - 1) * (2 * Real.pi)) b r
        rw [show a + (-(m : ℝ) - 1) * (2 * Real.pi) + 2 * Real.pi = a + (-(m : ℝ)) * (2 * Real.pi) by ring] at h
        rw [← h]; simpa using ih
    have hper₂ : ∀ (n : ℤ) (a b : ℝ),
        S.axialFlow a (b + (n : ℝ) * (2 * Real.pi)) r = S.axialFlow a b r := by
      intro n a b
      induction n using Int.induction_on with
      | zero => simp
      | succ m ih =>
        push_cast at ih ⊢
        rw [show b + ((m : ℝ) + 1) * (2 * Real.pi) = (b + (m : ℝ) * (2 * Real.pi)) + 2 * Real.pi by ring,
          S.axial_period₂, ih]
      | pred m ih =>
        push_cast at ih ⊢
        have h := S.axial_period₂ a (b + (-(m : ℝ) - 1) * (2 * Real.pi)) r
        rw [show b + (-(m : ℝ) - 1) * (2 * Real.pi) + 2 * Real.pi = b + (-(m : ℝ)) * (2 * Real.pi) by ring] at h
        rw [← h]; simpa using ih
    rw [hq_eq, show α₁ = β₁ + (k₁ : ℝ) * (2 * Real.pi) by dsimp [β₁]; ring,
      show α₂ = β₂ + (k₂ : ℝ) * (2 * Real.pi) by dsimp [β₂]; ring, hper₁, hper₂]
    exact hKU (show ((β₁, β₂), r) ∈ U₁ ×ˢ U from ⟨hK_U₁ hβ_K, hr_U⟩)
  exact ⟨W', hW'_open, hp_W', hW'_sub, hW'_inv⟩

/-- Standard separation of disjoint compact sets in a Hausdorff space by disjoint open sets. -/
lemma isCompact_disjoint_open_nhds {X : Type*} [TopologicalSpace X] [T2Space X]
    {K₁ K₂ : Set X} (hK₁ : IsCompact K₁) (hK₂ : IsCompact K₂) (hdisj : Disjoint K₁ K₂) :
    ∃ U V : Set X, IsOpen U ∧ IsOpen V ∧ K₁ ⊆ U ∧ K₂ ⊆ V ∧ Disjoint U V := by
  have hpt : ∀ x ∈ K₁, ∃ U V : Set X, IsOpen U ∧ IsOpen V ∧ x ∈ U ∧ K₂ ⊆ V ∧ Disjoint U V := by
    intro x hx
    have hcov : ∀ y ∈ K₂, ∃ u v : Set X, IsOpen u ∧ IsOpen v ∧ x ∈ u ∧ y ∈ v ∧ Disjoint u v :=
      fun y hy => t2_separation (fun hxy => Set.disjoint_left.mp hdisj hx (hxy ▸ hy))
    choose u v hu hv hxu hyv huv using hcov
    let v' : K₂ → Set X := fun y => v y.1 y.2
    obtain ⟨t, ht⟩ := hK₂.elim_finite_subcover v' (fun y => hv y.1 y.2)
      (fun y hy => Set.mem_iUnion.mpr ⟨⟨y, hy⟩, hyv y hy⟩)
    refine ⟨⋂ y ∈ t, u y.1 y.2, ⋃ y ∈ t, v y.1 y.2,
      isOpen_biInter_finset fun y _ => hu y.1 y.2,
      isOpen_biUnion fun y _ => hv y.1 y.2,
      Set.mem_iInter₂.mpr fun y _ => hxu y.1 y.2,
      ht, ?_⟩
    rw [Set.disjoint_left]
    intro z hz1 hz2
    obtain ⟨y, hyt, hzy⟩ := Set.mem_iUnion₂.mp hz2
    exact Set.disjoint_left.mp (huv y.1 y.2) (Set.mem_iInter₂.mp hz1 y hyt) hzy
  choose U V hU hV hxU hK₂V hUV using hpt
  let U' : K₁ → Set X := fun x => U x.1 x.2
  obtain ⟨s, hs⟩ := hK₁.elim_finite_subcover U' (fun x => hU x.1 x.2)
    (fun x hx => Set.mem_iUnion.mpr ⟨⟨x, hx⟩, hxU x hx⟩)
  refine ⟨⋃ x ∈ s, U x.1 x.2, ⋂ x ∈ s, V x.1 x.2,
    isOpen_biUnion fun x _ => hU x.1 x.2,
    isOpen_biInter_finset fun x _ => hV x.1 x.2,
    hs,
    Set.subset_iInter₂ fun x _ => hK₂V x.1 x.2, ?_⟩
  rw [Set.disjoint_left]
  intro z hz1 hz2
  obtain ⟨x, hxs, hzx⟩ := Set.mem_iUnion₂.mp hz1
  exact Set.disjoint_left.mp (hUV x.1 x.2) hzx (Set.mem_iInter₂.mp hz2 x hxs)

/-- Disjoint open `ℝ × U(1)²`-invariant neighborhoods for any two exterior points in distinct
`ℝ × U(1)²`-orbits. -/
theorem exists_disjoint_invariant_nhds (S : SmoothVacuumBlackHoleExterior)
    {p₁ p₂ : S.M} (hp₁ : p₁ ∈ S.exterior) (hp₂ : p₂ ∈ S.exterior)
    (hneq : ¬ ∃ s θ₁ θ₂ : ℝ, S.stationFlow s (S.axialFlow θ₁ θ₂ p₁) = p₂) :
    ∃ U₁ U₂ : Set S.M, IsOpen U₁ ∧ IsOpen U₂ ∧ p₁ ∈ U₁ ∧ p₂ ∈ U₂ ∧
      U₁ ⊆ S.exterior ∧ U₂ ⊆ S.exterior ∧ Disjoint U₁ U₂ ∧
      (∀ s θ₁ θ₂ : ℝ, ∀ q ∈ U₁, S.stationFlow s (S.axialFlow θ₁ θ₂ q) ∈ U₁) ∧
      (∀ s θ₁ θ₂ : ℝ, ∀ q ∈ U₂, S.stationFlow s (S.axialFlow θ₁ θ₂ q) ∈ U₂) := by
  set s₁ := projSlice S p₁
  set s₂ := projSlice S p₂
  let O₁ : Set S.M := {q | ∃ θ₁ θ₂ : ℝ, S.axialFlow θ₁ θ₂ s₁ = q}
  let O₂ : Set S.M := {q | ∃ θ₁ θ₂ : ℝ, S.axialFlow θ₁ θ₂ s₂ = q}
  have hO_disj : Disjoint O₁ O₂ := by
    rw [Set.disjoint_left]
    rintro q ⟨α₁, α₂, rfl⟩ ⟨β₁, β₂, hEq⟩
    apply hneq
    set t₁ := (S.slice_meets_orbits p₁ hp₁).exists.choose
    set t₂ := (S.slice_meets_orbits p₂ hp₂).exists.choose
    have hs₁_eq : s₁ = S.stationFlow t₁ p₁ := by
      dsimp only [s₁]; unfold projSlice; rw [dite_eq_left_of_eq_true (eq_true hp₁)]
    have hs₂_eq : s₂ = S.stationFlow t₂ p₂ := by
      dsimp only [s₂]; unfold projSlice; rw [dite_eq_left_of_eq_true (eq_true hp₂)]
    refine ⟨t₁ - t₂, α₁ - β₁, α₂ - β₂, ?_⟩
    have h1 : S.axialFlow α₁ α₂ (S.stationFlow t₁ p₁) = S.axialFlow β₁ β₂ (S.stationFlow t₂ p₂) := by
      rw [← hs₁_eq, ← hs₂_eq]; exact hEq.symm
    have h2 := congrArg (fun r => S.stationFlow (-t₂) (S.axialFlow (-β₁) (-β₂) r)) h1
    simp only [← S.axial_add, neg_add_cancel, S.axial_zero, ← S.station_add, S.flow_comm,
      neg_add_cancel, S.station_zero] at h2
    have h3 : -t₂ + t₁ = t₁ - t₂ := by ring
    have h4 : -β₁ + α₁ = α₁ - β₁ := by ring
    have h5 : -β₂ + α₂ = α₂ - β₂ := by ring
    rw [h3, h4, h5, ← S.flow_comm] at h2
    exact h2
  obtain ⟨V₁, V₂, hV₁_open, hV₂_open, hO₁_sub, hO₂_sub, hV_disj⟩ :=
    isCompact_disjoint_open_nhds (isCompact_axialOrbit S s₁) (isCompact_axialOrbit S s₂) hO_disj
  obtain ⟨W₁, hW₁_open, hs₁_W₁, hW₁_sub, hW₁_inv⟩ :=
    exists_axialInvariant_open_nhd S s₁ hV₁_open (fun θ₁ θ₂ => hO₁_sub ⟨θ₁, θ₂, rfl⟩)
  obtain ⟨W₂, hW₂_open, hs₂_W₂, hW₂_sub, hW₂_inv⟩ :=
    exists_axialInvariant_open_nhd S s₂ hV₂_open (fun θ₁ θ₂ => hO₂_sub ⟨θ₁, θ₂, rfl⟩)
  let U₁ : Set S.M := S.exterior ∩ projSlice S ⁻¹' W₁
  let U₂ : Set S.M := S.exterior ∩ projSlice S ⁻¹' W₂
  refine ⟨U₁, U₂,
    (projSlice_continuousOn S).isOpen_inter_preimage (isOpen_exterior S) hW₁_open,
    (projSlice_continuousOn S).isOpen_inter_preimage (isOpen_exterior S) hW₂_open,
    ⟨hp₁, hs₁_W₁⟩, ⟨hp₂, hs₂_W₂⟩, inter_subset_left, inter_subset_left, ?_, ?_, ?_⟩
  · rw [Set.disjoint_left]
    intro q hq1 hq2
    exact Set.disjoint_left.mp hV_disj (hW₁_sub hq1.2) (hW₂_sub hq2.2)
  · intro s θ₁ θ₂ q hq
    refine ⟨stationFlow_mem_exterior S s (axialFlow_mem_exterior S θ₁ θ₂ hq.1), ?_⟩
    show projSlice S (S.stationFlow s (S.axialFlow θ₁ θ₂ q)) ∈ W₁
    rw [projSlice_station S s (axialFlow_mem_exterior S θ₁ θ₂ hq.1), projSlice_axial S θ₁ θ₂ hq.1]
    exact hW₁_inv θ₁ θ₂ _ hq.2
  · intro s θ₁ θ₂ q hq
    refine ⟨stationFlow_mem_exterior S s (axialFlow_mem_exterior S θ₁ θ₂ hq.1), ?_⟩
    show projSlice S (S.stationFlow s (S.axialFlow θ₁ θ₂ q)) ∈ W₂
    rw [projSlice_station S s (axialFlow_mem_exterior S θ₁ θ₂ hq.1), projSlice_axial S θ₁ θ₂ hq.1]
    exact hW₂_inv θ₁ θ₂ _ hq.2

/-- Disjoint open neighborhoods separating an exterior point `p ∈ S.exterior` (by a
`ℝ × U(1)²`-invariant open set `U_p ⊆ S.exterior`) from a horizon point `S.horizonEmb q`
(by an open set `V_H ⊆ S.M` whose intersection with `S.slice` is disjoint from `U_p`). -/
theorem exists_disjoint_invariant_nhds_horizon (S : SmoothVacuumBlackHoleExterior)
    {p : S.M} (hp : p ∈ S.exterior) (q : S.H) :
    ∃ U_p V_H : Set S.M, IsOpen U_p ∧ IsOpen V_H ∧ p ∈ U_p ∧ S.horizonEmb q ∈ V_H ∧
      U_p ⊆ S.exterior ∧ Disjoint U_p (S.slice ∩ V_H) ∧
      (∀ s θ₁ θ₂ : ℝ, ∀ r ∈ U_p, S.stationFlow s (S.axialFlow θ₁ θ₂ r) ∈ U_p) := by
  set s_p := projSlice S p
  let O_p : Set S.M := {r | ∃ θ₁ θ₂ : ℝ, S.axialFlow θ₁ θ₂ s_p = r}
  have hnot_mem : S.horizonEmb q ∉ O_p := by
    rintro ⟨θ₁, θ₂, hEq⟩
    have hmem_ext : S.horizonEmb q ∈ S.exterior := by
      rw [← hEq]; exact axialFlow_mem_exterior S θ₁ θ₂ (projSlice_mem_slice S hp).2
    have hfront : S.horizonEmb q ∈ frontier S.exterior := by
      have h1 : S.horizonEmb q ∈ Set.range S.horizonEmb := ⟨q, rfl⟩
      rw [S.horizonEmb_range] at h1; exact h1.2
    exact hfront.2 (by rwa [(isOpen_exterior S).interior_eq])
  have hdisj : Disjoint O_p {S.horizonEmb q} := Set.disjoint_singleton_right.mpr hnot_mem
  obtain ⟨V₁, V_H, hV₁_open, hVH_open, hO_sub, hq_sub, hV_disj⟩ :=
    isCompact_disjoint_open_nhds (isCompact_axialOrbit S s_p) isCompact_singleton hdisj
  obtain ⟨W₁, hW₁_open, hs_W₁, hW₁_sub, hW₁_inv⟩ :=
    exists_axialInvariant_open_nhd S s_p hV₁_open (fun θ₁ θ₂ => hO_sub ⟨θ₁, θ₂, rfl⟩)
  let U_p : Set S.M := S.exterior ∩ projSlice S ⁻¹' W₁
  refine ⟨U_p, V_H,
    (projSlice_continuousOn S).isOpen_inter_preimage (isOpen_exterior S) hW₁_open,
    hVH_open, ⟨hp, hs_W₁⟩, hq_sub rfl, inter_subset_left, ?_, ?_⟩
  · rw [Set.disjoint_left]
    intro r hrU ⟨hr_sl, hr_VH⟩
    have hr_proj : projSlice S r = r := projSlice_of_mem_slice S hr_sl hrU.1
    have hr_V1 : r ∈ V₁ := hW₁_sub (hr_proj ▸ hrU.2)
    exact Set.disjoint_left.mp hV_disj hr_V1 hr_VH
  · intro s θ₁ θ₂ r hr
    refine ⟨stationFlow_mem_exterior S s (axialFlow_mem_exterior S θ₁ θ₂ hr.1), ?_⟩
    show projSlice S (S.stationFlow s (S.axialFlow θ₁ θ₂ r)) ∈ W₁
    rw [projSlice_station S s (axialFlow_mem_exterior S θ₁ θ₂ hr.1), projSlice_axial S θ₁ θ₂ hr.1]
    exact hW₁_inv θ₁ θ₂ _ hr.2

end

end TruthMines.Results.VacuumBlackLensNonexistence.Reduction.GlobalWeylMap