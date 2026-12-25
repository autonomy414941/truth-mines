module

public import TruthMines.Core.Geometry.Lorentzian.MGHD.BoundaryExtension
public import TruthMines.Core.Geometry.Lorentzian.MGHD.HyperboloidCorollaries
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ContDiff.Bounds

/-!
# Harmonic-chart transition, pullback of quasilinear wave systems, and local inversion

Helper lemmas for the Hausdorffness proof of the glued maximal globally hyperbolic
development (`GluedHausdorff.lean`):
1. `contDiffOn_fderiv_inverse_of_close` (using Mathlib's `Matrix.toEuclideanCLM`).
2. `dist_bounds_of_fderiv_close` and `ball_subset_image_of_fderiv_close` (quantitative
   inverse function theorem via Banach's contraction theorem).
3. `linear_wave_zero_both_sides`: two-sided uniqueness for homogeneous linear wave
   equations with lower-order drift from vanishing Cauchy data on a constant-time disk.
4. `chart_is_harmonic_iff_wave`: exact equivalence between harmonicity of a chart
   and the scalar wave equation for its coordinate functions.
5. `diffeo_pullback_wave`: exact pullback of a `HarmonicVacuumWaveSystem` along any
   smooth diffeomorphism `u : Vec4 → Vec4`, preserving `A_new(y, pack (g̃(u y))) = (g(y))⁻¹`.
-/

@[expose] public section
set_option autoImplicit false

open Set Filter Matrix
open scoped Matrix Matrix.Norms.Operator ContDiff Manifold Topology

namespace TruthMines.Core.Geometry.Lorentzian.MGHD

open TruthMines.Core.Analysis.HyperbolicPDE.Quasilinear (chartJet chartJet_comm)
open TruthMines.Core.Analysis.HyperbolicPDE.Quasilinear.WaveEvolution (splitChart split_time split_space)

noncomputable section

universe uM

private lemma toEuclideanCLM_symm_entry (L : Vec4 →L[ℝ] Vec4) (i j : Fin 4) :
    (Matrix.toEuclideanCLM (n := Fin 4) (𝕜 := ℝ)).symm L i j = (L (EuclideanSpace.single j 1)) i := by
  have h := congrArg (fun T : Vec4 →L[ℝ] Vec4 => (T (EuclideanSpace.single j 1)) i)
    ((Matrix.toEuclideanCLM (n := Fin 4) (𝕜 := ℝ)).apply_symm_apply L)
  change (((Matrix.toEuclideanCLM (n := Fin 4) (𝕜 := ℝ)).symm L) *ᵥ
    (EuclideanSpace.single j (1 : ℝ)).ofLp) i = _ at h
  simpa [Matrix.mulVec, dotProduct, EuclideanSpace.single, Pi.single_apply] using h

/-- Smoothness of matrix inversion at any nonsingular `4 × 4` matrix. -/
theorem contDiffAt_matrix_inv {M : Matrix (Fin 4) (Fin 4) ℝ} (hdet : M.det ≠ 0) :
    ContDiffAt ℝ ∞ (fun A : Matrix (Fin 4) (Fin 4) ℝ => A⁻¹) M := by
  have un := M.isUnit_iff_isUnit_det.2 (isUnit_iff_ne_zero.2 hdet)
  have cinv : ContDiffAt ℝ ∞ Ring.inverse M := by
    simpa only [un.unit_spec] using (contDiffAt_ringInverse (n := ∞) ℝ un.unit)
  simpa only [Matrix.nonsing_inv_eq_ringInverse] using cinv

/-- Smoothness of `x ↦ (fderiv ℝ u x).inverse` wherever `fderiv ℝ u x` is close to `id`. -/
theorem contDiffOn_fderiv_inverse_of_close {U : Set Vec4} (oU : IsOpen U) {u : Vec4 → Vec4}
    (hu : ContDiffOn ℝ ∞ u U)
    (hclose : ∀ y ∈ U, ‖fderiv ℝ u y - ContinuousLinearMap.id ℝ Vec4‖ ≤ 1 / 4) :
    (∀ y ∈ U, ((Matrix.toEuclideanCLM (n := Fin 4) (𝕜 := ℝ)).symm (fderiv ℝ u y)).det ≠ 0) ∧
    (∀ y ∈ U, ∀ v : Vec4, fderiv ℝ u y ((fderiv ℝ u y).inverse v) = v ∧
      (fderiv ℝ u y).inverse (fderiv ℝ u y v) = v) ∧
    ContDiffOn ℝ ∞ (fun y => (fderiv ℝ u y).inverse) U := by
  have hunit (y : Vec4) (hy : y ∈ U) : IsUnit (fderiv ℝ u y) := by
    let D := ContinuousLinearMap.id ℝ Vec4 - fderiv ℝ u y
    have hD : ‖D‖ < 1 := by
      calc ‖D‖ = ‖fderiv ℝ u y - ContinuousLinearMap.id ℝ Vec4‖ := norm_sub_rev _ _
        _ ≤ 1 / 4 := hclose y hy
        _ < 1 := by norm_num
    have hu_eq : fderiv ℝ u y = 1 - D := by ext v; simp [D]
    rw [hu_eq]
    exact isUnit_one_sub_of_norm_lt_one hD
  let eMat := Matrix.toEuclideanCLM (n := Fin 4) (𝕜 := ℝ)
  have hmat_det (y : Vec4) (hy : y ∈ U) : (eMat.symm (fderiv ℝ u y)).det ≠ 0 := by
    obtain ⟨e, he⟩ := hunit y hy
    have hmul : eMat.symm (fderiv ℝ u y) * eMat.symm e.inv = 1 := by
      rw [← map_mul, ← he, e.val_inv, map_one]
    intro h0
    have := congrArg Matrix.det hmul
    rw [Matrix.det_mul, h0, zero_mul, Matrix.det_one] at this
    exact zero_ne_one this
  have hinv_eq (y : Vec4) (hy : y ∈ U) :
      (fderiv ℝ u y).inverse = eMat (eMat.symm (fderiv ℝ u y))⁻¹ := by
    obtain ⟨e, he⟩ := hunit y hy
    let heCL : Vec4 ≃L[ℝ] Vec4 := ContinuousLinearEquiv.equivOfInverse e.val e.inv
      (fun v => by change (e.inv * e.val) v = v; rw [e.inv_val]; rfl)
      (fun v => by change (e.val * e.inv) v = v; rw [e.val_inv]; rfl)
    have hfe : fderiv ℝ u y = heCL.toContinuousLinearMap := he.symm
    have hinv_mat : (eMat.symm heCL.toContinuousLinearMap)⁻¹ = eMat.symm heCL.symm.toContinuousLinearMap := by
      refine Matrix.inv_eq_right_inv ?_
      rw [← map_mul]
      have h1 : heCL.toContinuousLinearMap * heCL.symm.toContinuousLinearMap = 1 := by
        ext v; exact congrFun (congrArg WithLp.ofLp (heCL.apply_symm_apply v)) _
      rw [h1, map_one]
    rw [hfe, ContinuousLinearMap.inverse_equiv heCL, hinv_mat, eMat.apply_symm_apply]
  have hlr (y : Vec4) (hy : y ∈ U) (v : Vec4) :
      fderiv ℝ u y ((fderiv ℝ u y).inverse v) = v ∧
      (fderiv ℝ u y).inverse (fderiv ℝ u y v) = v := by
    obtain ⟨e, he⟩ := hunit y hy
    let heCL : Vec4 ≃L[ℝ] Vec4 := ContinuousLinearEquiv.equivOfInverse e.val e.inv
      (fun w => by change (e.inv * e.val) w = w; rw [e.inv_val]; rfl)
      (fun w => by change (e.val * e.inv) w = w; rw [e.val_inv]; rfl)
    have hfe : fderiv ℝ u y = heCL.toContinuousLinearMap := he.symm
    rw [hfe, ContinuousLinearMap.inverse_equiv heCL]
    exact ⟨heCL.apply_symm_apply v, heCL.symm_apply_apply v⟩
  refine ⟨hmat_det, hlr, fun y hy => ?_⟩
  have hfd_sm : ContDiffAt ℝ ∞ (fun z => fderiv ℝ u z) y :=
    (hu.contDiffAt (oU.mem_nhds hy)).fderiv_right (by simp)
  have hmat_sm : ContDiffAt ℝ ∞ (fun z => eMat.symm (fderiv ℝ u z)) y :=
    eMat.symm.toAlgEquiv.toLinearEquiv.toLinearMap.toContinuousLinearMap.contDiff.contDiffAt.comp y hfd_sm
  have hinv_mat_sm : ContDiffAt ℝ ∞ (fun z => (eMat.symm (fderiv ℝ u z))⁻¹) y :=
    (contDiffAt_matrix_inv (hmat_det y hy)).comp y hmat_sm
  have hev : (fun z => (fderiv ℝ u z).inverse) =ᶠ[𝓝 y]
      fun z => eMat (eMat.symm (fderiv ℝ u z))⁻¹ :=
    Filter.mem_of_superset (oU.mem_nhds hy) hinv_eq
  exact ((eMat.toAlgEquiv.toLinearEquiv.toLinearMap.toContinuousLinearMap.contDiff.contDiffAt.comp y hinv_mat_sm).congr_of_eventuallyEq hev).contDiffWithinAt

/-- Quantitative expansion and Lipschitz bounds from `‖fderiv ℝ u - id‖ ≤ η` on a convex set. -/
theorem dist_bounds_of_fderiv_close {C : Set Vec4} (hC : Convex ℝ C)
    {u : Vec4 → Vec4} {η : ℝ} (_hη : 0 ≤ η)
    (hdiff : ∀ y ∈ C, DifferentiableAt ℝ u y)
    (hclose : ∀ y ∈ C, ‖fderiv ℝ u y - ContinuousLinearMap.id ℝ Vec4‖ ≤ η) :
    (∀ x ∈ C, ∀ y ∈ C, ‖(u x - u y) - (x - y)‖ ≤ η * ‖x - y‖) ∧
    (∀ x ∈ C, ∀ y ∈ C, (1 - η) * ‖x - y‖ ≤ ‖u x - u y‖) ∧
    (∀ x ∈ C, ∀ y ∈ C, ‖u x - u y‖ ≤ (1 + η) * ‖x - y‖) := by
  let g (z : Vec4) : Vec4 := u z - z
  have hg_bound : ∀ x ∈ C, ∀ y ∈ C, ‖g x - g y‖ ≤ η * ‖x - y‖ := fun x hx y hy => by
    refine Convex.norm_image_sub_le_of_norm_fderiv_le (fun z hz =>
      (hdiff z hz).sub differentiableAt_id) (fun z hz => ?_) hC hy hx
    have hfd : fderiv ℝ g z = fderiv ℝ u z - ContinuousLinearMap.id ℝ Vec4 :=
      ((hdiff z hz).hasFDerivAt.sub (hasFDerivAt_id z)).fderiv
    rw [hfd]; exact hclose z hz
  refine ⟨fun x hx y hy => by simpa [g, sub_sub_sub_comm] using hg_bound x hx y hy,
    fun x hx y hy => ?_, fun x hx y hy => ?_⟩
  · have h := hg_bound x hx y hy
    have htri : ‖x - y‖ ≤ ‖u x - u y‖ + ‖g x - g y‖ := by
      have : x - y = (u x - u y) - (g x - g y) := by simp [g]; abel
      rw [this]; exact norm_sub_le _ _
    linarith
  · have h := hg_bound x hx y hy
    have htri : ‖u x - u y‖ ≤ ‖x - y‖ + ‖g x - g y‖ := by
      have : u x - u y = (x - y) + (g x - g y) := by simp [g]; abel
      rw [this]; exact norm_add_le _ _
    linarith

/-- Quantitative inverse-function lemma via Banach's contraction theorem on a closed ball. -/
theorem ball_subset_image_of_fderiv_close {p : Vec4} {r : ℝ} (hr : 0 < r)
    {u : Vec4 → Vec4}
    (hdiff : ∀ y ∈ Metric.closedBall p r, DifferentiableAt ℝ u y)
    (hclose : ∀ y ∈ Metric.closedBall p r, ‖fderiv ℝ u y - ContinuousLinearMap.id ℝ Vec4‖ ≤ 1 / 4) :
    Metric.ball (u p) (r / 2) ⊆ u '' Metric.ball p r := by
  have hlip := (dist_bounds_of_fderiv_close (convex_closedBall p r) (by norm_num) hdiff hclose).1
  intro z hz
  let s : Set Vec4 := Metric.closedBall p (3 * r / 4)
  have hs_sub : s ⊆ Metric.closedBall p r := Metric.closedBall_subset_closedBall (by linarith)
  let T (x : Vec4) : Vec4 := x + (z - u x)
  have hT_dist (x y : Vec4) (hx : x ∈ s) (hy : y ∈ s) : dist (T x) (T y) ≤ (1 / 4 : ℝ) * dist x y := by
    rw [dist_eq_norm, dist_eq_norm]
    have heq : T x - T y = -((u x - u y) - (x - y)) := by simp [T]; abel
    rw [heq, norm_neg]
    exact hlip x (hs_sub hx) y (hs_sub hy)
  have hmaps : MapsTo T s s := fun x hx => by
    rw [Metric.mem_closedBall] at hx ⊢
    calc dist (T x) p ≤ dist (T x) (T p) + dist (T p) p := dist_triangle _ _ _
      _ ≤ (1 / 4) * dist x p + dist z (u p) := by
          refine add_le_add (hT_dist x p hx (Metric.mem_closedBall_self (by linarith))) ?_
          simp [T, dist_eq_norm]
      _ ≤ (1 / 4) * (3 * r / 4) + r / 2 := by
          have hz' : dist z (u p) < r / 2 := by simpa [Metric.mem_ball] using hz
          linarith
      _ ≤ 3 * r / 4 := by linarith
  have hcontr : ContractingWith (⟨1 / 4, by norm_num⟩ : NNReal) (hmaps.restrict T s s) := by
    refine ⟨show (1 / 4 : ℝ) < 1 by norm_num, LipschitzWith.of_dist_le_mul fun x y => ?_⟩
    exact hT_dist x.1 y.1 x.2 y.2
  obtain ⟨y, hy, hfix, _, _⟩ := ContractingWith.exists_fixedPoint'
    Metric.isClosed_closedBall.isComplete hmaps hcontr
    (Metric.mem_closedBall_self (by linarith)) (edist_ne_top _ _)
  have huy : u y = z := by
    have : y + (z - u y) = y := hfix
    have : z - u y = 0 := by simpa using congrArg (fun w => w - y) this
    exact (sub_eq_zero.1 this).symm
  refine ⟨y, ?_, huy⟩
  rw [Metric.mem_ball]
  have hy' : dist y p ≤ 3 * r / 4 := by simpa [s, Metric.mem_closedBall] using hy
  linarith

/-- Spatial coercivity and cone spacelikeness from `|A y a b - minkowskiMat a b| ≤ 1/64`. -/
private lemma cone_grad_spacelike_of_close {M : Matrix (Fin 4) (Fin 4) ℝ}
    (hclose : ∀ a b : Fin 4, |M a b - minkowskiMat a b| ≤ 1 / 64)
    {x : Vec3} {s : ℝ} (hs : 0 < s) (hφ0 : (∑ i : Fin 3, (x i) ^ 2) - s ^ 2 = 0) :
    let dφ : Fin 4 → ℝ := fun a => Fin.cases (4 * s) (fun i => 2 * x i) a
    Matrix.toBilin' M dφ dφ < 0 := by
  intro dφ
  have hx_sq : ∑ i : Fin 3, (x i) ^ 2 = s ^ 2 := sub_eq_zero.1 hφ0
  have hmink : Matrix.toBilin' minkowskiMat dφ dφ = -12 * s ^ 2 := by
    have hx' : x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 = s ^ 2 := by
      have := hx_sq; rw [Fin.sum_univ_three] at this; exact this
    have h0 : dφ 0 = 4 * s := rfl
    have h1 : dφ 1 = 2 * x 0 := rfl
    have h2 : dφ 2 = 2 * x 1 := rfl
    have h3 : dφ 3 = 2 * x 2 := rfl
    have hme (i j : Fin 4) : minkowskiMat i j = if i = j then (if i = 0 then (-1 : ℝ) else 1) else 0 := by
      fin_cases i <;> fin_cases j <;> norm_num [minkowskiMat, Matrix.diagonal] <;> rfl
    simp only [Matrix.toBilin'_apply, Fin.sum_univ_four, hme, h0, h1, h2, h3]
    simp only [Fin.isValue, ite_true, ite_false, Fin.reduceEq]
    nlinarith [hx']
  have hl1 : ∑ a : Fin 4, |dφ a| ≤ 8 * s := by
    rw [Fin.sum_univ_four]
    have hcs : (|x 0| + |x 1| + |x 2|) ^ 2 ≤ 3 * (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) := by
      nlinarith [sq_nonneg (|x 0| - |x 1|), sq_nonneg (|x 1| - |x 2|), sq_nonneg (|x 2| - |x 0|),
        sq_abs (x 0), sq_abs (x 1), sq_abs (x 2)]
    have hx' : x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 = s ^ 2 := by
      have := hx_sq; rw [Fin.sum_univ_three] at this; exact this
    have hs1 : |x 0| + |x 1| + |x 2| ≤ 2 * s := by
      nlinarith [abs_nonneg (x 0), abs_nonneg (x 1), abs_nonneg (x 2)]
    have h0 : dφ 0 = 4 * s := rfl
    have h1 : dφ 1 = 2 * x 0 := rfl
    have h2 : dφ 2 = 2 * x 1 := rfl
    have h3 : dφ 3 = 2 * x 2 := rfl
    rw [h0, h1, h2, h3, abs_of_pos (by linarith : 0 < 4 * s), abs_mul, abs_mul, abs_mul,
      abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith
  have herr : |Matrix.toBilin' M dφ dφ - Matrix.toBilin' minkowskiMat dφ dφ| ≤ (1 / 64 : ℝ) * (∑ a : Fin 4, |dφ a|) ^ 2 := by
    have heq : Matrix.toBilin' M dφ dφ - Matrix.toBilin' minkowskiMat dφ dφ =
        ∑ a : Fin 4, ∑ b : Fin 4, (M a b - minkowskiMat a b) * dφ a * dφ b := by
      simp only [Matrix.toBilin'_apply, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
    rw [heq]
    calc |∑ a : Fin 4, ∑ b : Fin 4, (M a b - minkowskiMat a b) * dφ a * dφ b|
        ≤ ∑ a : Fin 4, ∑ b : Fin 4, |(M a b - minkowskiMat a b) * dφ a * dφ b| :=
          (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun _ _ => Finset.abs_sum_le_sum_abs _ _)
      _ ≤ ∑ a : Fin 4, ∑ b : Fin 4, (1 / 64 : ℝ) * |dφ a| * |dφ b| :=
          Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => by
            rw [abs_mul, abs_mul]
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (hclose a b) (abs_nonneg _)) (abs_nonneg _)
      _ = (1 / 64 : ℝ) * (∑ a : Fin 4, |dφ a|) ^ 2 := by
          rw [pow_two, Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.mul_sum, Finset.mul_sum]
          exact Finset.sum_congr rfl fun b _ => by ring
  have hbound : Matrix.toBilin' M dφ dφ - Matrix.toBilin' minkowskiMat dφ dφ ≤ s ^ 2 := by
    have h1 := (abs_le.1 herr).2
    have h2 : (∑ a : Fin 4, |dφ a|) ^ 2 ≤ (8 * s) ^ 2 :=
      pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => abs_nonneg _) hl1 2
    nlinarith
  nlinarith [sq_pos_of_pos hs]

/-- Forward one-sided uniqueness for a linear homogeneous wave equation with drift
when `|A y a b - minkowskiMat a b| ≤ 1/64`. -/
private theorem linear_wave_zero_forward_of_close
    {U : Set Vec4} (oU : IsOpen U)
    {t₀ δ r₁ R : ℝ} (hδ : 0 < δ) (hδr : 2 * δ < r₁) (hrR : r₁ < R)
    {A : Vec4 → Matrix (Fin 4) (Fin 4) ℝ}
    {B : Vec4 → Fin 4 → ℝ}
    {v : Vec4 → ℝ}
    (hbig : ∀ t ∈ Icc t₀ (t₀ + δ), ∀ x : Vec3, (∀ j : Fin 3, x j ∈ Icc (-R) R) → splitChart.symm (t, x) ∈ U)
    (hA_sm : ∀ a b, ContDiffOn ℝ 1 (fun y => A y a b) U)
    (hA_sym : ∀ y ∈ U, (A y).IsSymm)
    (hA_close : ∀ y ∈ U, ∀ a b : Fin 4, |A y a b - minkowskiMat a b| ≤ 1 / 64)
    (hB_cont : ∀ a, ContinuousOn (fun y => B y a) U)
    (hv_sm : ContDiffOn ℝ 2 v U)
    (hwave : ∀ y ∈ U, ∑ a : Fin 4, ∑ b : Fin 4, A y a b * chartJet ((fun _pd_y => chartJet v _pd_y b)) y a =
      ∑ a : Fin 4, B y a * chartJet v y a)
    (hinit : ∀ x : Vec3, (∑ i : Fin 3, (x i) ^ 2) ≤ r₁ ^ 2 →
      v (splitChart.symm (t₀, x)) = 0 ∧ chartJet v (splitChart.symm (t₀, x)) 0 = 0) :
    ∀ t ∈ Icc t₀ (t₀ + δ), ∀ x : Vec3, (∑ i : Fin 3, (x i) ^ 2) < (r₁ - 2 * (t - t₀)) ^ 2 →
      v (splitChart.symm (t, x)) = 0 := by
  have hR : 0 < R := by linarith
  let φ : Vec4 → ℝ := fun y => (∑ i : Fin 3, (y i.succ) ^ 2) - (r₁ - 2 * (y 0 - t₀)) ^ 2
  have hφ_sm : ContDiffOn ℝ 1 φ U :=
    ((ContDiff.sum fun i _ => ((EuclideanSpace.proj i.succ : Vec4 →L[ℝ] ℝ).contDiff).pow 2).sub
      ((contDiff_const.sub (contDiff_const.mul ((EuclideanSpace.proj (0 : Fin 4) : Vec4 →L[ℝ] ℝ).contDiff.sub contDiff_const))).pow 2)).contDiffOn
  have hφ_fd (y : Vec4) : HasFDerivAt φ
      ((∑ i : Fin 3, (2 * y i.succ) • (EuclideanSpace.proj i.succ : Vec4 →L[ℝ] ℝ)) +
        (4 * (r₁ - 2 * (y 0 - t₀))) • (EuclideanSpace.proj (0 : Fin 4) : Vec4 →L[ℝ] ℝ)) y := by
    have hs : HasFDerivAt (fun z : Vec4 => ∑ i : Fin 3, (z i.succ) ^ 2)
        (∑ i : Fin 3, (2 * y i.succ) • (EuclideanSpace.proj i.succ : Vec4 →L[ℝ] ℝ)) y := by
      simpa using HasFDerivAt.fun_sum fun (i : Fin 3) _ =>
        ((EuclideanSpace.proj i.succ : Vec4 →L[ℝ] ℝ).hasFDerivAt (x := y)).pow 2
    have hlin : HasFDerivAt (fun z : Vec4 => r₁ - 2 * (z 0 - t₀))
        ((-2 : ℝ) • (EuclideanSpace.proj (0 : Fin 4) : Vec4 →L[ℝ] ℝ)) y := by
      have h0 : HasFDerivAt (fun z : Vec4 => 2 * (z 0 - t₀))
          ((2 : ℝ) • (EuclideanSpace.proj (0 : Fin 4) : Vec4 →L[ℝ] ℝ)) y :=
        ((EuclideanSpace.proj (0 : Fin 4) : Vec4 →L[ℝ] ℝ).hasFDerivAt (x := y).sub_const t₀).const_mul 2
      simpa only [neg_smul] using h0.const_sub r₁
    have hsq := hlin.pow 2
    convert hs.sub hsq using 1
    ext v; simp [pow_one]; ring
  have hpd_φ (y : Vec4) (a : Fin 4) :
      chartJet φ y a = Fin.cases (4 * (r₁ - 2 * (y 0 - t₀))) (fun i => 2 * y i.succ) a := by
    change fderiv ℝ φ y (EuclideanSpace.single a 1) = _
    rw [(hφ_fd y).fderiv]
    cases a using Fin.cases with
    | zero => simp [EuclideanSpace.single, Fin.succ_ne_zero]
    | succ j =>
      simp only [_root_.add_apply, _root_.sum_apply, _root_.smul_apply, smul_eq_mul, Fin.cases_succ]
      have h0 : (EuclideanSpace.proj (0 : Fin 4) : Vec4 →L[ℝ] ℝ) (EuclideanSpace.single j.succ (1 : ℝ)) = 0 := by
        simp [EuclideanSpace.single, (Fin.succ_ne_zero j).symm]
      rw [h0, mul_zero, add_zero, Finset.sum_eq_single j]
      · simp [EuclideanSpace.single]
      · intro i _ hij; simp [EuclideanSpace.single, hij]
      · intro h; exact absurd (Finset.mem_univ j) h
  have hA_time (y : Vec4) (hy : y ∈ U) : A y 0 0 < 0 := by
    have h := (abs_le.1 (hA_close y hy 0 0)).2; simp [minkowskiMat] at h; linarith
  have hA_space (y : Vec4) (hy : y ∈ U) (u : Fin 3 → ℝ) (hu : u ≠ 0) :
      0 < ∑ i : Fin 3, ∑ j : Fin 3, A y i.succ j.succ * u i * u j := by
    have hsum : |∑ i : Fin 3, ∑ j : Fin 3, (A y i.succ j.succ - minkowskiMat i.succ j.succ) * u i * u j| ≤
        (1 / 64 : ℝ) * (∑ i : Fin 3, |u i|) ^ 2 := by
      calc _ ≤ ∑ i : Fin 3, ∑ j : Fin 3, (1 / 64 : ℝ) * |u i| * |u j| :=
            ((Finset.abs_sum_le_sum_abs _ _).trans
              (Finset.sum_le_sum fun _ _ => Finset.abs_sum_le_sum_abs _ _)).trans
              (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => by
                rw [abs_mul, abs_mul]
                exact mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_right (hA_close y hy i.succ j.succ) (abs_nonneg _)) (abs_nonneg _))
        _ = (1 / 64 : ℝ) * (∑ i : Fin 3, |u i|) ^ 2 := by
            rw [pow_two, Finset.sum_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.mul_sum, Finset.mul_sum]
            exact Finset.sum_congr rfl fun j _ => by ring
    have hmink : ∑ i : Fin 3, ∑ j : Fin 3, minkowskiMat i.succ j.succ * u i * u j =
        ∑ i : Fin 3, (u i) ^ 2 := by
      simp [Fin.sum_univ_three, minkowskiMat, Matrix.diagonal]; ring
    have hcs : (∑ i : Fin 3, |u i|) ^ 2 ≤ 3 * ∑ i : Fin 3, (u i) ^ 2 := by
      simp only [Fin.sum_univ_three]
      nlinarith [sq_nonneg (|u 0| - |u 1|), sq_nonneg (|u 1| - |u 2|), sq_nonneg (|u 2| - |u 0|),
        sq_abs (u 0), sq_abs (u 1), sq_abs (u 2)]
    have hpos : 0 < ∑ i : Fin 3, (u i) ^ 2 := by
      have ⟨i, hi⟩ : ∃ i, u i ≠ 0 := Function.ne_iff.1 hu
      exact Finset.sum_pos' (fun j _ => sq_nonneg _) ⟨i, Finset.mem_univ i, sq_pos_of_ne_zero hi⟩
    have hsplit : ∑ i : Fin 3, ∑ j : Fin 3, A y i.succ j.succ * u i * u j =
        (∑ i : Fin 3, ∑ j : Fin 3, minkowskiMat i.succ j.succ * u i * u j) +
        (∑ i : Fin 3, ∑ j : Fin 3, (A y i.succ j.succ - minkowskiMat i.succ j.succ) * u i * u j) := by
      simp only [← Finset.sum_add_distrib, sub_mul]; congr 1; ext i; congr 1; ext j; ring
    rw [hsplit, hmink]
    linarith [(abs_le.1 hsum).1]
  intro t ht x hx
  refine linear_wave_zero_on_sublevel oU (by linarith) hR hbig ?_ hA_sm hA_sym hA_time hA_space
    hB_cont hφ_sm ?_ ?_ hv_sm hwave ?_ t ht x
    (fun j => by
      have hj : (x j) ^ 2 < R ^ 2 :=
        (Finset.single_le_sum (fun i _ => sq_nonneg (x i)) (Finset.mem_univ j)).trans_lt
          (hx.trans_le (by nlinarith [ht.1, ht.2]))
      exact abs_le.1 (by nlinarith [abs_nonneg (x j), sq_abs (x j)]))
    (by
      change (∑ i : Fin 3, (x i) ^ 2) - (r₁ - 2 * (t - t₀)) ^ 2 < 0
      linarith)
  · intro t ht x hx ⟨j, hj⟩
    have hs : r₁ - 2 * (t - t₀) ≤ r₁ := by linarith [ht.1]
    have hsp : 0 < r₁ - 2 * (t - t₀) := by linarith [ht.2]
    have hxR : R ^ 2 ≤ ∑ i : Fin 3, (x i) ^ 2 := by
      calc R ^ 2 = (x j) ^ 2 := by rw [← sq_abs (x j), hj]
        _ ≤ ∑ i : Fin 3, (x i) ^ 2 :=
          Finset.single_le_sum (fun i _ => sq_nonneg (x i)) (Finset.mem_univ j)
    have hφ_eq : φ (splitChart.symm (t, x)) = (∑ i : Fin 3, (x i) ^ 2) - (r₁ - 2 * (t - t₀)) ^ 2 := by
      have ht' : (splitChart.symm (t, x)) 0 = t := by rw [← split_time, splitChart.apply_symm_apply]
      have hx' (i : Fin 3) : (splitChart.symm (t, x)) i.succ = x i := by rw [← split_space, splitChart.apply_symm_apply]
      dsimp only [φ]; simp_rw [ht', hx']
    rw [hφ_eq]; nlinarith
  · intro t ht x _ _
    rw [hpd_φ]
    have ht' : (splitChart.symm (t, x)) 0 = t := by rw [← split_time, splitChart.apply_symm_apply]
    rw [ht']; simp only [Fin.cases_zero]; linarith [ht.2]
  · intro t ht x hx hφ0
    have hmem := hbig t ht x hx
    have hfn : (fun a => chartJet φ (splitChart.symm (t, x)) a) =
        fun a => Fin.cases (4 * (r₁ - 2 * (t - t₀))) (fun i => 2 * x i) a := by
      have ht' : (splitChart.symm (t, x)) 0 = t := by rw [← split_time, splitChart.apply_symm_apply]
      have hx' (i : Fin 3) : (splitChart.symm (t, x)) i.succ = x i := by rw [← split_space, splitChart.apply_symm_apply]
      funext a; rw [hpd_φ]; cases a using Fin.cases <;> simp [ht', hx']
    rw [hfn]
    have hφ_eq : (∑ i : Fin 3, (x i) ^ 2) - (r₁ - 2 * (t - t₀)) ^ 2 = 0 := by
      have ht' : (splitChart.symm (t, x)) 0 = t := by rw [← split_time, splitChart.apply_symm_apply]
      have hx' (i : Fin 3) : (splitChart.symm (t, x)) i.succ = x i := by rw [← split_space, splitChart.apply_symm_apply]
      dsimp only [φ] at hφ0; simpa only [ht', hx'] using hφ0
    exact cone_grad_spacelike_of_close (hA_close _ hmem) (by linarith [ht.2]) hφ_eq
  · intro x _ hφ_le
    exact hinit x (by change (∑ i : Fin 3, (x i) ^ 2) - (r₁ - 2 * (t₀ - t₀)) ^ 2 ≤ 0 at hφ_le; linarith)

/-- Two-sided uniqueness for a linear homogeneous wave equation with drift from
vanishing Cauchy data on a constant-time closed disk `{splitChart.symm (t₀, x) | ‖x‖ ≤ r₀}`,
assuming `|A y a b - minkowskiMat a b| ≤ 1/64` everywhere on `U`. -/
theorem linear_wave_zero_both_sides
    {U : Set Vec4} (oU : IsOpen U)
    {t₀ δ r₀ : ℝ} (hδ : 0 < δ) (_hr₀ : 0 < r₀) (hδr : 2 * δ < r₀)
    {A : Vec4 → Matrix (Fin 4) (Fin 4) ℝ}
    {B : Vec4 → Fin 4 → ℝ}
    {v : Vec4 → ℝ}
    (hbig : ∀ t ∈ Icc (t₀ - δ) (t₀ + δ), ∀ x : Vec3, (∀ j : Fin 3, x j ∈ Icc (-r₀) r₀) → splitChart.symm (t, x) ∈ U)
    (hA_sm : ∀ a b, ContDiffOn ℝ 1 (fun y => A y a b) U)
    (hA_sym : ∀ y ∈ U, (A y).IsSymm)
    (hA_close : ∀ y ∈ U, ∀ a b : Fin 4, |A y a b - minkowskiMat a b| ≤ 1 / 64)
    (hB_cont : ∀ a, ContinuousOn (fun y => B y a) U)
    (hv_sm : ContDiffOn ℝ 2 v U)
    (hwave : ∀ y ∈ U, ∑ a : Fin 4, ∑ b : Fin 4, A y a b * chartJet ((fun _pd_y => chartJet v _pd_y b)) y a =
      ∑ a : Fin 4, B y a * chartJet v y a)
    (hinit : ∀ x : Vec3, (∑ i : Fin 3, (x i) ^ 2) ≤ r₀ ^ 2 →
      v (splitChart.symm (t₀, x)) = 0 ∧ chartJet v (splitChart.symm (t₀, x)) 0 = 0) :
    ∀ t ∈ Icc (t₀ - δ) (t₀ + δ), ∀ x : Vec3, (∑ i : Fin 3, (x i) ^ 2) < (r₀ - 2 * |t - t₀|) ^ 2 →
      v (splitChart.symm (t, x)) = 0 := by
  intro t ht x hx
  have hpos_r : 0 < r₀ - 2 * |t - t₀| := by
    have : 2 * |t - t₀| ≤ 2 * δ := mul_le_mul_of_nonneg_left (abs_le.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩) (by norm_num)
    linarith
  let gap := min (r₀ - 2 * δ) ((r₀ - 2 * |t - t₀|) - √(∑ i : Fin 3, (x i) ^ 2))
  have hgap : 0 < gap :=
    lt_min (by linarith) (by have := (Real.sqrt_lt' hpos_r).2 hx; linarith)
  let r₁ := r₀ - gap / 2
  have hr₁_lt : r₁ < r₀ := by dsimp only [r₁]; linarith
  have hδr₁ : 2 * δ < r₁ := by
    have hg1 : gap ≤ r₀ - 2 * δ := min_le_left _ _
    dsimp only [r₁]; linarith
  have hx_r₁ : ∑ i : Fin 3, (x i) ^ 2 < (r₁ - 2 * |t - t₀|) ^ 2 := by
    have hg2 : gap ≤ (r₀ - 2 * |t - t₀|) - √(∑ i : Fin 3, (x i) ^ 2) := min_le_right _ _
    have hrt : √(∑ i : Fin 3, (x i) ^ 2) < r₁ - 2 * |t - t₀| := by dsimp only [r₁]; linarith
    have hm := mul_self_lt_mul_self (Real.sqrt_nonneg _) hrt
    rw [Real.mul_self_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)] at hm
    nlinarith
  by_cases hs : t₀ ≤ t
  · rw [abs_of_nonneg (sub_nonneg.2 hs)] at hx_r₁
    exact linear_wave_zero_forward_of_close oU hδ hδr₁ hr₁_lt
      (fun s hs' y hy => hbig s ⟨by linarith [hs'.1], hs'.2⟩ y hy)
      hA_sm hA_sym hA_close hB_cont hv_sm hwave
      (fun y hy => hinit y (hy.trans (by nlinarith))) t ⟨hs, ht.2⟩ x hx_r₁
  · push Not at hs
    rw [abs_of_neg (sub_neg.2 hs)] at hx_r₁
    -- Time-reflection `ρ(y) = (2 t₀ - y 0, (splitChart y).2)` reduces the past slab to the forward slab.
    let ρ : Vec4 → Vec4 := fun y => splitChart.symm ((2 * t₀ - y 0), (splitChart y).2)
    have hρ_inv (y : Vec4) : ρ (ρ y) = y := by
      apply splitChart.injective
      simp only [ρ, splitChart.apply_symm_apply]
      apply Prod.ext
      · rw [split_time, ← split_time, splitChart.apply_symm_apply]; ring
      · rfl
    have hρ_sm : ContDiff ℝ ∞ ρ :=
      splitChart.symm.contDiff.comp ((contDiff_const.sub (EuclideanSpace.proj (0 : Fin 4) : Vec4 →L[ℝ] ℝ).contDiff).prodMk
        ((WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).symm.toContinuousLinearMap.contDiff.comp
          (contDiff_pi.2 fun i => (EuclideanSpace.proj i.succ : Vec4 →L[ℝ] ℝ).contDiff)))
    have hρ_fd (y : Vec4) (a : Fin 4) :
        fderiv ℝ ρ y (EuclideanSpace.single a 1) =
          (if a = 0 then (-1 : ℝ) else 1) • EuclideanSpace.single a 1 := by
      let L : Vec4 →L[ℝ] Vec4 :=
        { toLinearMap :=
            { toFun := fun z => splitChart.symm ((-z 0), (splitChart z).2)
              map_add' := fun z w => by
                apply splitChart.injective
                simp only [map_add, splitChart.apply_symm_apply, Prod.mk_add_mk]
                exact Prod.ext (by simp; ring) rfl
              map_smul' := fun r z => by
                apply splitChart.injective
                simp only [map_smul, splitChart.apply_symm_apply, RingHom.id_apply, Prod.smul_mk]
                exact Prod.ext (by simp) rfl }
          cont := splitChart.symm.continuous.comp ((EuclideanSpace.proj (0 : Fin 4)).continuous.neg.prodMk
            ((WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).symm.toContinuousLinearMap.continuous.comp
              (continuous_pi fun i => (EuclideanSpace.proj i.succ : Vec4 →L[ℝ] ℝ).continuous))) }
      have hρ_aff : ρ = fun z => splitChart.symm ((2 * t₀), 0) + L z := by
        funext z; apply splitChart.injective
        simp only [ρ, L, ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk,
          map_add, splitChart.apply_symm_apply, Prod.mk_add_mk, zero_add]
        exact Prod.ext (by ring) rfl
      rw [hρ_aff, ((L.hasFDerivAt (x := y)).const_add _).fderiv]
      apply splitChart.injective
      cases a using Fin.cases with
      | zero =>
        simp only [L, ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk,
          splitChart.apply_symm_apply, ↓reduceIte, neg_one_smul, map_neg]
        exact Prod.ext (by simp [EuclideanSpace.single]) (by ext i; simp [EuclideanSpace.single])
      | succ i =>
        simp only [L, ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk,
          splitChart.apply_symm_apply, Fin.succ_ne_zero, ↓reduceIte, one_smul]
        exact Prod.ext (by simp [EuclideanSpace.single]) (by simp)
    let sgn (a : Fin 4) : ℝ := if a = 0 then -1 else 1
    let U' : Set Vec4 := ρ ⁻¹' U
    let A' (y : Vec4) : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of fun a b => sgn a * sgn b * A (ρ y) a b
    let B' (y : Vec4) (a : Fin 4) : ℝ := sgn a * B (ρ y) a
    let v' (y : Vec4) : ℝ := v (ρ y)
    have hpd1 (f : Vec4 → ℝ) {y : Vec4} (hf : DifferentiableAt ℝ f (ρ y)) (a : Fin 4) :
        chartJet (f ∘ ρ) y a = sgn a * chartJet f (ρ y) a := by
      have hd := (hf.hasFDerivAt.comp y (hρ_sm.contDiffAt.differentiableAt (by simp)).hasFDerivAt).fderiv
      change fderiv ℝ (f ∘ ρ) y (EuclideanSpace.single a 1) = _
      rw [hd, ContinuousLinearMap.comp_apply, hρ_fd y a, map_smul, smul_eq_mul]; rfl
    have hwave' (y : Vec4) (hy : y ∈ U') :
        ∑ a : Fin 4, ∑ b : Fin 4, A' y a b * chartJet ((fun _pd_y => chartJet v' _pd_y b)) y a =
          ∑ a : Fin 4, B' y a * chartJet v' y a := by
      have hdv : ∀ z ∈ U', DifferentiableAt ℝ v (ρ z) := fun z hz =>
        (hv_sm.contDiffAt (oU.mem_nhds hz)).differentiableAt (by norm_num)
      have hev1 (b : Fin 4) : (fun _pd_y => chartJet v' _pd_y b) =ᶠ[𝓝 y] fun z => sgn b * chartJet v (ρ z) b :=
        Filter.mem_of_superset ((hρ_sm.continuous.isOpen_preimage U oU).mem_nhds hy) fun z hz =>
          hpd1 v (hdv z hz) b
      have hpd2 (a b : Fin 4) : chartJet ((fun _pd_y => chartJet v' _pd_y b)) y a =
          sgn a * sgn b * chartJet ((fun _pd_y => chartJet v _pd_y b)) (ρ y) a := by
        have hdb : DifferentiableAt ℝ ((fun _pd_y => chartJet v _pd_y b)) (ρ y) := by
          have hv1 : ContDiffAt ℝ 1 (fderiv ℝ v) (ρ y) :=
            (hv_sm.contDiffAt (oU.mem_nhds hy)).fderiv_right (by norm_num)
          exact ((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single b 1)).contDiff.contDiffAt.comp (ρ y) hv1).differentiableAt (by norm_num)
        change fderiv ℝ ((fun _pd_y => chartJet v' _pd_y b)) y (EuclideanSpace.single a 1) = _
        rw [(hev1 b).fderiv_eq]
        have hd := ((hdb.hasFDerivAt.comp y (hρ_sm.contDiffAt.differentiableAt (by simp)).hasFDerivAt).const_mul (sgn b)).fderiv
        simp only [Function.comp_def] at hd
        rw [hd, _root_.smul_apply, ContinuousLinearMap.comp_apply, hρ_fd y a, map_smul, smul_eq_mul, smul_eq_mul]
        change sgn b * (sgn a * chartJet ((fun _pd_y => chartJet v _pd_y b)) (ρ y) a) = _
        ring
      have h1 (a : Fin 4) : chartJet v' y a = sgn a * chartJet v (ρ y) a := hpd1 v (hdv y hy) a
      have hlhs : ∑ a : Fin 4, ∑ b : Fin 4, A' y a b * chartJet ((fun _pd_y => chartJet v' _pd_y b)) y a =
          ∑ a : Fin 4, ∑ b : Fin 4, A (ρ y) a b * chartJet ((fun _pd_y => chartJet v _pd_y b)) (ρ y) a := by
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
        rw [hpd2 a b]
        have hsa : sgn a * sgn a = 1 := by cases a using Fin.cases <;> simp [sgn]
        have hsb : sgn b * sgn b = 1 := by cases b using Fin.cases <;> simp [sgn]
        change (sgn a * sgn b * A (ρ y) a b) * (sgn a * sgn b * chartJet ((fun _pd_y => chartJet v _pd_y b)) (ρ y) a) = _
        calc _ = (sgn a * sgn a) * (sgn b * sgn b) * (A (ρ y) a b * chartJet ((fun _pd_y => chartJet v _pd_y b)) (ρ y) a) := by ring
          _ = _ := by rw [hsa, hsb]; ring
      have hrhs : ∑ a : Fin 4, B' y a * chartJet v' y a =
          ∑ a : Fin 4, B (ρ y) a * chartJet v (ρ y) a := by
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [h1 a]
        have hsa : sgn a * sgn a = 1 := by cases a using Fin.cases <;> simp [sgn]
        change (sgn a * B (ρ y) a) * (sgn a * chartJet v (ρ y) a) = _
        calc _ = (sgn a * sgn a) * (B (ρ y) a * chartJet v (ρ y) a) := by ring
          _ = _ := by rw [hsa]; ring
      rw [hlhs, hrhs]; exact hwave (ρ y) hy
    have hres := linear_wave_zero_forward_of_close (hρ_sm.continuous.isOpen_preimage U oU) hδ hδr₁ hr₁_lt
      (fun s hs' y hy => by
        change ρ (splitChart.symm (s, y)) ∈ U
        have hsp : ρ (splitChart.symm (s, y)) = splitChart.symm ((2 * t₀ - s), y) := by
          dsimp only [ρ]; rw [← split_time, splitChart.apply_symm_apply]
        rw [hsp]; exact hbig (2 * t₀ - s) ⟨by linarith [hs'.2], by linarith [hs'.1]⟩ y hy)
      (fun a b => contDiffOn_const.mul ((hA_sm a b).comp (hρ_sm.contDiffOn.of_le (by simp)) (fun _ h => h)))
      (fun y hy => by ext a b; change sgn b * sgn a * A (ρ y) b a = sgn a * sgn b * A (ρ y) a b; rw [(hA_sym (ρ y) hy).apply b a]; ring)
      (fun y hy a b => by
        have h := hA_close (ρ y) hy a b
        have hdiag : sgn a * sgn b * minkowskiMat a b = minkowskiMat a b := by
          fin_cases a <;> fin_cases b <;> simp [sgn, minkowskiMat, Matrix.diagonal]
        change |sgn a * sgn b * A (ρ y) a b - minkowskiMat a b| ≤ 1 / 64
        rw [← hdiag, ← mul_sub, abs_mul, abs_mul]
        have ha : |sgn a| = 1 := by cases a using Fin.cases <;> simp [sgn]
        have hb : |sgn b| = 1 := by cases b using Fin.cases <;> simp [sgn]
        rw [ha, hb, one_mul, one_mul]; exact h)
      (fun a => continuousOn_const.mul ((hB_cont a).comp hρ_sm.continuous.continuousOn (fun _ h => h)))
      (hv_sm.comp (hρ_sm.contDiffOn.of_le (by simp)) (fun _ h => h)) hwave'
      (fun y hy => by
        have hfix : ρ (splitChart.symm (t₀, y)) = splitChart.symm (t₀, y) := by
          dsimp only [ρ]; rw [← split_time, splitChart.apply_symm_apply, show 2 * t₀ - t₀ = t₀ by ring]
        have hmem : splitChart.symm (t₀, y) ∈ U := hbig t₀ ⟨by linarith, by linarith⟩ y (fun j => by
          have hj : (y j) ^ 2 ≤ r₀ ^ 2 :=
            (Finset.single_le_sum (fun i _ => sq_nonneg (y i)) (Finset.mem_univ j)).trans
              (hy.trans (by nlinarith))
          exact abs_le.1 (by nlinarith [abs_nonneg (y j), sq_abs (y j)]))
        obtain ⟨h0, h1⟩ := hinit y (hy.trans (by nlinarith))
        refine ⟨by change v (ρ (splitChart.symm (t₀, y))) = 0; rw [hfix, h0], ?_⟩
        rw [hpd1 v ((hv_sm.contDiffAt (oU.mem_nhds (by rwa [hfix]))).differentiableAt (by norm_num)) 0,
          hfix, h1, mul_zero])
      (2 * t₀ - t) ⟨by linarith, by linarith [ht.1]⟩ x (by linarith)
    have hback : ρ (splitChart.symm ((2 * t₀ - t), x)) = splitChart.symm (t, x) := by
      dsimp only [ρ]; rw [← split_time, splitChart.apply_symm_apply, show 2 * t₀ - (2 * t₀ - t) = t by ring]
    change v (ρ (splitChart.symm ((2 * t₀ - t), x))) = 0 at hres
    rwa [hback] at hres

/-- A chart `c.trans u` (where `u` is a smooth diffeomorphism on `u.source ⊆ c.target`)
is harmonic iff `u` solves the harmonic-coordinate wave equation in chart `c`. -/
theorem chart_is_harmonic_iff_wave
    {M : Type uM} [TopologicalSpace M] [ChartedSpace Vec4 M] [IsManifold 𝓘(ℝ, Vec4) ∞ M]
    (G : LorentzianMetric 𝓘(ℝ, Vec4) M)
    (D : CovariantDerivative 𝓘(ℝ, Vec4) Vec4 (TangentSpace 𝓘(ℝ, Vec4) : M → Type _))
    (c : OpenPartialHomeomorph M Vec4) (hc : c ∈ IsManifold.maximalAtlas 𝓘(ℝ, Vec4) ∞ M)
    (u : OpenPartialHomeomorph Vec4 Vec4)
    (hu_sm : ContDiffOn ℝ ∞ (u : Vec4 → Vec4) u.source)
    (hu_smi : ContDiffOn ℝ ∞ (u.symm : Vec4 → Vec4) u.target)
    (hu_sub : u.source ⊆ c.target)
    (hclose : ∀ y ∈ u.source, ‖fderiv ℝ (u : Vec4 → Vec4) y - ContinuousLinearMap.id ℝ Vec4‖ ≤ 1 / 4)
    {y : Vec4} (hy : y ∈ u.source) :
    let c' := c.trans u
    let gMat := metricMatInChart G.toPseudoRiemannianMetric c
    let Γ := AtlasChart.connectionSymbol (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis c D
    let B (q : Vec4) (a : Fin 4) : ℝ :=
      ∑ p : Fin 4, ∑ r : Fin 4, (gMat q)⁻¹ p r * (Γ (c.symm q) (EuclideanSpace.single p 1) (EuclideanSpace.single r 1)) a
    (∀ k : Fin 4,
      ∑ a : Fin 4, ∑ b : Fin 4,
        (metricMatInChart G.toPseudoRiemannianMetric c' (u y))⁻¹ a b *
          (AtlasChart.connectionSymbol (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis c' D (c.symm y)
            (EuclideanSpace.single a 1) (EuclideanSpace.single b 1)) k = 0) ↔
    (∀ k : Fin 4,
      ∑ a : Fin 4, ∑ b : Fin 4, (gMat y)⁻¹ a b * chartJet ((fun _pd_y => chartJet (fun z => u z k) _pd_y b)) y a =
        ∑ a : Fin 4, B y a * chartJet (fun z => u z k) y a) := by
  intro c' gMat Γ B
  have hc'_atlas : c' ∈ IsManifold.maximalAtlas 𝓘(ℝ, Vec4) ∞ M :=
    OpenPartialHomeomorph.mem_maximalAtlas_of_contMDiffOn c'
      (fun p hp => ((hu_sm.contMDiffOn.contMDiffAt (u.open_source.mem_nhds hp.2)).comp p
        (contMDiffAt_of_mem_maximalAtlas hc hp.1)).contMDiffWithinAt)
      (fun z hz => ((contMDiffAt_symm_of_mem_maximalAtlas hc hz.2).comp z
        (hu_smi.contMDiffOn.contMDiffAt (u.open_target.mem_nhds hz.1))).contMDiffWithinAt)
  let p : M := c.symm y
  have hp_c : p ∈ c.source := c.map_target (hu_sub hy)
  have hcp : c p = y := c.right_inv (hu_sub hy)
  have hp_c' : p ∈ c'.source := show p ∈ c.source ∧ c p ∈ u.source from ⟨hp_c, by rwa [hcp]⟩
  have hc'p : c' p = u y := by change u (c p) = u y; rw [hcp]
  let J : Vec4 → Vec4 →L[ℝ] Vec4 := fun z => fderiv ℝ (u : Vec4 → Vec4) z
  let K : Vec4 → Vec4 →L[ℝ] Vec4 := fun z => (J z).inverse
  obtain ⟨hJ_det, hJK, hK_sm⟩ := contDiffOn_fderiv_inverse_of_close u.open_source hu_sm hclose
  -- Transformation law for `metricMatInChart` and its inverse.
  have hmvf_c' (q : M) (hq : q ∈ c'.source) (v : TangentSpace 𝓘(ℝ, Vec4) q) :
      mvfderiv 𝓘(ℝ, Vec4) c' q v = J (c q) (mvfderiv 𝓘(ℝ, Vec4) c q v) := by
    have hd_u := (hu_sm.contMDiffOn.contMDiffAt (u.open_source.mem_nhds hq.2)).mdifferentiableAt (by simp)
    have hd_c := (contMDiffAt_of_mem_maximalAtlas hc hq.1).mdifferentiableAt (by simp)
    have hcomp := mfderiv_comp_apply q hd_u hd_c v
    change mfderiv 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) ((u : Vec4 → Vec4) ∘ (c : M → Vec4)) q v = _
    change mfderiv 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) ((u : Vec4 → Vec4) ∘ (c : M → Vec4)) q v = _ at hcomp
    rw [hcomp]
    exact congrArg (fun L => L (mvfderiv 𝓘(ℝ, Vec4) c q v)) (mfderiv_eq_fderiv (𝕜 := ℝ) (f := (u : Vec4 → Vec4)) (x := c q))
  have hinv_c' (z : Vec4) (hz : z ∈ u.source) (w : Vec4) :
      (mfderiv 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) c' (c.symm z)).inverse w =
        (mfderiv 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) c (c.symm z)).inverse (K z w) := by
    have hq_c : c.symm z ∈ c.source := c.map_target (hu_sub hz)
    have hq_c' : c.symm z ∈ c'.source := show c.symm z ∈ c.source ∧ c (c.symm z) ∈ u.source from ⟨hq_c, by rwa [c.right_inv (hu_sub hz)]⟩
    have h1 := AtlasConnection.mvfderiv_chart_isInvertible c' hc'_atlas hq_c'
    have h2 := AtlasConnection.mvfderiv_chart_isInvertible c hc hq_c
    have hmul : mvfderiv 𝓘(ℝ, Vec4) c' (c.symm z)
        ((mfderiv 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) c (c.symm z)).inverse (K z w)) = w := by
      rw [hmvf_c' _ hq_c', c.right_inv (hu_sub hz)]
      change J z (mvfderiv 𝓘(ℝ, Vec4) c (c.symm z) ((mvfderiv 𝓘(ℝ, Vec4) c (c.symm z)).inverse (K z w))) = w
      rw [h2.self_apply_inverse, (hJK z hz _).1]
    have := congrArg (mvfderiv 𝓘(ℝ, Vec4) c' (c.symm z)).inverse hmul
    rw [h1.inverse_apply_self] at this; exact this.symm
  let gMat' := metricMatInChart G.toPseudoRiemannianMetric c'
  have hg'_mat : gMat' (u y) = ((Matrix.toEuclideanCLM (n := Fin 4) (𝕜 := ℝ)).symm (K y))ᵀ * gMat y * (Matrix.toEuclideanCLM (n := Fin 4) (𝕜 := ℝ)).symm (K y) := by
    ext i j
    have hcs : c'.symm (u y) = p := by
      change c.symm (u.symm (u y)) = c.symm y; rw [u.left_inv hy]
    change G.form (c'.symm (u y)) ((mfderiv 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) c' (c'.symm (u y))).inverse (EuclideanSpace.single i 1))
      ((mfderiv 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) c' (c'.symm (u y))).inverse (EuclideanSpace.single j 1)) = _
    rw [hcs, hinv_c' y hy, hinv_c' y hy]
    have hexp (w : Vec4) : w = ∑ r : Fin 4, w r • EuclideanSpace.single r (1 : ℝ) := by
      ext m; simp [EuclideanSpace.single, Pi.single_apply]
    have hbil (v₁ v₂ : Vec4) :
        G.form p ((mfderiv 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) c p).inverse v₁)
          ((mfderiv 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) c p).inverse v₂) =
        ∑ r : Fin 4, v₁ r * ∑ s : Fin 4, v₂ s * gMat y r s := by
      obtain ⟨e, he⟩ := AtlasConnection.mvfderiv_chart_isInvertible c hc hp_c
      have hinv_lin : (mfderiv 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) c p).inverse = e.symm.toContinuousLinearMap := by
        change (mvfderiv 𝓘(ℝ, Vec4) c p).inverse = _
        rw [← he]; exact ContinuousLinearMap.inverse_equiv e
      have harg (v : Vec4) : (mfderiv 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) c p).inverse v =
          ∑ r : Fin 4, v r • (mfderiv 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) c p).inverse (EuclideanSpace.single r 1) := by
        rw [hinv_lin]; conv_lhs => rw [hexp v]
        let es : Vec4 →L[ℝ] Vec4 := e.symm.toContinuousLinearMap
        change es (∑ r : Fin 4, v r • EuclideanSpace.single r (1 : ℝ)) = ∑ r : Fin 4, v r • es (EuclideanSpace.single r 1)
        rw [map_sum]; refine Finset.sum_congr rfl fun r _ => map_smul es _ _
      rw [harg v₁, harg v₂]
      simp only [map_sum, map_smul, _root_.sum_apply, _root_.smul_apply, smul_eq_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
      have hentry : G.form p ((mfderiv 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) c p).inverse (EuclideanSpace.single r 1))
          ((mfderiv 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) c p).inverse (EuclideanSpace.single s 1)) = gMat y r s := by
        change _ = AtlasChart.metricInChart G.toPseudoRiemannianMetric c y (EuclideanSpace.single r 1) (EuclideanSpace.single s 1)
        unfold AtlasChart.metricInChart; dsimp only; rw [show c.symm y = p from rfl]; rfl
      rw [hentry]; ring
    rw [hbil]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, toEuclideanCLM_symm_entry]
    simp_rw [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun r _ => by ring
  have hK_det : ((Matrix.toEuclideanCLM (n := Fin 4) (𝕜 := ℝ)).symm (K y)).det ≠ 0 := by
    have hmul : (Matrix.toEuclideanCLM (n := Fin 4) (𝕜 := ℝ)).symm (J y) * (Matrix.toEuclideanCLM (n := Fin 4) (𝕜 := ℝ)).symm (K y) = 1 := by
      rw [← map_mul]
      have : J y * K y = 1 := ContinuousLinearMap.ext fun v => (hJK y hy v).1
      rw [this, map_one]
    intro h0
    have := congrArg Matrix.det hmul
    rw [Matrix.det_mul, h0, mul_zero, Matrix.det_one] at this
    exact zero_ne_one this
  have hK_inv_mat : ((Matrix.toEuclideanCLM (n := Fin 4) (𝕜 := ℝ)).symm (K y))⁻¹ = (Matrix.toEuclideanCLM (n := Fin 4) (𝕜 := ℝ)).symm (J y) := by
    refine Matrix.inv_eq_right_inv ?_
    rw [← map_mul]
    have : K y * J y = 1 := ContinuousLinearMap.ext fun v => (hJK y hy v).2
    rw [this, map_one]
  have hginv' : (gMat' (u y))⁻¹ = (Matrix.toEuclideanCLM (n := Fin 4) (𝕜 := ℝ)).symm (J y) * (gMat y)⁻¹ * ((Matrix.toEuclideanCLM (n := Fin 4) (𝕜 := ℝ)).symm (J y))ᵀ := by
    rw [hg'_mat]
    have hKt : (((Matrix.toEuclideanCLM (n := Fin 4) (𝕜 := ℝ)).symm (K y))ᵀ)⁻¹ = ((Matrix.toEuclideanCLM (n := Fin 4) (𝕜 := ℝ)).symm (J y))ᵀ := by
      rw [← Matrix.transpose_nonsing_inv, hK_inv_mat]
    rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev, hK_inv_mat, hKt, Matrix.mul_assoc]
  -- Contraction identity: `∑ a b, g̃^{ab} (K e_a)^p (K e_b)^q = g^{pq}`.
  have hcontract (p' q' : Fin 4) :
      ∑ a : Fin 4, ∑ b : Fin 4, (gMat' (u y))⁻¹ a b *
        (K y (EuclideanSpace.single a 1) p') * (K y (EuclideanSpace.single b 1) q') =
      (gMat y)⁻¹ p' q' := by
    have hKJ : (Matrix.toEuclideanCLM (n := Fin 4) (𝕜 := ℝ)).symm (K y) * (Matrix.toEuclideanCLM (n := Fin 4) (𝕜 := ℝ)).symm (J y) = 1 := by
      rw [← map_mul]
      have : K y * J y = 1 := ContinuousLinearMap.ext fun v => (hJK y hy v).2
      rw [this, map_one]
    have hJKt : ((Matrix.toEuclideanCLM (n := Fin 4) (𝕜 := ℝ)).symm (J y))ᵀ * ((Matrix.toEuclideanCLM (n := Fin 4) (𝕜 := ℝ)).symm (K y))ᵀ = 1 := by
      rw [← Matrix.transpose_mul, hKJ, Matrix.transpose_one]
    have hmat_id : (Matrix.toEuclideanCLM (n := Fin 4) (𝕜 := ℝ)).symm (K y) * (gMat' (u y))⁻¹ * ((Matrix.toEuclideanCLM (n := Fin 4) (𝕜 := ℝ)).symm (K y))ᵀ = (gMat y)⁻¹ := by
      rw [hginv']
      calc _ = ((Matrix.toEuclideanCLM (n := Fin 4) (𝕜 := ℝ)).symm (K y) * (Matrix.toEuclideanCLM (n := Fin 4) (𝕜 := ℝ)).symm (J y)) * (gMat y)⁻¹ * (((Matrix.toEuclideanCLM (n := Fin 4) (𝕜 := ℝ)).symm (J y))ᵀ * ((Matrix.toEuclideanCLM (n := Fin 4) (𝕜 := ℝ)).symm (K y))ᵀ) := by
            simp only [Matrix.mul_assoc]
        _ = (gMat y)⁻¹ := by rw [hKJ, hJKt, Matrix.one_mul, Matrix.mul_one]
    have h := congrFun (congrFun hmat_id p') q'
    rw [← h]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, toEuclideanCLM_symm_entry, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    refine Finset.sum_congr rfl fun a _ => by ring
  -- Express `connectionSymbol c' D p e_b e_a` in chart `c`.
  let b4 := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
  have hsym_eq (a b : Fin 4) :
      AtlasChart.connectionSymbol b4 c' D p (EuclideanSpace.single b 1) (EuclideanSpace.single a 1) =
        J y (Γ p (K y (EuclideanSpace.single b 1)) (K y (EuclideanSpace.single a 1))) -
          (fderiv ℝ J y (K y (EuclideanSpace.single a 1))) (K y (EuclideanSpace.single b 1)) := by
    rw [AtlasChart.connectionSymbol_apply b4 c' hc'_atlas D hp_c']
    let Y := AtlasChart.field c' (EuclideanSpace.single b 1)
    let v := AtlasChart.field c' (EuclideanSpace.single a 1) p
    have hcv_eq : AtlasConnection.coordinateVelocity c Y =ᶠ[𝓝 p] fun q => K (c q) (EuclideanSpace.single b 1) := by
      filter_upwards [c'.open_source.mem_nhds hp_c'] with q hq
      have hpush := AtlasChart.push_field c' hc'_atlas (EuclideanSpace.single b 1) hq
      change mvfderiv 𝓘(ℝ, Vec4) c' q (AtlasChart.field c' (EuclideanSpace.single b 1) q) = EuclideanSpace.single b 1 at hpush
      rw [hmvf_c' q hq] at hpush
      have := congrArg (K (c q)) hpush
      rw [(hJK (c q) hq.2 _).2] at this
      exact this
    have hv_push : mvfderiv 𝓘(ℝ, Vec4) c p v = K y (EuclideanSpace.single a 1) := by
      have hpush := AtlasChart.push_field c' hc'_atlas (EuclideanSpace.single a 1) hp_c'
      change mvfderiv 𝓘(ℝ, Vec4) c' p (AtlasChart.field c' (EuclideanSpace.single a 1) p) = EuclideanSpace.single a 1 at hpush
      rw [hmvf_c' p hp_c', hcp] at hpush
      have := congrArg (K y) hpush
      rwa [(hJK y hy _).2] at this
    have hproj := AtlasChart.projected_covariant_action_vec b4 c hc D hp_c Y (AtlasChart.field_mdifferentiable c' hc'_atlas _ hp_c') v
    rw [hmvf_c' p hp_c', hcp, hproj, hcv_eq.self_of_nhds]; dsimp only; rw [hcp, hv_push, map_add]
    have hder_term : J y (mvfderiv 𝓘(ℝ, Vec4) (AtlasConnection.coordinateVelocity c Y) p v) =
        -(fderiv ℝ J y (K y (EuclideanSpace.single a 1))) (K y (EuclideanSpace.single b 1)) := by
      have hK_diff : DifferentiableAt ℝ (fun z => K z (EuclideanSpace.single b 1)) y :=
        (((hK_sm.contDiffAt (u.open_source.mem_nhds hy)).differentiableAt (by simp)).hasFDerivAt.clm_apply
          (hasFDerivAt_const (EuclideanSpace.single b (1 : ℝ)) y)).differentiableAt
      have hJ_diff : DifferentiableAt ℝ J y :=
        ((hu_sm.contDiffAt (u.open_source.mem_nhds hy)).fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
      have hconst : (fun z => J z (K z (EuclideanSpace.single b 1))) =ᶠ[𝓝 y] fun _ => EuclideanSpace.single b 1 :=
        Filter.mem_of_superset (u.open_source.mem_nhds hy) fun z hz => (hJK z hz _).1
      have hprod := (hJ_diff.hasFDerivAt.clm_apply hK_diff.hasFDerivAt).fderiv
      have hzero : fderiv ℝ (fun z => J z (K z (EuclideanSpace.single b 1))) y = 0 := by
        rw [hconst.fderiv_eq]; simp
      have hrel := congrArg (fun L => L (K y (EuclideanSpace.single a 1))) (hprod.symm.trans hzero)
      simp only [_root_.add_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.flip_apply, _root_.zero_apply] at hrel
      have hmvf : mvfderiv 𝓘(ℝ, Vec4) (AtlasConnection.coordinateVelocity c Y) p v =
          fderiv ℝ (fun z => K z (EuclideanSpace.single b 1)) y (K y (EuclideanSpace.single a 1)) := by
        have hcomp_eq : AtlasConnection.coordinateVelocity c Y =ᶠ[𝓝 p]
            (fun z => K z (EuclideanSpace.single b 1)) ∘ (c : M → Vec4) := hcv_eq
        change mfderiv 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) (AtlasConnection.coordinateVelocity c Y) p v = _
        rw [hcomp_eq.mfderiv_eq]
        have hd_c := (contMDiffAt_of_mem_maximalAtlas hc hp_c).mdifferentiableAt (by simp)
        have hm : HasMFDerivAt 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) ((fun z => K z (EuclideanSpace.single b 1)) ∘ (c : M → Vec4)) p
            ((fderiv ℝ (fun z => K z (EuclideanSpace.single b 1)) y).comp (mfderiv 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) (c : M → Vec4) p)) := by
          have h1 : HasMFDerivAt 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) (fun z => K z (EuclideanSpace.single b 1)) (c p)
              (fderiv ℝ (fun z => K z (EuclideanSpace.single b 1)) y) := by
            rw [hcp]; exact hK_diff.hasFDerivAt.hasMFDerivAt
          exact h1.comp p hd_c.hasMFDerivAt
        rw [hm.mfderiv]
        change fderiv ℝ (fun z => K z (EuclideanSpace.single b 1)) y (mvfderiv 𝓘(ℝ, Vec4) (c : M → Vec4) p v) = _
        exact congrArg (fderiv ℝ (fun z => K z (EuclideanSpace.single b 1)) y) hv_push
      rw [hmvf]; exact eq_neg_of_add_eq_zero_left hrel
    rw [hder_term]; abel
  -- Contract the transformation law with `g̃^{ab}`!
  have hmain (k : Fin 4) :
      ∑ a : Fin 4, ∑ b : Fin 4, (gMat' (u y))⁻¹ a b *
        (AtlasChart.connectionSymbol b4 c' D p (EuclideanSpace.single a 1) (EuclideanSpace.single b 1)) k =
      (∑ a : Fin 4, B y a * chartJet (fun z => u z k) y a) -
      (∑ a : Fin 4, ∑ b : Fin 4, (gMat y)⁻¹ a b * chartJet ((fun _pd_y => chartJet (fun z => u z k) _pd_y b)) y a) := by
    have hexp_k (w : Vec4) : (J y w) k = ∑ r : Fin 4, w r * chartJet (fun z => u z k) y r := by
      have hw : w = ∑ r : Fin 4, w r • EuclideanSpace.single r (1 : ℝ) := by
        ext m; simp [EuclideanSpace.single, Pi.single_apply]
      conv_lhs => rw [hw]
      change (EuclideanSpace.proj k : Vec4 →L[ℝ] ℝ) (J y (∑ r : Fin 4, w r • EuclideanSpace.single r 1)) = _
      simp only [map_sum, map_smul, smul_eq_mul]
      refine Finset.sum_congr rfl fun r _ => ?_
      congr 1
      have hdu := (hu_sm.contDiffAt (u.open_source.mem_nhds hy)).differentiableAt (by simp)
      have hd := ((EuclideanSpace.proj k : Vec4 →L[ℝ] ℝ).hasFDerivAt.comp y hdu.hasFDerivAt).fderiv
      exact (congrArg (fun L => L (EuclideanSpace.single r 1)) hd).symm
    have h2nd (p' q' : Fin 4) :
        ((fderiv ℝ J y (EuclideanSpace.single p' 1)) (EuclideanSpace.single q' 1)) k =
          chartJet ((fun _pd_y => chartJet (fun z => u z k) _pd_y q')) y p' := by
      have hJ_diff : DifferentiableAt ℝ J y :=
        ((hu_sm.contDiffAt (u.open_source.mem_nhds hy)).fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
      have hev : (fun _pd_y => chartJet (fun z => u z k) _pd_y q') =ᶠ[𝓝 y]
          fun z => (EuclideanSpace.proj k : Vec4 →L[ℝ] ℝ) (J z (EuclideanSpace.single q' 1)) :=
        Filter.mem_of_superset (u.open_source.mem_nhds hy) fun z hz => by
          have hdu := (hu_sm.contDiffAt (u.open_source.mem_nhds hz)).differentiableAt (by simp)
          have hd := ((EuclideanSpace.proj k : Vec4 →L[ℝ] ℝ).hasFDerivAt.comp z hdu.hasFDerivAt).fderiv
          exact congrArg (fun L => L (EuclideanSpace.single q' 1)) hd
      change _ = fderiv ℝ ((fun _pd_y => chartJet (fun z => u z k) _pd_y q')) y (EuclideanSpace.single p' 1)
      rw [hev.fderiv_eq]
      have hd1 := hJ_diff.hasFDerivAt.clm_apply (hasFDerivAt_const (EuclideanSpace.single q' (1 : ℝ)) y)
      have hd := ((EuclideanSpace.proj k : Vec4 →L[ℝ] ℝ).hasFDerivAt.comp y hd1).fderiv
      change _ = fderiv ℝ (⇑(EuclideanSpace.proj k : Vec4 →L[ℝ] ℝ) ∘ fun z => J z (EuclideanSpace.single q' 1)) y (EuclideanSpace.single p' 1)
      rw [hd]; simp [ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply]
    have hbilin_Γ (v₁ v₂ : Vec4) :
        Γ p v₁ v₂ = ∑ p' : Fin 4, ∑ q' : Fin 4, (v₁ p' * v₂ q') • Γ p (EuclideanSpace.single p' 1) (EuclideanSpace.single q' 1) := by
      have hv1 : v₁ = ∑ p' : Fin 4, v₁ p' • EuclideanSpace.single p' (1 : ℝ) := by
        ext m; simp [EuclideanSpace.single, Pi.single_apply]
      have hv2 : v₂ = ∑ q' : Fin 4, v₂ q' • EuclideanSpace.single q' (1 : ℝ) := by
        ext m; simp [EuclideanSpace.single, Pi.single_apply]
      conv_lhs => rw [hv1, hv2]
      simp only [map_sum, map_smul, _root_.sum_apply, _root_.smul_apply, Finset.smul_sum, smul_smul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p' _ => Finset.sum_congr rfl fun q' _ => ?_
      rw [mul_comm]
    have hbilin_d2 (v₁ v₂ : Vec4) :
        ((fderiv ℝ J y v₁) v₂) k = ∑ p' : Fin 4, ∑ q' : Fin 4, (v₁ p' * v₂ q') * chartJet ((fun _pd_y => chartJet (fun z => u z k) _pd_y q')) y p' := by
      have hv1 : v₁ = ∑ p' : Fin 4, v₁ p' • EuclideanSpace.single p' (1 : ℝ) := by
        ext m; simp [EuclideanSpace.single, Pi.single_apply]
      have hv2 : v₂ = ∑ q' : Fin 4, v₂ q' • EuclideanSpace.single q' (1 : ℝ) := by
        ext m; simp [EuclideanSpace.single, Pi.single_apply]
      conv_lhs => rw [hv1, hv2]
      change (EuclideanSpace.proj k : Vec4 →L[ℝ] ℝ) ((fderiv ℝ J y (∑ p', v₁ p' • EuclideanSpace.single p' 1)) (∑ q', v₂ q' • EuclideanSpace.single q' 1)) = _
      simp only [map_sum, map_smul, _root_.sum_apply, _root_.smul_apply, smul_eq_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p' _ => Finset.sum_congr rfl fun q' _ => ?_
      rw [show (EuclideanSpace.proj k : Vec4 →L[ℝ] ℝ) ((fderiv ℝ J y (EuclideanSpace.single p' 1)) (EuclideanSpace.single q' 1)) =
        chartJet ((fun _pd_y => chartJet (fun z => u z k) _pd_y q')) y p' from h2nd p' q']
      ring
    have hterm (a b : Fin 4) :
        (AtlasChart.connectionSymbol b4 c' D p (EuclideanSpace.single a 1) (EuclideanSpace.single b 1)) k =
          ∑ p' : Fin 4, ∑ q' : Fin 4,
            (K y (EuclideanSpace.single a 1) p' * K y (EuclideanSpace.single b 1) q') *
              ((∑ r : Fin 4, (Γ p (EuclideanSpace.single p' 1) (EuclideanSpace.single q' 1)) r * chartJet (fun z => u z k) y r) -
                chartJet ((fun _pd_y => chartJet (fun z => u z k) _pd_y p')) y q') := by
      rw [hsym_eq b a]
      change (J y (Γ p (K y (EuclideanSpace.single a 1)) (K y (EuclideanSpace.single b 1)))) k -
        ((fderiv ℝ J y (K y (EuclideanSpace.single b 1))) (K y (EuclideanSpace.single a 1))) k = _
      rw [hbilin_Γ (K y (EuclideanSpace.single a 1)) (K y (EuclideanSpace.single b 1)),
        hbilin_d2 (K y (EuclideanSpace.single b 1)) (K y (EuclideanSpace.single a 1))]
      have hJsum : (J y (∑ p' : Fin 4, ∑ q' : Fin 4,
            (K y (EuclideanSpace.single a 1) p' * K y (EuclideanSpace.single b 1) q') •
              Γ p (EuclideanSpace.single p' 1) (EuclideanSpace.single q' 1))) k =
          ∑ p' : Fin 4, ∑ q' : Fin 4,
            (K y (EuclideanSpace.single a 1) p' * K y (EuclideanSpace.single b 1) q') *
              ∑ r : Fin 4, (Γ p (EuclideanSpace.single p' 1) (EuclideanSpace.single q' 1)) r *
                chartJet (fun z => u z k) y r := by
        have hproj : ∀ w : Vec4, (EuclideanSpace.proj k : Vec4 →L[ℝ] ℝ) (J y w) = (J y w) k := fun _ => rfl
        rw [← hproj, map_sum, map_sum]
        refine Finset.sum_congr rfl fun p' _ => ?_
        rw [map_sum, map_sum]
        refine Finset.sum_congr rfl fun q' _ => ?_
        rw [map_smul, map_smul, smul_eq_mul, hproj, hexp_k]
      rw [hJsum]
      simp only [mul_sub, Finset.sum_sub_distrib]
      congr 1
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p' _ => Finset.sum_congr rfl fun q' _ => by ring
    let T (p' q' : Fin 4) : ℝ :=
      (∑ r : Fin 4, (Γ p (EuclideanSpace.single p' 1) (EuclideanSpace.single q' 1)) r * chartJet (fun z => u z k) y r) -
        chartJet ((fun _pd_y => chartJet (fun z => u z k) _pd_y p')) y q'
    have hstep1 : ∑ a : Fin 4, ∑ b : Fin 4, (gMat' (u y))⁻¹ a b *
          (AtlasChart.connectionSymbol b4 c' D p (EuclideanSpace.single a 1) (EuclideanSpace.single b 1)) k =
        ∑ p' : Fin 4, ∑ q' : Fin 4, (gMat y)⁻¹ p' q' * T p' q' := by
      have hexp' (a b : Fin 4) :
          (gMat' (u y))⁻¹ a b *
            (AtlasChart.connectionSymbol b4 c' D p (EuclideanSpace.single a 1) (EuclideanSpace.single b 1)) k =
          ∑ p' : Fin 4, ∑ q' : Fin 4,
            ((gMat' (u y))⁻¹ a b * K y (EuclideanSpace.single a 1) p' * K y (EuclideanSpace.single b 1) q') * T p' q' := by
        rw [hterm a b, Finset.mul_sum]
        refine Finset.sum_congr rfl fun p' _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun q' _ => by ring
      simp_rw [hexp']
      calc ∑ a : Fin 4, ∑ b : Fin 4, ∑ p' : Fin 4, ∑ q' : Fin 4,
            ((gMat' (u y))⁻¹ a b * K y (EuclideanSpace.single a 1) p' * K y (EuclideanSpace.single b 1) q') * T p' q'
          = ∑ a, ∑ p', ∑ b, ∑ q', _ := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ p', ∑ a, ∑ b, ∑ q', _ := Finset.sum_comm
        _ = ∑ p', ∑ a, ∑ q', ∑ b, _ := Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ p', ∑ q', ∑ a, ∑ b, _ := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ p', ∑ q', (∑ a, ∑ b, (gMat' (u y))⁻¹ a b * K y (EuclideanSpace.single a 1) p' * K y (EuclideanSpace.single b 1) q') * T p' q' := by
            refine Finset.sum_congr rfl fun p' _ => Finset.sum_congr rfl fun q' _ => ?_
            simp_rw [Finset.sum_mul]
        _ = ∑ p', ∑ q', (gMat y)⁻¹ p' q' * T p' q' := by
            refine Finset.sum_congr rfl fun p' _ => Finset.sum_congr rfl fun q' _ => by rw [hcontract p' q']
    rw [hstep1]
    simp only [T, mul_sub, Finset.sum_sub_distrib]
    refine congrArg₂ (· - ·) ?_ ?_
    · calc ∑ p' : Fin 4, ∑ q' : Fin 4, (gMat y)⁻¹ p' q' *
            ∑ r : Fin 4, (Γ p (EuclideanSpace.single p' 1) (EuclideanSpace.single q' 1)) r * chartJet (fun z => u z k) y r
          = ∑ p', ∑ q', ∑ r, (gMat y)⁻¹ p' q' * (Γ p (EuclideanSpace.single p' 1) (EuclideanSpace.single q' 1)) r * chartJet (fun z => u z k) y r := by
            refine Finset.sum_congr rfl fun p' _ => Finset.sum_congr rfl fun q' _ => ?_
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ => by ring
        _ = ∑ p', ∑ r, ∑ q', _ := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ r, ∑ p', ∑ q', _ := Finset.sum_comm
        _ = ∑ r, B y r * chartJet (fun z => u z k) y r := by
            refine Finset.sum_congr rfl fun r _ => ?_
            simp only [B, Finset.sum_mul]
            refine Finset.sum_congr rfl fun p' _ => Finset.sum_congr rfl fun q' _ => rfl
    · have hsym_g (p' q' : Fin 4) : (gMat y)⁻¹ p' q' = (gMat y)⁻¹ q' p' := by
        have hs : (gMat y).IsSymm := metricMatInChart_symm G.toPseudoRiemannianMetric c y
        exact congrFun (congrFun (by rw [Matrix.transpose_nonsing_inv, hs.eq] : ((gMat y)⁻¹)ᵀ = (gMat y)⁻¹) q') p'
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun q' _ => Finset.sum_congr rfl fun p' _ => ?_
      rw [hsym_g p' q']
  constructor
  · intro h k; linarith [h k, hmain k]
  · intro h k; linarith [h k, hmain k]

/-- Exact pullback of a `HarmonicVacuumWaveSystem` along a smooth diffeomorphism
`u : Vec4 → Vec4` on an open set `Uy`. -/
theorem diffeo_pullback_wave {m : ℕ}
    (H : HarmonicVacuumWaveSystem m)
    {Uy : Set Vec4} (oUy : IsOpen Uy)
    {u : Vec4 → Vec4} (hu_sm : ContDiffOn ℝ ∞ u Uy)
    (hclose : ∀ y ∈ Uy, ‖fderiv ℝ u y - ContinuousLinearMap.id ℝ Vec4‖ ≤ 1 / 4)
    {w : Vec4 → EuclideanSpace ℝ (Fin m)} (hw_sm : ContDiffOn ℝ 2 w (u '' Uy))
    (_hw_dom : ∀ z ∈ u '' Uy, (z, w z) ∈ H.dom)
    (hw_eq : ∀ z ∈ u '' Uy, Analysis.HyperbolicPDE.Quasilinear.WaveEquation H.principal H.source w z) :
    let Jinv (y : Vec4) : Matrix (Fin 4) (Fin 4) ℝ := (Matrix.toEuclideanCLM (n := Fin 4) (𝕜 := ℝ)).symm (fderiv ℝ u y).inverse
    let A (z : Vec4 × EuclideanSpace ℝ (Fin m)) : Matrix (Fin 4) (Fin 4) ℝ :=
      Jinv z.1 * H.principal (u z.1, z.2) * (Jinv z.1)ᵀ
    let F (q : Vec4 × EuclideanSpace ℝ (Fin m) × (Fin 4 → EuclideanSpace ℝ (Fin m))) : EuclideanSpace ℝ (Fin m) :=
      let dw' (p : Fin 4) : EuclideanSpace ℝ (Fin m) := ∑ a : Fin 4, Jinv q.1 a p • q.2.2 a
      H.source (u q.1, q.2.1, dw') +
        ∑ c : Fin 4, (∑ a : Fin 4, ∑ b : Fin 4, A (q.1, q.2.1) a b *
          chartJet ((fun _pd_y => chartJet (fun z => u z c) _pd_y b)) q.1 a) • dw' c
    let W : Set (Vec4 × EuclideanSpace ℝ (Fin m)) := {z | z.1 ∈ Uy ∧ (u z.1, z.2) ∈ H.dom}
    IsOpen W ∧
    (∀ a b, ContDiffOn ℝ 1 (fun z => A z a b) W) ∧
    (∀ z ∈ W, (A z).IsSymm) ∧
    ContDiffOn ℝ 1 F {q | (q.1, q.2.1) ∈ W} ∧
    (∀ y ∈ Uy, Analysis.HyperbolicPDE.Quasilinear.WaveEquation A F (w ∘ u) y) := by
  intro Jinv A F W
  obtain ⟨_, hJK, hK_sm⟩ := contDiffOn_fderiv_inverse_of_close oUy hu_sm hclose
  have oW : IsOpen W := isOpen_iff_mem_nhds.2 fun ⟨y, v⟩ ⟨hy, hv⟩ => by
    have hcont : ContinuousAt (fun z : Vec4 × EuclideanSpace ℝ (Fin m) => (u z.1, z.2)) (y, v) :=
      ((hu_sm.continuousOn.continuousAt (oUy.mem_nhds hy)).comp continuousAt_fst).prodMk continuousAt_snd
    exact Filter.inter_mem ((oUy.preimage continuous_fst).mem_nhds hy) (hcont.preimage_mem_nhds (H.open_dom.mem_nhds hv))
  have hJinv_sm (a b : Fin 4) : ContDiffOn ℝ ∞ (fun y => Jinv y a b) Uy := by
    let ev : (Vec4 →L[ℝ] Vec4) →L[ℝ] ℝ :=
      (EuclideanSpace.proj a : Vec4 →L[ℝ] ℝ).comp (ContinuousLinearMap.apply ℝ Vec4 (EuclideanSpace.single b 1))
    exact ev.contDiff.comp_contDiffOn hK_sm
  have hA_sm (a b : Fin 4) : ContDiffOn ℝ 1 (fun z => A z a b) W := by
    have hproj : MapsTo (fun z : Vec4 × EuclideanSpace ℝ (Fin m) => (u z.1, z.2)) W H.dom := fun _ h => h.2
    have hP (p q : Fin 4) : ContDiffOn ℝ 1 (fun z : Vec4 × EuclideanSpace ℝ (Fin m) => H.principal (u z.1, z.2) p q) W :=
      (H.principal_smooth p q).comp ((hu_sm.of_le (by simp)).comp contDiffOn_fst (fun _ h => h.1) |>.prodMk contDiffOn_snd) hproj
    have hK (p q : Fin 4) : ContDiffOn ℝ 1 (fun z : Vec4 × EuclideanSpace ℝ (Fin m) => Jinv z.1 p q) W :=
      ((hJinv_sm p q).of_le (by simp)).comp contDiffOn_fst (fun _ h => h.1)
    have heq : (fun z => A z a b) = fun z =>
        ∑ p : Fin 4, ∑ q : Fin 4, Jinv z.1 a p * H.principal (u z.1, z.2) p q * Jinv z.1 b q := by
      funext z; simp only [A, Matrix.mul_apply, Matrix.transpose_apply, Finset.mul_sum, mul_assoc]
    rw [heq]
    exact ContDiffOn.sum fun p _ => ContDiffOn.sum fun q _ => ((hK a p).mul (hP p q)).mul (hK b q)
  have hA_sym (z : Vec4 × EuclideanSpace ℝ (Fin m)) (hz : z ∈ W) : (A z).IsSymm := by
    have hs := H.principal_symm (u z.1, z.2) hz.2
    change (Jinv z.1 * H.principal (u z.1, z.2) * (Jinv z.1)ᵀ)ᵀ = _
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hs.eq, ← Matrix.mul_assoc]
  have hF_sm : ContDiffOn ℝ 1 F {q | (q.1, q.2.1) ∈ W} := by
    let QW : Set (Vec4 × EuclideanSpace ℝ (Fin m) × (Fin 4 → EuclideanSpace ℝ (Fin m))) :=
      {q | (q.1, q.2.1) ∈ W}
    have hdw_sm (p : Fin 4) : ContDiffOn ℝ 1 (fun q : Vec4 × EuclideanSpace ℝ (Fin m) × (Fin 4 → EuclideanSpace ℝ (Fin m)) =>
        ∑ a : Fin 4, Jinv q.1 a p • q.2.2 a) QW :=
      ContDiffOn.sum fun a _ =>
        (((hJinv_sm a p).of_le (by simp)).comp contDiffOn_fst (fun _ h => h.1)).smul
          ((contDiff_apply ℝ _ a).comp (contDiff_snd.comp contDiff_snd)).contDiffOn
    have hsrc_arg : ContDiffOn ℝ 1 (fun q : Vec4 × EuclideanSpace ℝ (Fin m) × (Fin 4 → EuclideanSpace ℝ (Fin m)) =>
        (u q.1, q.2.1, fun p => ∑ a : Fin 4, Jinv q.1 a p • q.2.2 a)) QW :=
      ((hu_sm.of_le (by simp)).comp contDiff_fst.contDiffOn (fun _ h => h.1)).prodMk
        (((contDiff_fst.comp contDiff_snd).contDiffOn).prodMk (contDiffOn_pi.2 hdw_sm))
    have h1 := H.source_smooth.comp hsrc_arg (fun _ h => h.2)
    have hd2_sm (c a b : Fin 4) : ContDiffOn ℝ 1 (fun y => chartJet ((fun _pd_y => chartJet (fun z => u z c) _pd_y b)) y a) Uy := by
      have hc : ContDiffOn ℝ ∞ (fun z => u z c) Uy := (EuclideanSpace.proj c : Vec4 →L[ℝ] ℝ).contDiff.comp_contDiffOn hu_sm
      have h1' : ContDiffOn ℝ ∞ ((fun _pd_y => chartJet (fun z => u z c) _pd_y b)) Uy := fun y hy =>
        ((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single b 1)).contDiff.contDiffAt.comp y
          ((hc.contDiffAt (oUy.mem_nhds hy)).fderiv_right (by simp))).contDiffWithinAt
      have h2' : ContDiffOn ℝ ∞ ((fun _pd_y => chartJet ((fun _pd_y => chartJet (fun z => u z c) _pd_y b)) _pd_y a)) Uy := fun y hy =>
        ((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single a 1)).contDiff.contDiffAt.comp y
          ((h1'.contDiffAt (oUy.mem_nhds hy)).fderiv_right (by simp))).contDiffWithinAt
      exact h2'.of_le (by simp)
    have h2 : ContDiffOn ℝ 1 (fun q : Vec4 × EuclideanSpace ℝ (Fin m) × (Fin 4 → EuclideanSpace ℝ (Fin m)) =>
        ∑ c : Fin 4, (∑ a : Fin 4, ∑ b : Fin 4, A (q.1, q.2.1) a b *
          chartJet ((fun _pd_y => chartJet (fun z => u z c) _pd_y b)) q.1 a) • (∑ a : Fin 4, Jinv q.1 a c • q.2.2 a)) QW :=
      ContDiffOn.sum fun c _ =>
        (ContDiffOn.sum fun a _ => ContDiffOn.sum fun b _ =>
          ((hA_sm a b).comp (contDiffOn_fst.prodMk (contDiff_fst.comp contDiff_snd).contDiffOn)
            (fun _ h => h)).mul ((hd2_sm c a b).comp contDiffOn_fst (fun _ h => h.1))).smul (hdw_sm c)
    exact h1.add h2
  refine ⟨oW, hA_sm, hA_sym, hF_sm, fun y hy => ?_⟩
  -- Pointwise chain rule for `w ∘ u` at `y ∈ Uy`.
  have hmem_im : u y ∈ u '' Uy := mem_image_of_mem u hy
  have hdu := (hu_sm.contDiffAt (oUy.mem_nhds hy)).differentiableAt (by simp)
  have oIm : IsOpen (u '' Uy) := by
    -- Openness follows from `ball_subset_image_of_fderiv_close`.
    rw [Metric.isOpen_iff]; rintro _ ⟨z, hz, rfl⟩
    obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.1 oUy z hz
    have hsub' : Metric.closedBall z (r / 2) ⊆ Uy := (Metric.closedBall_subset_ball (by linarith)).trans hsub
    refine ⟨r / 4, by linarith, ?_⟩
    have hb := ball_subset_image_of_fderiv_close (p := z) (r := r / 2) (by linarith)
      (fun x hx => (hu_sm.contDiffAt (oUy.mem_nhds (hsub' hx))).differentiableAt (by simp))
      (fun x hx => hclose x (hsub' hx))
    have hdiv : (r / 2) / 2 = r / 4 := by ring
    rw [hdiv] at hb
    exact hb.trans (image_mono (Metric.ball_subset_closedBall.trans hsub'))
  have hdw (z : Vec4) (hz : z ∈ Uy) : DifferentiableAt ℝ w (u z) :=
    (hw_sm.contDiffAt (oIm.mem_nhds (mem_image_of_mem u hz))).differentiableAt (by norm_num)
  have hjet_eq (p : Fin 4) :
      ∑ a : Fin 4, Jinv y a p • Analysis.HyperbolicPDE.Quasilinear.chartJet (w ∘ u) y a =
        Analysis.HyperbolicPDE.Quasilinear.chartJet w (u y) p := by
    have hcomp := (hdw y hy).hasFDerivAt.comp y hdu.hasFDerivAt
    have hvec (a : Fin 4) : Analysis.HyperbolicPDE.Quasilinear.chartJet (w ∘ u) y a =
        fderiv ℝ w (u y) (fderiv ℝ u y (EuclideanSpace.single a 1)) := by
      change fderiv ℝ (w ∘ u) y (EuclideanSpace.single a 1) = _; rw [hcomp.fderiv]; rfl
    simp_rw [hvec, ← map_smul, ← map_sum]
    have hsum : fderiv ℝ u y (∑ a : Fin 4, Jinv y a p • EuclideanSpace.single a (1 : ℝ)) =
        EuclideanSpace.single p (1 : ℝ) := by
      have heq_v : ∑ a : Fin 4, Jinv y a p • EuclideanSpace.single a (1 : ℝ) =
          (fderiv ℝ u y).inverse (EuclideanSpace.single p 1) := by
        ext r
        change (∑ a : Fin 4, Jinv y a p • EuclideanSpace.single a (1 : ℝ)).ofLp r = _
        simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
          Jinv, toEuclideanCLM_symm_entry]
        have hs (a : Fin 4) : (EuclideanSpace.single a (1 : ℝ)).ofLp r = if r = a then 1 else 0 := by
          change (Pi.single a (1 : ℝ) : Fin 4 → ℝ) r = if r = a then 1 else 0
          exact Pi.single_apply a (1 : ℝ) r
        simp_rw [hs, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
      rw [heq_v, (hJK y hy _).1]
    rw [hsum]; rfl
  intro k
  have hwk_sm : ContDiffAt ℝ 2 (fun z => w z k) (u y) :=
    (EuclideanSpace.proj k : EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ).contDiff.contDiffAt.comp (u y)
      (hw_sm.contDiffAt (oIm.mem_nhds hmem_im))
  have hpd1_ev (b : Fin 4) : (fun _pd_y => chartJet (fun z => (w ∘ u) z k) _pd_y b) =ᶠ[𝓝 y]
      fun z => ∑ q : Fin 4, chartJet (fun z' => u z' q) z b * chartJet (fun z' => w z' k) (u z) q :=
    Filter.mem_of_superset (oUy.mem_nhds hy) fun z hz => by
      have hduz := (hu_sm.contDiffAt (oUy.mem_nhds hz)).differentiableAt (by simp)
      have hdwz : DifferentiableAt ℝ (fun z' => w z' k) (u z) :=
        (EuclideanSpace.proj k : EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ).differentiableAt.comp (u z) (hdw z hz)
      have hc := (hdwz.hasFDerivAt.comp z hduz.hasFDerivAt).fderiv
      change fderiv ℝ ((fun z' => w z' k) ∘ u) z (EuclideanSpace.single b 1) = _
      rw [hc, ContinuousLinearMap.comp_apply]
      have hexp : fderiv ℝ u z (EuclideanSpace.single b 1) =
          ∑ q : Fin 4, (fderiv ℝ u z (EuclideanSpace.single b 1) q) • EuclideanSpace.single q (1 : ℝ) := by
        ext r; simp [EuclideanSpace.single, Pi.single_apply]
      conv_lhs => rw [hexp]
      simp only [map_sum, map_smul, smul_eq_mul]
      refine Finset.sum_congr rfl fun q _ => ?_
      congr 1
      have hq := ((EuclideanSpace.proj q : Vec4 →L[ℝ] ℝ).hasFDerivAt.comp z hduz.hasFDerivAt).fderiv
      exact (congrArg (fun L => L (EuclideanSpace.single b 1)) hq).symm
  have hpd2 (a b : Fin 4) :
      chartJet ((fun _pd_y => chartJet (fun z => (w ∘ u) z k) _pd_y b)) y a =
        (∑ p : Fin 4, ∑ q : Fin 4,
          chartJet (fun z => u z p) y a * chartJet (fun z => u z q) y b *
            chartJet ((fun _pd_y => chartJet (fun z => w z k) _pd_y q)) (u y) p) +
        (∑ c : Fin 4, chartJet ((fun _pd_y => chartJet (fun z => u z c) _pd_y b)) y a *
          chartJet (fun z => w z k) (u y) c) := by
    change fderiv ℝ ((fun _pd_y => chartJet (fun z => (w ∘ u) z k) _pd_y b)) y (EuclideanSpace.single a 1) = _
    rw [(hpd1_ev b).fderiv_eq]
    have hduq (q : Fin 4) : DifferentiableAt ℝ ((fun _pd_y => chartJet (fun z' => u z' q) _pd_y b)) y := by
      have hc : ContDiffAt ℝ ∞ (fun z' => u z' q) y :=
        (EuclideanSpace.proj q : Vec4 →L[ℝ] ℝ).contDiff.contDiffAt.comp y (hu_sm.contDiffAt (oUy.mem_nhds hy))
      exact ((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single b 1)).contDiff.contDiffAt.comp y
        (hc.fderiv_right (m := 1) (by norm_num))).differentiableAt (by norm_num)
    have hdwq (q : Fin 4) : DifferentiableAt ℝ ((fun _pd_y => chartJet (fun z' => w z' k) _pd_y q)) (u y) := by
      have hf1 : ContDiffAt ℝ 1 (fderiv ℝ (fun z' => w z' k)) (u y) :=
        hwk_sm.fderiv_right (m := 1) (by norm_num)
      have hfd1 : DifferentiableAt ℝ (fderiv ℝ (fun z' => w z' k)) (u y) :=
        hf1.differentiableAt (by norm_num)
      exact (hfd1.hasFDerivAt.clm_apply (hasFDerivAt_const (EuclideanSpace.single q (1 : ℝ)) (u y))).differentiableAt
    have hsum_fd := HasFDerivAt.fun_sum fun q (_ : q ∈ Finset.univ) =>
      (hduq q).hasFDerivAt.mul ((hdwq q).hasFDerivAt.comp y hdu.hasFDerivAt)
    have hfd_eq := hsum_fd.fderiv
    simp only [Pi.mul_apply, Function.comp_def] at hfd_eq
    rw [hfd_eq]
    simp only [_root_.sum_apply, _root_.add_apply, _root_.smul_apply,
      ContinuousLinearMap.comp_apply, smul_eq_mul]
    rw [Finset.sum_add_distrib]
    refine congrArg₂ (· + ·) ?_ (Finset.sum_congr rfl fun c _ => mul_comm _ _)
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun q _ => ?_
    have hexp : fderiv ℝ u y (EuclideanSpace.single a 1) =
        ∑ p : Fin 4, chartJet (fun z => u z p) y a • EuclideanSpace.single p (1 : ℝ) := by
      ext r
      have hr : (∑ p : Fin 4, chartJet (fun z => u z p) y a • EuclideanSpace.single p (1 : ℝ)).ofLp r =
          chartJet (fun z => u z r) y a := by
        simp [WithLp.ofLp_sum, EuclideanSpace.single, Pi.single_apply]
      rw [hr]
      have hq := ((EuclideanSpace.proj r : Vec4 →L[ℝ] ℝ).hasFDerivAt.comp y hdu.hasFDerivAt).fderiv
      exact (congrArg (fun L => L (EuclideanSpace.single a 1)) hq).symm
    rw [hexp]
    simp only [map_sum, map_smul, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun p _ => by
      change chartJet (fun z => u z q) y b * (chartJet (fun z => u z p) y a * chartJet ((fun _pd_y => chartJet (fun z => w z k) _pd_y q)) (u y) p) =
        chartJet (fun z => u z p) y a * chartJet (fun z => u z q) y b * chartJet ((fun _pd_y => chartJet (fun z => w z k) _pd_y q)) (u y) p
      ring
  have hcontract_J (p q : Fin 4) :
      ∑ a : Fin 4, ∑ b : Fin 4, A (y, (w ∘ u) y) a b *
        (chartJet (fun z => u z p) y a * chartJet (fun z => u z q) y b) =
      H.principal (u y, w (u y)) p q := by
    have hJM : (Matrix.toEuclideanCLM (n := Fin 4) (𝕜 := ℝ)).symm (fderiv ℝ u y) * Jinv y = 1 := by
      rw [show Jinv y = (Matrix.toEuclideanCLM (n := Fin 4) (𝕜 := ℝ)).symm (fderiv ℝ u y).inverse from rfl, ← map_mul]
      have : fderiv ℝ u y * (fderiv ℝ u y).inverse = 1 :=
        ContinuousLinearMap.ext fun v => (hJK y hy v).1
      rw [this, map_one]
    have hMt : (Jinv y)ᵀ * ((Matrix.toEuclideanCLM (n := Fin 4) (𝕜 := ℝ)).symm (fderiv ℝ u y))ᵀ = 1 := by
      rw [← Matrix.transpose_mul, hJM, Matrix.transpose_one]
    have hmat_id : (Matrix.toEuclideanCLM (n := Fin 4) (𝕜 := ℝ)).symm (fderiv ℝ u y) * A (y, (w ∘ u) y) * ((Matrix.toEuclideanCLM (n := Fin 4) (𝕜 := ℝ)).symm (fderiv ℝ u y))ᵀ =
        H.principal (u y, w (u y)) := by
      dsimp only [A, Function.comp_apply]
      calc _ = ((Matrix.toEuclideanCLM (n := Fin 4) (𝕜 := ℝ)).symm (fderiv ℝ u y) * Jinv y) * H.principal (u y, w (u y)) * ((Jinv y)ᵀ * ((Matrix.toEuclideanCLM (n := Fin 4) (𝕜 := ℝ)).symm (fderiv ℝ u y))ᵀ) := by
            simp only [Matrix.mul_assoc]
        _ = _ := by rw [hJM, hMt, Matrix.one_mul, Matrix.mul_one]
    have hpd_u (r s : Fin 4) : chartJet (fun z => u z r) y s = (Matrix.toEuclideanCLM (n := Fin 4) (𝕜 := ℝ)).symm (fderiv ℝ u y) r s := by
      have hr := ((EuclideanSpace.proj r : Vec4 →L[ℝ] ℝ).hasFDerivAt.comp y hdu.hasFDerivAt).fderiv
      exact congrArg (fun L => L (EuclideanSpace.single s 1)) hr
    rw [← hmat_id]
    simp_rw [hpd_u]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => by ring
  change ∑ a : Fin 4, ∑ b : Fin 4, A (y, (w ∘ u) y) a b *
    chartJet ((fun _pd_y => chartJet (fun z => (w ∘ u) z k) _pd_y b)) y a = (F (y, (w ∘ u) y, _)) k
  simp_rw [hpd2, mul_add, Finset.sum_add_distrib]
  have hpart1 : ∑ a : Fin 4, ∑ b : Fin 4, ∑ p : Fin 4, ∑ q : Fin 4,
        A (y, (w ∘ u) y) a b * (chartJet (fun z => u z p) y a * chartJet (fun z => u z q) y b *
          chartJet ((fun _pd_y => chartJet (fun z => w z k) _pd_y q)) (u y) p) =
      ∑ p : Fin 4, ∑ q : Fin 4, H.principal (u y, w (u y)) p q *
        chartJet ((fun _pd_y => chartJet (fun z => w z k) _pd_y q)) (u y) p := by
    trans ∑ p, ∑ q, (∑ a, ∑ b, A (y, (w ∘ u) y) a b *
        (chartJet (fun z => u z p) y a * chartJet (fun z => u z q) y b)) *
        chartJet ((fun _pd_y => chartJet (fun z => w z k) _pd_y q)) (u y) p
    · simp_rw [Finset.sum_mul]
      calc ∑ a : Fin 4, ∑ b : Fin 4, ∑ p : Fin 4, ∑ q : Fin 4,
            A (y, (w ∘ u) y) a b * (chartJet (fun z => u z p) y a * chartJet (fun z => u z q) y b *
              chartJet ((fun _pd_y => chartJet (fun z => w z k) _pd_y q)) (u y) p)
          = ∑ a, ∑ p, ∑ b, ∑ q, _ := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ p, ∑ a, ∑ b, ∑ q, _ := Finset.sum_comm
        _ = ∑ p, ∑ a, ∑ q, ∑ b, _ := Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ p, ∑ q, ∑ a, ∑ b, _ := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ p, ∑ q, ∑ a, ∑ b,
            A (y, (w ∘ u) y) a b * (chartJet (fun z => u z p) y a * chartJet (fun z => u z q) y b) *
              chartJet ((fun _pd_y => chartJet (fun z => w z k) _pd_y q)) (u y) p :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
            Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    · refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by rw [hcontract_J p q]
  simp_rw [Finset.mul_sum]
  rw [show (∑ a, ∑ b, ∑ p, ∑ q, A (y, (w ∘ u) y) a b *
      (chartJet (fun z => u z p) y a * chartJet (fun z => u z q) y b *
        chartJet ((fun _pd_y => chartJet (fun z => w z k) _pd_y q)) (u y) p)) = _ from hpart1]
  have hwk_eq := hw_eq (u y) hmem_im k
  change ∑ p, ∑ q, H.principal (u y, w (u y)) p q * chartJet ((fun _pd_y => chartJet (fun z => w z k) _pd_y q)) (u y) p =
    (H.source (u y, w (u y), Analysis.HyperbolicPDE.Quasilinear.chartJet w (u y))) k at hwk_eq
  rw [hwk_eq]
  have hF_eval : (F (y, (w ∘ u) y, Analysis.HyperbolicPDE.Quasilinear.chartJet (w ∘ u) y)) k =
      (H.source (u y, w (u y), Analysis.HyperbolicPDE.Quasilinear.chartJet w (u y))) k +
      ∑ c : Fin 4, (∑ a : Fin 4, ∑ b : Fin 4, A (y, (w ∘ u) y) a b *
        chartJet ((fun _pd_y => chartJet (fun z => u z c) _pd_y b)) y a) * chartJet (fun z => w z k) (u y) c := by
    have hjs : (fun p => ∑ a : Fin 4, Jinv y a p • Analysis.HyperbolicPDE.Quasilinear.chartJet (w ∘ u) y a) =
        Analysis.HyperbolicPDE.Quasilinear.chartJet w (u y) := funext hjet_eq
    change (H.source (u y, w (u y), fun p => ∑ a, Jinv y a p • _) +
      ∑ c, (∑ a, ∑ b, A (y, (w ∘ u) y) a b * chartJet ((fun _pd_y => chartJet (fun z => u z c) _pd_y b)) y a) •
        (∑ a, Jinv y a c • _)) k = _
    simp_rw [hjet_eq]
    rw [PiLp.add_apply, WithLp.ofLp_sum, Finset.sum_apply]
    congr 1; refine Finset.sum_congr rfl fun c _ => ?_
    rw [PiLp.smul_apply, smul_eq_mul]; congr 1
    have hd := ((EuclideanSpace.proj k : EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ).hasFDerivAt.comp (u y) (hdw y hy).hasFDerivAt).fderiv
    exact (congrArg (fun L => L (EuclideanSpace.single c 1)) hd).symm
  rw [hF_eval]; congr 1
  calc ∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4,
        A (y, (w ∘ u) y) a b * (chartJet ((fun _pd_y => chartJet (fun z => u z c) _pd_y b)) y a * chartJet (fun z => w z k) (u y) c)
      = ∑ a : Fin 4, ∑ c : Fin 4, ∑ b : Fin 4,
        A (y, (w ∘ u) y) a b * (chartJet ((fun _pd_y => chartJet (fun z => u z c) _pd_y b)) y a * chartJet (fun z => w z k) (u y) c) :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ c : Fin 4, ∑ a : Fin 4, ∑ b : Fin 4,
        A (y, (w ∘ u) y) a b * (chartJet ((fun _pd_y => chartJet (fun z => u z c) _pd_y b)) y a * chartJet (fun z => w z k) (u y) c) :=
        Finset.sum_comm
    _ = ∑ c : Fin 4, (∑ a : Fin 4, ∑ b : Fin 4,
        A (y, (w ∘ u) y) a b * chartJet ((fun _pd_y => chartJet (fun z => u z c) _pd_y b)) y a) * chartJet (fun z => w z k) (u y) c := by
        refine Finset.sum_congr rfl fun c _ => ?_
        simp_rw [Finset.sum_mul, mul_assoc]

end

end TruthMines.Core.Geometry.Lorentzian.MGHD
