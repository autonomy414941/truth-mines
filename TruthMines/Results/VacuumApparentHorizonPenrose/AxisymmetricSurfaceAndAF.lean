module

public import TruthMines.Results.VacuumApparentHorizonPenrose.AxisymmetricLift

/-!
# Axisymmetric Surface Curvature, Trace, `BoundingSurfaceP3`, and Asymptotically Flat Ends

Building on `AxisymmetricLift.lean`, this module establishes:

1. Exact 1D reduction formulas for `meanCurvature3`, `surfaceTrace3`, and `futureOuterExpansion3`
   on round spheres (`roundSphereDefiningFn3 R`) and on general smooth axisymmetric surfaces
   `axisymmetricDefiningFn c_scale r f x = isoRhoOfRadius c_scale r ‖x‖ - f (x 2 / ‖x‖)`.
2. The `BoundingSurfaceP3` constructor `axisymmetricBoundingSurfaceP3` for smooth profiles `f` on
   `(-9/8, 9/8)` together with finiteness of 2D Hausdorff measure `(μHE[2]) S.carrier ≠ ⊤` via
   Lipschitz radial parameterization over `Metric.sphere 0 1`.
3. The complete two-ended asymptotically flat initial-data constructor
   `isCompleteTwoEndedAFVacuumData3_axisymmetric` establishing `IsCompleteTwoEndedAFVacuumData3`
   with `P_ADM = 0` and `E_ADM = m_ADM`.
-/

@[expose] public section

noncomputable section

open Finset Filter MeasureTheory Measure Matrix Set
open scoped ContDiff ENNReal Real Topology

namespace TruthMines.VacuumApparentHorizonPenrose

open TruthMines.VacuumTrappedSurfaces

/-! ### 1. Round-sphere mean curvature, tangential trace, and future outer expansion -/

private lemma axK3_div_Q3 (c_scale : ℝ) (r d q0 B S : ℝ → ℝ)
    {x : Vec3} (hx : x ≠ 0) (i j : Fin 3) :
    axisymmetricK3 c_scale r d q0 B S x i j =
      ((r (isoRhoOfRadius c_scale r ‖x‖)) ^ 2 *
        (axK0 (d (isoRhoOfRadius c_scale r ‖x‖)) (q0 (isoRhoOfRadius c_scale r ‖x‖))
            (S (isoRhoOfRadius c_scale r ‖x‖)) * (if i = j then 1 else 0) * (radSqP3 x) ^ 2 +
         axK1 (d (isoRhoOfRadius c_scale r ‖x‖)) (S (isoRhoOfRadius c_scale r ‖x‖)) *
            (x 2) ^ 2 * (if i = j then 1 else 0) * radSqP3 x +
         axK2 (d (isoRhoOfRadius c_scale r ‖x‖)) (q0 (isoRhoOfRadius c_scale r ‖x‖))
            (B (isoRhoOfRadius c_scale r ‖x‖)) (S (isoRhoOfRadius c_scale r ‖x‖)) *
            x i * x j * radSqP3 x +
         axK3 (d (isoRhoOfRadius c_scale r ‖x‖)) (B (isoRhoOfRadius c_scale r ‖x‖))
            (S (isoRhoOfRadius c_scale r ‖x‖)) * (x 2) ^ 2 * x i * x j +
         axK4 (d (isoRhoOfRadius c_scale r ‖x‖)) (S (isoRhoOfRadius c_scale r ‖x‖)) *
            ((if i = 2 then 1 else 0) * (if j = 2 then 1 else 0)) * (radSqP3 x) ^ 2 +
         axK5 (d (isoRhoOfRadius c_scale r ‖x‖)) (B (isoRhoOfRadius c_scale r ‖x‖))
            (S (isoRhoOfRadius c_scale r ‖x‖)) * x 2 *
            (x i * (if j = 2 then 1 else 0) + x j * (if i = 2 then 1 else 0)) *
            radSqP3 x)) / (radSqP3 x) ^ 3 := by
  have hQ : radSqP3 x ≠ 0 := (radSqP3_pos hx).ne'
  unfold axisymmetricK3
  simp only [Matrix.of_apply]
  field_simp [hQ]

lemma meanCurvature3_axisymmetric_roundSphere {c_scale : ℝ} (hc : 0 < c_scale)
    {r rp : ℝ → ℝ} (hr : IsAdmissibleRadialProfile r)
    (hdr : ∀ ρ : ℝ, HasDerivAt r (rp ρ) ρ) (R : ℝ) {x : Vec3} (hx : x ≠ 0) :
    meanCurvature3 (axisymmetricG3 c_scale r) (roundSphereDefiningFn3 R) x =
      2 * rp (isoRhoOfRadius c_scale r ‖x‖) / r (isoRhoOfRadius c_scale r ‖x‖) := by
  have hu : 0 < ‖x‖ := norm_pos_iff.mpr hx
  let ρ := isoRhoOfRadius c_scale r ‖x‖
  have hr_pos : 0 < r ρ := hr.pos ρ
  have hΦ_pos : 0 < axisymmetricConformalFactor c_scale r ‖x‖ :=
    axisymmetricConformalFactor_pos hr hu
  have hdΦ : DifferentiableAt ℝ (axisymmetricConformalFactor c_scale r) ‖x‖ :=
    (hasDerivAt_axisymmetricConformalFactor hc hr hdr hu).differentiableAt
  unfold axisymmetricG3
  rw [meanCurvature3_conformal_roundSphere R hx hΦ_pos hdΦ,
    deriv_axisymmetricConformalFactor hc hr hdr hu]
  unfold axisymmetricConformalFactor
  have hsqrt : Real.sqrt ((r ρ / ‖x‖) ^ 2) = r ρ / ‖x‖ :=
    Real.sqrt_sq (div_pos hr_pos hu).le
  dsimp only [ρ] at hsqrt hr_pos
  rw [hsqrt]
  field_simp [hu.ne', hr_pos.ne']
  ring

lemma surfaceTrace3_axisymmetric_roundSphere (c_scale : ℝ)
    {r : ℝ → ℝ} (hr : IsAdmissibleRadialProfile r) (d q0 B S : ℝ → ℝ)
    (R : ℝ) {x : Vec3} (hx : x ≠ 0) :
    surfaceTrace3 (axisymmetricG3 c_scale r) (axisymmetricK3 c_scale r d q0 B S)
      (roundSphereDefiningFn3 R) x =
      q0 (isoRhoOfRadius c_scale r ‖x‖) +
        d (isoRhoOfRadius c_scale r ‖x‖) * (x 2 / ‖x‖) ^ 2 := by
  have hu : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hQ : 0 < radSqP3 x := radSqP3_pos hx
  have hr_pos : 0 < r (isoRhoOfRadius c_scale r ‖x‖) := hr.pos _
  have hΦ_pos : 0 < axisymmetricConformalFactor c_scale r ‖x‖ :=
    axisymmetricConformalFactor_pos hr hu
  have hegrad : euclidGradNorm3 (roundSphereDefiningFn3 R) x = 2 * ‖x‖ := by
    unfold euclidGradNorm3 roundSphereDefiningFn3
    simp_rw [pderiv3_norm_sq_sub]
    have hnorm2 : ‖x‖ ^ 2 = (x 0) ^ 2 + (x 1) ^ 2 + (x 2) ^ 2 := norm_sq_eq_sum_fin3 x
    have hsum : (∑ i : Fin 3, (2 * x i) ^ 2) = (2 * ‖x‖) ^ 2 := by
      rw [Fin.sum_univ_three]; linear_combination 4 * hnorm2.symm
    rw [hsum, Real.sqrt_sq (by positivity)]
  have hggrad : gradNorm3 (axisymmetricG3 c_scale r) (roundSphereDefiningFn3 R) x =
      2 * (‖x‖ ^ 2 / r (isoRhoOfRadius c_scale r ‖x‖)) := by
    unfold axisymmetricG3
    rw [gradNorm3_conformalMetric3 hΦ_pos, hegrad]
    unfold axisymmetricConformalFactor
    rw [Real.sqrt_sq (div_pos hr_pos hu).le]
    field_simp [hu.ne', hr_pos.ne']
  unfold surfaceTrace3 tangentialProj3 unitNormal3
  rw [hggrad]
  unfold axisymmetricG3 roundSphereDefiningFn3
  simp_rw [conformalMetric3_inv_apply hΦ_pos.ne', pderiv3_norm_sq_sub,
    axisymmetricConformalFactor_norm_eq, axK3_div_Q3 c_scale r d q0 B S hx]
  unfold axK0 axK1 axK2 axK3 axK4 axK5 axA0 axA2
  have hQ_norm : ‖x‖ ^ 2 = radSqP3 x := (radSqP3_eq_norm_sq x).symm
  simp only [Fin.sum_univ_three, Fin.isValue, Fin.reduceEq, ↓reduceIte,
    zero_mul, mul_zero, add_zero, zero_add]
  field_simp [hu.ne', hQ.ne', hr_pos.ne']
  rw [show ‖x‖ ^ 4 = (‖x‖ ^ 2) ^ 2 by ring, hQ_norm]
  unfold radSqP3
  ring

lemma futureOuterExpansion3_axisymmetric_roundSphere {c_scale : ℝ} (hc : 0 < c_scale)
    {r rp : ℝ → ℝ} (hr : IsAdmissibleRadialProfile r)
    (hdr : ∀ ρ : ℝ, HasDerivAt r (rp ρ) ρ) (d q0 B S : ℝ → ℝ)
    (R : ℝ) {x : Vec3} (hx : x ≠ 0) :
    futureOuterExpansion3 (axisymmetricG3 c_scale r) (axisymmetricK3 c_scale r d q0 B S)
      (roundSphereDefiningFn3 R) x =
      2 * rp (isoRhoOfRadius c_scale r ‖x‖) / r (isoRhoOfRadius c_scale r ‖x‖) +
        q0 (isoRhoOfRadius c_scale r ‖x‖) +
        d (isoRhoOfRadius c_scale r ‖x‖) * (x 2 / ‖x‖) ^ 2 := by
  unfold futureOuterExpansion3
  rw [meanCurvature3_axisymmetric_roundSphere hc hr hdr R hx,
    surfaceTrace3_axisymmetric_roundSphere c_scale hr d q0 B S R hx]
  ring

lemma futureOuterExpansion3_axisymmetric_roundSphere_ge {c_scale : ℝ} (hc : 0 < c_scale)
    {r rp : ℝ → ℝ} (hr : IsAdmissibleRadialProfile r)
    (hdr : ∀ ρ : ℝ, HasDerivAt r (rp ρ) ρ) (d q0 B S : ℝ → ℝ)
    (R : ℝ) {x : Vec3} (hx : x ≠ 0) :
    2 * rp (isoRhoOfRadius c_scale r ‖x‖) / r (isoRhoOfRadius c_scale r ‖x‖) +
      q0 (isoRhoOfRadius c_scale r ‖x‖) +
      min 0 (d (isoRhoOfRadius c_scale r ‖x‖)) ≤
      futureOuterExpansion3 (axisymmetricG3 c_scale r) (axisymmetricK3 c_scale r d q0 B S)
        (roundSphereDefiningFn3 R) x := by
  rw [futureOuterExpansion3_axisymmetric_roundSphere hc hr hdr d q0 B S R hx]
  have hu : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hmu_nn : 0 ≤ (x 2 / ‖x‖) ^ 2 := sq_nonneg _
  have hmu_le : (x 2 / ‖x‖) ^ 2 ≤ 1 := by
    have habs : |x 2| / ‖x‖ ≤ 1 := (div_le_one hu).mpr (abs_coord_le_norm3 x 2)
    have hsq := pow_le_pow_left₀ (by positivity) habs 2
    simpa [div_pow, sq_abs] using hsq
  rcases le_or_gt 0 (d (isoRhoOfRadius c_scale r ‖x‖)) with hd_nn | hd_neg
  · rw [min_eq_left hd_nn]
    nlinarith [mul_nonneg hd_nn hmu_nn]
  · rw [min_eq_right hd_neg.le]
    nlinarith

/-! ### 2. Axisymmetric surface `F(x) = ρ(‖x‖) - f(x_2 / ‖x‖)` 1D curvature and trace formulas -/

/-- Polar cosine coordinate `μ(x) = x_2 / ‖x‖ ∈ [-1, 1]` on `ℝ³ \ {0}`. -/
def polarCos3 (x : Vec3) : ℝ :=
  x 2 / ‖x‖

/-- Axisymmetric level-set defining function `F(x) = ρ(‖x‖) - f(x_2 / ‖x‖)` on `ℝ³ \ {0}`
(with sentinel value `-1` at `x = 0` so `F(x) = 0 → x ≠ 0`). -/
def axisymmetricDefiningFn (c_scale : ℝ) (r f : ℝ → ℝ) (x : Vec3) : ℝ :=
  if x = 0 then -1 else isoRhoOfRadius c_scale r ‖x‖ - f (polarCos3 x)

lemma axisymmetricDefiningFn_of_ne_zero (c_scale : ℝ) (r f : ℝ → ℝ) {x : Vec3} (hx : x ≠ 0) :
    axisymmetricDefiningFn c_scale r f x =
      isoRhoOfRadius c_scale r ‖x‖ - f (polarCos3 x) := by
  simp [axisymmetricDefiningFn, hx]

lemma axisymmetricDefiningFn_zero (c_scale : ℝ) (r f : ℝ → ℝ) :
    axisymmetricDefiningFn c_scale r f 0 = -1 := by
  simp [axisymmetricDefiningFn]

lemma abs_polarCos3_le_one {x : Vec3} (hx : x ≠ 0) : |polarCos3 x| ≤ 1 := by
  unfold polarCos3
  rw [abs_div, abs_of_pos (norm_pos_iff.mpr hx)]
  exact (div_le_one (norm_pos_iff.mpr hx)).mpr (abs_coord_le_norm3 x 2)

lemma polarCos3_mem_Icc {x : Vec3} (hx : x ≠ 0) : polarCos3 x ∈ Icc (-1 : ℝ) 1 :=
  abs_le.mp (abs_polarCos3_le_one hx)

lemma polarCos3_mem_Ioo_nine_eighths {x : Vec3} (hx : x ≠ 0) :
    polarCos3 x ∈ Ioo (-9 / 8 : ℝ) (9 / 8) := by
  have h := polarCos3_mem_Icc hx
  exact ⟨by linarith [h.1], by linarith [h.2]⟩

lemma contDiffOn_polarCos3 {n : WithTop ℕ∞} :
    ContDiffOn ℝ n polarCos3 puncturedSpace3 :=
  ((coordCLM3 2).contDiff.contDiffOn.of_le le_top).div contDiffOn_norm3
    fun _ hx => norm_ne_zero_iff.mpr hx

lemma contDiffAt_polarCos3 {n : WithTop ℕ∞} {x : Vec3} (hx : x ≠ 0) :
    ContDiffAt ℝ n polarCos3 x :=
  contDiffOn_polarCos3.contDiffAt (isOpen_puncturedSpace3.mem_nhds hx)

lemma differentiableAt_polarCos3 {x : Vec3} (hx : x ≠ 0) :
    DifferentiableAt ℝ polarCos3 x :=
  (contDiffAt_polarCos3 (n := 2) hx).differentiableAt (by norm_num)

lemma pderiv3_polarCos3 (a : Fin 3) {x : Vec3} (hx : x ≠ 0) :
    pderiv3 a polarCos3 x =
      ((if (2 : Fin 3) = a then 1 else 0) * ‖x‖ ^ 2 - x 2 * x a) / ‖x‖ ^ 3 := by
  have hu : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hd_inv : HasDerivAt (fun u : ℝ => u⁻¹) (-(‖x‖ ^ 2)⁻¹) ‖x‖ :=
    hasDerivAt_inv hu.ne'
  have hd_inv_norm : DifferentiableAt ℝ (fun z : Vec3 => (‖z‖)⁻¹) x :=
    hd_inv.differentiableAt.comp x (differentiableAt_norm3 hx)
  have hdz2 := (hasFDerivAt_coord3 2 x).differentiableAt
  have hrw : polarCos3 = fun z : Vec3 => z 2 * (‖z‖)⁻¹ := by
    ext z; simp [polarCos3, div_eq_mul_inv]
  rw [hrw, pderiv3_mul hdz2 hd_inv_norm a, pderiv3_coord a 2 x,
    pderiv3_comp_scalar a hd_inv (differentiableAt_norm3 hx), pderiv3_norm3 a hx]
  field_simp [hu.ne']
  ring

lemma contDiffOn_axisymmetricDefiningFn {c_scale : ℝ} (hc : 0 < c_scale)
    {r f : ℝ → ℝ} (hr : IsAdmissibleRadialProfile r) {n : ℕ∞}
    (hf : ContDiffOn ℝ n f (Ioo (-9 / 8) (9 / 8))) :
    ContDiffOn ℝ n (axisymmetricDefiningFn c_scale r f) puncturedSpace3 := by
  have h1 : ContDiffOn ℝ n (fun x : Vec3 => isoRhoOfRadius c_scale r ‖x‖) puncturedSpace3 :=
    (contDiffOn_radial (contDiffOn_isoRhoOfRadius hc hr)).of_le (by exact_mod_cast (le_top : n ≤ ⊤))
  have h2 : ContDiffOn ℝ n (fun x : Vec3 => f (polarCos3 x)) puncturedSpace3 :=
    hf.comp (contDiffOn_polarCos3 (n := n)) fun x hx => polarCos3_mem_Ioo_nine_eighths hx
  exact (h1.sub h2).congr fun x hx => axisymmetricDefiningFn_of_ne_zero c_scale r f hx

lemma pderiv3_axisymmetricDefiningFn (a : Fin 3) {c_scale : ℝ} (hc : 0 < c_scale)
    {r f : ℝ → ℝ} (hr : IsAdmissibleRadialProfile r) {x : Vec3} (hx : x ≠ 0)
    {fp0 : ℝ} (hf : HasDerivAt f fp0 (polarCos3 x)) :
    pderiv3 a (axisymmetricDefiningFn c_scale r f) x =
      r (isoRhoOfRadius c_scale r ‖x‖) * x a / ‖x‖ ^ 2 -
        fp0 * (((if (2 : Fin 3) = a then 1 else 0) * ‖x‖ ^ 2 - x 2 * x a) / ‖x‖ ^ 3) := by
  have hu : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hd_rho : DifferentiableAt ℝ (fun z : Vec3 => isoRhoOfRadius c_scale r ‖z‖) x :=
    (hasDerivAt_isoRhoOfRadius hc hr hu).differentiableAt.comp x (differentiableAt_norm3 hx)
  have hd_f : DifferentiableAt ℝ (fun z : Vec3 => f (polarCos3 z)) x :=
    hf.differentiableAt.comp x (differentiableAt_polarCos3 hx)
  have hev : axisymmetricDefiningFn c_scale r f =ᶠ[𝓝 x]
      fun z => isoRhoOfRadius c_scale r ‖z‖ + (-1 : ℝ) * f (polarCos3 z) := by
    filter_upwards [isOpen_puncturedSpace3.mem_nhds hx] with z hz
    rw [axisymmetricDefiningFn_of_ne_zero c_scale r f hz]
    ring
  rw [pderiv3_eq_of_eventuallyEq hev a, pderiv3_add hd_rho (hd_f.const_mul (-1)) a,
    pderiv3_const_mul hd_f (-1) a]
  have hp_rho : pderiv3 a (fun z : Vec3 => isoRhoOfRadius c_scale r ‖z‖) x =
      r (isoRhoOfRadius c_scale r ‖x‖) * x a / ‖x‖ ^ 2 := by
    rw [pderiv3_comp_scalar a (hasDerivAt_isoRhoOfRadius hc hr hu) (differentiableAt_norm3 hx),
      pderiv3_norm3 a hx]
    field_simp [hu.ne']
  rw [hp_rho, pderiv3_comp_scalar a hf (differentiableAt_polarCos3 hx), pderiv3_polarCos3 a hx]
  ring

lemma sum_pderiv3_sq_axisymmetricDefiningFn {c_scale : ℝ} (hc : 0 < c_scale)
    {r f : ℝ → ℝ} (hr : IsAdmissibleRadialProfile r) {x : Vec3} (hx : x ≠ 0)
    {fp0 : ℝ} (hf : HasDerivAt f fp0 (polarCos3 x)) :
    ∑ i : Fin 3, (pderiv3 i (axisymmetricDefiningFn c_scale r f) x) ^ 2 =
      ((r (isoRhoOfRadius c_scale r ‖x‖)) ^ 2 + (1 - (polarCos3 x) ^ 2) * fp0 ^ 2) / ‖x‖ ^ 2 := by
  have hu : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hx0_sq : (x 0) ^ 2 = ‖x‖ ^ 2 - (x 1) ^ 2 - (x 2) ^ 2 := by
    rw [norm_sq_eq_sum_fin3 x]; ring
  simp_rw [pderiv3_axisymmetricDefiningFn _ hc hr hx hf]
  unfold polarCos3
  simp only [Fin.sum_univ_three, Fin.isValue, Fin.reduceEq, ↓reduceIte]
  field_simp [hu.ne']
  ring_nf
  rw [hx0_sq]
  ring

lemma regular_axisymmetricDefiningFn {c_scale : ℝ} (hc : 0 < c_scale)
    {r f : ℝ → ℝ} (hr : IsAdmissibleRadialProfile r) {x : Vec3} (hx : x ≠ 0)
    {fp0 : ℝ} (hf : HasDerivAt f fp0 (polarCos3 x)) :
    ∑ i : Fin 3, (pderiv3 i (axisymmetricDefiningFn c_scale r f) x) ^ 2 ≠ 0 := by
  rw [sum_pderiv3_sq_axisymmetricDefiningFn hc hr hx hf]
  have hu : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hr_pos : 0 < r (isoRhoOfRadius c_scale r ‖x‖) := hr.pos _
  have h1_mu : 0 ≤ 1 - (polarCos3 x) ^ 2 := by
    have h := abs_polarCos3_le_one hx
    have hsq : (polarCos3 x) ^ 2 ≤ 1 := by
      have := pow_le_pow_left₀ (abs_nonneg _) h 2
      simpa [sq_abs] using this
    linarith
  exact ne_of_gt (div_pos (by positivity) (pow_pos hu 2))

lemma gradNorm3_axisymmetricDefiningFn {c_scale : ℝ} (hc : 0 < c_scale)
    {r f : ℝ → ℝ} (hr : IsAdmissibleRadialProfile r) {x : Vec3} (hx : x ≠ 0)
    {fp0 : ℝ} (hf : HasDerivAt f fp0 (polarCos3 x)) :
    gradNorm3 (axisymmetricG3 c_scale r) (axisymmetricDefiningFn c_scale r f) x =
      Real.sqrt (1 + (1 - (polarCos3 x) ^ 2) * fp0 ^ 2 /
        (r (isoRhoOfRadius c_scale r ‖x‖)) ^ 2) := by
  have hu : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hr_pos : 0 < r (isoRhoOfRadius c_scale r ‖x‖) := hr.pos _
  have hΦ_pos : 0 < axisymmetricConformalFactor c_scale r ‖x‖ :=
    axisymmetricConformalFactor_pos hr hu
  unfold axisymmetricG3
  rw [gradNorm3_conformalMetric3 hΦ_pos]
  unfold euclidGradNorm3 axisymmetricConformalFactor
  rw [sum_pderiv3_sq_axisymmetricDefiningFn hc hr hx hf,
    Real.sqrt_sq (div_pos hr_pos hu).le]
  have h1_mu : 0 ≤ 1 - (polarCos3 x) ^ 2 := by
    have h := pow_le_pow_left₀ (abs_nonneg _) (abs_polarCos3_le_one hx) 2
    have h2 : (polarCos3 x) ^ 2 ≤ 1 := by simpa [sq_abs] using h
    linarith
  have harg_nn : 0 ≤ 1 + (1 - (polarCos3 x) ^ 2) * fp0 ^ 2 /
      (r (isoRhoOfRadius c_scale r ‖x‖)) ^ 2 := by positivity
  rw [← Real.sqrt_sq (inv_nonneg.mpr (div_pos hr_pos hu).le),
    ← Real.sqrt_mul (sq_nonneg _)]
  congr 1
  field_simp [hu.ne', hr_pos.ne']

private lemma forall_fin3_sf {P : Fin 3 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) :
    ∀ i : Fin 3, P i := by
  intro i; fin_cases i; exacts [h0, h1, h2]

/-- Contract the projector against the six spatial coefficient tensors. The
    special axis enters through the second coordinate of the normal numerator. -/
private lemma projected_spatial_sum (x : Vec3) (R v K0 K1 K2 K3 K4 K5 : ℝ) :
    let U := ‖x‖
    let W := U ^ 2 * R ^ 2 + (U ^ 2 - (x 2) ^ 2) * v ^ 2
    let D := fun c : Fin 3 => R * U * x c -
      v * ((if (2 : Fin 3) = c then 1 else 0) * U ^ 2 - x 2 * x c)
    (∑ a : Fin 3, ∑ b : Fin 3,
      (((if a = b then (1 : ℝ) else 0) * U ^ 2 * W - D a * D b) *
        (K0 * (if a = b then 1 else 0) * U ^ 4 +
         K1 * (x 2) ^ 2 * (if a = b then 1 else 0) * U ^ 2 +
         K2 * x a * x b * U ^ 2 +
         K3 * (x 2) ^ 2 * x a * x b +
         K4 * ((if a = 2 then 1 else 0) * (if b = 2 then 1 else 0)) * U ^ 4 +
         K5 * x 2 * (x a * (if b = 2 then 1 else 0) + x b * (if a = 2 then 1 else 0)) *
           U ^ 2))) =
     2 * U ^ 2 * W * (K0 * U ^ 4 + K1 * (x 2) ^ 2 * U ^ 2) +
     (U ^ 4 * W - (R * U ^ 3) ^ 2) * (K2 * U ^ 2 + K3 * (x 2) ^ 2) +
     (U ^ 2 * W - D 2 ^ 2) * K4 * U ^ 4 +
     (x 2 * U ^ 2 * W - R * U ^ 3 * D 2) * 2 * K5 * x 2 * U ^ 2 := by
  intro U W D
  have hx0_sq : (x 0) ^ 2 = U ^ 2 - (x 1) ^ 2 - (x 2) ^ 2 := by
    dsimp only [U]
    rw [norm_sq_eq_sum_fin3 x]
    ring
  have hx0_4 : (x 0) ^ 4 = (U ^ 2 - (x 1) ^ 2 - (x 2) ^ 2) ^ 2 := by
    rw [← hx0_sq]
    ring
  simp only [D,W,Fin.sum_univ_three,Fin.isValue,Fin.reduceEq,↓reduceIte,
    zero_mul,mul_zero,one_mul,mul_one,add_zero,zero_add]
  ring_nf
  repeat rw [hx0_4]
  repeat rw [hx0_sq]
  ring

lemma surfaceTrace3_axisymmetricDefiningFn {c_scale : ℝ} (hc : 0 < c_scale)
    {r f : ℝ → ℝ} (hr : IsAdmissibleRadialProfile r) (d q0 B S : ℝ → ℝ)
    {x : Vec3} (hx : x ≠ 0) {fp0 : ℝ} (hf : HasDerivAt f fp0 (polarCos3 x)) :
    surfaceTrace3 (axisymmetricG3 c_scale r) (axisymmetricK3 c_scale r d q0 B S)
      (axisymmetricDefiningFn c_scale r f) x =
      let ρ := isoRhoOfRadius c_scale r ‖x‖
      let μ := polarCos3 x
      let p2 := (1 - μ ^ 2) * fp0 ^ 2 / (r ρ) ^ 2
      let s0 := S ρ * d ρ
      let c0 := (q0 ρ + s0) / 2
      let d0 := (q0 ρ - s0) / 2
      let c2 := (d ρ - s0) / 2
      (p2 * (axA0 (d ρ) (q0 ρ) (B ρ) (S ρ) + axA2 (B ρ) (S ρ) * d ρ * μ ^ 2) -
        2 * (1 - μ ^ 2) * μ * fp0 * B ρ * d ρ / r ρ + (c0 + c2 * μ ^ 2)) / (1 + p2) +
      (d0 + (c0 + c2 - d0) * μ ^ 2) := by
  have hu : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hQ : 0 < radSqP3 x := radSqP3_pos hx
  have hr_pos : 0 < r (isoRhoOfRadius c_scale r ‖x‖) := hr.pos _
  have hΦ_pos : 0 < axisymmetricConformalFactor c_scale r ‖x‖ :=
    axisymmetricConformalFactor_pos hr hu
  have h1_mu : 0 ≤ 1 - (polarCos3 x) ^ 2 := by
    have h := pow_le_pow_left₀ (abs_nonneg _) (abs_polarCos3_le_one hx) 2
    have h2 : (polarCos3 x) ^ 2 ≤ 1 := by simpa [sq_abs] using h
    linarith
  let W2 := 1 + (1 - (polarCos3 x) ^ 2) * fp0 ^ 2 / (r (isoRhoOfRadius c_scale r ‖x‖)) ^ 2
  have hW2_pos : 0 < W2 := by dsimp [W2]; positivity
  have hW_pos : 0 < Real.sqrt W2 := Real.sqrt_pos.mpr hW2_pos
  have hW_sq : (Real.sqrt W2) ^ 2 = W2 := Real.sq_sqrt hW2_pos.le
  have hmul : ∀ a b : Fin 3,
      tangentialProj3 (axisymmetricG3 c_scale r) (axisymmetricDefiningFn c_scale r f) x a b =
      ((if a = b then (radSqP3 x / (r (isoRhoOfRadius c_scale r ‖x‖)) ^ 2) else 0) -
        ((radSqP3 x / (r (isoRhoOfRadius c_scale r ‖x‖)) ^ 2) ^ 2 *
          (r (isoRhoOfRadius c_scale r ‖x‖) * x a / ‖x‖ ^ 2 -
            fp0 * (((if (2 : Fin 3) = a then 1 else 0) * ‖x‖ ^ 2 - x 2 * x a) / ‖x‖ ^ 3)) *
          (r (isoRhoOfRadius c_scale r ‖x‖) * x b / ‖x‖ ^ 2 -
            fp0 * (((if (2 : Fin 3) = b then 1 else 0) * ‖x‖ ^ 2 - x 2 * x b) / ‖x‖ ^ 3))) /
          W2) := by
    unfold tangentialProj3 unitNormal3
    simp_rw [gradNorm3_axisymmetricDefiningFn hc hr hx hf]
    unfold axisymmetricG3
    simp_rw [conformalMetric3_inv_apply hΦ_pos.ne', axisymmetricConformalFactor_norm_eq,
      pderiv3_axisymmetricDefiningFn _ hc hr hx hf]
    change ∀ a b : Fin 3,
      ((if a = b then ((r (isoRhoOfRadius c_scale r ‖x‖)) ^ 2 / radSqP3 x)⁻¹ else 0) -
        ((∑ c : Fin 3, (if a = c then ((r (isoRhoOfRadius c_scale r ‖x‖)) ^ 2 / radSqP3 x)⁻¹ else 0) * _) /
          Real.sqrt W2) *
        ((∑ c : Fin 3, (if b = c then ((r (isoRhoOfRadius c_scale r ‖x‖)) ^ 2 / radSqP3 x)⁻¹ else 0) * _) /
          Real.sqrt W2)) = _
    refine forall_fin3_sf (forall_fin3_sf ?_ ?_ ?_) (forall_fin3_sf ?_ ?_ ?_)
        (forall_fin3_sf ?_ ?_ ?_) <;>
      (simp only [Fin.sum_univ_three, Fin.isValue, Fin.reduceEq, ↓reduceIte,
         zero_mul, add_zero, zero_add, inv_div];
       rw [div_mul_div_comm, ← sq (Real.sqrt W2), hW_sq];
       ring)
  let r0 := r (isoRhoOfRadius c_scale r ‖x‖)
  let W_poly := ‖x‖ ^ 2 * r0 ^ 2 + (‖x‖ ^ 2 - (x 2) ^ 2) * fp0 ^ 2
  have h2_le : (x 2) ^ 2 ≤ ‖x‖ ^ 2 := by
    rw [norm_sq_eq_sum_fin3 x]; nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
  have hW_poly_pos : 0 < W_poly := by
    dsimp only [W_poly, r0]
    nlinarith [mul_pos (pow_pos hu 2) (pow_pos hr_pos 2),
      mul_nonneg (sub_nonneg.mpr h2_le) (sq_nonneg fp0)]
  let dF_num : Fin 3 → ℝ := fun c =>
    r0 * ‖x‖ * x c - fp0 * ((if (2 : Fin 3) = c then 1 else 0) * ‖x‖ ^ 2 - x 2 * x c)
  have hmul_clear : ∀ a b : Fin 3,
      tangentialProj3 (axisymmetricG3 c_scale r) (axisymmetricDefiningFn c_scale r f) x a b *
        axisymmetricK3 c_scale r d q0 B S x a b =
      (((if a = b then (1 : ℝ) else 0) * ‖x‖ ^ 2 * W_poly - dF_num a * dF_num b) *
        (axK0 (d (isoRhoOfRadius c_scale r ‖x‖)) (q0 (isoRhoOfRadius c_scale r ‖x‖))
            (S (isoRhoOfRadius c_scale r ‖x‖)) * (if a = b then 1 else 0) * ‖x‖ ^ 4 +
         axK1 (d (isoRhoOfRadius c_scale r ‖x‖)) (S (isoRhoOfRadius c_scale r ‖x‖)) *
            (x 2) ^ 2 * (if a = b then 1 else 0) * ‖x‖ ^ 2 +
         axK2 (d (isoRhoOfRadius c_scale r ‖x‖)) (q0 (isoRhoOfRadius c_scale r ‖x‖))
            (B (isoRhoOfRadius c_scale r ‖x‖)) (S (isoRhoOfRadius c_scale r ‖x‖)) *
            x a * x b * ‖x‖ ^ 2 +
         axK3 (d (isoRhoOfRadius c_scale r ‖x‖)) (B (isoRhoOfRadius c_scale r ‖x‖))
            (S (isoRhoOfRadius c_scale r ‖x‖)) * (x 2) ^ 2 * x a * x b +
         axK4 (d (isoRhoOfRadius c_scale r ‖x‖)) (S (isoRhoOfRadius c_scale r ‖x‖)) *
            ((if a = 2 then 1 else 0) * (if b = 2 then 1 else 0)) * ‖x‖ ^ 4 +
         axK5 (d (isoRhoOfRadius c_scale r ‖x‖)) (B (isoRhoOfRadius c_scale r ‖x‖))
            (S (isoRhoOfRadius c_scale r ‖x‖)) * x 2 *
            (x a * (if b = 2 then 1 else 0) + x b * (if a = 2 then 1 else 0)) *
            ‖x‖ ^ 2)) / (W_poly * ‖x‖ ^ 6) := by
    intro a b
    have hT : tangentialProj3 (axisymmetricG3 c_scale r)
        (axisymmetricDefiningFn c_scale r f) x a b =
        ((if a = b then (1 : ℝ) else 0) * ‖x‖ ^ 2 * W_poly - dF_num a * dF_num b) /
          (r0 ^ 2 * W_poly) := by
      rw [hmul a b, radSqP3_eq_norm_sq]
      dsimp only [W2, W_poly, dF_num, r0] at hW2_pos hW_poly_pos hr_pos ⊢
      unfold polarCos3 at hW2_pos ⊢
      split_ifs <;> (field_simp [hu.ne', hr_pos.ne', hW2_pos.ne', hW_poly_pos.ne']; try ring)
    have hK : axisymmetricK3 c_scale r d q0 B S x a b =
        (r0 ^ 2 *
          (axK0 (d (isoRhoOfRadius c_scale r ‖x‖)) (q0 (isoRhoOfRadius c_scale r ‖x‖))
              (S (isoRhoOfRadius c_scale r ‖x‖)) * (if a = b then 1 else 0) * ‖x‖ ^ 4 +
           axK1 (d (isoRhoOfRadius c_scale r ‖x‖)) (S (isoRhoOfRadius c_scale r ‖x‖)) *
              (x 2) ^ 2 * (if a = b then 1 else 0) * ‖x‖ ^ 2 +
           axK2 (d (isoRhoOfRadius c_scale r ‖x‖)) (q0 (isoRhoOfRadius c_scale r ‖x‖))
              (B (isoRhoOfRadius c_scale r ‖x‖)) (S (isoRhoOfRadius c_scale r ‖x‖)) *
              x a * x b * ‖x‖ ^ 2 +
           axK3 (d (isoRhoOfRadius c_scale r ‖x‖)) (B (isoRhoOfRadius c_scale r ‖x‖))
              (S (isoRhoOfRadius c_scale r ‖x‖)) * (x 2) ^ 2 * x a * x b +
           axK4 (d (isoRhoOfRadius c_scale r ‖x‖)) (S (isoRhoOfRadius c_scale r ‖x‖)) *
              ((if a = 2 then 1 else 0) * (if b = 2 then 1 else 0)) * ‖x‖ ^ 4 +
           axK5 (d (isoRhoOfRadius c_scale r ‖x‖)) (B (isoRhoOfRadius c_scale r ‖x‖))
              (S (isoRhoOfRadius c_scale r ‖x‖)) * x 2 *
              (x a * (if b = 2 then 1 else 0) + x b * (if a = 2 then 1 else 0)) *
              ‖x‖ ^ 2)) / ‖x‖ ^ 6 := by
      rw [axK3_div_Q3 c_scale r d q0 B S hx a b, radSqP3_eq_norm_sq]
      dsimp only [r0]; ring
    rw [hT, hK]
    have hr0_ne : r0 ≠ 0 := hr_pos.ne'
    field_simp [hr0_ne, hW_poly_pos.ne', hu.ne']
  unfold surfaceTrace3
  dsimp only
  simp_rw [hmul_clear, ← Finset.sum_div]
  generalize hS_lhs : (∑ a : Fin 3, ∑ b : Fin 3,
    (((if a = b then (1 : ℝ) else 0) * ‖x‖ ^ 2 * W_poly - dF_num a * dF_num b) *
      (axK0 (d (isoRhoOfRadius c_scale r ‖x‖)) (q0 (isoRhoOfRadius c_scale r ‖x‖))
          (S (isoRhoOfRadius c_scale r ‖x‖)) * (if a = b then 1 else 0) * ‖x‖ ^ 4 +
       axK1 (d (isoRhoOfRadius c_scale r ‖x‖)) (S (isoRhoOfRadius c_scale r ‖x‖)) *
          (x 2) ^ 2 * (if a = b then 1 else 0) * ‖x‖ ^ 2 +
       axK2 (d (isoRhoOfRadius c_scale r ‖x‖)) (q0 (isoRhoOfRadius c_scale r ‖x‖))
          (B (isoRhoOfRadius c_scale r ‖x‖)) (S (isoRhoOfRadius c_scale r ‖x‖)) *
          x a * x b * ‖x‖ ^ 2 +
       axK3 (d (isoRhoOfRadius c_scale r ‖x‖)) (B (isoRhoOfRadius c_scale r ‖x‖))
          (S (isoRhoOfRadius c_scale r ‖x‖)) * (x 2) ^ 2 * x a * x b +
       axK4 (d (isoRhoOfRadius c_scale r ‖x‖)) (S (isoRhoOfRadius c_scale r ‖x‖)) *
          ((if a = 2 then 1 else 0) * (if b = 2 then 1 else 0)) * ‖x‖ ^ 4 +
       axK5 (d (isoRhoOfRadius c_scale r ‖x‖)) (B (isoRhoOfRadius c_scale r ‖x‖))
          (S (isoRhoOfRadius c_scale r ‖x‖)) * x 2 *
          (x a * (if b = 2 then 1 else 0) + x b * (if a = 2 then 1 else 0)) *
          ‖x‖ ^ 2))) = S_lhs
  dsimp only [W_poly, r0] at hW_poly_pos ⊢
  unfold polarCos3 at hW2_pos ⊢
  dsimp only [W2] at hW2_pos
  have hden_r2 : ‖x‖ ^ 2 * (r (isoRhoOfRadius c_scale r ‖x‖)) ^ 2 +
      fp0 ^ 2 * (‖x‖ ^ 2 - (x 2) ^ 2) ≠ 0 := by linarith
  field_simp [hu.ne', hr_pos.ne', hW2_pos.ne', hW_poly_pos.ne', hden_r2]
  rw [← hS_lhs]
  let t := isoRhoOfRadius c_scale r ‖x‖
  have hs := projected_spatial_sum x (r t) fp0
    (axK0 (d t) (q0 t) (S t)) (axK1 (d t) (S t)) (axK2 (d t) (q0 t) (B t) (S t))
    (axK3 (d t) (B t) (S t)) (axK4 (d t) (S t)) (axK5 (d t) (B t) (S t))
  dsimp only [W_poly,dF_num,r0]
  dsimp only [t] at hs
  rw [hs]
  unfold axK0 axK1 axK2 axK3 axK4 axK5 axA0 axA2
  simp only [↓reduceIte]
  ring

lemma pderiv3_pderiv3_polarCos3 (a b : Fin 3) {x : Vec3} (hx : x ≠ 0) :
    pderiv3 a (pderiv3 b polarCos3) x =
      (((if (2 : Fin 3) = b then 1 else 0) * (2 * x a) -
        ((if (2 : Fin 3) = a then 1 else 0) * x b + x 2 * (if b = a then 1 else 0))) *
          ‖x‖ ^ 2 -
       3 * x a * ((if (2 : Fin 3) = b then 1 else 0) * ‖x‖ ^ 2 - x 2 * x b)) / ‖x‖ ^ 5 := by
  have hu : 0 < ‖x‖ := norm_pos_iff.mpr hx
  let M : Vec3 → ℝ := fun z =>
    (if (2 : Fin 3) = b then (1 : ℝ) else 0) * radSqP3 z + (-1 : ℝ) * (z 2 * z b)
  let I3 : Vec3 → ℝ := fun z => (‖z‖ ^ 3)⁻¹
  have hev : pderiv3 b polarCos3 =ᶠ[𝓝 x] fun z => M z * I3 z := by
    filter_upwards [isOpen_puncturedSpace3.mem_nhds hx] with z hz
    rw [pderiv3_polarCos3 b hz]
    dsimp only [M, I3]
    rw [radSqP3_eq_norm_sq]
    ring
  rw [pderiv3_eq_of_eventuallyEq hev a]
  have hd_rad : DifferentiableAt ℝ (fun z => (if (2 : Fin 3) = b then (1 : ℝ) else 0) * radSqP3 z) x :=
    (differentiableAt_radSqP3 x).const_mul _
  have hdz2 := (hasFDerivAt_coord3 2 x).differentiableAt
  have hdzb := (hasFDerivAt_coord3 b x).differentiableAt
  have hd_prod : DifferentiableAt ℝ (fun z : Vec3 => z 2 * z b) x := hdz2.mul hdzb
  have hdM : DifferentiableAt ℝ M x := hd_rad.fun_add (hd_prod.const_mul (-1))
  have hd_u3 : HasDerivAt (fun u : ℝ => (u ^ 3)⁻¹)
      (-(3 * ‖x‖ ^ 2) / (‖x‖ ^ 3) ^ 2) ‖x‖ := by
    have hp : HasDerivAt (fun u : ℝ => u ^ 3) (3 * ‖x‖ ^ 2) ‖x‖ := by
      simpa using hasDerivAt_pow 3 ‖x‖
    exact hp.inv (pow_ne_zero 3 hu.ne')
  have hdI3 : DifferentiableAt ℝ I3 x :=
    hd_u3.differentiableAt.comp x (differentiableAt_norm3 hx)
  rw [pderiv3_mul hdM hdI3 a]
  have hpM : pderiv3 a M x =
      (if (2 : Fin 3) = b then 1 else 0) * (2 * x a) -
        ((if (2 : Fin 3) = a then 1 else 0) * x b + x 2 * (if b = a then 1 else 0)) := by
    dsimp only [M]
    rw [pderiv3_add hd_rad (hd_prod.const_mul (-1)) a,
      pderiv3_const_mul (differentiableAt_radSqP3 x) _ a, pderiv3_radSqP3,
      pderiv3_const_mul hd_prod (-1) a, pderiv3_mul hdz2 hdzb a,
      pderiv3_coord, pderiv3_coord]
    ring
  have hpI3 : pderiv3 a I3 x = -3 * x a / ‖x‖ ^ 5 := by
    dsimp only [I3]
    rw [pderiv3_comp_scalar a hd_u3 (differentiableAt_norm3 hx), pderiv3_norm3 a hx]
    field_simp [hu.ne']
  rw [hpM, hpI3]
  dsimp only [M, I3]
  rw [radSqP3_eq_norm_sq]
  field_simp [hu.ne']
  ring

lemma meanCurvature3_axisymmetricDefiningFn {c_scale : ℝ} (hc : 0 < c_scale)
    {r rp f : ℝ → ℝ} (hr : IsAdmissibleRadialProfile r)
    (hdr : ∀ ρ : ℝ, HasDerivAt r (rp ρ) ρ)
    {x : Vec3} (hx : x ≠ 0) (hf_c2 : ContDiffAt ℝ 2 f (polarCos3 x)) :
    meanCurvature3 (axisymmetricG3 c_scale r) (axisymmetricDefiningFn c_scale r f) x =
      let ρ := isoRhoOfRadius c_scale r ‖x‖
      let μ := polarCos3 x
      let fp0 := deriv f μ
      let fpp0 := deriv (deriv f) μ
      let p2 := (1 - μ ^ 2) * fp0 ^ 2 / (r ρ) ^ 2
      ((2 + 3 * p2) * rp ρ / r ρ + (μ * fp0 * (2 + p2) - (1 - μ ^ 2) * fpp0) / (r ρ) ^ 2) /
        (Real.sqrt (1 + p2)) ^ 3 := by
  have hu : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hQ : 0 < radSqP3 x := radSqP3_pos hx
  let ρ := isoRhoOfRadius c_scale r ‖x‖
  have hr_pos : 0 < r ρ := hr.pos ρ
  have hΦ_pos : 0 < axisymmetricConformalFactor c_scale r ‖x‖ :=
    axisymmetricConformalFactor_pos hr hu
  have hdΦ : DifferentiableAt ℝ (axisymmetricConformalFactor c_scale r) ‖x‖ :=
    (hasDerivAt_axisymmetricConformalFactor hc hr hdr hu).differentiableAt
  let fp0 := deriv f (polarCos3 x)
  let fpp0 := deriv (deriv f) (polarCos3 x)
  have hf_d1 : HasDerivAt f fp0 (polarCos3 x) :=
    (hf_c2.differentiableAt (by norm_num)).hasDerivAt
  have hf_d2 : HasDerivAt (deriv f) fpp0 (polarCos3 x) :=
    (differentiableAt_deriv_of_contDiffAt2 hf_c2).hasDerivAt
  have hf_near : ∀ᶠ μ in 𝓝 (polarCos3 x), DifferentiableAt ℝ f μ :=
    (hf_c2.eventually (by simp)).mono fun μ hμ => hμ.differentiableAt (by norm_num)
  have h1_mu : 0 ≤ 1 - (polarCos3 x) ^ 2 := by
    have h := pow_le_pow_left₀ (abs_nonneg _) (abs_polarCos3_le_one hx) 2
    have h2 : (polarCos3 x) ^ 2 ≤ 1 := by simpa [sq_abs] using h
    linarith
  let W2 := 1 + (1 - (polarCos3 x) ^ 2) * fp0 ^ 2 / (r ρ) ^ 2
  have hW2_pos : 0 < W2 := by dsimp [W2]; positivity
  have hW_pos : 0 < Real.sqrt W2 := Real.sqrt_pos.mpr hW2_pos
  have hW_sq : (Real.sqrt W2) ^ 2 = W2 := Real.sq_sqrt hW2_pos.le
  -- Second partial derivative of `axisymmetricDefiningFn`
  have hp2F : ∀ a b : Fin 3,
      pderiv3 a (pderiv3 b (axisymmetricDefiningFn c_scale r f)) x =
        ((rp ρ * r ρ * x a * x b + r ρ * (if b = a then 1 else 0) * ‖x‖ ^ 2 -
          2 * r ρ * x a * x b) / ‖x‖ ^ 4) -
        (fpp0 * (((if (2 : Fin 3) = a then 1 else 0) * ‖x‖ ^ 2 - x 2 * x a) / ‖x‖ ^ 3) *
          (((if (2 : Fin 3) = b then 1 else 0) * ‖x‖ ^ 2 - x 2 * x b) / ‖x‖ ^ 3) +
         fp0 * ((((if (2 : Fin 3) = b then 1 else 0) * (2 * x a) -
            ((if (2 : Fin 3) = a then 1 else 0) * x b + x 2 * (if b = a then 1 else 0))) *
              ‖x‖ ^ 2 -
           3 * x a * ((if (2 : Fin 3) = b then 1 else 0) * ‖x‖ ^ 2 - x 2 * x b)) / ‖x‖ ^ 5)) := by
    intro a b
    let R_b : Vec3 → ℝ := fun z =>
      (r (isoRhoOfRadius c_scale r ‖z‖) * z b) * (radSqP3 z)⁻¹
    let P_b : Vec3 → ℝ := fun z =>
      ((if (2 : Fin 3) = b then (1 : ℝ) else 0) * radSqP3 z + (-1 : ℝ) * (z 2 * z b)) *
        ((‖z‖ ^ 3)⁻¹)
    have hev_F : pderiv3 b (axisymmetricDefiningFn c_scale r f) =ᶠ[𝓝 x]
        fun z => R_b z + (-1 : ℝ) * (deriv f (polarCos3 z) * P_b z) := by
      filter_upwards [isOpen_puncturedSpace3.mem_nhds hx,
        (differentiableAt_polarCos3 hx).continuousAt.eventually hf_near] with z hz hfz
      rw [pderiv3_axisymmetricDefiningFn b hc hr hz hfz.hasDerivAt]
      dsimp only [R_b, P_b]
      rw [radSqP3_eq_norm_sq]
      ring
    rw [pderiv3_eq_of_eventuallyEq hev_F a]
    have hdr_comp := differentiableAt_comp_isoRhoOfRadius_norm hc hr hx (hdr ρ).differentiableAt
    have hdzb := (hasFDerivAt_coord3 b x).differentiableAt
    have hd_numR : DifferentiableAt ℝ (fun z => r (isoRhoOfRadius c_scale r ‖z‖) * z b) x :=
      hdr_comp.mul hdzb
    have hd_invQ_s : HasDerivAt (fun q : ℝ => q⁻¹) (-((radSqP3 x) ^ 2)⁻¹) (radSqP3 x) :=
      hasDerivAt_inv hQ.ne'
    have hd_invQ : DifferentiableAt ℝ (fun z => (radSqP3 z)⁻¹) x :=
      hd_invQ_s.differentiableAt.comp x (differentiableAt_radSqP3 x)
    have hd_Rb : DifferentiableAt ℝ R_b x := hd_numR.mul hd_invQ
    have hd_fp_comp : DifferentiableAt ℝ (fun z => deriv f (polarCos3 z)) x :=
      hf_d2.differentiableAt.comp x (differentiableAt_polarCos3 hx)
    have hd_u3 : HasDerivAt (fun u : ℝ => (u ^ 3)⁻¹)
        (-(3 * ‖x‖ ^ 2) / (‖x‖ ^ 3) ^ 2) ‖x‖ := by
      have hp : HasDerivAt (fun u : ℝ => u ^ 3) (3 * ‖x‖ ^ 2) ‖x‖ := by
        simpa using hasDerivAt_pow 3 ‖x‖
      exact hp.inv (pow_ne_zero 3 hu.ne')
    have hd_Pb : DifferentiableAt ℝ P_b x := by
      dsimp only [P_b]
      exact (((differentiableAt_radSqP3 x).const_mul _).fun_add
        (((hasFDerivAt_coord3 2 x).differentiableAt.mul hdzb).const_mul (-1))).mul
        (hd_u3.differentiableAt.comp x (differentiableAt_norm3 hx))
    have hd_prod : DifferentiableAt ℝ (fun z => deriv f (polarCos3 z) * P_b z) x :=
      hd_fp_comp.mul hd_Pb
    rw [pderiv3_add hd_Rb (hd_prod.const_mul (-1)) a, pderiv3_const_mul hd_prod (-1) a,
      pderiv3_mul hd_fp_comp hd_Pb a]
    have hp_Rb : pderiv3 a R_b x =
        (rp ρ * r ρ * x a * x b + r ρ * (if b = a then 1 else 0) * ‖x‖ ^ 2 -
          2 * r ρ * x a * x b) / ‖x‖ ^ 4 := by
      dsimp only [R_b]
      rw [pderiv3_mul hd_numR hd_invQ a, pderiv3_mul hdr_comp hdzb a,
        pderiv3_comp_isoRhoOfRadius_norm a hc hr hx (hdr ρ), pderiv3_coord,
        pderiv3_comp_scalar a hd_invQ_s (differentiableAt_radSqP3 x), pderiv3_radSqP3]
      dsimp only [ρ]
      rw [radSqP3_eq_norm_sq]
      field_simp [hu.ne']
      ring
    have hev_Pb : pderiv3 b polarCos3 =ᶠ[𝓝 x] P_b := by
      filter_upwards [isOpen_puncturedSpace3.mem_nhds hx] with z hz
      rw [pderiv3_polarCos3 b hz]
      dsimp only [P_b]
      rw [radSqP3_eq_norm_sq]; ring
    have hp_Pb : pderiv3 a P_b x = pderiv3 a (pderiv3 b polarCos3) x :=
      (pderiv3_eq_of_eventuallyEq hev_Pb a).symm
    have hPb_x : P_b x = ((if (2 : Fin 3) = b then 1 else 0) * ‖x‖ ^ 2 - x 2 * x b) / ‖x‖ ^ 3 := by
      dsimp only [P_b]; rw [radSqP3_eq_norm_sq]; ring
    rw [hp_Rb, pderiv3_comp_scalar a hf_d2 (differentiableAt_polarCos3 hx),
      pderiv3_polarCos3 a hx, hPb_x, hp_Pb, pderiv3_pderiv3_polarCos3 a b hx]
    ring
  -- Now evaluate the `W2`-rational double sum inside `meanCurvature3`
  unfold meanCurvature3
  rw [gradNorm3_axisymmetricDefiningFn hc hr hx hf_d1]
  have hmul : ∀ a b : Fin 3,
      tangentialProj3 (axisymmetricG3 c_scale r) (axisymmetricDefiningFn c_scale r f) x a b =
      ((if a = b then (‖x‖ ^ 2 / (r ρ) ^ 2) else 0) -
        ((‖x‖ ^ 2 / (r ρ) ^ 2) ^ 2 *
          (r ρ * x a / ‖x‖ ^ 2 -
            fp0 * (((if (2 : Fin 3) = a then 1 else 0) * ‖x‖ ^ 2 - x 2 * x a) / ‖x‖ ^ 3)) *
          (r ρ * x b / ‖x‖ ^ 2 -
            fp0 * (((if (2 : Fin 3) = b then 1 else 0) * ‖x‖ ^ 2 - x 2 * x b) / ‖x‖ ^ 3))) /
          W2) := by
    unfold tangentialProj3 unitNormal3
    simp_rw [gradNorm3_axisymmetricDefiningFn hc hr hx hf_d1]
    unfold axisymmetricG3
    simp_rw [conformalMetric3_inv_apply hΦ_pos.ne', axisymmetricConformalFactor_norm_eq,
      pderiv3_axisymmetricDefiningFn _ hc hr hx hf_d1, radSqP3_eq_norm_sq]
    change ∀ a b : Fin 3,
      ((if a = b then ((r ρ) ^ 2 / ‖x‖ ^ 2)⁻¹ else 0) -
        ((∑ c : Fin 3, (if a = c then ((r ρ) ^ 2 / ‖x‖ ^ 2)⁻¹ else 0) * _) / Real.sqrt W2) *
        ((∑ c : Fin 3, (if b = c then ((r ρ) ^ 2 / ‖x‖ ^ 2)⁻¹ else 0) * _) / Real.sqrt W2)) = _
    refine forall_fin3_sf (forall_fin3_sf ?_ ?_ ?_) (forall_fin3_sf ?_ ?_ ?_)
        (forall_fin3_sf ?_ ?_ ?_) <;>
      (simp only [Fin.sum_univ_three, Fin.isValue, Fin.reduceEq, ↓reduceIte,
         zero_mul, add_zero, zero_add, inv_div];
       rw [div_mul_div_comm, ← sq (Real.sqrt W2), hW_sq];
       ring)
  have hchris : ∀ c a b : Fin 3,
      christoffel3 (axisymmetricG3 c_scale r) x c a b =
        ((rp ρ - 1) / ‖x‖ ^ 2) *
          ((if b = c then 1 else 0) * x a + (if a = c then 1 else 0) * x b -
           (if a = b then 1 else 0) * x c) := by
    intro c a b
    unfold axisymmetricG3
    rw [christoffel3_conformalMetric3 hx hΦ_pos hdΦ,
      deriv_axisymmetricConformalFactor hc hr hdr hu,
      axisymmetricConformalFactor_norm_eq, radSqP3_eq_norm_sq]
    dsimp only [ρ] at hr_pos ⊢
    field_simp [hu.ne', hr_pos.ne']
  have hsum_eq :
      (∑ a : Fin 3, ∑ b : Fin 3,
        tangentialProj3 (axisymmetricG3 c_scale r) (axisymmetricDefiningFn c_scale r f) x a b *
          (pderiv3 a (pderiv3 b (axisymmetricDefiningFn c_scale r f)) x -
            ∑ c : Fin 3, christoffel3 (axisymmetricG3 c_scale r) x c a b *
              pderiv3 c (axisymmetricDefiningFn c_scale r f) x)) =
      ((2 + 3 * ((1 - (polarCos3 x) ^ 2) * fp0 ^ 2 / (r ρ) ^ 2)) * rp ρ / r ρ +
        (polarCos3 x * fp0 * (2 + (1 - (polarCos3 x) ^ 2) * fp0 ^ 2 / (r ρ) ^ 2) -
          (1 - (polarCos3 x) ^ 2) * fpp0) / (r ρ) ^ 2) / W2 := by
    simp_rw [hmul, hp2F, hchris, pderiv3_axisymmetricDefiningFn _ hc hr hx hf_d1]
    dsimp only [W2, ρ] at hW2_pos hr_pos ⊢
    unfold polarCos3 at hW2_pos ⊢
    have hx0_sq : (x 0) ^ 2 = ‖x‖ ^ 2 - (x 1) ^ 2 - (x 2) ^ 2 := by
      rw [norm_sq_eq_sum_fin3 x]; ring
    have hx0_4 : (x 0) ^ 4 = (‖x‖ ^ 2 - (x 1) ^ 2 - (x 2) ^ 2) ^ 2 := by
      rw [← hx0_sq]; ring
    generalize r (isoRhoOfRadius c_scale r ‖x‖) = r0 at hr_pos hW2_pos ⊢
    generalize rp (isoRhoOfRadius c_scale r ‖x‖) = rp0
    generalize fp0 = fpv at hW2_pos ⊢
    generalize fpp0 = fppv
    have hden_r2 : ‖x‖ ^ 2 * r0 ^ 2 + fpv ^ 2 * (‖x‖ ^ 2 - (x 2) ^ 2) ≠ 0 := by
      have h2_le : (x 2) ^ 2 ≤ ‖x‖ ^ 2 := by
        rw [norm_sq_eq_sum_fin3 x]; nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
      nlinarith [mul_pos (pow_pos hu 2) (pow_pos hr_pos 2),
        mul_nonneg (sq_nonneg fpv) (sub_nonneg.mpr h2_le)]
    simp only [Fin.sum_univ_three, Fin.isValue, Fin.reduceEq, ↓reduceIte,
      zero_mul, mul_zero, one_mul, mul_one, add_zero, zero_add, sub_zero]
    field_simp [hu.ne', hr_pos.ne', hW2_pos.ne', hden_r2]
    ring_nf
    repeat rw [hx0_4]
    repeat rw [hx0_sq]
    ring
  rw [hsum_eq]
  change (Real.sqrt W2)⁻¹ * (_ / W2) = _ / (Real.sqrt W2) ^ 3
  have hW_cube : (Real.sqrt W2) ^ 3 = Real.sqrt W2 * W2 := by
    rw [show (Real.sqrt W2) ^ 3 = Real.sqrt W2 * (Real.sqrt W2) ^ 2 by ring, hW_sq]
  rw [hW_cube]
  dsimp only [ρ, fp0, fpp0] at hW_pos hW2_pos hr_pos ⊢
  field_simp [hW_pos.ne', hW2_pos.ne', hr_pos.ne']

/-! ### 3. `axisymmetricBoundingSurfaceP3`, finite `μHE[2]` measure, and conformal area lower bound -/

private lemma norm_basisVec3_two : ‖basisVec3 (2 : Fin 3)‖ = 1 := by
  have hsq : ‖basisVec3 (2 : Fin 3)‖ ^ 2 = 1 := by
    rw [norm_sq_eq_sum_fin3]
    simp [basisVec3_apply]
  have hnn : 0 ≤ ‖basisVec3 (2 : Fin 3)‖ := norm_nonneg _
  nlinarith

/-- Construct a `BoundingSurfaceP3` from any `C²` axisymmetric radial-latitude profile
`f : ℝ → ℝ` on `(-9/8, 9/8)` bounded by `[f_lo, f_hi]` on `[-1, 1]`. -/
def axisymmetricBoundingSurfaceP3 {c_scale f_lo f_hi : ℝ} (hc : 0 < c_scale)
    {r f : ℝ → ℝ} (hr : IsAdmissibleRadialProfile r)
    (hf_c2 : ContDiffOn ℝ 2 f (Ioo (-9 / 8) (9 / 8)))
    (hf_bounds : ∀ μ ∈ Icc (-1 : ℝ) 1, f_lo ≤ f μ ∧ f μ ≤ f_hi) :
    BoundingSurfaceP3 where
  definingFn := axisymmetricDefiningFn c_scale r f
  contDiffOn_definingFn := contDiffOn_axisymmetricDefiningFn hc hr hf_c2
  subset_punctured := by
    intro x hx
    change axisymmetricDefiningFn c_scale r f x = 0 at hx
    intro h0
    rw [h0, axisymmetricDefiningFn_zero] at hx
    norm_num at hx
  compact_carrier := by
    let u_lo := isoRadiusOfRho c_scale r f_lo
    let u_hi := isoRadiusOfRho c_scale r f_hi
    have hu_lo : 0 < u_lo := isoRadiusOfRho_pos hc r f_lo
    let A : Set Vec3 := {x : Vec3 | u_lo ≤ ‖x‖} ∩ Metric.closedBall (0 : Vec3) u_hi
    have hA_closed : IsClosed A :=
      (isClosed_le continuous_const continuous_norm).inter Metric.isClosed_closedBall
    have hA_compact : IsCompact A :=
      IsCompact.of_isClosed_subset (isCompact_closedBall (0 : Vec3) u_hi) hA_closed
        Set.inter_subset_right
    have hA_punc : A ⊆ puncturedSpace3 := fun x hx =>
      norm_pos_iff.mp (lt_of_lt_of_le hu_lo hx.1)
    have hcar_eq : {x : Vec3 | axisymmetricDefiningFn c_scale r f x = 0} =
        A ∩ (axisymmetricDefiningFn c_scale r f) ⁻¹' {(0 : ℝ)} := by
      ext x
      constructor
      · intro hx
        change axisymmetricDefiningFn c_scale r f x = 0 at hx
        have hx_ne : x ≠ 0 := by
          intro h0; rw [h0, axisymmetricDefiningFn_zero] at hx; norm_num at hx
        have h_eq : isoRhoOfRadius c_scale r ‖x‖ = f (polarCos3 x) := by
          rw [axisymmetricDefiningFn_of_ne_zero c_scale r f hx_ne] at hx
          linarith
        have hfb := hf_bounds (polarCos3 x) (polarCos3_mem_Icc hx_ne)
        have hnorm_eq : ‖x‖ = isoRadiusOfRho c_scale r (f (polarCos3 x)) := by
          rw [← h_eq, isoRadiusOfRho_isoRhoOfRadius hc hr (norm_pos_iff.mpr hx_ne)]
        have h1 : u_lo ≤ ‖x‖ := by
          rw [hnorm_eq]; exact (strictMono_isoRadiusOfRho hc hr).monotone hfb.1
        have h2 : ‖x‖ ≤ u_hi := by
          rw [hnorm_eq]; exact (strictMono_isoRadiusOfRho hc hr).monotone hfb.2
        refine ⟨⟨h1, ?_⟩, hx⟩
        rw [Metric.mem_closedBall, dist_zero_right]
        exact h2
      · exact fun hx => hx.2
    rw [hcar_eq]
    have hcontA : ContinuousOn (axisymmetricDefiningFn c_scale r f) A :=
      (contDiffOn_axisymmetricDefiningFn hc hr hf_c2).continuousOn.mono hA_punc
    exact IsCompact.of_isClosed_subset hA_compact
      (hcontA.preimage_isClosed_of_isClosed hA_closed isClosed_singleton) Set.inter_subset_left
  nonempty_carrier := by
    let u₁ := isoRadiusOfRho c_scale r (f 1)
    have hu₁ : 0 < u₁ := isoRadiusOfRho_pos hc r (f 1)
    let x₁ : Vec3 := u₁ • basisVec3 (2 : Fin 3)
    have hx₁_norm : ‖x₁‖ = u₁ := by
      dsimp [x₁]
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hu₁, norm_basisVec3_two, mul_one]
    have hx₁_ne : x₁ ≠ 0 := norm_pos_iff.mp (hx₁_norm ▸ hu₁)
    have hx₁_cos : polarCos3 x₁ = 1 := by
      unfold polarCos3
      rw [hx₁_norm]
      have hx₁_2 : x₁ 2 = u₁ := by
        dsimp [x₁]; simp [basisVec3_apply]
      rw [hx₁_2, div_self hu₁.ne']
    refine ⟨x₁, ?_⟩
    change axisymmetricDefiningFn c_scale r f x₁ = 0
    rw [axisymmetricDefiningFn_of_ne_zero c_scale r f hx₁_ne, hx₁_norm, hx₁_cos,
      isoRhoOfRadius_isoRadiusOfRho hc hr (f 1), sub_self]
  regular_carrier := by
    intro x hx
    have hx_ne : x ≠ 0 := by
      intro h0; rw [h0, axisymmetricDefiningFn_zero] at hx; norm_num at hx
    have hf_at : ContDiffAt ℝ 2 f (polarCos3 x) :=
      hf_c2.contDiffAt (isOpen_Ioo.mem_nhds (polarCos3_mem_Ioo_nine_eighths hx_ne))
    exact regular_axisymmetricDefiningFn hc hr hx_ne
      (hf_at.differentiableAt (by norm_num)).hasDerivAt
  inner_end_neg := by
    let r_in := isoRadiusOfRho c_scale r (f_lo - 1)
    refine ⟨r_in, isoRadiusOfRho_pos hc r (f_lo - 1), fun x hx hle => ?_⟩
    have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
    rw [axisymmetricDefiningFn_of_ne_zero c_scale r f hx]
    have hrho_le : isoRhoOfRadius c_scale r ‖x‖ ≤ f_lo - 1 := by
      calc isoRhoOfRadius c_scale r ‖x‖
          ≤ isoRhoOfRadius c_scale r r_in :=
            (strictMonoOn_isoRhoOfRadius hc hr).monotoneOn hx_pos
              (isoRadiusOfRho_pos hc r (f_lo - 1)) hle
        _ = f_lo - 1 := isoRhoOfRadius_isoRadiusOfRho hc hr (f_lo - 1)
    have hfb := (hf_bounds (polarCos3 x) (polarCos3_mem_Icc hx)).1
    linarith
  outer_end_pos := by
    let r_out := isoRadiusOfRho c_scale r (f_hi + 1)
    have hr_out : 0 < r_out := isoRadiusOfRho_pos hc r (f_hi + 1)
    refine ⟨r_out, hr_out, fun x hge => ?_⟩
    have hx_pos : 0 < ‖x‖ := lt_of_lt_of_le hr_out hge
    have hx_ne : x ≠ 0 := norm_pos_iff.mp hx_pos
    rw [axisymmetricDefiningFn_of_ne_zero c_scale r f hx_ne]
    have hrho_ge : f_hi + 1 ≤ isoRhoOfRadius c_scale r ‖x‖ := by
      calc f_hi + 1 = isoRhoOfRadius c_scale r r_out :=
            (isoRhoOfRadius_isoRadiusOfRho hc hr (f_hi + 1)).symm
        _ ≤ isoRhoOfRadius c_scale r ‖x‖ :=
            (strictMonoOn_isoRhoOfRadius hc hr).monotoneOn hr_out hx_pos hge
    have hfb := (hf_bounds (polarCos3 x) (polarCos3_mem_Icc hx_ne)).2
    linarith

lemma axisymmetricBoundingSurfaceP3_carrier_iff {c_scale f_lo f_hi : ℝ} (hc : 0 < c_scale)
    {r f : ℝ → ℝ} (hr : IsAdmissibleRadialProfile r)
    (hf_c2 : ContDiffOn ℝ 2 f (Ioo (-9 / 8) (9 / 8)))
    (hf_bounds : ∀ μ ∈ Icc (-1 : ℝ) 1, f_lo ≤ f μ ∧ f μ ≤ f_hi) (x : Vec3) :
    x ∈ (axisymmetricBoundingSurfaceP3 hc hr hf_c2 hf_bounds).carrier ↔
      x ≠ 0 ∧ isoRhoOfRadius c_scale r ‖x‖ = f (polarCos3 x) := by
  change axisymmetricDefiningFn c_scale r f x = 0 ↔ _
  constructor
  · intro hx
    have hx_ne : x ≠ 0 := by
      intro h0; rw [h0, axisymmetricDefiningFn_zero] at hx; norm_num at hx
    rw [axisymmetricDefiningFn_of_ne_zero c_scale r f hx_ne] at hx
    exact ⟨hx_ne, sub_eq_zero.mp hx⟩
  · rintro ⟨hx_ne, heq⟩
    rw [axisymmetricDefiningFn_of_ne_zero c_scale r f hx_ne, heq, sub_self]

lemma euclideanHausdorffMeasure_axisymmetricBoundingSurfaceP3_ne_top
    {c_scale f_lo f_hi : ℝ} (hc : 0 < c_scale)
    {r f : ℝ → ℝ} (hr : IsAdmissibleRadialProfile r)
    (hf_c2 : ContDiffOn ℝ 2 f (Ioo (-9 / 8) (9 / 8)))
    (hf_bounds : ∀ μ ∈ Icc (-1 : ℝ) 1, f_lo ≤ f μ ∧ f μ ≤ f_hi) :
    (μHE[2] : Measure Vec3)
      (axisymmetricBoundingSurfaceP3 hc hr hf_c2 hf_bounds).carrier ≠ ⊤ := by
  let S := axisymmetricBoundingSurfaceP3 hc hr hf_c2 hf_bounds
  let g : ℝ → ℝ := fun μ => isoRadiusOfRho c_scale r (f μ)
  let Ψ : Vec3 → Vec3 := fun v => g (v 2) • v
  have hsub_Ioo : Icc (-1 : ℝ) 1 ⊆ Ioo (-9 / 8 : ℝ) (9 / 8) := fun μ hμ =>
    ⟨by linarith [hμ.1], by linarith [hμ.2]⟩
  have hg_c2 : ContDiffOn ℝ 2 g (Ioo (-9 / 8) (9 / 8)) :=
    ((contDiff_isoRadiusOfRho c_scale hr).of_le (by norm_num)).comp_contDiffOn hf_c2
  have hg_cont : ContinuousOn g (Icc (-1) 1) := hg_c2.continuousOn.mono hsub_Ioo
  have hg'_cont : ContinuousOn (deriv g) (Icc (-1) 1) :=
    (hg_c2.continuousOn_deriv_of_isOpen isOpen_Ioo (by norm_num)).mono hsub_Ioo
  obtain ⟨M₀, hM₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hg_cont
  obtain ⟨M₁, hM₁⟩ := isCompact_Icc.exists_bound_of_continuousOn hg'_cont
  let C₀ : ℝ := max M₀ 0
  let C₁ : ℝ := max M₁ 0
  let K : NNReal := ⟨C₁ + C₀, by positivity⟩
  have hg_diff : ∀ μ ∈ Icc (-1 : ℝ) 1, DifferentiableAt ℝ g μ := fun μ hμ =>
    (hg_c2.contDiffAt (isOpen_Ioo.mem_nhds (hsub_Ioo hμ))).differentiableAt (by norm_num)
  have hg_lip : ∀ μ₁ ∈ Icc (-1 : ℝ) 1, ∀ μ₂ ∈ Icc (-1 : ℝ) 1,
      ‖g μ₁ - g μ₂‖ ≤ C₁ * ‖μ₁ - μ₂‖ := by
    intro μ₁ hμ₁ μ₂ hμ₂
    exact Convex.norm_image_sub_le_of_norm_deriv_le hg_diff
      (fun μ hμ => (hM₁ μ hμ).trans (le_max_left M₁ 0)) (convex_Icc (-1) 1) hμ₂ hμ₁
  have hΨ_lip : LipschitzOnWith K Ψ (Metric.sphere (0 : Vec3) 1) := by
    apply LipschitzOnWith.of_dist_le_mul
    intro v₁ hv₁ v₂ hv₂
    have hn1 : ‖v₁‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hv₁
    have hn2 : ‖v₂‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hv₂
    have hμ₁ : v₁ 2 ∈ Icc (-1 : ℝ) 1 := abs_le.mp ((abs_coord_le_norm3 v₁ 2).trans_eq hn1)
    have hμ₂ : v₂ 2 ∈ Icc (-1 : ℝ) 1 := abs_le.mp ((abs_coord_le_norm3 v₂ 2).trans_eq hn2)
    rw [dist_eq_norm, dist_eq_norm]
    have hdecomp : Ψ v₁ - Ψ v₂ = (g (v₁ 2) - g (v₂ 2)) • v₁ + g (v₂ 2) • (v₁ - v₂) := by
      dsimp [Ψ]; module
    rw [hdecomp]
    have h1 : ‖(g (v₁ 2) - g (v₂ 2)) • v₁‖ ≤ C₁ * ‖v₁ - v₂‖ := by
      rw [norm_smul, hn1, mul_one]
      have hcoord_diff : ‖v₁ 2 - v₂ 2‖ ≤ ‖v₁ - v₂‖ := by
        rw [Real.norm_eq_abs]
        exact abs_coord_le_norm3 (v₁ - v₂) 2
      exact (hg_lip (v₁ 2) hμ₁ (v₂ 2) hμ₂).trans
        (mul_le_mul_of_nonneg_left hcoord_diff (le_max_right M₁ 0))
    have h2 : ‖g (v₂ 2) • (v₁ - v₂)‖ ≤ C₀ * ‖v₁ - v₂‖ := by
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_right
        ((hM₀ (v₂ 2) hμ₂).trans (le_max_left M₀ 0)) (norm_nonneg _)
    calc ‖(g (v₁ 2) - g (v₂ 2)) • v₁ + g (v₂ 2) • (v₁ - v₂)‖
        ≤ ‖(g (v₁ 2) - g (v₂ 2)) • v₁‖ + ‖g (v₂ 2) • (v₁ - v₂)‖ := norm_add_le _ _
      _ ≤ C₁ * ‖v₁ - v₂‖ + C₀ * ‖v₁ - v₂‖ := add_le_add h1 h2
      _ = (K : ℝ) * ‖v₁ - v₂‖ := by change _ = (C₁ + C₀) * _; ring
  have hsub_img : S.carrier ⊆ Ψ '' Metric.sphere (0 : Vec3) 1 := by
    intro x hx
    obtain ⟨hx_ne, hrho_eq⟩ :=
      (axisymmetricBoundingSurfaceP3_carrier_iff hc hr hf_c2 hf_bounds x).mp hx
    have hu : 0 < ‖x‖ := norm_pos_iff.mpr hx_ne
    let v : Vec3 := (‖x‖⁻¹) • x
    have hv_sphere : v ∈ Metric.sphere (0 : Vec3) 1 := by
      rw [Metric.mem_sphere, dist_zero_right]
      dsimp [v]
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hu), inv_mul_cancel₀ hu.ne']
    refine ⟨v, hv_sphere, ?_⟩
    have hv2 : v 2 = polarCos3 x := by
      dsimp [v, polarCos3]; ring
    have hgv : g (v 2) = ‖x‖ := by
      dsimp [g]
      rw [hv2, ← hrho_eq, isoRadiusOfRho_isoRhoOfRadius hc hr hu]
    dsimp [Ψ]
    rw [hgv]
    dsimp [v]
    rw [smul_smul, mul_inv_cancel₀ hu.ne', one_smul]
  have hlt_top : (μHE[2] : Measure Vec3) S.carrier < ⊤ := by
    calc (μHE[2] : Measure Vec3) S.carrier
        ≤ (μHE[2] : Measure Vec3) (Ψ '' Metric.sphere (0 : Vec3) 1) := measure_mono hsub_img
      _ ≤ (K : ℝ≥0∞) ^ 2 * (μHE[2] : Measure Vec3) (Metric.sphere (0 : Vec3) 1) :=
          hΨ_lip.euclideanHausdorffMeasure_image_le 2
      _ = (K : ℝ≥0∞) ^ 2 * ENNReal.ofReal (4 * Real.pi * 1 ^ 2) := by
          rw [euclideanHausdorffMeasure_sphere3 zero_le_one]
      _ < ⊤ := ENNReal.mul_lt_top (ENNReal.pow_lt_top ENNReal.coe_lt_top) ENNReal.ofReal_lt_top
  exact hlt_top.ne

lemma riemannianSurfaceAreaP3_axisymmetric_lower_bound
    {c_scale f_lo f_hi r_min : ℝ} (hc : 0 < c_scale) (hr_min : 0 < r_min)
    {r f : ℝ → ℝ} (hr : IsAdmissibleRadialProfile r)
    (hf_c2 : ContDiffOn ℝ 2 f (Ioo (-9 / 8) (9 / 8)))
    (hf_bounds : ∀ μ ∈ Icc (-1 : ℝ) 1, f_lo ≤ f μ ∧ f μ ≤ f_hi)
    (hr_on : ∀ ρ ∈ Icc f_lo f_hi, r_min ≤ r ρ) :
    4 * Real.pi * r_min ^ 2 * Real.exp (-2 * ∫ s in f_lo..f_hi, (r s)⁻¹) ≤
      riemannianSurfaceAreaP3 (axisymmetricG3 c_scale r)
        (axisymmetricBoundingSurfaceP3 hc hr hf_c2 hf_bounds) := by
  let S := axisymmetricBoundingSurfaceP3 hc hr hf_c2 hf_bounds
  let u_lo := isoRadiusOfRho c_scale r f_lo
  let u_hi := isoRadiusOfRho c_scale r f_hi
  have hu_lo : 0 < u_lo := isoRadiusOfRho_pos hc r f_lo
  have hu_hi : 0 < u_hi := isoRadiusOfRho_pos hc r f_hi
  let c_min := (r_min / u_hi) ^ 2
  have hc_min : 0 < c_min := pow_pos (div_pos hr_min hu_hi) 2
  have hfin : (μHE[2] : Measure Vec3) S.carrier ≠ ⊤ :=
    euclideanHausdorffMeasure_axisymmetricBoundingSurfaceP3_ne_top hc hr hf_c2 hf_bounds
  have hcont : ContinuousOn (fun x : Vec3 => axisymmetricConformalFactor c_scale r ‖x‖)
      S.carrier :=
    ((contDiffOn_radial (contDiffOn_axisymmetricConformalFactor hc hr)).continuousOn).mono
      S.subset_punctured
  have hsub : ∀ x ∈ S.carrier, u_lo ≤ ‖x‖ ∧ c_min ≤ axisymmetricConformalFactor c_scale r ‖x‖ := by
    intro x hx
    obtain ⟨hx_ne, hrho_eq⟩ :=
      (axisymmetricBoundingSurfaceP3_carrier_iff hc hr hf_c2 hf_bounds x).mp hx
    have hu : 0 < ‖x‖ := norm_pos_iff.mpr hx_ne
    have hfb := hf_bounds (polarCos3 x) (polarCos3_mem_Icc hx_ne)
    have hnorm_eq : ‖x‖ = isoRadiusOfRho c_scale r (f (polarCos3 x)) := by
      rw [← hrho_eq, isoRadiusOfRho_isoRhoOfRadius hc hr hu]
    have hnorm_ge : u_lo ≤ ‖x‖ := by
      rw [hnorm_eq]; exact (strictMono_isoRadiusOfRho hc hr).monotone hfb.1
    have hnorm_le : ‖x‖ ≤ u_hi := by
      rw [hnorm_eq]; exact (strictMono_isoRadiusOfRho hc hr).monotone hfb.2
    have hr_ge : r_min ≤ r (isoRhoOfRadius c_scale r ‖x‖) := by
      rw [hrho_eq]; exact hr_on (polarCos3 x |> f) hfb
    refine ⟨hnorm_ge, ?_⟩
    unfold axisymmetricConformalFactor
    dsimp [c_min]
    have hdiv_le : r_min / u_hi ≤ r (isoRhoOfRadius c_scale r ‖x‖) / ‖x‖ :=
      div_le_div₀ (hr.pos _).le hr_ge hu hnorm_le
    exact pow_le_pow_left₀ (by positivity) hdiv_le 2
  have harea := riemannianSurfaceAreaP3_conformal_lower_bound hu_lo hc_min hfin hcont hsub
  have hratio : u_lo ^ 2 * c_min = r_min ^ 2 * Real.exp (-2 * ∫ s in f_lo..f_hi, (r s)⁻¹) := by
    dsimp [u_lo, u_hi, c_min]
    unfold isoRadiusOfRho isoLogU
    have hint_cont : Continuous (fun s : ℝ => (r s)⁻¹) := (contDiff_inv_radialProfile hr).continuous
    have hsplit : (∫ s in (0 : ℝ)..f_lo, (r s)⁻¹) + (∫ s in f_lo..f_hi, (r s)⁻¹) =
        ∫ s in (0 : ℝ)..f_hi, (r s)⁻¹ :=
      intervalIntegral.integral_add_adjacent_intervals
        (hint_cont.intervalIntegrable 0 f_lo) (hint_cont.intervalIntegrable f_lo f_hi)
    have hdiff_int : (∫ s in (0 : ℝ)..f_lo, (r s)⁻¹) - (∫ s in (0 : ℝ)..f_hi, (r s)⁻¹) =
        -(∫ s in f_lo..f_hi, (r s)⁻¹) := by linarith
    have hexp_pos : 0 < Real.exp (∫ s in (0 : ℝ)..f_hi, (r s)⁻¹) := Real.exp_pos _
    have hexp_quot :
        Real.exp (∫ s in (0 : ℝ)..f_lo, (r s)⁻¹) / Real.exp (∫ s in (0 : ℝ)..f_hi, (r s)⁻¹) =
        Real.exp (-(∫ s in f_lo..f_hi, (r s)⁻¹)) := by
      rw [← Real.exp_sub, hdiff_int]
    have hexp_sq : (Real.exp (-(∫ s in f_lo..f_hi, (r s)⁻¹))) ^ 2 =
        Real.exp (-2 * ∫ s in f_lo..f_hi, (r s)⁻¹) := by
      rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
    rw [← hexp_sq, ← hexp_quot]
    field_simp [hc.ne', hexp_pos.ne']
  unfold axisymmetricG3
  calc 4 * Real.pi * r_min ^ 2 * Real.exp (-2 * ∫ s in f_lo..f_hi, (r s)⁻¹)
      = 4 * Real.pi * (u_lo ^ 2 * c_min) := by rw [hratio]; ring
    _ = 4 * Real.pi * u_lo ^ 2 * c_min := by ring
    _ ≤ riemannianSurfaceAreaP3 (conformalMetric3 (axisymmetricConformalFactor c_scale r)) S :=
        harea

/-! ### 4. Pointwise `axisymmetricK3` decay and `isCompleteTwoEndedAFVacuumData3_axisymmetric` -/

lemma tendsto_isoRhoOfRadius_atTop {c_scale : ℝ} (hc : 0 < c_scale)
    {r : ℝ → ℝ} (hr : IsAdmissibleRadialProfile r) :
    Tendsto (isoRhoOfRadius c_scale r) atTop atTop := by
  rw [Filter.tendsto_atTop_atTop]
  intro b
  refine ⟨max 1 (isoRadiusOfRho c_scale r b), fun u hu => ?_⟩
  have hu_pos : 0 < u := lt_of_lt_of_le one_pos ((le_max_left _ _).trans hu)
  calc b = isoRhoOfRadius c_scale r (isoRadiusOfRho c_scale r b) :=
        (isoRhoOfRadius_isoRadiusOfRho hc hr b).symm
    _ ≤ isoRhoOfRadius c_scale r u :=
        (strictMonoOn_isoRhoOfRadius hc hr).monotoneOn
          (isoRadiusOfRho_pos hc r b) hu_pos ((le_max_right _ _).trans hu)

private lemma abs_pderiv3_radial_mul_spatial
    {c_scale : ℝ} (hc : 0 < c_scale) {r F : ℝ → ℝ} (hr : IsAdmissibleRadialProfile r)
    {G : Vec3 → ℝ} {x : Vec3} (hx : x ≠ 0) {F' B_F B_dF c_G c_dG : ℝ}
    (hF : HasDerivAt F F' (isoRhoOfRadius c_scale r ‖x‖))
    (hG : DifferentiableAt ℝ G x)
    (hBF : |F (isoRhoOfRadius c_scale r ‖x‖)| ≤ B_F)
    (hBdF : |F' * r (isoRhoOfRadius c_scale r ‖x‖)| ≤ B_dF)
    (_hcG : 0 ≤ c_G) (_hc_dG : 0 ≤ c_dG)
    (hBG : |G x| ≤ c_G / ‖x‖ ^ 2) (a : Fin 3)
    (hBdG : |pderiv3 a G x| ≤ c_dG / ‖x‖ ^ 3) :
    |pderiv3 a (fun z => F (isoRhoOfRadius c_scale r ‖z‖) * G z) x| ≤
      (c_G * B_dF + c_dG * B_F) / ‖x‖ ^ 3 := by
  have hu : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hBF_nn : 0 ≤ B_F := (abs_nonneg _).trans hBF
  have hBdF_nn : 0 ≤ B_dF := (abs_nonneg _).trans hBdF
  have hdF_z := differentiableAt_comp_isoRhoOfRadius_norm hc hr hx hF.differentiableAt
  rw [pderiv3_mul hdF_z hG a, pderiv3_comp_isoRhoOfRadius_norm a hc hr hx hF, radSqP3_eq_norm_sq]
  have hxa : |x a| / ‖x‖ ≤ 1 := (div_le_one hu).mpr (abs_coord_le_norm3 x a)
  have ht1 : |(F' * r (isoRhoOfRadius c_scale r ‖x‖) * x a / ‖x‖ ^ 2) * G x| ≤
      (c_G * B_dF) / ‖x‖ ^ 3 := by
    have h1 : |F' * r (isoRhoOfRadius c_scale r ‖x‖) * x a / ‖x‖ ^ 2| ≤ B_dF / ‖x‖ := by
      rw [abs_div, abs_mul, abs_of_pos (pow_pos hu 2)]
      have hrew : |F' * r (isoRhoOfRadius c_scale r ‖x‖)| * |x a| / ‖x‖ ^ 2 =
          (|F' * r (isoRhoOfRadius c_scale r ‖x‖)| * (|x a| / ‖x‖)) / ‖x‖ := by
        field_simp [hu.ne']
      rw [hrew]
      refine div_le_div_of_nonneg_right ?_ hu.le
      calc |F' * r (isoRhoOfRadius c_scale r ‖x‖)| * (|x a| / ‖x‖)
          ≤ B_dF * 1 := mul_le_mul hBdF hxa (by positivity) hBdF_nn
        _ = B_dF := mul_one _
    rw [abs_mul]
    calc |F' * r (isoRhoOfRadius c_scale r ‖x‖) * x a / ‖x‖ ^ 2| * |G x|
        ≤ (B_dF / ‖x‖) * (c_G / ‖x‖ ^ 2) :=
          mul_le_mul h1 hBG (abs_nonneg _) (div_nonneg hBdF_nn hu.le)
      _ = (c_G * B_dF) / ‖x‖ ^ 3 := by field_simp [hu.ne']
  have ht2 : |F (isoRhoOfRadius c_scale r ‖x‖) * pderiv3 a G x| ≤ (c_dG * B_F) / ‖x‖ ^ 3 := by
    rw [abs_mul]
    calc |F (isoRhoOfRadius c_scale r ‖x‖)| * |pderiv3 a G x|
        ≤ B_F * (c_dG / ‖x‖ ^ 3) :=
          mul_le_mul hBF hBdG (abs_nonneg _) hBF_nn
      _ = (c_dG * B_F) / ‖x‖ ^ 3 := by ring
  exact (abs_add_le _ _).trans (by rw [add_div]; linarith)

private lemma abs_pderiv3_const_div_radSq
    (a : Fin 3) (c₀ : ℝ) {x : Vec3} (hx : x ≠ 0) :
    DifferentiableAt ℝ (fun z => c₀ * (radSqP3 z)⁻¹) x ∧
      |c₀ * (radSqP3 x)⁻¹| ≤ |c₀| / ‖x‖ ^ 2 ∧
      |pderiv3 a (fun z => c₀ * (radSqP3 z)⁻¹) x| ≤ (2 * |c₀|) / ‖x‖ ^ 3 := by
  have hu : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hQ : 0 < radSqP3 x := radSqP3_pos hx
  have hd_inv : HasDerivAt (fun q : ℝ => q⁻¹) (-((radSqP3 x) ^ 2)⁻¹) (radSqP3 x) :=
    hasDerivAt_inv hQ.ne'
  have hd_z : DifferentiableAt ℝ (fun z => (radSqP3 z)⁻¹) x :=
    hd_inv.differentiableAt.comp x (differentiableAt_radSqP3 x)
  refine ⟨hd_z.const_mul c₀, ?_, ?_⟩
  · rw [abs_mul, radSqP3_eq_norm_sq, abs_inv, abs_of_pos (pow_pos hu 2), div_eq_mul_inv]
  · rw [pderiv3_const_mul hd_z c₀ a, pderiv3_comp_scalar a hd_inv (differentiableAt_radSqP3 x),
      pderiv3_radSqP3, radSqP3_eq_norm_sq]
    have hxa : |x a| ≤ ‖x‖ := abs_coord_le_norm3 x a
    have hrew : c₀ * (-((‖x‖ ^ 2) ^ 2)⁻¹ * (2 * x a)) = -(2 * c₀ * x a) / ‖x‖ ^ 4 := by
      field_simp [hu.ne']
    rw [hrew, abs_div, abs_neg, abs_mul, abs_mul, abs_of_pos two_pos,
      abs_of_pos (pow_pos hu 4), div_le_div_iff₀ (pow_pos hu 4) (pow_pos hu 3)]
    have h1 : 2 * |c₀| * |x a| * ‖x‖ ^ 3 ≤ 2 * |c₀| * ‖x‖ * ‖x‖ ^ 3 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hxa (by positivity)) (by positivity)
    linarith [show 2 * |c₀| * ‖x‖ * ‖x‖ ^ 3 = 2 * |c₀| * ‖x‖ ^ 4 by ring]

private lemma abs_pderiv3_homog_div_radSq
    (a : Fin 3) {H : Vec3 → ℝ} {x : Vec3} (hx : x ≠ 0)
    (hH : DifferentiableAt ℝ H x) (k : ℕ)
    {c_H c_dH : ℝ} (hcH : 0 ≤ c_H)
    (hBH : |H x| ≤ c_H * ‖x‖ ^ (2 * (k + 1)))
    (hBdH : |pderiv3 a H x| ≤ c_dH * ‖x‖ ^ (2 * k + 1)) :
    DifferentiableAt ℝ (fun z => H z * ((radSqP3 z) ^ (k + 2))⁻¹) x ∧
      |H x * ((radSqP3 x) ^ (k + 2))⁻¹| ≤ c_H / ‖x‖ ^ 2 ∧
      |pderiv3 a (fun z => H z * ((radSqP3 z) ^ (k + 2))⁻¹) x| ≤
        (c_dH + 2 * ((k + 2 : ℕ) : ℝ) * c_H) / ‖x‖ ^ 3 := by
  have hu : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hQ : 0 < radSqP3 x := radSqP3_pos hx
  let m : ℕ := k + 2
  have hd_pow : HasDerivAt (fun q : ℝ => (q ^ m)⁻¹)
      (-((m : ℝ) * (radSqP3 x) ^ (m - 1)) / ((radSqP3 x) ^ m) ^ 2) (radSqP3 x) := by
    have hp : HasDerivAt (fun q : ℝ => q ^ m) ((m : ℝ) * (radSqP3 x) ^ (m - 1)) (radSqP3 x) := by
      simpa using hasDerivAt_pow m (radSqP3 x)
    exact hp.inv (pow_ne_zero m hQ.ne')
  have hd_inv : DifferentiableAt ℝ (fun z => ((radSqP3 z) ^ m)⁻¹) x :=
    hd_pow.differentiableAt.comp x (differentiableAt_radSqP3 x)
  refine ⟨hH.mul hd_inv, ?_, ?_⟩
  · rw [abs_mul, radSqP3_eq_norm_sq, abs_inv, abs_of_pos (pow_pos (pow_pos hu 2) m)]
    have hpow_eq : (‖x‖ ^ 2) ^ m = ‖x‖ ^ (2 * (k + 1)) * ‖x‖ ^ 2 := by
      dsimp [m]; rw [← pow_mul, ← pow_add]; congr 1
    rw [hpow_eq]
    calc |H x| * (‖x‖ ^ (2 * (k + 1)) * ‖x‖ ^ 2)⁻¹
        ≤ (c_H * ‖x‖ ^ (2 * (k + 1))) * (‖x‖ ^ (2 * (k + 1)) * ‖x‖ ^ 2)⁻¹ :=
          mul_le_mul_of_nonneg_right hBH (by positivity)
      _ = c_H / ‖x‖ ^ 2 := by
          have hp1 : ‖x‖ ^ (2 * (k + 1)) ≠ 0 := pow_ne_zero _ hu.ne'
          field_simp [hu.ne', hp1]
  · rw [pderiv3_mul hH hd_inv a,
      pderiv3_comp_scalar a hd_pow (differentiableAt_radSqP3 x), pderiv3_radSqP3]
    have ht1 : |pderiv3 a H x * ((radSqP3 x) ^ m)⁻¹| ≤ c_dH / ‖x‖ ^ 3 := by
      rw [abs_mul, radSqP3_eq_norm_sq, abs_inv, abs_of_pos (pow_pos (pow_pos hu 2) m)]
      have hpow_eq : (‖x‖ ^ 2) ^ m = ‖x‖ ^ (2 * k + 1) * ‖x‖ ^ 3 := by
        dsimp [m]; rw [← pow_mul, ← pow_add]; congr 1
      rw [hpow_eq]
      calc |pderiv3 a H x| * (‖x‖ ^ (2 * k + 1) * ‖x‖ ^ 3)⁻¹
          ≤ (c_dH * ‖x‖ ^ (2 * k + 1)) * (‖x‖ ^ (2 * k + 1))⁻¹ * (‖x‖ ^ 3)⁻¹ := by
            rw [mul_inv, ← mul_assoc]
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hBdH (by positivity)) (by positivity)
        _ = c_dH / ‖x‖ ^ 3 := by
            have hp1 : ‖x‖ ^ (2 * k + 1) ≠ 0 := pow_ne_zero _ hu.ne'
            field_simp [hu.ne', hp1]
    have ht2 : |H x * ((-((m : ℝ) * (radSqP3 x) ^ (m - 1)) / ((radSqP3 x) ^ m) ^ 2) * (2 * x a))| ≤
        (2 * (m : ℝ) * c_H) / ‖x‖ ^ 3 := by
      have hQ_pow : (radSqP3 x) ^ (m - 1) / ((radSqP3 x) ^ m) ^ 2 = (radSqP3 x)⁻¹ ^ (k + 3) := by
        have h1 : (radSqP3 x) ^ (m - 1) = (radSqP3 x) ^ (k + 1) := rfl
        have h2 : ((radSqP3 x) ^ m) ^ 2 = (radSqP3 x) ^ (k + 1) * (radSqP3 x) ^ (k + 3) := by
          dsimp [m]; rw [← pow_mul, ← pow_add]; congr 1; omega
        rw [h1, h2, inv_pow]
        have hp1 : (radSqP3 x) ^ (k + 1) ≠ 0 := pow_ne_zero _ hQ.ne'
        have hp2 : (radSqP3 x) ^ (k + 3) ≠ 0 := pow_ne_zero _ hQ.ne'
        field_simp [hp1, hp2]
      have hrew : H x * ((-((m : ℝ) * (radSqP3 x) ^ (m - 1)) / ((radSqP3 x) ^ m) ^ 2) * (2 * x a)) =
          -(2 * (m : ℝ) * H x * x a) * ((radSqP3 x) ^ (m - 1) / ((radSqP3 x) ^ m) ^ 2) := by ring
      rw [hrew, hQ_pow, radSqP3_eq_norm_sq, abs_mul, abs_neg, abs_mul, abs_mul,
        abs_of_pos (by dsimp [m]; positivity : 0 < 2 * (m : ℝ)),
        abs_pow, abs_inv, abs_of_pos (pow_pos hu 2), ← inv_pow, ← pow_mul]
      have hxa : |x a| ≤ ‖x‖ := abs_coord_le_norm3 x a
      have hprod : |H x| * |x a| ≤ c_H * ‖x‖ ^ (2 * k + 3) := by
        calc |H x| * |x a| ≤ (c_H * ‖x‖ ^ (2 * (k + 1))) * ‖x‖ :=
              mul_le_mul hBH hxa (abs_nonneg _) (by positivity)
          _ = c_H * ‖x‖ ^ (2 * k + 3) := by
              rw [mul_assoc, ← pow_succ]; rfl
      have hpow2 : 2 * (k + 3) = (2 * k + 3) + 3 := by omega
      rw [hpow2, pow_add, inv_pow, inv_pow]
      calc 2 * (m : ℝ) * |H x| * |x a| * ((‖x‖ ^ (2 * k + 3))⁻¹ * (‖x‖ ^ 3)⁻¹)
          = 2 * (m : ℝ) * (|H x| * |x a|) * (‖x‖ ^ (2 * k + 3))⁻¹ * (‖x‖ ^ 3)⁻¹ := by ring
        _ ≤ 2 * (m : ℝ) * (c_H * ‖x‖ ^ (2 * k + 3)) * (‖x‖ ^ (2 * k + 3))⁻¹ * (‖x‖ ^ 3)⁻¹ := by
            gcongr
        _ = (2 * (m : ℝ) * c_H) / ‖x‖ ^ 3 := by
            have hp1 : ‖x‖ ^ (2 * k + 3) ≠ 0 := pow_ne_zero _ hu.ne'
            field_simp [hu.ne', hp1]
    refine (abs_add_le _ _).trans ?_
    calc |pderiv3 a H x * ((radSqP3 x) ^ m)⁻¹| +
          |H x * ((-((m : ℝ) * (radSqP3 x) ^ (m - 1)) / ((radSqP3 x) ^ m) ^ 2) * (2 * x a))|
        ≤ c_dH / ‖x‖ ^ 3 + (2 * (m : ℝ) * c_H) / ‖x‖ ^ 3 := add_le_add ht1 ht2
      _ = (c_dH + 2 * ((k + 2 : ℕ) : ℝ) * c_H) / ‖x‖ ^ 3 := by dsimp [m]; ring

private lemma ax_scaled_coeff_bounds {ρ M : ℝ} (hM : 1 ≤ M)
    {r d q0 B S : ℝ → ℝ} (hr_pos : 0 < r ρ) (hB : |B ρ| ≤ M) (hS : |S ρ| ≤ M)
    (hdr2 : (r ρ) ^ 2 * |d ρ| ≤ M)
    (hqr2 : (r ρ) ^ 2 * |q0 ρ| ≤ M)
    (hA2_b : |axA2 (B ρ) (S ρ)| ≤ 2 * M ^ 2)
    (hA0_b : (r ρ) ^ 2 * |axA0 (d ρ) (q0 ρ) (B ρ) (S ρ)| ≤ 5 * M ^ 3) :
    |(r ρ) ^ 2 * axK0 (d ρ) (q0 ρ) (S ρ)| ≤ 6 * M ^ 3 ∧
    |(r ρ) ^ 2 * axK1 (d ρ) (S ρ)| ≤ 6 * M ^ 3 ∧
    |(r ρ) ^ 2 * axK2 (d ρ) (q0 ρ) (B ρ) (S ρ)| ≤ 6 * M ^ 3 ∧
    |(r ρ) ^ 2 * axK3 (d ρ) (B ρ) (S ρ)| ≤ 6 * M ^ 3 ∧
    |(r ρ) ^ 2 * axK4 (d ρ) (S ρ)| ≤ 6 * M ^ 3 ∧
    |(r ρ) ^ 2 * axK5 (d ρ) (B ρ) (S ρ)| ≤ 6 * M ^ 3 := by
  have hM0 : 0 ≤ M := zero_le_one.trans hM
  have hM12 : M ≤ M ^ 2 := by
    simpa using pow_le_pow_right₀ hM (show 1 ≤ 2 by decide)
  have hM23 : M ^ 2 ≤ M ^ 3 := by
    simpa using pow_le_pow_right₀ hM (show 2 ≤ 3 by decide)
  let F0 : ℝ → ℝ := fun s => (r s) ^ 2 * axK0 (d s) (q0 s) (S s)
  let F1 : ℝ → ℝ := fun s => (r s) ^ 2 * axK1 (d s) (S s)
  let F2 : ℝ → ℝ := fun s => (r s) ^ 2 * axK2 (d s) (q0 s) (B s) (S s)
  let F3 : ℝ → ℝ := fun s => (r s) ^ 2 * axK3 (d s) (B s) (S s)
  let F4 : ℝ → ℝ := fun s => (r s) ^ 2 * axK4 (d s) (S s)
  let F5 : ℝ → ℝ := fun s => (r s) ^ 2 * axK5 (d s) (B s) (S s)
  have h2_abs : |(2 : ℝ)| = 2 := by norm_num
  have hBF0 : |F0 ρ| ≤ 6 * M ^ 3 := by
    dsimp [F0]; unfold axK0
    rw [abs_mul, abs_of_pos (pow_pos hr_pos 2), abs_div, h2_abs]
    have h1 : (r ρ) ^ 2 * |q0 ρ - S ρ * d ρ| ≤ M + M * M := by
      calc (r ρ) ^ 2 * |q0 ρ - S ρ * d ρ|
          ≤ (r ρ) ^ 2 * (|q0 ρ| + |S ρ| * |d ρ|) :=
            mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (by rw [abs_mul])) (by positivity)
        _ = (r ρ) ^ 2 * |q0 ρ| + |S ρ| * ((r ρ) ^ 2 * |d ρ|) := by ring
        _ ≤ M + M * M := add_le_add hqr2 (mul_le_mul hS hdr2 (by positivity) hM0)
    linarith only [hM0,h1,hM12,hM23]
  have hBF1 : |F1 ρ| ≤ 6 * M ^ 3 := by
    dsimp [F1]; unfold axK1
    rw [abs_mul, abs_of_pos (pow_pos hr_pos 2), abs_div, h2_abs]
    have h1 : (r ρ) ^ 2 * |d ρ + S ρ * d ρ| ≤ M + M * M := by
      calc (r ρ) ^ 2 * |d ρ + S ρ * d ρ|
          ≤ (r ρ) ^ 2 * (|d ρ| + |S ρ| * |d ρ|) :=
            mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (by rw [abs_mul])) (by positivity)
        _ = (r ρ) ^ 2 * |d ρ| + |S ρ| * ((r ρ) ^ 2 * |d ρ|) := by ring
        _ ≤ M + M * M := add_le_add hdr2 (mul_le_mul hS hdr2 (by positivity) hM0)
    linarith only [hM0,h1,hM12,hM23]
  have hBF2 : |F2 ρ| ≤ 6 * M ^ 3 := by
    have hrew : F2 ρ = (r ρ) ^ 2 * axA0 (d ρ) (q0 ρ) (B ρ) (S ρ) - F0 ρ := by
      dsimp [F2, F0]; unfold axK2 axK0; ring
    have hF0_small : |F0 ρ| ≤ M ^ 3 := by
      dsimp [F0]; unfold axK0
      rw [abs_mul, abs_of_pos (pow_pos hr_pos 2), abs_div, h2_abs]
      have h1 : (r ρ) ^ 2 * |q0 ρ - S ρ * d ρ| ≤ M + M * M := by
        calc (r ρ) ^ 2 * |q0 ρ - S ρ * d ρ|
            ≤ (r ρ) ^ 2 * (|q0 ρ| + |S ρ| * |d ρ|) :=
              mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (by rw [abs_mul])) (by positivity)
          _ = (r ρ) ^ 2 * |q0 ρ| + |S ρ| * ((r ρ) ^ 2 * |d ρ|) := by ring
          _ ≤ M + M * M := add_le_add hqr2 (mul_le_mul hS hdr2 (by positivity) hM0)
      linarith only [hM0,h1,hM12,hM23]
    rw [hrew]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_of_pos (pow_pos hr_pos 2)]
    linarith only [hA0_b,hF0_small]
  have hBF3 : |F3 ρ| ≤ 6 * M ^ 3 := by
    dsimp [F3]; unfold axK3
    rw [abs_mul, abs_of_pos (pow_pos hr_pos 2)]
    have h1 : |axA2 (B ρ) (S ρ) * d ρ + 2 * B ρ * d ρ + (S ρ * d ρ - d ρ) / 2| ≤
        (2 * M ^ 2 + 2 * M + (M + 1) / 2) * |d ρ| := by
      have ha : |axA2 (B ρ) (S ρ) * d ρ| ≤ 2 * M ^ 2 * |d ρ| := by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_right hA2_b (abs_nonneg _)
      have hb : |2 * B ρ * d ρ| ≤ 2 * M * |d ρ| := by
        rw [abs_mul, abs_mul, h2_abs]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hB zero_le_two) (abs_nonneg _)
      have hc1 : |(S ρ * d ρ - d ρ) / 2| ≤ ((M + 1) / 2) * |d ρ| := by
        rw [show S ρ * d ρ - d ρ = (S ρ - 1) * d ρ by ring, abs_div, abs_mul, h2_abs]
        have hs1 : |S ρ - 1| ≤ M + 1 := (abs_sub _ _).trans (by norm_num; linarith only [hS])
        calc |S ρ - 1| * |d ρ| / 2 ≤ ((M + 1) * |d ρ|) / 2 :=
              div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hs1 (abs_nonneg _)) zero_le_two
          _ = ((M + 1) / 2) * |d ρ| := by ring
      exact ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)).trans (by linarith only [ha,hb,hc1])
    calc (r ρ) ^ 2 * |axA2 (B ρ) (S ρ) * d ρ + 2 * B ρ * d ρ + (S ρ * d ρ - d ρ) / 2|
        ≤ (r ρ) ^ 2 * ((2 * M ^ 2 + 2 * M + (M + 1) / 2) * |d ρ|) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = (2 * M ^ 2 + 2 * M + (M + 1) / 2) * ((r ρ) ^ 2 * |d ρ|) := by ring
      _ ≤ (2 * M ^ 2 + 2 * M + (M + 1) / 2) * M :=
          mul_le_mul_of_nonneg_left hdr2 (by positivity)
      _ ≤ 6 * M ^ 3 := by linarith only [hM0,hM12,hM23]
  have hBF4 : |F4 ρ| ≤ 6 * M ^ 3 := by
    dsimp [F4]; unfold axK4
    rw [abs_mul, abs_mul, abs_of_pos (pow_pos hr_pos 2)]
    calc (r ρ) ^ 2 * (|S ρ| * |d ρ|) = |S ρ| * ((r ρ) ^ 2 * |d ρ|) := by ring
      _ ≤ M * M := mul_le_mul hS hdr2 (by positivity) hM0
      _ ≤ 6 * M ^ 3 := by linarith only [hM0,hM12,hM23]
  have hBF5 : |F5 ρ| ≤ 6 * M ^ 3 := by
    dsimp [F5]; unfold axK5
    rw [abs_mul, abs_neg, abs_of_pos (pow_pos hr_pos 2)]
    calc (r ρ) ^ 2 * |S ρ * d ρ + B ρ * d ρ|
        ≤ (r ρ) ^ 2 * ((|S ρ| + |B ρ|) * |d ρ|) := by
          gcongr; exact (abs_add_le _ _).trans (by rw [abs_mul, abs_mul]; linarith only)
      _ = (|S ρ| + |B ρ|) * ((r ρ) ^ 2 * |d ρ|) := by ring
      _ ≤ (M + M) * M := mul_le_mul (add_le_add hS hB) hdr2 (by positivity) (by positivity)
      _ ≤ 6 * M ^ 3 := by linarith only [hM0,hM12,hM23]
  exact ⟨hBF0,hBF1,hBF2,hBF3,hBF4,hBF5⟩

private lemma ax_scaled_ode_bounds {ρ M : ℝ} (hM : 1 ≤ M)
    {r rp d q0 B S : ℝ → ℝ} (hr_pos : 0 < r ρ) (hrp : |rp ρ| ≤ M)
    (hB : |B ρ| ≤ M) (hS : |S ρ| ≤ M)
    (hdr2 : (r ρ) ^ 2 * |d ρ| ≤ M)
    (hqr2 : (r ρ) ^ 2 * |q0 ρ| ≤ M)
    (hB2 : (B ρ) ^ 2 ≤ M ^ 2)
    (hS2 : (S ρ) ^ 2 ≤ M ^ 2)
    (hA0_b : (r ρ) ^ 2 * |axA0 (d ρ) (q0 ρ) (B ρ) (S ρ)| ≤ 5 * M ^ 3) :
    let dp0 := (d ρ / r ρ) * ((-2 * (B ρ) ^ 2 + (S ρ) ^ 2 / 2 - 3 / 2) * rp ρ + 3 * B ρ)
    let q0p0 := ((2 * axA0 (d ρ) (q0 ρ) (B ρ) (S ρ) - q0 ρ) * rp ρ - B ρ * d ρ) / r ρ
    let Bp0 := ((2 * (B ρ) ^ 3 - B ρ * (S ρ) ^ 2 / 2 - 3 * B ρ / 2) * rp ρ -
        (B ρ) ^ 2 - (S ρ) ^ 2 / 2 - 2 * S ρ - 1 / 2) / r ρ
    (r ρ) ^ 3 * |dp0| ≤ 8 * M ^ 4 ∧ (r ρ) ^ 3 * |q0p0| ≤ 12 * M ^ 4 ∧ r ρ * |Bp0| ≤ 10 * M ^ 4 := by
  intro dp0 q0p0 Bp0
  have hM0 : 0 ≤ M := zero_le_one.trans hM
  have hM12 : M ≤ M ^ 2 := by
    simpa using pow_le_pow_right₀ hM (show 1 ≤ 2 by decide)
  have hM23 : M ^ 2 ≤ M ^ 3 := by
    simpa using pow_le_pow_right₀ hM (show 2 ≤ 3 by decide)
  have hM34 : M ^ 3 ≤ M ^ 4 := by
    simpa using pow_le_pow_right₀ hM (show 3 ≤ 4 by decide)
  have h2_abs : |(2 : ℝ)| = 2 := by norm_num
  have hrdp_b : (r ρ) ^ 3 * |dp0| ≤ 8 * M ^ 4 := by
    have hrew : (r ρ) ^ 3 * |dp0| =
        ((r ρ) ^ 2 * |d ρ|) * |(-2 * (B ρ) ^ 2 + (S ρ) ^ 2 / 2 - 3 / 2) * rp ρ + 3 * B ρ| := by
      dsimp [dp0]
      rw [abs_mul, abs_div, abs_of_pos hr_pos]
      field_simp [hr_pos.ne']
    rw [hrew]
    have hcoef : |(-2 * (B ρ) ^ 2 + (S ρ) ^ 2 / 2 - 3 / 2) * rp ρ + 3 * B ρ| ≤ 8 * M ^ 3 := by
      have h1 : |-2 * (B ρ) ^ 2 + (S ρ) ^ 2 / 2 - 3 / 2| ≤ 4 * M ^ 2 := by
        rw [abs_le]; constructor <;> linarith only [hB2,hS2,hM,hM12,sq_nonneg (B ρ),sq_nonneg (S ρ)]
      have h2 : |(-2 * (B ρ) ^ 2 + (S ρ) ^ 2 / 2 - 3 / 2) * rp ρ| ≤ 4 * M ^ 3 := by
        rw [abs_mul]
        calc |-2 * (B ρ) ^ 2 + (S ρ) ^ 2 / 2 - 3 / 2| * |rp ρ|
            ≤ (4 * M ^ 2) * M := mul_le_mul h1 hrp (by positivity) (by positivity)
          _ = 4 * M ^ 3 := by ring
      have h3 : |3 * B ρ| ≤ 3 * M := by
        rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)]; linarith only [hB]
      exact (abs_add_le _ _).trans (by linarith only [h2,h3,hM0,hM12,hM23])
    calc ((r ρ) ^ 2 * |d ρ|) * |(-2 * (B ρ) ^ 2 + (S ρ) ^ 2 / 2 - 3 / 2) * rp ρ + 3 * B ρ|
        ≤ M * (8 * M ^ 3) := mul_le_mul hdr2 hcoef (by positivity) hM0
      _ = 8 * M ^ 4 := by ring
  have hrqp_b : (r ρ) ^ 3 * |q0p0| ≤ 12 * M ^ 4 := by
    have hrew : (r ρ) ^ 3 * |q0p0| =
        |(2 * ((r ρ) ^ 2 * axA0 (d ρ) (q0 ρ) (B ρ) (S ρ)) - (r ρ) ^ 2 * q0 ρ) * rp ρ -
          B ρ * ((r ρ) ^ 2 * d ρ)| := by
      dsimp [q0p0]
      rw [abs_div, abs_of_pos hr_pos]
      have hpos2 : (r ρ) ^ 2 = |(r ρ) ^ 2| := (abs_of_pos (pow_pos hr_pos 2)).symm
      calc (r ρ) ^ 3 * (|(2 * axA0 (d ρ) (q0 ρ) (B ρ) (S ρ) - q0 ρ) * rp ρ - B ρ * d ρ| / r ρ)
          = (r ρ) ^ 2 * |(2 * axA0 (d ρ) (q0 ρ) (B ρ) (S ρ) - q0 ρ) * rp ρ - B ρ * d ρ| := by
            field_simp [hr_pos.ne']
        _ = |(r ρ) ^ 2 * ((2 * axA0 (d ρ) (q0 ρ) (B ρ) (S ρ) - q0 ρ) * rp ρ - B ρ * d ρ)| := by
            rw [abs_mul, ← hpos2]
        _ = _ := by congr 1; ring
    rw [hrew]
    have h1 : |2 * ((r ρ) ^ 2 * axA0 (d ρ) (q0 ρ) (B ρ) (S ρ)) - (r ρ) ^ 2 * q0 ρ| ≤ 11 * M ^ 3 := by
      have ha : |(r ρ) ^ 2 * axA0 (d ρ) (q0 ρ) (B ρ) (S ρ)| ≤ 5 * M ^ 3 := by
        rwa [abs_mul, abs_of_pos (pow_pos hr_pos 2)]
      have hq : |(r ρ) ^ 2 * q0 ρ| ≤ M := by
        rwa [abs_mul, abs_of_pos (pow_pos hr_pos 2)]
      refine (abs_sub _ _).trans ?_
      rw [abs_mul, abs_of_pos two_pos]
      linarith only [ha,hq,hM12,hM23]
    have h2 : |(2 * ((r ρ) ^ 2 * axA0 (d ρ) (q0 ρ) (B ρ) (S ρ)) - (r ρ) ^ 2 * q0 ρ) * rp ρ| ≤
        11 * M ^ 4 := by
      rw [abs_mul]
      calc |2 * ((r ρ) ^ 2 * axA0 (d ρ) (q0 ρ) (B ρ) (S ρ)) - (r ρ) ^ 2 * q0 ρ| * |rp ρ|
          ≤ (11 * M ^ 3) * M := mul_le_mul h1 hrp (by positivity) (by positivity)
        _ = 11 * M ^ 4 := by ring
    have h3 : |B ρ * ((r ρ) ^ 2 * d ρ)| ≤ M ^ 2 := by
      rw [abs_mul, abs_mul, abs_of_pos (pow_pos hr_pos 2)]
      calc |B ρ| * ((r ρ) ^ 2 * |d ρ|) ≤ M * M := mul_le_mul hB hdr2 (by positivity) hM0
        _ = M ^ 2 := (sq M).symm
    exact (abs_sub _ _).trans (by linarith only [h2,h3,hM23,hM34])
  have h3_abs : |(3 : ℝ)| = 3 := by norm_num
  have hrBp_b : r ρ * |Bp0| ≤ 10 * M ^ 4 := by
    have hrew : r ρ * |Bp0| =
        |(2 * (B ρ) ^ 3 - B ρ * (S ρ) ^ 2 / 2 - 3 * B ρ / 2) * rp ρ -
          (B ρ) ^ 2 - (S ρ) ^ 2 / 2 - 2 * S ρ - 1 / 2| := by
      dsimp [Bp0]; rw [abs_div, abs_of_pos hr_pos]; field_simp [hr_pos.ne']
    rw [hrew]
    have hB3 : |B ρ| ^ 3 ≤ M ^ 3 := pow_le_pow_left₀ (abs_nonneg _) hB 3
    have h1 : |2 * (B ρ) ^ 3 - B ρ * (S ρ) ^ 2 / 2 - 3 * B ρ / 2| ≤ 5 * M ^ 3 := by
      have ha : |2 * (B ρ) ^ 3| ≤ 2 * M ^ 3 := by
        rw [abs_mul, h2_abs, abs_pow]; linarith only [hB3]
      have hb : |B ρ * (S ρ) ^ 2 / 2| ≤ M ^ 3 := by
        rw [abs_div, abs_mul, h2_abs, abs_sq]
        have : |B ρ| * (S ρ) ^ 2 ≤ M * M ^ 2 :=
          mul_le_mul hB hS2 (sq_nonneg _) hM0
        linarith only [this,hM0,hM12,hM23]
      have hc1 : |3 * B ρ / 2| ≤ 2 * M ^ 3 := by
        rw [abs_div, abs_mul, h2_abs, h3_abs]
        linarith only [hM0,hB,hM12,hM23]
      exact ((abs_sub _ _).trans (add_le_add (abs_sub _ _) le_rfl)).trans (by linarith only [ha,hb,hc1])
    have h2 : |(2 * (B ρ) ^ 3 - B ρ * (S ρ) ^ 2 / 2 - 3 * B ρ / 2) * rp ρ| ≤ 5 * M ^ 4 := by
      rw [abs_mul]
      calc |2 * (B ρ) ^ 3 - B ρ * (S ρ) ^ 2 / 2 - 3 * B ρ / 2| * |rp ρ|
          ≤ (5 * M ^ 3) * M := mul_le_mul h1 hrp (by positivity) (by positivity)
        _ = 5 * M ^ 4 := by ring
    have htail : |(B ρ) ^ 2 + (S ρ) ^ 2 / 2 + 2 * S ρ + 1 / 2| ≤ 5 * M ^ 2 := by
      have hs_abs := abs_le.mp hS
      rw [abs_le]
      constructor <;> linarith only [hB2, hS2, hs_abs.1, hs_abs.2, hM, hM12, sq_nonneg (B ρ), sq_nonneg (S ρ)]
    have hsub_eq :
        (2 * (B ρ) ^ 3 - B ρ * (S ρ) ^ 2 / 2 - 3 * B ρ / 2) * rp ρ -
          (B ρ) ^ 2 - (S ρ) ^ 2 / 2 - 2 * S ρ - 1 / 2 =
        (2 * (B ρ) ^ 3 - B ρ * (S ρ) ^ 2 / 2 - 3 * B ρ / 2) * rp ρ -
          ((B ρ) ^ 2 + (S ρ) ^ 2 / 2 + 2 * S ρ + 1 / 2) := by ring
    rw [hsub_eq]
    exact (abs_sub _ _).trans (by linarith only [h2,htail,hM23,hM34])
  exact ⟨hrdp_b,hrqp_b,hrBp_b⟩

private lemma ax_scaled_aux_deriv_bounds {ρ M : ℝ} (hM : 1 ≤ M)
    {r d q0 B S : ℝ → ℝ} {dp0 q0p0 Bp0 Sp0 : ℝ}
    (hr_pos : 0 < r ρ) (hB : |B ρ| ≤ M) (hS : |S ρ| ≤ M)
    (hdS_b : |r ρ * Sp0| ≤ M)
    (hdr2 : (r ρ) ^ 2 * |d ρ| ≤ M)
    (hqr2 : (r ρ) ^ 2 * |q0 ρ| ≤ M)
    (hB2 : (B ρ) ^ 2 ≤ M ^ 2)
    (hS2 : (S ρ) ^ 2 ≤ M ^ 2)
    (hA2_b : |axA2 (B ρ) (S ρ)| ≤ 2 * M ^ 2)
    (hrdp_b : (r ρ) ^ 3 * |dp0| ≤ 8 * M ^ 4)
    (hrqp_b : (r ρ) ^ 3 * |q0p0| ≤ 12 * M ^ 4)
    (hrBp_b : r ρ * |Bp0| ≤ 10 * M ^ 4) :
    let A0' := (-(2 * S ρ * Sp0 - 8 * B ρ * Bp0) / 4) * q0 ρ +
        (-axA2 (B ρ) (S ρ) - 1 / 2) * q0p0 +
        (2 * B ρ * Bp0 - S ρ * Sp0) * d ρ +
        ((B ρ) ^ 2 - (S ρ) ^ 2 / 2) * dp0
    r ρ * |(2 * S ρ * Sp0 - 8 * B ρ * Bp0) / 4| ≤ 21 * M ^ 5 ∧
    (r ρ) ^ 3 * |Sp0 * d ρ + S ρ * dp0| ≤ 9 * M ^ 5 ∧
    (r ρ) ^ 3 * |Bp0 * d ρ + B ρ * dp0| ≤ 18 * M ^ 5 ∧
    (r ρ) ^ 3 * |A0'| ≤ 94 * M ^ 6 := by
  intro A0'
  have hM0 : 0 ≤ M := zero_le_one.trans hM
  have hM12 : M ≤ M ^ 2 := by
    simpa using pow_le_pow_right₀ hM (show 1 ≤ 2 by decide)
  have hM23 : M ^ 2 ≤ M ^ 3 := by
    simpa using pow_le_pow_right₀ hM (show 2 ≤ 3 by decide)
  have hM34 : M ^ 3 ≤ M ^ 4 := by
    simpa using pow_le_pow_right₀ hM (show 3 ≤ 4 by decide)
  have hM45 : M ^ 4 ≤ M ^ 5 := by
    simpa using pow_le_pow_right₀ hM (show 4 ≤ 5 by decide)
  have h2_abs : |(2 : ℝ)| = 2 := by norm_num
  have h4_abs : |(4 : ℝ)| = 4 := by norm_num
  have h8_abs : |(8 : ℝ)| = 8 := by norm_num
  have hrSp_b : r ρ * |Sp0| ≤ M := by
    have : |r ρ * Sp0| ≤ M := hdS_b
    rwa [abs_mul, abs_of_pos hr_pos] at this
  have hrA2p_b : r ρ * |(2 * S ρ * Sp0 - 8 * B ρ * Bp0) / 4| ≤ 21 * M ^ 5 := by
    rw [abs_div, h4_abs]
    have hrew : r ρ * (|2 * S ρ * Sp0 - 8 * B ρ * Bp0| / 4) =
        |2 * S ρ * (r ρ * Sp0) - 8 * B ρ * (r ρ * Bp0)| / 4 := by
      have hp : r ρ = |r ρ| := (abs_of_pos hr_pos).symm
      calc r ρ * (|2 * S ρ * Sp0 - 8 * B ρ * Bp0| / 4)
          = (|r ρ| * |2 * S ρ * Sp0 - 8 * B ρ * Bp0|) / 4 := by rw [← hp]; ring
        _ = |r ρ * (2 * S ρ * Sp0 - 8 * B ρ * Bp0)| / 4 := by rw [← abs_mul]
        _ = _ := by congr 2; ring
    rw [hrew]
    have ha : |2 * S ρ * (r ρ * Sp0)| ≤ 2 * M ^ 2 := by
      rw [abs_mul, abs_mul, abs_mul, h2_abs, abs_of_pos hr_pos]
      calc 2 * |S ρ| * (r ρ * |Sp0|) ≤ 2 * M * M :=
            mul_le_mul (mul_le_mul_of_nonneg_left hS zero_le_two) hrSp_b (by positivity) (by positivity)
        _ = 2 * M ^ 2 := by ring
    have hb : |8 * B ρ * (r ρ * Bp0)| ≤ 80 * M ^ 5 := by
      rw [abs_mul, abs_mul, abs_mul, h8_abs, abs_of_pos hr_pos]
      calc 8 * |B ρ| * (r ρ * |Bp0|) ≤ 8 * M * (10 * M ^ 4) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hB (by norm_num)) hrBp_b (by positivity) (by positivity)
        _ = 80 * M ^ 5 := by ring
    have hsum := (abs_sub _ _).trans (add_le_add ha hb)
    linarith [hsum, hM23, hM34, hM45]
  have hrSd_b : (r ρ) ^ 3 * |Sp0 * d ρ + S ρ * dp0| ≤ 9 * M ^ 5 := by
    calc (r ρ) ^ 3 * |Sp0 * d ρ + S ρ * dp0|
        ≤ (r ρ) ^ 3 * (|Sp0| * |d ρ| + |S ρ| * |dp0|) :=
          mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (by rw [abs_mul, abs_mul])) (by positivity)
      _ = (r ρ * |Sp0|) * ((r ρ) ^ 2 * |d ρ|) + |S ρ| * ((r ρ) ^ 3 * |dp0|) := by ring
      _ ≤ M * M + M * (8 * M ^ 4) :=
          add_le_add (mul_le_mul hrSp_b hdr2 (by positivity) hM0)
            (mul_le_mul hS hrdp_b (by positivity) hM0)
      _ = M ^ 2 + 8 * M ^ 5 := by ring
      _ ≤ 9 * M ^ 5 := by linarith [hM23, hM34, hM45]
  have hrBd_b : (r ρ) ^ 3 * |Bp0 * d ρ + B ρ * dp0| ≤ 18 * M ^ 5 := by
    calc (r ρ) ^ 3 * |Bp0 * d ρ + B ρ * dp0|
        ≤ (r ρ) ^ 3 * (|Bp0| * |d ρ| + |B ρ| * |dp0|) :=
          mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (by rw [abs_mul, abs_mul])) (by positivity)
      _ = (r ρ * |Bp0|) * ((r ρ) ^ 2 * |d ρ|) + |B ρ| * ((r ρ) ^ 3 * |dp0|) := by ring
      _ ≤ (10 * M ^ 4) * M + M * (8 * M ^ 4) :=
          add_le_add (mul_le_mul hrBp_b hdr2 (by positivity) (by positivity))
            (mul_le_mul hB hrdp_b (by positivity) hM0)
      _ = 18 * M ^ 5 := by ring
  have hrA0p_b : (r ρ) ^ 3 * |A0'| ≤ 94 * M ^ 6 := by
    dsimp [A0']
    have h1 : |-axA2 (B ρ) (S ρ) - 1 / 2| ≤ 3 * M ^ 2 := by
      have h_a2 := abs_le.mp hA2_b
      rw [abs_le]; constructor <;> linarith only [h_a2.1, h_a2.2, hM, hM12]
    have h2 : |(B ρ) ^ 2 - (S ρ) ^ 2 / 2| ≤ 2 * M ^ 2 := by
      rw [abs_le]; constructor <;> linarith only [hB2, hS2, sq_nonneg (B ρ), sq_nonneg (S ρ)]
    have h3 : r ρ * |2 * B ρ * Bp0 - S ρ * Sp0| ≤ 21 * M ^ 5 := by
      calc r ρ * |2 * B ρ * Bp0 - S ρ * Sp0|
          ≤ r ρ * (2 * |B ρ| * |Bp0| + |S ρ| * |Sp0|) := by
            refine mul_le_mul_of_nonneg_left ((abs_sub _ _).trans ?_) hr_pos.le
            rw [abs_mul, abs_mul, abs_mul, h2_abs]
        _ = 2 * |B ρ| * (r ρ * |Bp0|) + |S ρ| * (r ρ * |Sp0|) := by ring
        _ ≤ 2 * M * (10 * M ^ 4) + M * M :=
            add_le_add (mul_le_mul (mul_le_mul_of_nonneg_left hB zero_le_two) hrBp_b
              (by positivity) (by positivity))
              (mul_le_mul hS hrSp_b (by positivity) hM0)
        _ = 20 * M ^ 5 + M ^ 2 := by ring
        _ ≤ 21 * M ^ 5 := by linarith [hM23, hM34, hM45]
    have habs : |(-(2 * S ρ * Sp0 - 8 * B ρ * Bp0) / 4) * q0 ρ +
        (-axA2 (B ρ) (S ρ) - 1 / 2) * q0p0 +
        (2 * B ρ * Bp0 - S ρ * Sp0) * d ρ +
        ((B ρ) ^ 2 - (S ρ) ^ 2 / 2) * dp0| ≤
        |(2 * S ρ * Sp0 - 8 * B ρ * Bp0) / 4| * |q0 ρ| +
        |-axA2 (B ρ) (S ρ) - 1 / 2| * |q0p0| +
        |2 * B ρ * Bp0 - S ρ * Sp0| * |d ρ| +
        |(B ρ) ^ 2 - (S ρ) ^ 2 / 2| * |dp0| := by
      refine ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans
        (add_le_add (abs_add_le _ _) le_rfl)) le_rfl)).trans ?_
      rw [abs_mul, abs_mul, abs_mul, abs_mul, neg_div, abs_neg]
    calc (r ρ) ^ 3 * |(-(2 * S ρ * Sp0 - 8 * B ρ * Bp0) / 4) * q0 ρ +
          (-axA2 (B ρ) (S ρ) - 1 / 2) * q0p0 +
          (2 * B ρ * Bp0 - S ρ * Sp0) * d ρ +
          ((B ρ) ^ 2 - (S ρ) ^ 2 / 2) * dp0|
        ≤ (r ρ) ^ 3 * (|(2 * S ρ * Sp0 - 8 * B ρ * Bp0) / 4| * |q0 ρ| +
            |-axA2 (B ρ) (S ρ) - 1 / 2| * |q0p0| +
            |2 * B ρ * Bp0 - S ρ * Sp0| * |d ρ| +
            |(B ρ) ^ 2 - (S ρ) ^ 2 / 2| * |dp0|) :=
          mul_le_mul_of_nonneg_left habs (by positivity)
      _ = (r ρ * |(2 * S ρ * Sp0 - 8 * B ρ * Bp0) / 4|) * ((r ρ) ^ 2 * |q0 ρ|) +
          |-axA2 (B ρ) (S ρ) - 1 / 2| * ((r ρ) ^ 3 * |q0p0|) +
          (r ρ * |2 * B ρ * Bp0 - S ρ * Sp0|) * ((r ρ) ^ 2 * |d ρ|) +
          |(B ρ) ^ 2 - (S ρ) ^ 2 / 2| * ((r ρ) ^ 3 * |dp0|) := by ring
      _ ≤ (21 * M ^ 5) * M + (3 * M ^ 2) * (12 * M ^ 4) +
          (21 * M ^ 5) * M + (2 * M ^ 2) * (8 * M ^ 4) :=
          add_le_add (add_le_add
            (add_le_add (mul_le_mul hrA2p_b hqr2 (by positivity) (by positivity))
              (mul_le_mul h1 hrqp_b (by positivity) (by positivity)))
            (mul_le_mul h3 hdr2 (by positivity) (by positivity)))
            (mul_le_mul h2 hrdp_b (by positivity) (by positivity))
      _ = 94 * M ^ 6 := by ring
  exact ⟨hrA2p_b,hrSd_b,hrBd_b,hrA0p_b⟩

private lemma ax_scaled_coeff_derivs {ρ M : ℝ} (hM : 1 ≤ M)
    {r rp d q0 B S : ℝ → ℝ} {dp0 q0p0 Bp0 Sp0 A0' : ℝ}
    (hr_pos : 0 < r ρ) (hrp : |rp ρ| ≤ M)
    (hdr2 : (r ρ) ^ 2 * |d ρ| ≤ M)
    (hA2_b : |axA2 (B ρ) (S ρ)| ≤ 2 * M ^ 2)
    (hrdp_b : (r ρ) ^ 3 * |dp0| ≤ 8 * M ^ 4)
    (hrqp_b : (r ρ) ^ 3 * |q0p0| ≤ 12 * M ^ 4)
    (hrA2p_b : r ρ * |(2 * S ρ * Sp0 - 8 * B ρ * Bp0) / 4| ≤ 21 * M ^ 5)
    (hrSd_b : (r ρ) ^ 3 * |Sp0 * d ρ + S ρ * dp0| ≤ 9 * M ^ 5)
    (hrBd_b : (r ρ) ^ 3 * |Bp0 * d ρ + B ρ * dp0| ≤ 18 * M ^ 5)
    (hrA0p_b : (r ρ) ^ 3 * |A0'| ≤ 94 * M ^ 6)
    (hBF0 : |(r ρ) ^ 2 * axK0 (d ρ) (q0 ρ) (S ρ)| ≤ 6 * M ^ 3)
    (hBF1 : |(r ρ) ^ 2 * axK1 (d ρ) (S ρ)| ≤ 6 * M ^ 3)
    (hBF2 : |(r ρ) ^ 2 * axK2 (d ρ) (q0 ρ) (B ρ) (S ρ)| ≤ 6 * M ^ 3)
    (hBF3 : |(r ρ) ^ 2 * axK3 (d ρ) (B ρ) (S ρ)| ≤ 6 * M ^ 3)
    (hBF4 : |(r ρ) ^ 2 * axK4 (d ρ) (S ρ)| ≤ 6 * M ^ 3)
    (hBF5 : |(r ρ) ^ 2 * axK5 (d ρ) (B ρ) (S ρ)| ≤ 6 * M ^ 3) :
    let F0' := 2 * r ρ * rp ρ * axK0 (d ρ) (q0 ρ) (S ρ) +
        (r ρ) ^ 2 * ((q0p0 - (Sp0 * d ρ + S ρ * dp0)) / 2)
    let F1' := 2 * r ρ * rp ρ * axK1 (d ρ) (S ρ) +
        (r ρ) ^ 2 * ((dp0 + (Sp0 * d ρ + S ρ * dp0)) / 2)
    let F2' := 2 * r ρ * rp ρ * axK2 (d ρ) (q0 ρ) (B ρ) (S ρ) +
        (r ρ) ^ 2 * (A0' - (q0p0 - (Sp0 * d ρ + S ρ * dp0)) / 2)
    let F3' := 2 * r ρ * rp ρ * axK3 (d ρ) (B ρ) (S ρ) +
        (r ρ) ^ 2 * (((2 * S ρ * Sp0 - 8 * B ρ * Bp0) / 4) * d ρ +
          axA2 (B ρ) (S ρ) * dp0 + 2 * (Bp0 * d ρ + B ρ * dp0) +
          ((Sp0 * d ρ + S ρ * dp0) - dp0) / 2)
    let F4' := 2 * r ρ * rp ρ * axK4 (d ρ) (S ρ) + (r ρ) ^ 2 * (Sp0 * d ρ + S ρ * dp0)
    let F5' := 2 * r ρ * rp ρ * axK5 (d ρ) (B ρ) (S ρ) -
        (r ρ) ^ 2 * ((Sp0 * d ρ + S ρ * dp0) + (Bp0 * d ρ + B ρ * dp0))
    |F0' * r ρ| ≤ 160 * M ^ 6 ∧
    |F1' * r ρ| ≤ 160 * M ^ 6 ∧
    |F2' * r ρ| ≤ 160 * M ^ 6 ∧
    |F3' * r ρ| ≤ 160 * M ^ 6 ∧
    |F4' * r ρ| ≤ 160 * M ^ 6 ∧
    |F5' * r ρ| ≤ 160 * M ^ 6 := by
  intro F0' F1' F2' F3' F4' F5'
  have hM0 : 0 ≤ M := zero_le_one.trans hM
  have hM12 : M ≤ M ^ 2 := by
    simpa using pow_le_pow_right₀ hM (show 1 ≤ 2 by decide)
  have hM23 : M ^ 2 ≤ M ^ 3 := by
    simpa using pow_le_pow_right₀ hM (show 2 ≤ 3 by decide)
  have hM34 : M ^ 3 ≤ M ^ 4 := by
    simpa using pow_le_pow_right₀ hM (show 3 ≤ 4 by decide)
  have hM45 : M ^ 4 ≤ M ^ 5 := by
    simpa using pow_le_pow_right₀ hM (show 4 ≤ 5 by decide)
  have hM56 : M ^ 5 ≤ M ^ 6 := by
    simpa using pow_le_pow_right₀ hM (show 5 ≤ 6 by decide)
  have h2_abs : |(2 : ℝ)| = 2 := by norm_num
  have hlead : ∀ {K_val : ℝ}, |(r ρ) ^ 2 * K_val| ≤ 6 * M ^ 3 →
      |2 * r ρ * rp ρ * K_val * r ρ| ≤ 12 * M ^ 4 := by
    intro K_val hK
    have hrew : 2 * r ρ * rp ρ * K_val * r ρ = 2 * rp ρ * ((r ρ) ^ 2 * K_val) := by ring
    rw [hrew, abs_mul, abs_mul, abs_of_pos two_pos]
    calc 2 * |rp ρ| * |(r ρ) ^ 2 * K_val|
        ≤ 2 * M * (6 * M ^ 3) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hrp zero_le_two) hK (by positivity) (by positivity)
      _ = 12 * M ^ 4 := by ring
  have hBdF0 : |F0' * r ρ| ≤ 160 * M ^ 6 := by
    have hrew : F0' * r ρ = 2 * r ρ * rp ρ * axK0 (d ρ) (q0 ρ) (S ρ) * r ρ +
        ((r ρ) ^ 3 * (q0p0 - (Sp0 * d ρ + S ρ * dp0))) / 2 := by dsimp [F0']; ring
    rw [hrew]
    have h1 := hlead hBF0
    have h2 : |((r ρ) ^ 3 * (q0p0 - (Sp0 * d ρ + S ρ * dp0))) / 2| ≤ 11 * M ^ 5 := by
      rw [abs_div, abs_mul, abs_of_pos (pow_pos hr_pos 3), h2_abs]
      have hs := (abs_sub q0p0 (Sp0 * d ρ + S ρ * dp0))
      have hm := mul_le_mul_of_nonneg_left hs (pow_pos hr_pos 3).le
      linarith [hm, hrqp_b, hrSd_b, hM45]
    exact (abs_add_le _ _).trans (by linarith [h1, h2, hM45, hM56])
  have hBdF1 : |F1' * r ρ| ≤ 160 * M ^ 6 := by
    have hrew : F1' * r ρ = 2 * r ρ * rp ρ * axK1 (d ρ) (S ρ) * r ρ +
        ((r ρ) ^ 3 * (dp0 + (Sp0 * d ρ + S ρ * dp0))) / 2 := by dsimp [F1']; ring
    rw [hrew]
    have h1 := hlead hBF1
    have h2 : |((r ρ) ^ 3 * (dp0 + (Sp0 * d ρ + S ρ * dp0))) / 2| ≤ 9 * M ^ 5 := by
      rw [abs_div, abs_mul, abs_of_pos (pow_pos hr_pos 3), h2_abs]
      have hs := (abs_add_le dp0 (Sp0 * d ρ + S ρ * dp0))
      have hm := mul_le_mul_of_nonneg_left hs (pow_pos hr_pos 3).le
      linarith [hm, hrdp_b, hrSd_b, hM45]
    exact (abs_add_le _ _).trans (by linarith [h1, h2, hM45, hM56])
  have hBdF2 : |F2' * r ρ| ≤ 160 * M ^ 6 := by
    have hrew : F2' * r ρ = 2 * r ρ * rp ρ * axK2 (d ρ) (q0 ρ) (B ρ) (S ρ) * r ρ +
        ((r ρ) ^ 3 * A0' - ((r ρ) ^ 3 * (q0p0 - (Sp0 * d ρ + S ρ * dp0))) / 2) := by
      dsimp [F2']; ring
    rw [hrew]
    have h1 := hlead hBF2
    have h2a : |(r ρ) ^ 3 * A0'| ≤ 94 * M ^ 6 := by
      rwa [abs_mul, abs_of_pos (pow_pos hr_pos 3)]
    have h2b : |((r ρ) ^ 3 * (q0p0 - (Sp0 * d ρ + S ρ * dp0))) / 2| ≤ 11 * M ^ 5 := by
      rw [abs_div, abs_mul, abs_of_pos (pow_pos hr_pos 3), h2_abs]
      have hm := mul_le_mul_of_nonneg_left (abs_sub q0p0 (Sp0 * d ρ + S ρ * dp0))
        (pow_pos hr_pos 3).le
      linarith [hm, hrqp_b, hrSd_b, hM45]
    exact (abs_add_le _ _).trans ((add_le_add le_rfl (abs_sub _ _)).trans
      (by linarith [h1, h2a, h2b, hM45, hM56]))
  have hBdF3 : |F3' * r ρ| ≤ 160 * M ^ 6 := by
    have hrew : F3' * r ρ = 2 * r ρ * rp ρ * axK3 (d ρ) (B ρ) (S ρ) * r ρ +
        ((r ρ) ^ 3 * (((2 * S ρ * Sp0 - 8 * B ρ * Bp0) / 4) * d ρ) +
         (r ρ) ^ 3 * (axA2 (B ρ) (S ρ) * dp0) +
         2 * ((r ρ) ^ 3 * (Bp0 * d ρ + B ρ * dp0)) +
         ((r ρ) ^ 3 * ((Sp0 * d ρ + S ρ * dp0) - dp0)) / 2) := by
      dsimp [F3']; ring
    rw [hrew]
    have h1 := hlead hBF3
    have ha : |(r ρ) ^ 3 * (((2 * S ρ * Sp0 - 8 * B ρ * Bp0) / 4) * d ρ)| ≤ 21 * M ^ 6 := by
      rw [abs_mul, abs_mul, abs_of_pos (pow_pos hr_pos 3)]
      calc (r ρ) ^ 3 * (|(2 * S ρ * Sp0 - 8 * B ρ * Bp0) / 4| * |d ρ|)
          = (r ρ * |(2 * S ρ * Sp0 - 8 * B ρ * Bp0) / 4|) * ((r ρ) ^ 2 * |d ρ|) := by ring
        _ ≤ (21 * M ^ 5) * M := mul_le_mul hrA2p_b hdr2 (by positivity) (by positivity)
        _ = 21 * M ^ 6 := by ring
    have hb : |(r ρ) ^ 3 * (axA2 (B ρ) (S ρ) * dp0)| ≤ 16 * M ^ 6 := by
      rw [abs_mul, abs_mul, abs_of_pos (pow_pos hr_pos 3)]
      calc (r ρ) ^ 3 * (|axA2 (B ρ) (S ρ)| * |dp0|)
          = |axA2 (B ρ) (S ρ)| * ((r ρ) ^ 3 * |dp0|) := by ring
        _ ≤ (2 * M ^ 2) * (8 * M ^ 4) := mul_le_mul hA2_b hrdp_b (by positivity) (by positivity)
        _ = 16 * M ^ 6 := by ring
    have hc1 : |2 * ((r ρ) ^ 3 * (Bp0 * d ρ + B ρ * dp0))| ≤ 36 * M ^ 5 := by
      rw [abs_mul, abs_mul, h2_abs, abs_of_pos (pow_pos hr_pos 3)]; linarith [hrBd_b]
    have hd1 : |((r ρ) ^ 3 * ((Sp0 * d ρ + S ρ * dp0) - dp0)) / 2| ≤ 9 * M ^ 5 := by
      rw [abs_div, abs_mul, abs_of_pos (pow_pos hr_pos 3), h2_abs]
      have hm := mul_le_mul_of_nonneg_left (abs_sub (Sp0 * d ρ + S ρ * dp0) dp0)
        (pow_pos hr_pos 3).le
      linarith [hm, hrSd_b, hrdp_b, hM45]
    have hsum4 := ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans
      (add_le_add (abs_add_le _ _) le_rfl)) le_rfl)).trans
      (add_le_add (add_le_add (add_le_add ha hb) hc1) hd1)
    exact (abs_add_le _ _).trans (by linarith [h1, hsum4, hM45, hM56])
  have hBdF4 : |F4' * r ρ| ≤ 160 * M ^ 6 := by
    have hrew : F4' * r ρ = 2 * r ρ * rp ρ * axK4 (d ρ) (S ρ) * r ρ +
        (r ρ) ^ 3 * (Sp0 * d ρ + S ρ * dp0) := by dsimp [F4']; ring
    rw [hrew]
    have h1 := hlead hBF4
    have h2 : |(r ρ) ^ 3 * (Sp0 * d ρ + S ρ * dp0)| ≤ 9 * M ^ 5 := by
      rwa [abs_mul, abs_of_pos (pow_pos hr_pos 3)]
    exact (abs_add_le _ _).trans (by linarith [h1, h2, hM45, hM56])
  have hBdF5 : |F5' * r ρ| ≤ 160 * M ^ 6 := by
    have hrew : F5' * r ρ = 2 * r ρ * rp ρ * axK5 (d ρ) (B ρ) (S ρ) * r ρ -
        ((r ρ) ^ 3 * (Sp0 * d ρ + S ρ * dp0) + (r ρ) ^ 3 * (Bp0 * d ρ + B ρ * dp0)) := by
      dsimp [F5']; ring
    rw [hrew]
    have h1 := hlead hBF5
    have h2a : |(r ρ) ^ 3 * (Sp0 * d ρ + S ρ * dp0)| ≤ 9 * M ^ 5 := by
      rwa [abs_mul, abs_of_pos (pow_pos hr_pos 3)]
    have h2b : |(r ρ) ^ 3 * (Bp0 * d ρ + B ρ * dp0)| ≤ 18 * M ^ 5 := by
      rwa [abs_mul, abs_of_pos (pow_pos hr_pos 3)]
    exact (abs_sub _ _).trans ((add_le_add le_rfl (abs_add_le _ _)).trans
      (by linarith [h1, h2a, h2b, hM45, hM56]))
  exact ⟨hBdF0,hBdF1,hBdF2,hBdF3,hBdF4,hBdF5⟩

private lemma ax_spatial_coeff_bounds {x : Vec3} (hx : x ≠ 0) :
    let G0 : Fin 3 → Fin 3 → Vec3 → ℝ := fun i j z =>
      (if i = j then (1 : ℝ) else 0) * (radSqP3 z)⁻¹
    let G1 : Fin 3 → Fin 3 → Vec3 → ℝ := fun i j z =>
      ((if i = j then (1 : ℝ) else 0) * (z 2) ^ 2) * ((radSqP3 z) ^ 2)⁻¹
    let G2 : Fin 3 → Fin 3 → Vec3 → ℝ := fun i j z =>
      (z i * z j) * ((radSqP3 z) ^ 2)⁻¹
    let G3 : Fin 3 → Fin 3 → Vec3 → ℝ := fun i j z =>
      ((z 2) ^ 2 * (z i * z j)) * ((radSqP3 z) ^ 3)⁻¹
    let G4 : Fin 3 → Fin 3 → Vec3 → ℝ := fun i j z =>
      ((if i = 2 then (1 : ℝ) else 0) * (if j = 2 then (1 : ℝ) else 0)) * (radSqP3 z)⁻¹
    let G5 : Fin 3 → Fin 3 → Vec3 → ℝ := fun i j z =>
      (z 2 * (z i * (if j = 2 then (1 : ℝ) else 0) + z j * (if i = 2 then (1 : ℝ) else 0))) *
        ((radSqP3 z) ^ 2)⁻¹
    ∀ i j a : Fin 3,
      (DifferentiableAt ℝ (G0 i j) x ∧ |G0 i j x| ≤ 1 / ‖x‖ ^ 2 ∧
        |pderiv3 a (G0 i j) x| ≤ 2 / ‖x‖ ^ 3) ∧
      (DifferentiableAt ℝ (G1 i j) x ∧ |G1 i j x| ≤ 1 / ‖x‖ ^ 2 ∧
        |pderiv3 a (G1 i j) x| ≤ 6 / ‖x‖ ^ 3) ∧
      (DifferentiableAt ℝ (G2 i j) x ∧ |G2 i j x| ≤ 1 / ‖x‖ ^ 2 ∧
        |pderiv3 a (G2 i j) x| ≤ 6 / ‖x‖ ^ 3) ∧
      (DifferentiableAt ℝ (G3 i j) x ∧ |G3 i j x| ≤ 1 / ‖x‖ ^ 2 ∧
        |pderiv3 a (G3 i j) x| ≤ 10 / ‖x‖ ^ 3) ∧
      (DifferentiableAt ℝ (G4 i j) x ∧ |G4 i j x| ≤ 1 / ‖x‖ ^ 2 ∧
        |pderiv3 a (G4 i j) x| ≤ 2 / ‖x‖ ^ 3) ∧
      (DifferentiableAt ℝ (G5 i j) x ∧ |G5 i j x| ≤ 2 / ‖x‖ ^ 2 ∧
        |pderiv3 a (G5 i j) x| ≤ 12 / ‖x‖ ^ 3) := by
  intro G0 G1 G2 G3 G4 G5
  have hu : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have h2_abs : |(2 : ℝ)| = 2 := by norm_num
  intro i j a
  have hdz2 := (hasFDerivAt_coord3 2 x).differentiableAt
  have hdzi := (hasFDerivAt_coord3 i x).differentiableAt
  have hdzj := (hasFDerivAt_coord3 j x).differentiableAt
  have hx2 := abs_coord_le_norm3 x 2
  have hxi := abs_coord_le_norm3 x i
  have hxj := abs_coord_le_norm3 x j
  have hx2_sq : (x 2) ^ 2 ≤ ‖x‖ ^ 2 := by
    have := pow_le_pow_left₀ (abs_nonneg _) hx2 2; simpa [sq_abs] using this
  have hp_z2_sq : pderiv3 a (fun z : Vec3 => (z 2) ^ 2) x =
      2 * x 2 * (if (2 : Fin 3) = a then 1 else 0) := by
    have hfn : (fun z : Vec3 => (z 2) ^ 2) = fun z => z 2 * z 2 := by ext z; ring
    rw [hfn, pderiv3_mul hdz2 hdz2 a, pderiv3_coord]; ring
  have hp_ij : pderiv3 a (fun z : Vec3 => z i * z j) x =
      (if i = a then 1 else 0) * x j + x i * (if j = a then 1 else 0) := by
    rw [pderiv3_mul hdzi hdzj a, pderiv3_coord, pderiv3_coord]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h0 := abs_pderiv3_const_div_radSq a (if i = j then (1 : ℝ) else 0) hx
    have hc0 : |(if i = j then (1 : ℝ) else 0)| ≤ 1 := by split_ifs <;> norm_num
    exact ⟨h0.1, h0.2.1.trans (div_le_div_of_nonneg_right hc0 (by positivity)),
      h0.2.2.trans (div_le_div_of_nonneg_right (by linarith) (by positivity))⟩
  · have hd_z2_sq : DifferentiableAt ℝ (fun z : Vec3 => (z 2) ^ 2) x := hdz2.pow 2
    have hdH1 : DifferentiableAt ℝ (fun z : Vec3 => (if i = j then (1 : ℝ) else 0) * (z 2) ^ 2) x :=
      hd_z2_sq.const_mul _
    have h1 := abs_pderiv3_homog_div_radSq a hx hdH1 0 zero_le_one
      (c_H := 1) (c_dH := 2)
      (by
        rw [abs_mul, abs_sq]
        have hc : |(if i = j then (1 : ℝ) else 0)| ≤ 1 := by split_ifs <;> norm_num
        simpa using mul_le_mul hc hx2_sq (sq_nonneg _) zero_le_one)
      (by
        rw [pderiv3_const_mul hd_z2_sq _ a, hp_z2_sq, abs_mul, abs_mul, abs_mul, h2_abs]
        have hc1 : |(if i = j then (1 : ℝ) else 0)| ≤ 1 := by split_ifs <;> norm_num
        have hc2 : |(if (2 : Fin 3) = a then (1 : ℝ) else 0)| ≤ 1 := by split_ifs <;> norm_num
        have hle1 : |(if i = j then (1 : ℝ) else 0)| * (2 * |x 2| * |(if (2 : Fin 3) = a then (1 : ℝ) else 0)|) ≤
            1 * (2 * ‖x‖ * 1) :=
          mul_le_mul hc1 (mul_le_mul (mul_le_mul_of_nonneg_left hx2 zero_le_two) hc2
            (abs_nonneg _) (by positivity)) (by positivity) zero_le_one
        simpa using hle1)
    refine ⟨h1.1, h1.2.1, h1.2.2.trans ?_⟩
    norm_num
  · have hdH2 : DifferentiableAt ℝ (fun z : Vec3 => z i * z j) x := hdzi.mul hdzj
    have h2 := abs_pderiv3_homog_div_radSq a hx hdH2 0 zero_le_one
      (c_H := 1) (c_dH := 2)
      (by
        dsimp only
        rw [abs_mul]; simpa [sq] using mul_le_mul hxi hxj (abs_nonneg _) hu.le)
      (by
        rw [hp_ij]
        have ha1 : |(if i = a then (1 : ℝ) else 0) * x j| ≤ ‖x‖ := by
          split_ifs <;> simp [hxj, hu.le]
        have ha2 : |x i * (if j = a then (1 : ℝ) else 0)| ≤ ‖x‖ := by
          split_ifs <;> simp [hxi, hu.le]
        simpa [two_mul] using (abs_add_le _ _).trans (add_le_add ha1 ha2))
    refine ⟨h2.1, h2.2.1, h2.2.2.trans ?_⟩
    norm_num
  · have hd_z2_sq : DifferentiableAt ℝ (fun z : Vec3 => (z 2) ^ 2) x := hdz2.pow 2
    have hd_ij : DifferentiableAt ℝ (fun z : Vec3 => z i * z j) x := hdzi.mul hdzj
    have hdH3 : DifferentiableAt ℝ (fun z : Vec3 => (z 2) ^ 2 * (z i * z j)) x :=
      hd_z2_sq.mul hd_ij
    have h3 := abs_pderiv3_homog_div_radSq a hx hdH3 1 zero_le_one
      (c_H := 1) (c_dH := 4)
      (by
        rw [abs_mul, abs_mul, abs_sq]
        have hij : |x i| * |x j| ≤ ‖x‖ ^ 2 := by
          simpa [sq] using mul_le_mul hxi hxj (abs_nonneg _) hu.le
        calc (x 2) ^ 2 * (|x i| * |x j|) ≤ ‖x‖ ^ 2 * ‖x‖ ^ 2 :=
              mul_le_mul hx2_sq hij (by positivity) (by positivity)
          _ = 1 * ‖x‖ ^ (2 * (1 + 1)) := by ring)
      (by
        rw [pderiv3_mul hd_z2_sq hd_ij a, hp_z2_sq, hp_ij]
        have htA : |(2 * x 2 * (if (2 : Fin 3) = a then 1 else 0)) * (x i * x j)| ≤
            2 * ‖x‖ ^ 3 := by
          rw [abs_mul, abs_mul, abs_mul, abs_mul, h2_abs]
          have hc2 : |(if (2 : Fin 3) = a then (1 : ℝ) else 0)| ≤ 1 := by split_ifs <;> norm_num
          have h1 : 2 * |x 2| * |(if (2 : Fin 3) = a then (1 : ℝ) else 0)| ≤ 2 * ‖x‖ := by
            calc 2 * |x 2| * |(if (2 : Fin 3) = a then (1 : ℝ) else 0)|
                ≤ (2 * ‖x‖) * 1 :=
                  mul_le_mul (mul_le_mul_of_nonneg_left hx2 zero_le_two) hc2
                    (abs_nonneg _) (by positivity)
              _ = 2 * ‖x‖ := mul_one _
          have h2 : |x i| * |x j| ≤ ‖x‖ ^ 2 := by
            simpa [sq] using mul_le_mul hxi hxj (abs_nonneg _) hu.le
          calc (2 * |x 2| * |(if (2 : Fin 3) = a then (1 : ℝ) else 0)|) * (|x i| * |x j|)
              ≤ (2 * ‖x‖) * ‖x‖ ^ 2 := mul_le_mul h1 h2 (by positivity) (by positivity)
            _ = 2 * ‖x‖ ^ 3 := by ring
        have htB : |(x 2) ^ 2 * ((if i = a then 1 else 0) * x j + x i * (if j = a then 1 else 0))| ≤
            2 * ‖x‖ ^ 3 := by
          rw [abs_mul, abs_sq]
          have ha1 : |(if i = a then (1 : ℝ) else 0) * x j| ≤ ‖x‖ := by
            split_ifs <;> simp [hxj, hu.le]
          have ha2 : |x i * (if j = a then (1 : ℝ) else 0)| ≤ ‖x‖ := by
            split_ifs <;> simp [hxi, hu.le]
          have h12 : |(if i = a then (1 : ℝ) else 0) * x j + x i * (if j = a then (1 : ℝ) else 0)| ≤
              2 * ‖x‖ := (abs_add_le _ _).trans (by linarith)
          calc (x 2) ^ 2 * |(if i = a then (1 : ℝ) else 0) * x j + x i * (if j = a then (1 : ℝ) else 0)|
              ≤ ‖x‖ ^ 2 * (2 * ‖x‖) := mul_le_mul hx2_sq h12 (abs_nonneg _) (by positivity)
            _ = 2 * ‖x‖ ^ 3 := by ring
        exact (abs_add_le _ _).trans ((add_le_add htA htB).trans_eq (by ring)))
    refine ⟨h3.1, h3.2.1, h3.2.2.trans ?_⟩
    norm_num
  · have h4 := abs_pderiv3_const_div_radSq a
      ((if i = 2 then (1 : ℝ) else 0) * (if j = 2 then (1 : ℝ) else 0)) hx
    have hc4 : |((if i = 2 then (1 : ℝ) else 0) * (if j = 2 then (1 : ℝ) else 0))| ≤ 1 := by
      split_ifs <;> norm_num
    exact ⟨h4.1, h4.2.1.trans (div_le_div_of_nonneg_right hc4 (by positivity)),
      h4.2.2.trans (div_le_div_of_nonneg_right (by linarith) (by positivity))⟩
  · let L5 : Vec3 → ℝ := fun z =>
      z i * (if j = 2 then (1 : ℝ) else 0) + z j * (if i = 2 then (1 : ℝ) else 0)
    have hdL5 : DifferentiableAt ℝ L5 x :=
      (hdzi.mul_const _).fun_add (hdzj.mul_const _)
    have hL5_x : |L5 x| ≤ 2 * ‖x‖ := by
      dsimp [L5]
      have ha1 : |x i * (if j = 2 then (1 : ℝ) else 0)| ≤ ‖x‖ := by
        split_ifs <;> simp [hxi, hu.le]
      have ha2 : |x j * (if i = 2 then (1 : ℝ) else 0)| ≤ ‖x‖ := by
        split_ifs <;> simp [hxj, hu.le]
      exact (abs_add_le _ _).trans (by linarith)
    have hpL5 : |pderiv3 a L5 x| ≤ 2 := by
      have hrew : L5 = fun z =>
          (if j = 2 then (1 : ℝ) else 0) * z i + (if i = 2 then (1 : ℝ) else 0) * z j := by
        ext z; dsimp [L5]; ring
      rw [hrew,
        pderiv3_add (hdzi.const_mul _) (hdzj.const_mul _) a,
        pderiv3_const_mul hdzi _ a, pderiv3_const_mul hdzj _ a,
        pderiv3_coord, pderiv3_coord]
      have hc1 : |(if j = 2 then (1 : ℝ) else 0) * (if i = a then 1 else 0)| ≤ 1 := by
        split_ifs <;> norm_num
      have hc2 : |(if i = 2 then (1 : ℝ) else 0) * (if j = a then 1 else 0)| ≤ 1 := by
        split_ifs <;> norm_num
      exact (abs_add_le _ _).trans (by linarith)
    have h5 := abs_pderiv3_homog_div_radSq a hx (hdz2.mul hdL5) 0 zero_le_two
      (c_H := 2) (c_dH := 4)
      (by
        change |x 2 * L5 x| ≤ 2 * ‖x‖ ^ 2
        rw [abs_mul]
        calc |x 2| * |L5 x| ≤ ‖x‖ * (2 * ‖x‖) :=
              mul_le_mul hx2 hL5_x (abs_nonneg _) hu.le
          _ = 2 * ‖x‖ ^ 2 := by ring)
      (by
        change |pderiv3 a (fun z => z 2 * L5 z) x| ≤ 4 * ‖x‖ ^ 1
        rw [pderiv3_mul hdz2 hdL5 a, pderiv3_coord, pow_one]
        have ha1 : |(if (2 : Fin 3) = a then (1 : ℝ) else 0) * L5 x| ≤ 2 * ‖x‖ := by
          split_ifs
          · simpa using hL5_x
          · simp [hu.le]
        have ha2 : |x 2 * pderiv3 a L5 x| ≤ 2 * ‖x‖ := by
          rw [abs_mul]
          calc |x 2| * |pderiv3 a L5 x| ≤ ‖x‖ * 2 :=
                mul_le_mul hx2 hpL5 (abs_nonneg _) hu.le
            _ = 2 * ‖x‖ := by ring
        exact (abs_add_le _ _).trans ((add_le_add ha1 ha2).trans_eq (by ring)))
    refine ⟨h5.1, h5.2.1, h5.2.2.trans ?_⟩
    norm_num

lemma axisymmetricK3_pointwise_bounds {c_scale M : ℝ} (hc : 0 < c_scale) (hM : 1 ≤ M)
    {r rp d q0 B S : ℝ → ℝ} (hode : SatisfiesAxisymmetricVacuumODE r rp d q0 B S)
    {x : Vec3} (hx : x ≠ 0)
    (hrp : |rp (isoRhoOfRadius c_scale r ‖x‖)| ≤ M)
    (hB : |B (isoRhoOfRadius c_scale r ‖x‖)| ≤ M)
    (hS : |S (isoRhoOfRadius c_scale r ‖x‖)| ≤ M)
    (hdS_b : |r (isoRhoOfRadius c_scale r ‖x‖) * deriv S (isoRhoOfRadius c_scale r ‖x‖)| ≤ M)
    (hd : |d (isoRhoOfRadius c_scale r ‖x‖)| ≤ M / (r (isoRhoOfRadius c_scale r ‖x‖)) ^ 2)
    (hq0 : |q0 (isoRhoOfRadius c_scale r ‖x‖)| ≤ M / (r (isoRhoOfRadius c_scale r ‖x‖)) ^ 2) :
    (∀ i j : Fin 3,
      |axisymmetricK3 c_scale r d q0 B S x i j| ≤ (42 * M ^ 3) / ‖x‖ ^ 2) ∧
    (∀ i j a : Fin 3,
      |pderiv3 a (fun z => axisymmetricK3 c_scale r d q0 B S z i j) x| ≤
        (2400 * M ^ 6) / ‖x‖ ^ 3) := by
  have hu : 0 < ‖x‖ := norm_pos_iff.mpr hx
  let ρ := isoRhoOfRadius c_scale r ‖x‖
  have hr_pos : 0 < r ρ := hode.admissible_r.pos ρ
  have hM0 : 0 ≤ M := zero_le_one.trans hM
  have hM12 : M ≤ M ^ 2 := by
    simpa using pow_le_pow_right₀ hM (show 1 ≤ 2 by decide)
  have hM23 : M ^ 2 ≤ M ^ 3 := by
    simpa using pow_le_pow_right₀ hM (show 2 ≤ 3 by decide)
  have hM34 : M ^ 3 ≤ M ^ 4 := by
    simpa using pow_le_pow_right₀ hM (show 3 ≤ 4 by decide)
  have hM45 : M ^ 4 ≤ M ^ 5 := by
    simpa using pow_le_pow_right₀ hM (show 4 ≤ 5 by decide)
  have hM56 : M ^ 5 ≤ M ^ 6 := by
    simpa using pow_le_pow_right₀ hM (show 5 ≤ 6 by decide)
  have hdr2 : (r ρ) ^ 2 * |d ρ| ≤ M := by
    calc (r ρ) ^ 2 * |d ρ| ≤ (r ρ) ^ 2 * (M / (r ρ) ^ 2) :=
          mul_le_mul_of_nonneg_left hd (by positivity)
      _ = M := by field_simp [hr_pos.ne']
  have hqr2 : (r ρ) ^ 2 * |q0 ρ| ≤ M := by
    calc (r ρ) ^ 2 * |q0 ρ| ≤ (r ρ) ^ 2 * (M / (r ρ) ^ 2) :=
          mul_le_mul_of_nonneg_left hq0 (by positivity)
      _ = M := by field_simp [hr_pos.ne']
  have hB2 : (B ρ) ^ 2 ≤ M ^ 2 := by
    have := pow_le_pow_left₀ (abs_nonneg _) hB 2; simpa [sq_abs] using this
  have hS2 : (S ρ) ^ 2 ≤ M ^ 2 := by
    have := pow_le_pow_left₀ (abs_nonneg _) hS 2; simpa [sq_abs] using this
  have hA2_b : |axA2 (B ρ) (S ρ)| ≤ 2 * M ^ 2 := by
    unfold axA2
    rw [abs_le]
    constructor <;> linarith only [hB2,hS2,hM,hM12,sq_nonneg (B ρ),sq_nonneg (S ρ)]
  have hA0_b : (r ρ) ^ 2 * |axA0 (d ρ) (q0 ρ) (B ρ) (S ρ)| ≤ 5 * M ^ 3 := by
    unfold axA0
    have h1 : |-axA2 (B ρ) (S ρ) - 1 / 2| ≤ 3 * M ^ 2 := by
      have := abs_le.mp hA2_b; rw [abs_le]; constructor <;> linarith only [this.1,this.2,hM,hM12]
    have h2 : |(B ρ) ^ 2 - (S ρ) ^ 2 / 2| ≤ 2 * M ^ 2 := by
      rw [abs_le]; constructor <;> linarith only [hB2,hS2,hM,hM12,sq_nonneg (B ρ),sq_nonneg (S ρ)]
    calc (r ρ) ^ 2 * |(-axA2 (B ρ) (S ρ) - 1 / 2) * q0 ρ + ((B ρ) ^ 2 - (S ρ) ^ 2 / 2) * d ρ|
        ≤ (r ρ) ^ 2 * (|-axA2 (B ρ) (S ρ) - 1 / 2| * |q0 ρ| +
            |(B ρ) ^ 2 - (S ρ) ^ 2 / 2| * |d ρ|) := by
          gcongr
          exact (abs_add_le _ _).trans (by rw [abs_mul, abs_mul])
      _ = |-axA2 (B ρ) (S ρ) - 1 / 2| * ((r ρ) ^ 2 * |q0 ρ|) +
          |(B ρ) ^ 2 - (S ρ) ^ 2 / 2| * ((r ρ) ^ 2 * |d ρ|) := by ring
      _ ≤ (3 * M ^ 2) * M + (2 * M ^ 2) * M :=
          add_le_add (mul_le_mul h1 hqr2 (by positivity) (by positivity))
            (mul_le_mul h2 hdr2 (by positivity) (by positivity))
      _ = 5 * M ^ 3 := by ring
  -- Define `F0..F5` and their derivatives at `ρ`
  let F0 : ℝ → ℝ := fun s => (r s) ^ 2 * axK0 (d s) (q0 s) (S s)
  let F1 : ℝ → ℝ := fun s => (r s) ^ 2 * axK1 (d s) (S s)
  let F2 : ℝ → ℝ := fun s => (r s) ^ 2 * axK2 (d s) (q0 s) (B s) (S s)
  let F3 : ℝ → ℝ := fun s => (r s) ^ 2 * axK3 (d s) (B s) (S s)
  let F4 : ℝ → ℝ := fun s => (r s) ^ 2 * axK4 (d s) (S s)
  let F5 : ℝ → ℝ := fun s => (r s) ^ 2 * axK5 (d s) (B s) (S s)
  obtain ⟨hBF0,hBF1,hBF2,hBF3,hBF4,hBF5⟩ :=
    ax_scaled_coeff_bounds hM hr_pos hB hS hdr2 hqr2 hA2_b hA0_b
  -- Derivatives of `F0..F5` at `ρ` and bounds on `|F_l' * r ρ| ≤ 160 * M ^ 6`
  let Sp0 := deriv S ρ
  have hdS : HasDerivAt S Sp0 ρ := (hode.smooth_S.differentiable (by simp) ρ).hasDerivAt
  let dp0 := (d ρ / r ρ) * ((-2 * (B ρ) ^ 2 + (S ρ) ^ 2 / 2 - 3 / 2) * rp ρ + 3 * B ρ)
  let q0p0 := ((2 * axA0 (d ρ) (q0 ρ) (B ρ) (S ρ) - q0 ρ) * rp ρ - B ρ * d ρ) / r ρ
  let Bp0 := ((2 * (B ρ) ^ 3 - B ρ * (S ρ) ^ 2 / 2 - 3 * B ρ / 2) * rp ρ -
      (B ρ) ^ 2 - (S ρ) ^ 2 / 2 - 2 * S ρ - 1 / 2) / r ρ
  have hA2_d : HasDerivAt (fun s => axA2 (B s) (S s))
      ((2 * S ρ * Sp0 - 8 * B ρ * Bp0) / 4) ρ := by
    unfold axA2
    have h1 := ((hdS.pow 2).sub (((hode.deriv_B ρ).pow 2).const_mul 4)).sub_const 1
    convert h1.div_const 4 using 1; ring
  let A0' := (-(2 * S ρ * Sp0 - 8 * B ρ * Bp0) / 4) * q0 ρ +
      (-axA2 (B ρ) (S ρ) - 1 / 2) * q0p0 +
      (2 * B ρ * Bp0 - S ρ * Sp0) * d ρ +
      ((B ρ) ^ 2 - (S ρ) ^ 2 / 2) * dp0
  have hA0_d : HasDerivAt (fun s => axA0 (d s) (q0 s) (B s) (S s)) A0' ρ := by
    unfold axA0
    have h1 : HasDerivAt
        (fun s => (-axA2 (B s) (S s) - 1 / 2) * q0 s + ((B s) ^ 2 - (S s) ^ 2 / 2) * d s) _ ρ :=
      ((hA2_d.neg.sub_const (1 / 2 : ℝ)).mul (hode.deriv_q0 ρ)).add
        ((((hode.deriv_B ρ).pow 2).sub ((hdS.pow 2).div_const 2)).mul (hode.deriv_d ρ))
    convert h1 using 1; dsimp [A0', q0p0, Bp0, dp0]; ring
  have hSd_d : HasDerivAt (fun s => S s * d s) (Sp0 * d ρ + S ρ * dp0) ρ :=
    hdS.mul (hode.deriv_d ρ)
  have hBd_d : HasDerivAt (fun s => B s * d s) (Bp0 * d ρ + B ρ * dp0) ρ :=
    (hode.deriv_B ρ).mul (hode.deriv_d ρ)
  have hr2_d : HasDerivAt (fun s => (r s) ^ 2) (2 * r ρ * rp ρ) ρ := by
    convert (hode.deriv_r ρ).pow 2 using 1; ring
  let F0' := 2 * r ρ * rp ρ * axK0 (d ρ) (q0 ρ) (S ρ) +
      (r ρ) ^ 2 * ((q0p0 - (Sp0 * d ρ + S ρ * dp0)) / 2)
  let F1' := 2 * r ρ * rp ρ * axK1 (d ρ) (S ρ) +
      (r ρ) ^ 2 * ((dp0 + (Sp0 * d ρ + S ρ * dp0)) / 2)
  let F2' := 2 * r ρ * rp ρ * axK2 (d ρ) (q0 ρ) (B ρ) (S ρ) +
      (r ρ) ^ 2 * (A0' - (q0p0 - (Sp0 * d ρ + S ρ * dp0)) / 2)
  let F3' := 2 * r ρ * rp ρ * axK3 (d ρ) (B ρ) (S ρ) +
      (r ρ) ^ 2 * (((2 * S ρ * Sp0 - 8 * B ρ * Bp0) / 4) * d ρ +
        axA2 (B ρ) (S ρ) * dp0 + 2 * (Bp0 * d ρ + B ρ * dp0) +
        ((Sp0 * d ρ + S ρ * dp0) - dp0) / 2)
  let F4' := 2 * r ρ * rp ρ * axK4 (d ρ) (S ρ) + (r ρ) ^ 2 * (Sp0 * d ρ + S ρ * dp0)
  let F5' := 2 * r ρ * rp ρ * axK5 (d ρ) (B ρ) (S ρ) -
      (r ρ) ^ 2 * ((Sp0 * d ρ + S ρ * dp0) + (Bp0 * d ρ + B ρ * dp0))
  have hdF0 : HasDerivAt F0 F0' ρ := by
    dsimp [F0, F0']; unfold axK0
    convert hr2_d.mul (((hode.deriv_q0 ρ).sub hSd_d).div_const 2) using 1
  have hdF1 : HasDerivAt F1 F1' ρ := by
    dsimp [F1, F1']; unfold axK1
    convert hr2_d.mul (((hode.deriv_d ρ).add hSd_d).div_const 2) using 1
  have hdF2 : HasDerivAt F2 F2' ρ := by
    dsimp [F2, F2']; unfold axK2
    convert hr2_d.mul (hA0_d.sub (((hode.deriv_q0 ρ).sub hSd_d).div_const 2)) using 1
  have hdF3 : HasDerivAt F3 F3' ρ := by
    dsimp [F3, F3']; unfold axK3
    have h1 : HasDerivAt (fun s => (r s) ^ 2 *
        (axA2 (B s) (S s) * d s + 2 * (B s * d s) + (S s * d s - d s) / 2)) _ ρ :=
      hr2_d.mul (((hA2_d.mul (hode.deriv_d ρ)).add (hBd_d.const_mul 2)).add
        ((hSd_d.sub (hode.deriv_d ρ)).div_const 2))
    convert h1 using 1
    · ext s; ring
    · dsimp [dp0]; ring
  have hdF4 : HasDerivAt F4 F4' ρ := by
    dsimp [F4, F4']; unfold axK4; convert hr2_d.mul hSd_d using 1
  have hdF5 : HasDerivAt F5 F5' ρ := by
    dsimp [F5, F5']; unfold axK5
    have h1 : HasDerivAt (fun s => (r s) ^ 2 * (-(S s * d s + B s * d s))) _ ρ :=
      hr2_d.mul ((hSd_d.add hBd_d).neg)
    convert h1 using 1
    ring
  obtain ⟨hrdp_b,hrqp_b,hrBp_b⟩ :=
    ax_scaled_ode_bounds hM hr_pos hrp hB hS hdr2 hqr2 hB2 hS2 hA0_b
  obtain ⟨hrA2p_b,hrSd_b,hrBd_b,hrA0p_b⟩ :=
    ax_scaled_aux_deriv_bounds hM hr_pos hB hS hdS_b hdr2 hqr2 hB2 hS2 hA2_b
      hrdp_b hrqp_b hrBp_b
  obtain ⟨hBdF0,hBdF1,hBdF2,hBdF3,hBdF4,hBdF5⟩ :=
    ax_scaled_coeff_derivs hM hr_pos hrp hdr2 hA2_b hrdp_b hrqp_b hrA2p_b
      hrSd_b hrBd_b hrA0p_b hBF0 hBF1 hBF2 hBF3 hBF4 hBF5
  -- Spatial homogeneous functions `G0..G5`
  let G0 : Fin 3 → Fin 3 → Vec3 → ℝ := fun i j z =>
    (if i = j then (1 : ℝ) else 0) * (radSqP3 z)⁻¹
  let G1 : Fin 3 → Fin 3 → Vec3 → ℝ := fun i j z =>
    ((if i = j then (1 : ℝ) else 0) * (z 2) ^ 2) * ((radSqP3 z) ^ 2)⁻¹
  let G2 : Fin 3 → Fin 3 → Vec3 → ℝ := fun i j z =>
    (z i * z j) * ((radSqP3 z) ^ 2)⁻¹
  let G3 : Fin 3 → Fin 3 → Vec3 → ℝ := fun i j z =>
    ((z 2) ^ 2 * (z i * z j)) * ((radSqP3 z) ^ 3)⁻¹
  let G4 : Fin 3 → Fin 3 → Vec3 → ℝ := fun i j z =>
    ((if i = 2 then (1 : ℝ) else 0) * (if j = 2 then (1 : ℝ) else 0)) * (radSqP3 z)⁻¹
  let G5 : Fin 3 → Fin 3 → Vec3 → ℝ := fun i j z =>
    (z 2 * (z i * (if j = 2 then (1 : ℝ) else 0) + z j * (if i = 2 then (1 : ℝ) else 0))) *
      ((radSqP3 z) ^ 2)⁻¹
  have hG_bounds := ax_spatial_coeff_bounds hx
  -- Decomposition of `axisymmetricK3` into `∑_{l=0}^5 F_l(ρ(‖z‖)) * G_l(z)`
  have hk_decomp : ∀ i j : Fin 3, ∀ z : Vec3, z ≠ 0 →
      axisymmetricK3 c_scale r d q0 B S z i j =
        F0 (isoRhoOfRadius c_scale r ‖z‖) * G0 i j z +
        F1 (isoRhoOfRadius c_scale r ‖z‖) * G1 i j z +
        F2 (isoRhoOfRadius c_scale r ‖z‖) * G2 i j z +
        F3 (isoRhoOfRadius c_scale r ‖z‖) * G3 i j z +
        F4 (isoRhoOfRadius c_scale r ‖z‖) * G4 i j z +
        F5 (isoRhoOfRadius c_scale r ‖z‖) * G5 i j z := by
    intro i j z hz
    have hQz : radSqP3 z ≠ 0 := (radSqP3_pos hz).ne'
    unfold axisymmetricK3
    simp only [Matrix.of_apply]
    dsimp only [F0, F1, F2, F3, F4, F5, G0, G1, G2, G3, G4, G5]
    field_simp [hQz]
  constructor
  · intro i j
    obtain ⟨h0, h1, h2, h3, h4, h5⟩ := hG_bounds i j 0
    rw [hk_decomp i j x hx]
    have ht0 : |F0 ρ * G0 i j x| ≤ (6 * M ^ 3) / ‖x‖ ^ 2 := by
      rw [abs_mul]
      calc |F0 ρ| * |G0 i j x|
          ≤ (6 * M ^ 3) * (1 / ‖x‖ ^ 2) :=
            mul_le_mul hBF0 h0.2.1 (abs_nonneg _) (by positivity)
        _ = (6 * M ^ 3) / ‖x‖ ^ 2 := by ring
    have ht1 : |F1 ρ * G1 i j x| ≤ (6 * M ^ 3) / ‖x‖ ^ 2 := by
      rw [abs_mul]
      calc |F1 ρ| * |G1 i j x|
          ≤ (6 * M ^ 3) * (1 / ‖x‖ ^ 2) :=
            mul_le_mul hBF1 h1.2.1 (abs_nonneg _) (by positivity)
        _ = (6 * M ^ 3) / ‖x‖ ^ 2 := by ring
    have ht2 : |F2 ρ * G2 i j x| ≤ (6 * M ^ 3) / ‖x‖ ^ 2 := by
      rw [abs_mul]
      calc |F2 ρ| * |G2 i j x|
          ≤ (6 * M ^ 3) * (1 / ‖x‖ ^ 2) :=
            mul_le_mul hBF2 h2.2.1 (abs_nonneg _) (by positivity)
        _ = (6 * M ^ 3) / ‖x‖ ^ 2 := by ring
    have ht3 : |F3 ρ * G3 i j x| ≤ (6 * M ^ 3) / ‖x‖ ^ 2 := by
      rw [abs_mul]
      calc |F3 ρ| * |G3 i j x|
          ≤ (6 * M ^ 3) * (1 / ‖x‖ ^ 2) :=
            mul_le_mul hBF3 h3.2.1 (abs_nonneg _) (by positivity)
        _ = (6 * M ^ 3) / ‖x‖ ^ 2 := by ring
    have ht4 : |F4 ρ * G4 i j x| ≤ (6 * M ^ 3) / ‖x‖ ^ 2 := by
      rw [abs_mul]
      calc |F4 ρ| * |G4 i j x|
          ≤ (6 * M ^ 3) * (1 / ‖x‖ ^ 2) :=
            mul_le_mul hBF4 h4.2.1 (abs_nonneg _) (by positivity)
        _ = (6 * M ^ 3) / ‖x‖ ^ 2 := by ring
    have ht5 : |F5 ρ * G5 i j x| ≤ (12 * M ^ 3) / ‖x‖ ^ 2 := by
      rw [abs_mul]
      calc |F5 ρ| * |G5 i j x|
          ≤ (6 * M ^ 3) * (2 / ‖x‖ ^ 2) :=
            mul_le_mul hBF5 h5.2.1 (abs_nonneg _) (by positivity)
        _ = (12 * M ^ 3) / ‖x‖ ^ 2 := by ring
    have hsum6 :=
      ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans
        (add_le_add ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans
          (add_le_add (abs_add_le _ _) le_rfl)) le_rfl)) le_rfl)) le_rfl)).trans
        (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add ht0 ht1) ht2) ht3) ht4) ht5)
    have hcomb : (6 * M ^ 3) / ‖x‖ ^ 2 + (6 * M ^ 3) / ‖x‖ ^ 2 + (6 * M ^ 3) / ‖x‖ ^ 2 +
        (6 * M ^ 3) / ‖x‖ ^ 2 + (6 * M ^ 3) / ‖x‖ ^ 2 + (12 * M ^ 3) / ‖x‖ ^ 2 =
        (42 * M ^ 3) / ‖x‖ ^ 2 := by ring
    dsimp [ρ] at hsum6
    exact hsum6.trans_eq hcomb
  · intro i j a
    obtain ⟨h0, h1, h2, h3, h4, h5⟩ := hG_bounds i j a
    have hev : (fun z => axisymmetricK3 c_scale r d q0 B S z i j) =ᶠ[𝓝 x]
        fun z =>
          F0 (isoRhoOfRadius c_scale r ‖z‖) * G0 i j z +
          F1 (isoRhoOfRadius c_scale r ‖z‖) * G1 i j z +
          F2 (isoRhoOfRadius c_scale r ‖z‖) * G2 i j z +
          F3 (isoRhoOfRadius c_scale r ‖z‖) * G3 i j z +
          F4 (isoRhoOfRadius c_scale r ‖z‖) * G4 i j z +
          F5 (isoRhoOfRadius c_scale r ‖z‖) * G5 i j z := by
      filter_upwards [isOpen_puncturedSpace3.mem_nhds hx] with z hz
      exact hk_decomp i j z hz
    rw [pderiv3_eq_of_eventuallyEq hev a]
    have d0 : DifferentiableAt ℝ
        (fun z => F0 (isoRhoOfRadius c_scale r ‖z‖) * G0 i j z) x :=
      (differentiableAt_comp_isoRhoOfRadius_norm hc hode.admissible_r hx
        hdF0.differentiableAt).mul h0.1
    have d1 : DifferentiableAt ℝ
        (fun z => F1 (isoRhoOfRadius c_scale r ‖z‖) * G1 i j z) x :=
      (differentiableAt_comp_isoRhoOfRadius_norm hc hode.admissible_r hx
        hdF1.differentiableAt).mul h1.1
    have d2 : DifferentiableAt ℝ
        (fun z => F2 (isoRhoOfRadius c_scale r ‖z‖) * G2 i j z) x :=
      (differentiableAt_comp_isoRhoOfRadius_norm hc hode.admissible_r hx
        hdF2.differentiableAt).mul h2.1
    have d3 : DifferentiableAt ℝ
        (fun z => F3 (isoRhoOfRadius c_scale r ‖z‖) * G3 i j z) x :=
      (differentiableAt_comp_isoRhoOfRadius_norm hc hode.admissible_r hx
        hdF3.differentiableAt).mul h3.1
    have d4 : DifferentiableAt ℝ
        (fun z => F4 (isoRhoOfRadius c_scale r ‖z‖) * G4 i j z) x :=
      (differentiableAt_comp_isoRhoOfRadius_norm hc hode.admissible_r hx
        hdF4.differentiableAt).mul h4.1
    have d5 : DifferentiableAt ℝ
        (fun z => F5 (isoRhoOfRadius c_scale r ‖z‖) * G5 i j z) x :=
      (differentiableAt_comp_isoRhoOfRadius_norm hc hode.admissible_r hx
        hdF5.differentiableAt).mul h5.1
    rw [pderiv3_add ((((d0.fun_add d1).fun_add d2).fun_add d3).fun_add d4) d5 a,
      pderiv3_add (((d0.fun_add d1).fun_add d2).fun_add d3) d4 a,
      pderiv3_add ((d0.fun_add d1).fun_add d2) d3 a,
      pderiv3_add (d0.fun_add d1) d2 a,
      pderiv3_add d0 d1 a]
    have b0 := abs_pderiv3_radial_mul_spatial hc hode.admissible_r hx hdF0 h0.1 hBF0 hBdF0
      zero_le_one zero_le_two h0.2.1 a h0.2.2
    have b1 := abs_pderiv3_radial_mul_spatial hc hode.admissible_r hx hdF1 h1.1 hBF1 hBdF1
      zero_le_one (by norm_num) h1.2.1 a h1.2.2
    have b2 := abs_pderiv3_radial_mul_spatial hc hode.admissible_r hx hdF2 h2.1 hBF2 hBdF2
      zero_le_one (by norm_num) h2.2.1 a h2.2.2
    have b3 := abs_pderiv3_radial_mul_spatial hc hode.admissible_r hx hdF3 h3.1 hBF3 hBdF3
      zero_le_one (by norm_num) h3.2.1 a h3.2.2
    have b4 := abs_pderiv3_radial_mul_spatial hc hode.admissible_r hx hdF4 h4.1 hBF4 hBdF4
      zero_le_one zero_le_two h4.2.1 a h4.2.2
    have b5 := abs_pderiv3_radial_mul_spatial hc hode.admissible_r hx hdF5 h5.1 hBF5 hBdF5
      zero_le_two (by norm_num) h5.2.1 a h5.2.2
    have hsum6 :=
      ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans
        (add_le_add ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans
          (add_le_add (abs_add_le _ _) le_rfl)) le_rfl)) le_rfl)) le_rfl)).trans
        (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add b0 b1) b2) b3) b4) b5)
    have hle_num :
        ((1 * (160 * M ^ 6) + 2 * (6 * M ^ 3)) +
         (1 * (160 * M ^ 6) + 6 * (6 * M ^ 3)) +
         (1 * (160 * M ^ 6) + 6 * (6 * M ^ 3)) +
         (1 * (160 * M ^ 6) + 10 * (6 * M ^ 3)) +
         (1 * (160 * M ^ 6) + 2 * (6 * M ^ 3)) +
         (2 * (160 * M ^ 6) + 12 * (6 * M ^ 3))) / ‖x‖ ^ 3 ≤
        (2400 * M ^ 6) / ‖x‖ ^ 3 := by
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      have hM3_nn : 0 ≤ M ^ 3 := pow_nonneg hM0 3
      linarith only [hM3_nn, hM34, hM45, hM56]
    have hsum_eq :
        (1 * (160 * M ^ 6) + 2 * (6 * M ^ 3)) / ‖x‖ ^ 3 +
        (1 * (160 * M ^ 6) + 6 * (6 * M ^ 3)) / ‖x‖ ^ 3 +
        (1 * (160 * M ^ 6) + 6 * (6 * M ^ 3)) / ‖x‖ ^ 3 +
        (1 * (160 * M ^ 6) + 10 * (6 * M ^ 3)) / ‖x‖ ^ 3 +
        (1 * (160 * M ^ 6) + 2 * (6 * M ^ 3)) / ‖x‖ ^ 3 +
        (2 * (160 * M ^ 6) + 12 * (6 * M ^ 3)) / ‖x‖ ^ 3 =
        ((1 * (160 * M ^ 6) + 2 * (6 * M ^ 3)) +
         (1 * (160 * M ^ 6) + 6 * (6 * M ^ 3)) +
         (1 * (160 * M ^ 6) + 6 * (6 * M ^ 3)) +
         (1 * (160 * M ^ 6) + 10 * (6 * M ^ 3)) +
         (1 * (160 * M ^ 6) + 2 * (6 * M ^ 3)) +
         (2 * (160 * M ^ 6) + 12 * (6 * M ^ 3))) / ‖x‖ ^ 3 := by ring
    exact (hsum6.trans_eq hsum_eq).trans hle_num

private lemma axJ0_r3_bound {M r0 d0 q0v B0 S0 : ℝ}
    (hM : 1 ≤ M) (hr1 : 1 ≤ r0)
    (hB : |B0| ≤ M) (hS : |S0| ≤ M)
    (hd : |d0| ≤ M / r0 ^ 2) (hq0 : |q0v| ≤ M / r0 ^ 2) :
    |r0 ^ 3 * axJ0 d0 q0v B0 S0| ≤ 10 * M ^ 4 := by
  have hr_pos : 0 < r0 := lt_of_lt_of_le one_pos hr1
  have hM0 : 0 ≤ M := by linarith
  have hB2 : B0 ^ 2 ≤ M ^ 2 := by
    have := pow_le_pow_left₀ (abs_nonneg _) hB 2; simpa [sq_abs] using this
  have hS2 : S0 ^ 2 ≤ M ^ 2 := by
    have := pow_le_pow_left₀ (abs_nonneg _) hS 2; simpa [sq_abs] using this
  have hsum : |q0v + d0| ≤ (2 * M) / r0 ^ 2 := by
    calc |q0v + d0| ≤ |q0v| + |d0| := abs_add_le _ _
      _ ≤ M / r0 ^ 2 + M / r0 ^ 2 := add_le_add hq0 hd
      _ = (2 * M) / r0 ^ 2 := by ring
  have hprod1 : |q0v * (q0v + d0)| ≤ (2 * M ^ 2) / r0 ^ 4 := by
    rw [abs_mul]
    calc |q0v| * |q0v + d0| ≤ (M / r0 ^ 2) * ((2 * M) / r0 ^ 2) :=
          mul_le_mul hq0 hsum (abs_nonneg _) (by positivity)
      _ = (2 * M ^ 2) / r0 ^ 4 := by field_simp [hr_pos.ne']
  have hprod2 : (q0v + d0) ^ 2 ≤ (4 * M ^ 2) / r0 ^ 4 := by
    have := pow_le_pow_left₀ (abs_nonneg _) hsum 2
    simpa [sq_abs, div_pow, show (2 * M) ^ 2 = 4 * M ^ 2 by ring,
      show (r0 ^ 2) ^ 2 = r0 ^ 4 by ring] using this
  have hJ0 : |axJ0 d0 q0v B0 S0| ≤ (6 * M ^ 4) / r0 ^ 4 := by
    unfold axJ0
    have ht1 : |2 * B0 ^ 2 * q0v * (q0v + d0)| ≤ (4 * M ^ 4) / r0 ^ 4 := by
      rw [show 2 * B0 ^ 2 * q0v * (q0v + d0) = (2 * B0 ^ 2) * (q0v * (q0v + d0)) by ring,
        abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * B0 ^ 2)]
      calc (2 * B0 ^ 2) * |q0v * (q0v + d0)|
          ≤ (2 * M ^ 2) * ((2 * M ^ 2) / r0 ^ 4) :=
            mul_le_mul (by linarith) hprod1 (abs_nonneg _) (by positivity)
        _ = (4 * M ^ 4) / r0 ^ 4 := by ring
    have ht2 : |S0 ^ 2 * (q0v + d0) ^ 2 / 2| ≤ (2 * M ^ 4) / r0 ^ 4 := by
      rw [abs_of_nonneg (by positivity)]
      calc S0 ^ 2 * (q0v + d0) ^ 2 / 2
          ≤ (M ^ 2 * ((4 * M ^ 2) / r0 ^ 4)) / 2 :=
            div_le_div_of_nonneg_right
              (mul_le_mul hS2 hprod2 (by positivity) (by positivity)) zero_le_two
        _ = (2 * M ^ 4) / r0 ^ 4 := by ring
    refine (abs_sub _ _).trans ((add_le_add ht1 ht2).trans ?_)
    linarith [show (4 * M ^ 4) / r0 ^ 4 + (2 * M ^ 4) / r0 ^ 4 = (6 * M ^ 4) / r0 ^ 4 by ring]
  rw [abs_mul, abs_of_pos (pow_pos hr_pos 3)]
  calc r0 ^ 3 * |axJ0 d0 q0v B0 S0|
      ≤ r0 ^ 3 * ((6 * M ^ 4) / r0 ^ 4) :=
        mul_le_mul_of_nonneg_left hJ0 (by positivity)
    _ = (6 * M ^ 4) / r0 := by field_simp [hr_pos.ne']
    _ ≤ (6 * M ^ 4) / 1 := by
        rw [div_le_div_iff₀ hr_pos one_pos]; nlinarith [pow_nonneg hM0 4]
    _ ≤ 10 * M ^ 4 := by nlinarith [pow_nonneg hM0 4]

private def kelvinConformalFactor (c_scale c : ℝ) (r : ℝ → ℝ) (v : ℝ) : ℝ :=
  (c / v) ^ 4 * axisymmetricConformalFactor c_scale r (c ^ 2 / v)

private lemma kelvinConformalFactor_eq_sq {c_scale c : ℝ} (hc_in : 0 < c) (r : ℝ → ℝ)
    {v : ℝ} (hv : 0 < v) :
    kelvinConformalFactor c_scale c r v =
      (r (isoRhoOfRadius c_scale r (c ^ 2 / v)) / v) ^ 2 := by
  unfold kelvinConformalFactor axisymmetricConformalFactor
  field_simp [hc_in.ne', hv.ne']

private lemma kelvinConformalFactor_derivs {c_scale c : ℝ} (hc : 0 < c_scale) (hc_in : 0 < c)
    {r rp d q0 B S : ℝ → ℝ} (hode : SatisfiesAxisymmetricVacuumODE r rp d q0 B S)
    {v : ℝ} (hv : 0 < v) :
    let ρ := isoRhoOfRadius c_scale r (c ^ 2 / v)
    ContDiffAt ℝ 2 (kelvinConformalFactor c_scale c r) v ∧
    deriv (kelvinConformalFactor c_scale c r) v =
      -2 * (r ρ) ^ 2 * (rp ρ + 1) / v ^ 3 ∧
    deriv (deriv (kelvinConformalFactor c_scale c r)) v =
      2 * (r ρ) ^ 2 *
        (r ρ * ((1 - (rp ρ) ^ 2) / (2 * r ρ) + (r ρ / 4) * axJ0 (d ρ) (q0 ρ) (B ρ) (S ρ)) +
          2 * (rp ρ) ^ 2 + 5 * rp ρ + 3) / v ^ 4 := by
  let w : ℝ → ℝ := fun s => isoRhoOfRadius c_scale r (c ^ 2 / s)
  have h_inv_c2 : ContDiffOn ℝ (⊤ : ℕ∞) (fun s : ℝ => c ^ 2 / s) (Ioi 0) :=
    contDiffOn_const.div contDiffOn_id fun s hs => ne_of_gt hs
  have hw_cd : ContDiffOn ℝ (⊤ : ℕ∞) w (Ioi 0) :=
    (contDiffOn_isoRhoOfRadius hc hode.admissible_r).comp h_inv_c2
      fun s hs => div_pos (pow_pos hc_in 2) hs
  have hΨ_cd : ContDiffOn ℝ (⊤ : ℕ∞) (kelvinConformalFactor c_scale c r) (Ioi 0) := by
    have h1 : ContDiffOn ℝ (⊤ : ℕ∞) (fun s : ℝ => (r (w s) / s) ^ 2) (Ioi 0) :=
      ((hode.admissible_r.smooth.comp_contDiffOn hw_cd).div contDiffOn_id
        fun s hs => ne_of_gt hs).pow 2
    exact h1.congr fun s hs => kelvinConformalFactor_eq_sq hc_in r hs
  have hc2_at : ContDiffAt ℝ 2 (kelvinConformalFactor c_scale c r) v :=
    (hΨ_cd.contDiffAt (isOpen_Ioi.mem_nhds hv)).of_le (by norm_num)
  have hdw : ∀ {s : ℝ}, 0 < s → HasDerivAt w (-r (w s) / s) s := by
    intro s hs
    have hu_s : 0 < c ^ 2 / s := div_pos (pow_pos hc_in 2) hs
    have hd1 : HasDerivAt (fun t : ℝ => c ^ 2 * t⁻¹) (c ^ 2 * (-(s ^ 2)⁻¹)) s :=
      (hasDerivAt_inv hs.ne').const_mul (c ^ 2)
    have hd1' : HasDerivAt (fun t : ℝ => c ^ 2 / t) (-(c ^ 2) / s ^ 2) s := by
      convert hd1 using 1
      · ext t; simp [div_eq_mul_inv]
      · field_simp [hs.ne']
    have hcomp := (hasDerivAt_isoRhoOfRadius hc hode.admissible_r hu_s).comp s hd1'
    convert hcomp using 1
    · ext t; rfl
    · dsimp [w]; field_simp [hc_in.ne', hs.ne']
  have hdΨ1 : ∀ {s : ℝ}, 0 < s →
      HasDerivAt (kelvinConformalFactor c_scale c r)
        (-2 * (r (w s)) ^ 2 * (rp (w s) + 1) / s ^ 3) s := by
    intro s hs
    have hdr_s : HasDerivAt (fun t => r (w t)) (rp (w s) * (-r (w s) / s)) s :=
      (hode.deriv_r (w s)).comp s (hdw hs)
    have hdiv0 : HasDerivAt (fun t => r (w t) / t)
        ((rp (w s) * (-r (w s) / s) * s - r (w s) * 1) / s ^ 2) s :=
      hdr_s.div (hasDerivAt_id s) hs.ne'
    have hdiv : HasDerivAt (fun t => r (w t) / t)
        (-(r (w s) * (rp (w s) + 1)) / s ^ 2) s := by
      convert hdiv0 using 1
      field_simp [hs.ne']; ring
    have hsq : HasDerivAt (fun t => (r (w t) / t) ^ 2)
        (-2 * (r (w s)) ^ 2 * (rp (w s) + 1) / s ^ 3) s := by
      convert hdiv.pow 2 using 1
      ring
    have hev : (fun t => (r (w t) / t) ^ 2) =ᶠ[𝓝 s] kelvinConformalFactor c_scale c r := by
      filter_upwards [isOpen_Ioi.mem_nhds hs] with t ht
      exact (kelvinConformalFactor_eq_sq hc_in r ht).symm
    exact hsq.congr_of_eventuallyEq hev.symm
  refine ⟨hc2_at, (hdΨ1 hv).deriv, ?_⟩
  let rpp0 := (1 - (rp (w v)) ^ 2) / (2 * r (w v)) +
      (r (w v) / 4) * axJ0 (d (w v)) (q0 (w v)) (B (w v)) (S (w v))
  have hdr_v : HasDerivAt (fun t => r (w t)) (rp (w v) * (-r (w v) / v)) v :=
    (hode.deriv_r (w v)).comp v (hdw hv)
  have hdr2_v : HasDerivAt (fun t => -2 * (r (w t)) ^ 2)
      (4 * (r (w v)) ^ 2 * rp (w v) / v) v := by
    convert (hdr_v.pow 2).const_mul (-2) using 1
    field_simp [hv.ne']; ring
  have hdrp_v : HasDerivAt (fun t => rp (w t) + 1) (rpp0 * (-r (w v) / v)) v :=
    ((hode.deriv_rp (w v)).comp v (hdw hv)).add_const 1
  have hnum : HasDerivAt (fun t => (-2 * (r (w t)) ^ 2) * (rp (w t) + 1))
      ((4 * (r (w v)) ^ 2 * rp (w v) / v) * (rp (w v) + 1) +
        (-2 * (r (w v)) ^ 2) * (rpp0 * (-r (w v) / v))) v :=
    hdr2_v.mul hdrp_v
  have hden : HasDerivAt (fun t : ℝ => t ^ 3) (3 * v ^ 2) v := by
    simpa using hasDerivAt_pow 3 v
  have hquot : HasDerivAt (fun t => (-2 * (r (w t)) ^ 2 * (rp (w t) + 1)) / t ^ 3) _ v :=
    hnum.div hden (pow_ne_zero 3 hv.ne')
  have hev_d : deriv (kelvinConformalFactor c_scale c r) =ᶠ[𝓝 v]
      fun t => (-2 * (r (w t)) ^ 2 * (rp (w t) + 1)) / t ^ 3 := by
    filter_upwards [isOpen_Ioi.mem_nhds hv] with t ht
    exact (hdΨ1 ht).deriv
  have hrw_ne : r (isoRhoOfRadius c_scale r (c ^ 2 / v)) ≠ 0 :=
    hode.admissible_r.ne_zero _
  rw [hev_d.deriv_eq, hquot.deriv]
  dsimp [w, rpp0]
  field_simp [hv.ne', hrw_ne]
  ring

/-- Bundle of 1D outer and inner asymptotic bounds for a solution `(r, rp, d, q0, B, S)` of
`SatisfiesAxisymmetricVacuumODE`, implying complete two-ended `τ = 1` asymptotic flatness
(`IsCompleteTwoEndedAFVacuumData3`) with `E_ADM = m_ADM` and `P_ADM = 0`. -/
structure HasAxisymmetricTwoEndedAFAsymptotics
    (c_scale m_ADM : ℝ) (r rp d q0 B S : ℝ → ℝ) where
  c_scale_pos : 0 < c_scale
  m_ADM_nonneg : 0 ≤ m_ADM
  ρ_out : ℝ
  C_out : ℝ
  C_out_pos : 0 < C_out
  outer_radius_diff : ∀ ρ : ℝ, ρ_out ≤ ρ → |r ρ - isoRadiusOfRho c_scale r ρ| ≤ C_out
  outer_rp_bound : ∀ ρ : ℝ, ρ_out ≤ ρ → |rp ρ| ≤ C_out
  outer_mass_bound : ∀ ρ : ℝ, ρ_out ≤ ρ → |r ρ * (rp ρ - 1)| ≤ C_out
  outer_tendsto_mass : Tendsto (fun ρ : ℝ => r ρ * (1 - rp ρ)) atTop (𝓝 m_ADM)
  outer_B_bound : ∀ ρ : ℝ, ρ_out ≤ ρ → |B ρ| ≤ C_out
  outer_S_bound : ∀ ρ : ℝ, ρ_out ≤ ρ → |S ρ| ≤ C_out
  outer_dS_bound : ∀ ρ : ℝ, ρ_out ≤ ρ → |r ρ * deriv S ρ| ≤ C_out
  outer_d_decay : ∀ ρ : ℝ, ρ_out ≤ ρ → |d ρ| ≤ C_out / (r ρ) ^ 3
  outer_q0_decay : ∀ ρ : ℝ, ρ_out ≤ ρ → |q0 ρ| ≤ C_out / (r ρ) ^ 3
  ρ_in : ℝ
  c_in : ℝ
  C_in : ℝ
  c_in_pos : 0 < c_in
  C_in_pos : 0 < C_in
  inner_radius_prod : ∀ ρ : ℝ, ρ ≤ ρ_in →
    |r ρ * isoRadiusOfRho c_scale r ρ - c_in ^ 2| ≤ C_in * isoRadiusOfRho c_scale r ρ
  inner_rp_bound : ∀ ρ : ℝ, ρ ≤ ρ_in → |rp ρ| ≤ C_in
  inner_mass_bound : ∀ ρ : ℝ, ρ ≤ ρ_in → |r ρ * (rp ρ + 1)| ≤ C_in
  inner_B_bound : ∀ ρ : ℝ, ρ ≤ ρ_in → |B ρ| ≤ C_in
  inner_S_bound : ∀ ρ : ℝ, ρ ≤ ρ_in → |S ρ| ≤ C_in
  inner_dS_bound : ∀ ρ : ℝ, ρ ≤ ρ_in → |r ρ * deriv S ρ| ≤ C_in
  inner_d_decay : ∀ ρ : ℝ, ρ ≤ ρ_in → |d ρ| ≤ C_in / (r ρ) ^ 3
  inner_q0_decay : ∀ ρ : ℝ, ρ ≤ ρ_in → |q0 ρ| ≤ C_in / (r ρ) ^ 3

private lemma exists_inner_af_axisymmetric
    {c_scale m_ADM : ℝ} {r rp d q0 B S : ℝ → ℝ}
    (hode : SatisfiesAxisymmetricVacuumODE r rp d q0 B S)
    (hasym : HasAxisymmetricTwoEndedAFAsymptotics c_scale m_ADM r rp d q0 B S) :
    ∃ c : ℝ, 0 < c ∧
      HasStandardAFEndDecay3
        (kelvinPullbackSym2_3 c (axisymmetricG3 c_scale r))
        (kelvinPullbackSym2_3 c (axisymmetricK3 c_scale r d q0 B S)) := by
  have hc := hasym.c_scale_pos
  have hr := hode.admissible_r
  have h2_abs : |(2 : ℝ)| = 2 := by norm_num
  have h4_abs : |(4 : ℝ)| = 4 := by norm_num
  let c := hasym.c_in
  have hc_in : 0 < c := hasym.c_in_pos
  let M_in : ℝ := max 1 hasym.C_in
  have hM_in1 : 1 ≤ M_in := le_max_left 1 _
  have hM_inC : hasym.C_in ≤ M_in := le_max_right 1 _
  have hM_in_pos : 0 < M_in := lt_of_lt_of_le one_pos hM_in1
  let u_small : ℝ :=
    min (isoRadiusOfRho c_scale r hasym.ρ_in) (min (c ^ 2 / 2) (c ^ 2 / (2 * M_in)))
  have hu_small_pos : 0 < u_small :=
    lt_min (isoRadiusOfRho_pos hc r _) (lt_min (by positivity) (by positivity))
  let R_in : ℝ := max 1 (2 * c ^ 2 / u_small)
  have hR_in1 : 1 ≤ R_in := le_max_left 1 _
  have hR_in_pos : 0 < R_in := lt_of_lt_of_le one_pos hR_in1
  have h2c_le_small : 2 * c ^ 2 / R_in ≤ u_small := by
    rw [div_le_iff₀ hR_in_pos]
    have h1 : 2 * c ^ 2 / u_small ≤ R_in := le_max_right 1 _
    have h2 := (div_le_iff₀ hu_small_pos).mp h1
    linarith only [h2]
  have h_inner_u : ∀ {u : ℝ}, 0 < u → u ≤ u_small →
      isoRhoOfRadius c_scale r u ≤ hasym.ρ_in ∧
      1 ≤ r (isoRhoOfRadius c_scale r u) ∧
      r (isoRhoOfRadius c_scale r u) * u ≤ 3 * c ^ 2 / 2 ∧
      |r (isoRhoOfRadius c_scale r u) * u - c ^ 2| ≤ M_in * u := by
    intro u hu_pos hu_le
    have hu_rho : u ≤ isoRadiusOfRho c_scale r hasym.ρ_in :=
      hu_le.trans (min_le_left _ _)
    have hu_c2 : u ≤ c ^ 2 / 2 :=
      hu_le.trans ((min_le_right _ _).trans (min_le_left _ _))
    have hu_cM : u ≤ c ^ 2 / (2 * M_in) :=
      hu_le.trans ((min_le_right _ _).trans (min_le_right _ _))
    let ρ := isoRhoOfRadius c_scale r u
    have hρ_le : ρ ≤ hasym.ρ_in := by
      calc ρ ≤ isoRhoOfRadius c_scale r (isoRadiusOfRho c_scale r hasym.ρ_in) :=
            (strictMonoOn_isoRhoOfRadius hc hr).monotoneOn hu_pos
              (isoRadiusOfRho_pos hc r _) hu_rho
        _ = hasym.ρ_in := isoRhoOfRadius_isoRadiusOfRho hc hr hasym.ρ_in
    have hprod : |r ρ * u - c ^ 2| ≤ M_in * u := by
      have h1 := hasym.inner_radius_prod ρ hρ_le
      rw [isoRadiusOfRho_isoRhoOfRadius hc hr hu_pos] at h1
      exact h1.trans (mul_le_mul_of_nonneg_right hM_inC hu_pos.le)
    have hMu_le : M_in * u ≤ c ^ 2 / 2 := by
      have h1 := (le_div_iff₀' (by positivity : 0 < 2 * M_in)).mp hu_cM
      linarith only [h1]
    have hru_ge : c ^ 2 / 2 ≤ r ρ * u := by
      have h1 := (abs_le.mp hprod).1; linarith only [h1, hMu_le]
    have hru_le : r ρ * u ≤ 3 * c ^ 2 / 2 := by
      have h1 := (abs_le.mp hprod).2; linarith only [h1, hMu_le]
    have hr1 : 1 ≤ r ρ := by
      have hru_div : (c ^ 2 / 2) / u ≤ r ρ := (div_le_iff₀ hu_pos).mpr hru_ge
      calc (1 : ℝ) ≤ (c ^ 2 / 2) / u := (one_le_div hu_pos).mpr hu_c2
        _ ≤ r ρ := hru_div
    exact ⟨hρ_le, hr1, hru_le, hprod⟩
  have hk_kelvin := kelvinPullbackSym2_3_decay_bounds
    (k := axisymmetricK3 c_scale r d q0 B S) (c := c) (R₀ := R_in)
    (C_k := 2400 * M_in ^ 6) hc_in hR_in_pos (by positivity)
    (fun x hx _ a b =>
      ((contDiffOn_axisymmetricK3 hc hr hode.smooth_d hode.smooth_q0 hode.smooth_B
        hode.smooth_S a b).contDiffAt (isOpen_puncturedSpace3.mem_nhds hx)).differentiableAt
        (by simp))
    (fun x hx hx_le a b => by
      have hu_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
      obtain ⟨hρ_le, hr1, _, _⟩ := h_inner_u hu_pos (hx_le.trans h2c_le_small)
      let ρ := isoRhoOfRadius c_scale r ‖x‖
      have hr23 : (r ρ) ^ 2 ≤ (r ρ) ^ 3 := by nlinarith only [hr1]
      have hkb := (axisymmetricK3_pointwise_bounds hc hM_in1 hode hx
        ((hasym.inner_rp_bound ρ hρ_le).trans hM_inC)
        ((hasym.inner_B_bound ρ hρ_le).trans hM_inC)
        ((hasym.inner_S_bound ρ hρ_le).trans hM_inC)
        ((hasym.inner_dS_bound ρ hρ_le).trans hM_inC)
        ((hasym.inner_d_decay ρ hρ_le).trans
          (div_le_div₀ hM_in_pos.le hM_inC (pow_pos (hr.pos ρ) 2) hr23))
        ((hasym.inner_q0_decay ρ hρ_le).trans
          (div_le_div₀ hM_in_pos.le hM_inC (pow_pos (hr.pos ρ) 2) hr23))).1 a b
      have hM_in36 : M_in ^ 3 ≤ M_in ^ 6 := by
        have h1 : 1 ≤ M_in ^ 3 := one_le_pow₀ hM_in1
        nlinarith only [h1]
      have hM6_nn : 0 ≤ M_in ^ 6 := pow_nonneg hM_in_pos.le 6
      refine hkb.trans (div_le_div_of_nonneg_right ?_ (sq_nonneg _))
      linarith only [hM_in36, hM6_nn])
    (fun x hx hx_le a b m => by
      have hu_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
      obtain ⟨hρ_le, hr1, _, _⟩ := h_inner_u hu_pos (hx_le.trans h2c_le_small)
      let ρ := isoRhoOfRadius c_scale r ‖x‖
      have hr23 : (r ρ) ^ 2 ≤ (r ρ) ^ 3 := by nlinarith only [hr1]
      exact (axisymmetricK3_pointwise_bounds hc hM_in1 hode hx
        ((hasym.inner_rp_bound ρ hρ_le).trans hM_inC)
        ((hasym.inner_B_bound ρ hρ_le).trans hM_inC)
        ((hasym.inner_S_bound ρ hρ_le).trans hM_inC)
        ((hasym.inner_dS_bound ρ hρ_le).trans hM_inC)
        ((hasym.inner_d_decay ρ hρ_le).trans
          (div_le_div₀ hM_in_pos.le hM_inC (pow_pos (hr.pos ρ) 2) hr23))
        ((hasym.inner_q0_decay ρ hρ_le).trans
          (div_le_div₀ hM_in_pos.le hM_inC (pow_pos (hr.pos ρ) 2) hr23))).2 a b m)
  refine ⟨c, hc_in, ?_⟩
  let C_in0 : ℝ := 1485 * (2400 * M_in ^ 6)
  have hM_in12 : M_in ≤ M_in ^ 2 := by
    simpa using pow_le_pow_right₀ hM_in1 (show 1 ≤ 2 by norm_num)
  have hM_in24 : M_in ^ 2 ≤ M_in ^ 4 :=
    pow_le_pow_right₀ hM_in1 (show 2 ≤ 4 by norm_num)
  have hM_in14 : M_in ≤ M_in ^ 4 := hM_in12.trans hM_in24
  have hM_in46 : M_in ^ 4 ≤ M_in ^ 6 :=
    pow_le_pow_right₀ hM_in1 (show 4 ≤ 6 by norm_num)
  have hM_in16 : M_in ≤ M_in ^ 6 := hM_in14.trans hM_in46
  have hM6_nn : 0 ≤ M_in ^ 6 := pow_nonneg hM_in_pos.le 6
  refine hasStandardAFEndDecay3_of_conformal_eqOn (Ψ := kelvinConformalFactor c_scale c r)
    hR_in_pos (by positivity : 0 < C_in0)
    (fun z hz => kelvinPullbackSym2_3_conformalMetric3 hc_in
      (axisymmetricConformalFactor c_scale r)
      (norm_pos_iff.mp (lt_trans (half_pos hR_in_pos) hz)))
    (fun v hv => (kelvinConformalFactor_derivs hc hc_in hode (lt_of_lt_of_le hR_in_pos hv)).1)
    (fun v hv => ?_)
    (fun v hv => ?_)
    (fun v hv => ?_)
    hk_kelvin.1
    hk_kelvin.2
  · have hv_pos : 0 < v := lt_of_lt_of_le hR_in_pos hv
    let u := c ^ 2 / v
    have hu_pos : 0 < u := div_pos (pow_pos hc_in 2) hv_pos
    have hu_le : u ≤ u_small := by
      have h1 : c ^ 2 / v ≤ c ^ 2 / R_in :=
        div_le_div_of_nonneg_left (sq_nonneg c) hR_in_pos hv
      have h2 : c ^ 2 / R_in ≤ 2 * c ^ 2 / R_in :=
        div_le_div_of_nonneg_right (by nlinarith only [sq_nonneg c]) hR_in_pos.le
      exact (h1.trans h2).trans h2c_le_small
    obtain ⟨_, _, hru_le, hprod⟩ := h_inner_u hu_pos hu_le
    let ρ := isoRhoOfRadius c_scale r u
    rw [kelvinConformalFactor_eq_sq hc_in r hv_pos]
    have hrv_le : r ρ / v ≤ 3 / 2 := by
      have heq : r ρ / v = (r ρ * u) / c ^ 2 := by
        dsimp [u]; field_simp [hc_in.ne', hv_pos.ne']
      rw [heq, div_le_iff₀ (pow_pos hc_in 2)]
      linarith only [hru_le]
    have hrv_diff : |r ρ / v - 1| ≤ M_in / v := by
      have heq : r ρ / v - 1 = (r ρ * u - c ^ 2) / c ^ 2 := by
        dsimp [u]; field_simp [hc_in.ne', hv_pos.ne']
      rw [heq, abs_div, abs_of_pos (pow_pos hc_in 2)]
      calc |r ρ * u - c ^ 2| / c ^ 2
          ≤ (M_in * u) / c ^ 2 := div_le_div_of_nonneg_right hprod (sq_nonneg c)
        _ = M_in / v := by dsimp [u]; field_simp [hc_in.ne', hv_pos.ne']
    have hfac : (r ρ / v) ^ 2 - 1 = (r ρ / v - 1) * (r ρ / v + 1) := by ring
    change |(r ρ / v) ^ 2 - 1| ≤ _
    rw [hfac, abs_mul, abs_of_nonneg (by positivity : 0 ≤ r ρ / v + 1)]
    calc |r ρ / v - 1| * (r ρ / v + 1)
        ≤ (M_in / v) * (3 / 2 + 1) :=
          mul_le_mul hrv_diff (by linarith only [hrv_le]) (by positivity) (by positivity)
      _ = (5 * M_in / 2) * v⁻¹ := by ring
      _ ≤ (3 * M_in) * v⁻¹ :=
          mul_le_mul_of_nonneg_right (by linarith only [hM_in_pos]) (inv_nonneg.mpr hv_pos.le)
      _ ≤ C_in0 * v⁻¹ :=
          mul_le_mul_of_nonneg_right (by dsimp [C_in0]; linarith only [hM_in16, hM6_nn])
            (by positivity)
  · have hv_pos : 0 < v := lt_of_lt_of_le hR_in_pos hv
    let u := c ^ 2 / v
    have hu_pos : 0 < u := div_pos (pow_pos hc_in 2) hv_pos
    have hu_le : u ≤ u_small := by
      have h1 : c ^ 2 / v ≤ 2 * c ^ 2 / R_in :=
        (div_le_div_of_nonneg_left (sq_nonneg c) hR_in_pos hv).trans
          (div_le_div_of_nonneg_right (by nlinarith only [sq_nonneg c]) hR_in_pos.le)
      exact h1.trans h2c_le_small
    obtain ⟨hρ_le, _, hru_le, _⟩ := h_inner_u hu_pos hu_le
    let ρ := isoRhoOfRadius c_scale r u
    rw [(kelvinConformalFactor_derivs hc hc_in hode hv_pos).2.1]
    have hrv_le : r ρ / v ≤ 3 / 2 := by
      have heq : r ρ / v = (r ρ * u) / c ^ 2 := by
        dsimp [u]; field_simp [hc_in.ne', hv_pos.ne']
      rw [heq, div_le_iff₀ (pow_pos hc_in 2)]; linarith only [hru_le]
    have hrew : -2 * (r ρ) ^ 2 * (rp ρ + 1) / v ^ 3 =
        -(2 * (r ρ / v) * (r ρ * (rp ρ + 1))) * (v ^ 2)⁻¹ := by
      field_simp [hv_pos.ne']
    change |-2 * (r ρ) ^ 2 * (rp ρ + 1) / v ^ 3| ≤ _
    rw [hrew, abs_mul, abs_neg, abs_mul, abs_mul, h2_abs,
      abs_of_pos (div_pos (hr.pos ρ) hv_pos), abs_of_pos (inv_pos.mpr (pow_pos hv_pos 2))]
    have hm_b : |r ρ * (rp ρ + 1)| ≤ M_in :=
      (hasym.inner_mass_bound ρ hρ_le).trans hM_inC
    have hprod : 2 * (r ρ / v) * |r ρ * (rp ρ + 1)| ≤ 3 * M_in := by
      calc 2 * (r ρ / v) * |r ρ * (rp ρ + 1)|
          ≤ (2 * (3 / 2)) * M_in :=
            mul_le_mul (by linarith only [hrv_le]) hm_b (abs_nonneg _) (by norm_num)
        _ = 3 * M_in := by ring
    exact mul_le_mul_of_nonneg_right
      (hprod.trans (by dsimp [C_in0]; linarith only [hM_in16, hM6_nn])) (by positivity)
  · have hv_pos : 0 < v := lt_of_lt_of_le hR_in_pos hv
    let u := c ^ 2 / v
    have hu_pos : 0 < u := div_pos (pow_pos hc_in 2) hv_pos
    have hu_le : u ≤ u_small := by
      have h1 : c ^ 2 / v ≤ 2 * c ^ 2 / R_in :=
        (div_le_div_of_nonneg_left (sq_nonneg c) hR_in_pos hv).trans
          (div_le_div_of_nonneg_right (by nlinarith only [sq_nonneg c]) hR_in_pos.le)
      exact h1.trans h2c_le_small
    obtain ⟨hρ_le, hr1, hru_le, _⟩ := h_inner_u hu_pos hu_le
    let ρ := isoRhoOfRadius c_scale r u
    have hr_pos : 0 < r ρ := hr.pos ρ
    rw [(kelvinConformalFactor_derivs hc hc_in hode hv_pos).2.2]
    have hrv_le : r ρ / v ≤ 3 / 2 := by
      have heq : r ρ / v = (r ρ * u) / c ^ 2 := by
        dsimp [u]; field_simp [hc_in.ne', hv_pos.ne']
      rw [heq, div_le_iff₀ (pow_pos hc_in 2)]; linarith only [hru_le]
    have hfac :
        2 * (r ρ) ^ 2 *
          (r ρ * ((1 - (rp ρ) ^ 2) / (2 * r ρ) +
            (r ρ / 4) * axJ0 (d ρ) (q0 ρ) (B ρ) (S ρ)) +
            2 * (rp ρ) ^ 2 + 5 * rp ρ + 3) / v ^ 4 =
        (2 * (r ρ / v) *
          ((r ρ * (rp ρ + 1)) * (3 * rp ρ + 7) / 2 +
            ((r ρ) ^ 3 * axJ0 (d ρ) (q0 ρ) (B ρ) (S ρ)) / 4)) * (v ^ 3)⁻¹ := by
      field_simp [hv_pos.ne', hr_pos.ne']; ring
    change |2 * (r ρ) ^ 2 * _ / v ^ 4| ≤ _
    rw [hfac, abs_mul, abs_of_pos (inv_pos.mpr (pow_pos hv_pos 3))]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    have hr23 : (r ρ) ^ 2 ≤ (r ρ) ^ 3 := by nlinarith only [hr1]
    have hd_r2 : |d ρ| ≤ M_in / (r ρ) ^ 2 :=
      (hasym.inner_d_decay ρ hρ_le).trans
        (div_le_div₀ hM_in_pos.le hM_inC (pow_pos hr_pos 2) hr23)
    have hq_r2 : |q0 ρ| ≤ M_in / (r ρ) ^ 2 :=
      (hasym.inner_q0_decay ρ hρ_le).trans
        (div_le_div₀ hM_in_pos.le hM_inC (pow_pos hr_pos 2) hr23)
    have hJ_b := axJ0_r3_bound hM_in1 hr1
      ((hasym.inner_B_bound ρ hρ_le).trans hM_inC)
      ((hasym.inner_S_bound ρ hρ_le).trans hM_inC) hd_r2 hq_r2
    have hm_b : |r ρ * (rp ρ + 1)| ≤ M_in :=
      (hasym.inner_mass_bound ρ hρ_le).trans hM_inC
    have hrp_b : |rp ρ| ≤ M_in :=
      (hasym.inner_rp_bound ρ hρ_le).trans hM_inC
    have h3rp : |3 * rp ρ + 7| ≤ 10 * M_in := by
      have h1 := abs_le.mp hrp_b; rw [abs_le]
      exact ⟨by linarith only [h1.1, hM_in1], by linarith only [h1.2, hM_in1]⟩
    have ht1 : |(r ρ * (rp ρ + 1)) * (3 * rp ρ + 7) / 2| ≤ 5 * M_in ^ 2 := by
      rw [abs_div, abs_mul, h2_abs]
      calc |r ρ * (rp ρ + 1)| * |3 * rp ρ + 7| / 2
          ≤ (M_in * (10 * M_in)) / 2 :=
            div_le_div_of_nonneg_right
              (mul_le_mul hm_b h3rp (abs_nonneg _) hM_in_pos.le) zero_le_two
        _ = 5 * M_in ^ 2 := by ring
    have ht2 : |((r ρ) ^ 3 * axJ0 (d ρ) (q0 ρ) (B ρ) (S ρ)) / 4| ≤ 3 * M_in ^ 4 := by
      have hM4_nn : 0 ≤ M_in ^ 4 := pow_nonneg hM_in_pos.le 4
      rw [abs_div, h4_abs]; linarith only [hJ_b, hM4_nn]
    have hbr : |(r ρ * (rp ρ + 1)) * (3 * rp ρ + 7) / 2 +
        ((r ρ) ^ 3 * axJ0 (d ρ) (q0 ρ) (B ρ) (S ρ)) / 4| ≤ 8 * M_in ^ 4 :=
      (abs_add_le _ _).trans (by linarith only [ht1, ht2, hM_in24])
    rw [abs_mul, abs_mul, h2_abs, abs_of_pos (div_pos hr_pos hv_pos)]
    calc 2 * (r ρ / v) *
          |(r ρ * (rp ρ + 1)) * (3 * rp ρ + 7) / 2 +
            ((r ρ) ^ 3 * axJ0 (d ρ) (q0 ρ) (B ρ) (S ρ)) / 4|
        ≤ (2 * (3 / 2)) * (8 * M_in ^ 4) :=
          mul_le_mul (by linarith only [hrv_le]) hbr (abs_nonneg _) (by norm_num)
      _ ≤ C_in0 := by dsimp [C_in0]; linarith only [hM_in46, hM6_nn]

private lemma tendsto_admMomentumSphere3_axisymmetric
    {c_scale m_ADM : ℝ} {r rp d q0 B S : ℝ → ℝ}
    (hode : SatisfiesAxisymmetricVacuumODE r rp d q0 B S)
    (hasym : HasAxisymmetricTwoEndedAFAsymptotics c_scale m_ADM r rp d q0 B S) :
    ∀ i : Fin 3,
      Tendsto (admMomentumSphere3 (axisymmetricG3 c_scale r)
        (axisymmetricK3 c_scale r d q0 B S) i) atTop (𝓝 0) := by
  intro i
  have hc := hasym.c_scale_pos
  have hr := hode.admissible_r
  have h2_abs : |(2 : ℝ)| = 2 := by norm_num
  let M_out : ℝ := max 1 hasym.C_out
  have hM_out1 : 1 ≤ M_out := le_max_left 1 _
  have hM_outC : hasym.C_out ≤ M_out := le_max_right 1 _
  have hM_out_pos : 0 < M_out := lt_of_lt_of_le one_pos hM_out1
  have hM12 : M_out ≤ M_out ^ 2 := by nlinarith only [hM_out1]
  have hM23 : M_out ^ 2 ≤ M_out ^ 3 := by nlinarith only [hM_out1, hM12]
  have hM13 : M_out ≤ M_out ^ 3 := hM12.trans hM23
  have hM3_nn : 0 ≤ M_out ^ 3 := pow_nonneg hM_out_pos.le 3
  let R_out : ℝ := max 2 (max (2 * M_out) (isoRadiusOfRho c_scale r hasym.ρ_out))
  have hR_out2 : 2 ≤ R_out := le_max_left 2 _
  have hR_out_pos : 0 < R_out := lt_of_lt_of_le two_pos hR_out2
  have h_upper0 : Tendsto (fun R : ℝ => (156 * M_out ^ 3) * R⁻¹) atTop (𝓝 0) := by
    have h1 := tendsto_inv_atTop_zero.const_mul (156 * M_out ^ 3)
    rwa [mul_zero] at h1
  refine squeeze_zero_norm' ?_ h_upper0
  filter_upwards [eventually_ge_atTop R_out] with R hR
  have hR_pos : 0 < R := lt_of_lt_of_le hR_out_pos hR
  have hR_rho : isoRadiusOfRho c_scale r hasym.ρ_out ≤ R :=
    ((le_max_right _ _).trans (le_max_right 2 _)).trans hR
  let ρ := isoRhoOfRadius c_scale r R
  have hρ_ge : hasym.ρ_out ≤ ρ := by
    calc hasym.ρ_out = isoRhoOfRadius c_scale r (isoRadiusOfRho c_scale r hasym.ρ_out) :=
          (isoRhoOfRadius_isoRadiusOfRho hc hr hasym.ρ_out).symm
      _ ≤ ρ := (strictMonoOn_isoRhoOfRadius hc hr).monotoneOn
          (isoRadiusOfRho_pos hc r _) hR_pos hR_rho
  have hr_pos : 0 < r ρ := hr.pos ρ
  have hr_ge_half : R / 2 ≤ r ρ := by
    have h1 := hasym.outer_radius_diff ρ hρ_ge
    rw [isoRadiusOfRho_isoRhoOfRadius hc hr hR_pos] at h1
    have h2 := (abs_le.mp (h1.trans hM_outC)).1
    have h2M : 2 * M_out ≤ R := ((le_max_left _ _).trans (le_max_right 2 _)).trans hR
    linarith only [h2, h2M]
  have hflux_b : ∀ x ∈ Metric.sphere (0 : Vec3) R,
      ‖admMomentumFluxDensity3 (axisymmetricG3 c_scale r)
        (axisymmetricK3 c_scale r d q0 B S) i x‖ ≤ (312 * M_out ^ 3) / R ^ 3 := by
    intro x hx
    have hnorm : ‖x‖ = R := by simpa [Metric.mem_sphere, dist_zero_right] using hx
    have hx_ne : x ≠ 0 := norm_pos_iff.mp (hnorm ▸ hR_pos)
    rw [Real.norm_eq_abs]
    have hdr3 : (r ρ) ^ 3 * |d ρ| ≤ M_out := by
      calc (r ρ) ^ 3 * |d ρ| ≤ (r ρ) ^ 3 * (hasym.C_out / (r ρ) ^ 3) :=
            mul_le_mul_of_nonneg_left (hasym.outer_d_decay ρ hρ_ge) (by positivity)
        _ = hasym.C_out := by field_simp [hr_pos.ne']
        _ ≤ M_out := hM_outC
    have hqr3 : (r ρ) ^ 3 * |q0 ρ| ≤ M_out := by
      calc (r ρ) ^ 3 * |q0 ρ| ≤ (r ρ) ^ 3 * (hasym.C_out / (r ρ) ^ 3) :=
            mul_le_mul_of_nonneg_left (hasym.outer_q0_decay ρ hρ_ge) (by positivity)
        _ = hasym.C_out := by field_simp [hr_pos.ne']
        _ ≤ M_out := hM_outC
    have hB_b := (hasym.outer_B_bound ρ hρ_ge).trans hM_outC
    have hS_b := (hasym.outer_S_bound ρ hρ_ge).trans hM_outC
    have hB2 : (B ρ) ^ 2 ≤ M_out ^ 2 := by
      have := pow_le_pow_left₀ (abs_nonneg _) hB_b 2; simpa [sq_abs] using this
    have hS2 : (S ρ) ^ 2 ≤ M_out ^ 2 := by
      have := pow_le_pow_left₀ (abs_nonneg _) hS_b 2; simpa [sq_abs] using this
    have hB2_nn : 0 ≤ (B ρ) ^ 2 := sq_nonneg _
    have hS2_nn : 0 ≤ (S ρ) ^ 2 := sq_nonneg _
    have hA2_b : |axA2 (B ρ) (S ρ)| ≤ 2 * M_out ^ 2 := by
      unfold axA2; rw [abs_le]
      exact ⟨by linarith only [hB2, hS2_nn, hM12, hM_out1],
        by linarith only [hS2, hB2_nn, hM12, hM_out1]⟩
    have hA0_b : (r ρ) ^ 3 * |axA0 (d ρ) (q0 ρ) (B ρ) (S ρ)| ≤ 5 * M_out ^ 3 := by
      unfold axA0
      have h1 : |-axA2 (B ρ) (S ρ) - 1 / 2| ≤ 3 * M_out ^ 2 := by
        have ha := abs_le.mp hA2_b; rw [abs_le]
        exact ⟨by linarith only [ha.2, hM12, hM_out1],
          by linarith only [ha.1, hM12, hM_out1]⟩
      have h2 : |(B ρ) ^ 2 - (S ρ) ^ 2 / 2| ≤ 2 * M_out ^ 2 := by
        rw [abs_le]
        exact ⟨by linarith only [hS2, hB2_nn, hM12, hM_out1],
          by linarith only [hB2, hS2_nn, hM12, hM_out1]⟩
      calc (r ρ) ^ 3 * |(-axA2 (B ρ) (S ρ) - 1 / 2) * q0 ρ + ((B ρ) ^ 2 - (S ρ) ^ 2 / 2) * d ρ|
          ≤ |-axA2 (B ρ) (S ρ) - 1 / 2| * ((r ρ) ^ 3 * |q0 ρ|) +
              |(B ρ) ^ 2 - (S ρ) ^ 2 / 2| * ((r ρ) ^ 3 * |d ρ|) := by
            have ht := mul_le_mul_of_nonneg_left
              ((abs_add_le ((-axA2 (B ρ) (S ρ) - 1 / 2) * q0 ρ)
                (((B ρ) ^ 2 - (S ρ) ^ 2 / 2) * d ρ)).trans (by rw [abs_mul, abs_mul]))
              (pow_pos hr_pos 3).le
            linarith only [ht]
        _ ≤ (3 * M_out ^ 2) * M_out + (2 * M_out ^ 2) * M_out :=
            add_le_add (mul_le_mul h1 hqr3 (by positivity) (by positivity))
              (mul_le_mul h2 hdr3 (by positivity) (by positivity))
        _ = 5 * M_out ^ 3 := by ring
    have hQ : radSqP3 x = R ^ 2 := by rw [radSqP3_eq_norm_sq, hnorm]
    have hx2_nn : 0 ≤ (x 2) ^ 2 / R ^ 2 := div_nonneg (sq_nonneg _) (sq_nonneg _)
    have hx2_le : (x 2) ^ 2 / R ^ 2 ≤ 1 := by
      rw [div_le_one (pow_pos hR_pos 2)]
      have := pow_le_pow_left₀ (abs_nonneg _) ((abs_coord_le_norm3 x 2).trans_eq hnorm) 2
      simpa [sq_abs] using this
    have hSd : |S ρ| * ((r ρ) ^ 3 * |d ρ|) ≤ M_out ^ 2 := by
      simpa [sq] using mul_le_mul hS_b hdr3 (by positivity) hM_out_pos.le
    have hBd : |B ρ| * ((r ρ) ^ 3 * |d ρ|) ≤ M_out ^ 2 := by
      simpa [sq] using mul_le_mul hB_b hdr3 (by positivity) hM_out_pos.le
    have hrk_b : ∀ j : Fin 3,
        r ρ * |axisymmetricK3 c_scale r d q0 B S x i j| ≤ (42 * M_out ^ 3) / R ^ 2 := by
      intro j
      unfold axisymmetricK3
      simp only [Matrix.of_apply, hnorm, hQ]
      have hpos_f : 0 < (r ρ) ^ 2 / R ^ 2 := div_pos (pow_pos hr_pos 2) (pow_pos hR_pos 2)
      rw [abs_mul, abs_of_pos hpos_f]
      have hmul_r : ∀ A : ℝ, r ρ * (((r ρ) ^ 2 / R ^ 2) * A) = ((r ρ) ^ 3 * A) / R ^ 2 := by
        intro A; ring
      rw [hmul_r]
      refine div_le_div_of_nonneg_right ?_ (sq_nonneg R)
      have hxij_le : |x i * x j / R ^ 2| ≤ 1 := by
        rw [abs_div, abs_mul, abs_of_pos (pow_pos hR_pos 2), div_le_one (pow_pos hR_pos 2)]
        simpa [sq] using mul_le_mul ((abs_coord_le_norm3 x i).trans_eq hnorm)
          ((abs_coord_le_norm3 x j).trans_eq hnorm) (abs_nonneg _) hR_pos.le
      have hx3_le : |(x 2) ^ 2 * x i * x j / (R ^ 2) ^ 2| ≤ 1 := by
        have hrew : (x 2) ^ 2 * x i * x j / (R ^ 2) ^ 2 =
            ((x 2) ^ 2 / R ^ 2) * (x i * x j / R ^ 2) := by field_simp [hR_pos.ne']
        rw [hrew, abs_mul, abs_of_nonneg hx2_nn]
        simpa using mul_le_mul hx2_le hxij_le (abs_nonneg _) zero_le_one
      have hx5_le : |x 2 * (x i * (if j = 2 then 1 else 0) + x j * (if i = 2 then 1 else 0)) / R ^ 2| ≤ 2 := by
        rw [abs_div, abs_mul, abs_of_pos (pow_pos hR_pos 2), div_le_iff₀ (pow_pos hR_pos 2)]
        have ha1 : |x i * (if j = 2 then (1 : ℝ) else 0)| ≤ R := by
          split_ifs <;> simp [(abs_coord_le_norm3 x i).trans_eq hnorm, hR_pos.le]
        have ha2 : |x j * (if i = 2 then (1 : ℝ) else 0)| ≤ R := by
          split_ifs <;> simp [(abs_coord_le_norm3 x j).trans_eq hnorm, hR_pos.le]
        calc |x 2| * |x i * (if j = 2 then 1 else 0) + x j * (if i = 2 then 1 else 0)|
            ≤ R * (2 * R) :=
              mul_le_mul ((abs_coord_le_norm3 x 2).trans_eq hnorm)
                ((abs_add_le _ _).trans (by linarith only [ha1, ha2])) (abs_nonneg _) hR_pos.le
          _ = 2 * R ^ 2 := by ring
      have hk0_b : (r ρ) ^ 3 * |axK0 (d ρ) (q0 ρ) (S ρ) * (if i = j then 1 else 0)| ≤ 6 * M_out ^ 3 := by
        unfold axK0; split_ifs
        · rw [mul_one, abs_div, h2_abs]
          have ht := mul_le_mul_of_nonneg_left ((abs_sub (q0 ρ) (S ρ * d ρ)).trans (by rw [abs_mul]))
            (pow_pos hr_pos 3).le
          linarith only [ht, hqr3, hSd, hM13, hM23, hM3_nn]
        · simp [hM_out_pos.le]
      have hk1_b : (r ρ) ^ 3 * |axK1 (d ρ) (S ρ) * ((x 2) ^ 2 / R ^ 2) * (if i = j then 1 else 0)| ≤ 6 * M_out ^ 3 := by
        unfold axK1; split_ifs
        · rw [mul_one, abs_mul, abs_of_nonneg hx2_nn, abs_div, h2_abs]
          have h1 : (r ρ) ^ 3 * (|d ρ + S ρ * d ρ| / 2) ≤ 6 * M_out ^ 3 := by
            have ht := mul_le_mul_of_nonneg_left ((abs_add_le (d ρ) (S ρ * d ρ)).trans (by rw [abs_mul]))
              (pow_pos hr_pos 3).le
            linarith only [ht, hdr3, hSd, hM13, hM23, hM3_nn]
          calc (r ρ) ^ 3 * (|d ρ + S ρ * d ρ| / 2 * ((x 2) ^ 2 / R ^ 2))
              ≤ (r ρ) ^ 3 * (|d ρ + S ρ * d ρ| / 2 * 1) :=
                mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_left hx2_le (by positivity)) (by positivity)
            _ ≤ 6 * M_out ^ 3 := by simpa using h1
        · simp [hM_out_pos.le]
      have hk2_b : (r ρ) ^ 3 * |axK2 (d ρ) (q0 ρ) (B ρ) (S ρ) * (x i * x j / R ^ 2)| ≤ 6 * M_out ^ 3 := by
        rw [abs_mul]
        have h1 : (r ρ) ^ 3 * |axK2 (d ρ) (q0 ρ) (B ρ) (S ρ)| ≤ 6 * M_out ^ 3 := by
          unfold axK2
          have ha := mul_le_mul_of_nonneg_left (abs_sub (axA0 (d ρ) (q0 ρ) (B ρ) (S ρ))
            ((q0 ρ - S ρ * d ρ) / 2)) (pow_pos hr_pos 3).le
          have hb := mul_le_mul_of_nonneg_left ((abs_sub (q0 ρ) (S ρ * d ρ)).trans (by rw [abs_mul]))
            (pow_pos hr_pos 3).le
          rw [abs_div, h2_abs] at ha
          linarith only [ha, hb, hA0_b, hqr3, hSd, hM13, hM23, hM3_nn]
        calc (r ρ) ^ 3 * (|axK2 (d ρ) (q0 ρ) (B ρ) (S ρ)| * |x i * x j / R ^ 2|)
            = ((r ρ) ^ 3 * |axK2 (d ρ) (q0 ρ) (B ρ) (S ρ)|) * |x i * x j / R ^ 2| := by ring
          _ ≤ (6 * M_out ^ 3) * 1 := mul_le_mul h1 hxij_le (abs_nonneg _) (by positivity)
          _ = 6 * M_out ^ 3 := mul_one _
      have hk3_b : (r ρ) ^ 3 * |axK3 (d ρ) (B ρ) (S ρ) * ((x 2) ^ 2 * x i * x j / (R ^ 2) ^ 2)| ≤ 6 * M_out ^ 3 := by
        rw [abs_mul]
        have h1 : (r ρ) ^ 3 * |axK3 (d ρ) (B ρ) (S ρ)| ≤ 6 * M_out ^ 3 := by
          unfold axK3
          have ha : |axA2 (B ρ) (S ρ) * d ρ + 2 * B ρ * d ρ + (S ρ * d ρ - d ρ) / 2| ≤
              (2 * M_out ^ 2 + 2 * M_out + (M_out + 1) / 2) * |d ρ| := by
            have p1 : |axA2 (B ρ) (S ρ) * d ρ| ≤ 2 * M_out ^ 2 * |d ρ| := by
              rw [abs_mul]; exact mul_le_mul_of_nonneg_right hA2_b (abs_nonneg _)
            have p2 : |2 * B ρ * d ρ| ≤ 2 * M_out * |d ρ| := by
              rw [abs_mul, abs_mul, h2_abs]
              exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hB_b zero_le_two) (abs_nonneg _)
            have p3 : |(S ρ * d ρ - d ρ) / 2| ≤ ((M_out + 1) / 2) * |d ρ| := by
              rw [show S ρ * d ρ - d ρ = (S ρ - 1) * d ρ by ring, abs_div, abs_mul, h2_abs]
              have hs1 : |S ρ - 1| ≤ M_out + 1 := (abs_sub _ _).trans (by norm_num; linarith only [hS_b])
              calc |S ρ - 1| * |d ρ| / 2 ≤ ((M_out + 1) * |d ρ|) / 2 :=
                    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hs1 (abs_nonneg _)) zero_le_two
                _ = ((M_out + 1) / 2) * |d ρ| := by ring
            exact ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)).trans
              (by linarith only [p1, p2, p3])
          calc (r ρ) ^ 3 * |axA2 (B ρ) (S ρ) * d ρ + 2 * B ρ * d ρ + (S ρ * d ρ - d ρ) / 2|
              ≤ (2 * M_out ^ 2 + 2 * M_out + (M_out + 1) / 2) * ((r ρ) ^ 3 * |d ρ|) := by
                have ht := mul_le_mul_of_nonneg_left ha (pow_pos hr_pos 3).le
                linarith only [ht]
            _ ≤ (2 * M_out ^ 2 + 2 * M_out + (M_out + 1) / 2) * M_out :=
                mul_le_mul_of_nonneg_left hdr3 (by positivity)
            _ ≤ 6 * M_out ^ 3 := by nlinarith only [hM_out1, hM12, hM23, hM13, hM3_nn]
        calc (r ρ) ^ 3 * (|axK3 (d ρ) (B ρ) (S ρ)| * |(x 2) ^ 2 * x i * x j / (R ^ 2) ^ 2|)
            = ((r ρ) ^ 3 * |axK3 (d ρ) (B ρ) (S ρ)|) * |(x 2) ^ 2 * x i * x j / (R ^ 2) ^ 2| := by ring
          _ ≤ (6 * M_out ^ 3) * 1 := mul_le_mul h1 hx3_le (abs_nonneg _) (by positivity)
          _ = 6 * M_out ^ 3 := mul_one _
      have hk4_b : (r ρ) ^ 3 * |axK4 (d ρ) (S ρ) * ((if i = 2 then 1 else 0) * (if j = 2 then 1 else 0))| ≤ 6 * M_out ^ 3 := by
        unfold axK4; rw [abs_mul, abs_mul]
        have hc4 : |((if i = 2 then (1 : ℝ) else 0) * (if j = 2 then (1 : ℝ) else 0))| ≤ 1 := by
          split_ifs <;> norm_num
        calc (r ρ) ^ 3 * (|S ρ| * |d ρ| * |((if i = 2 then (1 : ℝ) else 0) * (if j = 2 then (1 : ℝ) else 0))|)
            ≤ (r ρ) ^ 3 * (|S ρ| * |d ρ| * 1) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left hc4 (by positivity)) (by positivity)
          _ = |S ρ| * ((r ρ) ^ 3 * |d ρ|) := by ring
          _ ≤ 6 * M_out ^ 3 := by linarith only [hSd, hM23, hM3_nn]
      have hk5_b : (r ρ) ^ 3 * |axK5 (d ρ) (B ρ) (S ρ) *
          (x 2 * (x i * (if j = 2 then 1 else 0) + x j * (if i = 2 then 1 else 0)) / R ^ 2)| ≤ 12 * M_out ^ 3 := by
        unfold axK5; rw [abs_mul, abs_neg]
        have h1 : (r ρ) ^ 3 * |S ρ * d ρ + B ρ * d ρ| ≤ 2 * M_out ^ 2 := by
          have ha := mul_le_mul_of_nonneg_left
            ((abs_add_le (S ρ * d ρ) (B ρ * d ρ)).trans (by rw [abs_mul, abs_mul]))
            (pow_pos hr_pos 3).le
          linarith only [ha, hSd, hBd]
        calc (r ρ) ^ 3 * (|S ρ * d ρ + B ρ * d ρ| *
              |x 2 * (x i * (if j = 2 then 1 else 0) + x j * (if i = 2 then 1 else 0)) / R ^ 2|)
            = ((r ρ) ^ 3 * |S ρ * d ρ + B ρ * d ρ|) *
              |x 2 * (x i * (if j = 2 then 1 else 0) + x j * (if i = 2 then 1 else 0)) / R ^ 2| := by ring
          _ ≤ (2 * M_out ^ 2) * 2 := mul_le_mul h1 hx5_le (abs_nonneg _) (by positivity)
          _ ≤ 12 * M_out ^ 3 := by linarith only [hM23, hM3_nn]
      refine (mul_le_mul_of_nonneg_left
        ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans
          (add_le_add ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans
            (add_le_add (abs_add_le _ _) le_rfl)) le_rfl)) le_rfl)) le_rfl))
        (pow_pos hr_pos 3).le).trans ?_
      linarith only [hk0_b, hk1_b, hk2_b, hk3_b, hk4_b, hk5_b]
    have hk_R3 : ∀ j : Fin 3,
        |axisymmetricK3 c_scale r d q0 B S x i j| ≤ (84 * M_out ^ 3) / R ^ 3 := by
      intro j
      have h1 := hrk_b j
      have h2 : |axisymmetricK3 c_scale r d q0 B S x i j| ≤ (42 * M_out ^ 3) / (R ^ 2 * r ρ) := by
        rw [le_div_iff₀' (mul_pos (pow_pos hR_pos 2) hr_pos)]
        have h1' := (le_div_iff₀ (pow_pos hR_pos 2)).mp h1
        linarith only [h1']
      refine h2.trans ?_
      have hden_ge : R ^ 3 / 2 ≤ R ^ 2 * r ρ := by
        have ht := mul_le_mul_of_nonneg_left hr_ge_half (sq_nonneg R); linarith only [ht]
      calc (42 * M_out ^ 3) / (R ^ 2 * r ρ)
          ≤ (42 * M_out ^ 3) / (R ^ 3 / 2) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) hden_ge
        _ = (84 * M_out ^ 3) / R ^ 3 := by field_simp [hR_pos.ne']; ring
    have htr_b : (r ρ) ^ 3 *
        |covTrace3 (axisymmetricG3 c_scale r) (axisymmetricK3 c_scale r d q0 B S) x| ≤
          10 * M_out ^ 3 := by
      rw [covTrace3_axisymmetric c_scale hr d q0 B S hx_ne, hnorm, hQ]
      change (r ρ) ^ 3 * |axA0 (d ρ) (q0 ρ) (B ρ) (S ρ) + q0 ρ +
        (axA2 (B ρ) (S ρ) * d ρ + d ρ) * (x 2) ^ 2 / R ^ 2| ≤ _
      have hlast : (r ρ) ^ 3 * |(axA2 (B ρ) (S ρ) * d ρ + d ρ) * (x 2) ^ 2 / R ^ 2| ≤
          3 * M_out ^ 3 := by
        rw [show (axA2 (B ρ) (S ρ) * d ρ + d ρ) * (x 2) ^ 2 / R ^ 2 =
            (axA2 (B ρ) (S ρ) + 1) * d ρ * ((x 2) ^ 2 / R ^ 2) by ring,
          abs_mul, abs_mul, abs_of_nonneg hx2_nn]
        have ha2 : |axA2 (B ρ) (S ρ) + 1| ≤ 3 * M_out ^ 2 :=
          (abs_add_le _ _).trans (by norm_num; linarith only [hA2_b, hM_out1, hM12])
        calc (r ρ) ^ 3 * (|axA2 (B ρ) (S ρ) + 1| * |d ρ| * ((x 2) ^ 2 / R ^ 2))
            ≤ (r ρ) ^ 3 * (|axA2 (B ρ) (S ρ) + 1| * |d ρ| * 1) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left hx2_le (by positivity)) (by positivity)
          _ = |axA2 (B ρ) (S ρ) + 1| * ((r ρ) ^ 3 * |d ρ|) := by ring
          _ ≤ (3 * M_out ^ 2) * M_out :=
              mul_le_mul ha2 hdr3 (by positivity) (by positivity)
          _ = 3 * M_out ^ 3 := by ring
      have htri := mul_le_mul_of_nonneg_left
        ((abs_add_le (axA0 (d ρ) (q0 ρ) (B ρ) (S ρ) + q0 ρ)
          ((axA2 (B ρ) (S ρ) * d ρ + d ρ) * (x 2) ^ 2 / R ^ 2)).trans
          (add_le_add (abs_add_le _ _) le_rfl)) (pow_pos hr_pos 3).le
      linarith only [htri, hA0_b, hqr3, hlast, hM13, hM3_nn]
    have htrg_b : ∀ j : Fin 3,
        |covTrace3 (axisymmetricG3 c_scale r) (axisymmetricK3 c_scale r d q0 B S) x *
          axisymmetricG3 c_scale r x i j| ≤ (20 * M_out ^ 3) / R ^ 3 := by
      intro j
      conv_lhs => rw [show axisymmetricG3 c_scale r x i j =
        conformalMetric3 (axisymmetricConformalFactor c_scale r) x i j from rfl]
      rw [conformalMetric3_apply]
      split_ifs
      · unfold axisymmetricConformalFactor
        rw [hnorm]
        change |covTrace3 (axisymmetricG3 c_scale r)
          (axisymmetricK3 c_scale r d q0 B S) x * (r ρ / R) ^ 2| ≤ _
        rw [abs_mul, abs_of_pos (pow_pos (div_pos hr_pos hR_pos) 2)]
        have h1 : |covTrace3 (axisymmetricG3 c_scale r)
            (axisymmetricK3 c_scale r d q0 B S) x| ≤
            (10 * M_out ^ 3) / (r ρ) ^ 3 :=
          (le_div_iff₀' (pow_pos hr_pos 3)).mpr htr_b
        calc |covTrace3 (axisymmetricG3 c_scale r)
              (axisymmetricK3 c_scale r d q0 B S) x| * (r ρ / R) ^ 2
            ≤ ((10 * M_out ^ 3) / (r ρ) ^ 3) * (r ρ / R) ^ 2 :=
              mul_le_mul_of_nonneg_right h1 (by positivity)
          _ = (10 * M_out ^ 3) / (R ^ 2 * r ρ) := by
              field_simp [hR_pos.ne', hr_pos.ne']
          _ ≤ (10 * M_out ^ 3) / (R ^ 3 / 2) := by
              refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
              have ht := mul_le_mul_of_nonneg_left hr_ge_half (sq_nonneg R); linarith only [ht]
          _ = (20 * M_out ^ 3) / R ^ 3 := by field_simp [hR_pos.ne']; ring
      · rw [mul_zero, abs_zero]; positivity
    unfold admMomentumFluxDensity3
    have hterm : ∀ j : Fin 3,
        |(axisymmetricK3 c_scale r d q0 B S x i j -
          covTrace3 (axisymmetricG3 c_scale r) (axisymmetricK3 c_scale r d q0 B S) x *
            axisymmetricG3 c_scale r x i j) * (x j / ‖x‖)| ≤ (104 * M_out ^ 3) / R ^ 3 := by
      intro j
      rw [abs_mul, hnorm, abs_div, abs_of_pos hR_pos]
      have hxj : |x j| / R ≤ 1 :=
        (div_le_one hR_pos).mpr ((abs_coord_le_norm3 x j).trans_eq hnorm)
      have hsub : |axisymmetricK3 c_scale r d q0 B S x i j -
          covTrace3 (axisymmetricG3 c_scale r) (axisymmetricK3 c_scale r d q0 B S) x *
            axisymmetricG3 c_scale r x i j| ≤ (104 * M_out ^ 3) / R ^ 3 := by
        calc |axisymmetricK3 c_scale r d q0 B S x i j -
              covTrace3 (axisymmetricG3 c_scale r) (axisymmetricK3 c_scale r d q0 B S) x *
                axisymmetricG3 c_scale r x i j|
            ≤ |axisymmetricK3 c_scale r d q0 B S x i j| +
              |covTrace3 (axisymmetricG3 c_scale r) (axisymmetricK3 c_scale r d q0 B S) x *
                axisymmetricG3 c_scale r x i j| := abs_sub _ _
          _ ≤ (84 * M_out ^ 3) / R ^ 3 + (20 * M_out ^ 3) / R ^ 3 :=
              add_le_add (hk_R3 j) (htrg_b j)
          _ = (104 * M_out ^ 3) / R ^ 3 := by ring
      calc |axisymmetricK3 c_scale r d q0 B S x i j -
            covTrace3 (axisymmetricG3 c_scale r) (axisymmetricK3 c_scale r d q0 B S) x *
              axisymmetricG3 c_scale r x i j| * (|x j| / R)
          ≤ ((104 * M_out ^ 3) / R ^ 3) * 1 :=
            mul_le_mul hsub hxj (by positivity) (by positivity)
        _ = (104 * M_out ^ 3) / R ^ 3 := mul_one _
    have hs := (Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => hterm j)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hs
    have h3_104 : (3 : ℝ) * ((104 * M_out ^ 3) / R ^ 3) = (312 * M_out ^ 3) / R ^ 3 := by ring
    linarith only [hs, h3_104]
  unfold admMomentumSphere3
  rw [norm_mul, Real.norm_of_nonneg (by positivity : 0 ≤ 1 / (8 * Real.pi))]
  have hint_norm := MeasureTheory.norm_setIntegral_le_of_norm_le_const
    (μ := (μHE[2] : Measure Vec3)) (s := Metric.sphere (0 : Vec3) R)
    (C := (312 * M_out ^ 3) / R ^ 3)
    (by rw [euclideanHausdorffMeasure_sphere3 hR_pos.le]; exact ENNReal.ofReal_lt_top)
    hflux_b
  rw [Measure.real, euclideanHausdorffMeasure_sphere3 hR_pos.le,
    ENNReal.toReal_ofReal (by positivity)] at hint_norm
  calc (1 / (8 * Real.pi)) *
        ‖∫ x in Metric.sphere (0 : Vec3) R,
          admMomentumFluxDensity3 (axisymmetricG3 c_scale r)
            (axisymmetricK3 c_scale r d q0 B S) i x ∂(μHE[2] : Measure Vec3)‖
      ≤ (1 / (8 * Real.pi)) * (((312 * M_out ^ 3) / R ^ 3) * (4 * Real.pi * R ^ 2)) :=
        mul_le_mul_of_nonneg_left hint_norm (by positivity)
    _ = (156 * M_out ^ 3) * R⁻¹ := by field_simp [Real.pi_ne_zero, hR_pos.ne']; ring

theorem isCompleteTwoEndedAFVacuumData3_axisymmetric
    {c_scale m_ADM : ℝ} {r rp d q0 B S : ℝ → ℝ}
    (hode : SatisfiesAxisymmetricVacuumODE r rp d q0 B S)
    (hasym : HasAxisymmetricTwoEndedAFAsymptotics c_scale m_ADM r rp d q0 B S) :
    IsCompleteTwoEndedAFVacuumData3
      (axisymmetricG3 c_scale r) (axisymmetricK3 c_scale r d q0 B S)
      m_ADM 0 m_ADM := by
  have hc := hasym.c_scale_pos
  have hr := hode.admissible_r
  have h2_abs : |(2 : ℝ)| = 2 := by norm_num
  have h4_abs : |(4 : ℝ)| = 4 := by norm_num
  let g := axisymmetricG3 c_scale r
  let k := axisymmetricK3 c_scale r d q0 B S
  -- Outer radius threshold `R_out`
  let M_out : ℝ := max 1 hasym.C_out
  have hM_out1 : 1 ≤ M_out := le_max_left 1 _
  have hM_outC : hasym.C_out ≤ M_out := le_max_right 1 _
  have hM_out_pos : 0 < M_out := lt_of_lt_of_le one_pos hM_out1
  let R_out : ℝ := max 2 (max (2 * M_out) (isoRadiusOfRho c_scale r hasym.ρ_out))
  have hR_out2 : 2 ≤ R_out := le_max_left 2 _
  have hR_out_pos : 0 < R_out := lt_of_lt_of_le two_pos hR_out2
  have h_outer_u : ∀ {u : ℝ}, R_out ≤ u →
      hasym.ρ_out ≤ isoRhoOfRadius c_scale r u ∧
      1 ≤ r (isoRhoOfRadius c_scale r u) ∧
      r (isoRhoOfRadius c_scale r u) / u ≤ 3 / 2 ∧
      |axisymmetricConformalFactor c_scale r u - 1| ≤ (3 * M_out) * u⁻¹ := by
    intro u hu
    have hu_pos : 0 < u := lt_of_lt_of_le hR_out_pos hu
    have hu_2M : 2 * M_out ≤ u := ((le_max_left _ _).trans (le_max_right 2 _)).trans hu
    have hu_rho : isoRadiusOfRho c_scale r hasym.ρ_out ≤ u :=
      ((le_max_right _ _).trans (le_max_right 2 _)).trans hu
    let ρ := isoRhoOfRadius c_scale r u
    have hρ_ge : hasym.ρ_out ≤ ρ := by
      calc hasym.ρ_out = isoRhoOfRadius c_scale r (isoRadiusOfRho c_scale r hasym.ρ_out) :=
            (isoRhoOfRadius_isoRadiusOfRho hc hr hasym.ρ_out).symm
        _ ≤ ρ := (strictMonoOn_isoRhoOfRadius hc hr).monotoneOn
            (isoRadiusOfRho_pos hc r _) hu_pos hu_rho
    have hdiff : |r ρ - u| ≤ M_out := by
      have h1 := hasym.outer_radius_diff ρ hρ_ge
      rw [isoRadiusOfRho_isoRhoOfRadius hc hr hu_pos] at h1
      exact h1.trans hM_outC
    have hr_ge : 1 ≤ r ρ := by
      have := (abs_le.mp hdiff).1
      have : 2 ≤ u := hR_out2.trans hu
      linarith
    have hr_div_le : r ρ / u ≤ 3 / 2 := by
      rw [div_le_iff₀ hu_pos]
      have := (abs_le.mp hdiff).2
      linarith
    have hΦ_diff : |axisymmetricConformalFactor c_scale r u - 1| ≤ (3 * M_out) * u⁻¹ := by
      unfold axisymmetricConformalFactor
      have hfac : (r ρ / u) ^ 2 - 1 = ((r ρ - u) / u) * (r ρ / u + 1) := by
        field_simp [hu_pos.ne']; ring
      change |(r ρ / u) ^ 2 - 1| ≤ _
      rw [hfac, abs_mul, abs_div, abs_of_pos hu_pos,
        abs_of_nonneg (by positivity : 0 ≤ r ρ / u + 1)]
      calc (|r ρ - u| / u) * (r ρ / u + 1)
          ≤ (M_out / u) * (3 / 2 + 1) :=
            mul_le_mul (div_le_div_of_nonneg_right hdiff hu_pos.le) (by linarith)
              (by positivity) (by positivity)
        _ = (5 * M_out / 2) * u⁻¹ := by ring
        _ ≤ (3 * M_out) * u⁻¹ :=
            mul_le_mul_of_nonneg_right (by linarith) (inv_nonneg.mpr hu_pos.le)
    exact ⟨hρ_ge, hr_ge, hr_div_le, hΦ_diff⟩
  -- 1. `outer_af`
  have h_outer_af : HasStandardAFEndDecay3 g k := by
    let C₀ : ℝ := 2400 * M_out ^ 6
    have hC₀ : 0 < C₀ := by positivity
    have hM12 : M_out ≤ M_out ^ 2 := by nlinarith
    have hM24 : M_out ^ 2 ≤ M_out ^ 4 := by nlinarith
    have hM14 : M_out ≤ M_out ^ 4 := hM12.trans hM24
    have hM46 : M_out ^ 4 ≤ M_out ^ 6 := by nlinarith [pow_nonneg hM_out_pos.le 3]
    refine hasStandardAFEndDecay3_of_conformal_eqOn hR_out_pos hC₀
      (fun _ _ => rfl)
      (fun u hu => contDiffAt_axisymmetricConformalFactor hc hr (lt_of_lt_of_le hR_out_pos hu))
      (fun u hu => (h_outer_u hu).2.2.2.trans
        (mul_le_mul_of_nonneg_right (by dsimp [C₀]; nlinarith)
          (inv_nonneg.mpr (lt_of_lt_of_le hR_out_pos hu).le)))
      (fun u hu => ?_)
      (fun u hu => ?_)
      (fun x hx i j => ?_)
      (fun x hx i j a => ?_)
    · have hu_pos : 0 < u := lt_of_lt_of_le hR_out_pos hu
      obtain ⟨hρ_ge, _, hr_div_le, _⟩ := h_outer_u hu
      let ρ := isoRhoOfRadius c_scale r u
      rw [deriv_axisymmetricConformalFactor hc hr hode.deriv_r hu_pos]
      have hrew : 2 * (r ρ) ^ 2 * (rp ρ - 1) / u ^ 3 =
          (2 * (r ρ / u) * (r ρ * (rp ρ - 1))) * (u ^ 2)⁻¹ := by
        field_simp [hu_pos.ne']
      rw [hrew, abs_mul, abs_mul, abs_mul, abs_of_pos two_pos,
        abs_of_pos (div_pos (hr.pos ρ) hu_pos), abs_of_pos (inv_pos.mpr (pow_pos hu_pos 2))]
      have hm_b : |r ρ * (rp ρ - 1)| ≤ M_out :=
        (hasym.outer_mass_bound ρ hρ_ge).trans hM_outC
      have hprod : 2 * (r ρ / u) * |r ρ * (rp ρ - 1)| ≤ 3 * M_out := by
        calc 2 * (r ρ / u) * |r ρ * (rp ρ - 1)|
            ≤ (2 * (3 / 2)) * M_out :=
              mul_le_mul (by linarith) hm_b (abs_nonneg _) (by norm_num)
          _ = 3 * M_out := by ring
      exact mul_le_mul_of_nonneg_right (hprod.trans (by dsimp [C₀]; nlinarith)) (by positivity)
    · have hu_pos : 0 < u := lt_of_lt_of_le hR_out_pos hu
      obtain ⟨hρ_ge, hr1, hr_div_le, _⟩ := h_outer_u hu
      let ρ := isoRhoOfRadius c_scale r u
      have hr_pos : 0 < r ρ := hr.pos ρ
      rw [deriv2_axisymmetricConformalFactor hc hr hode.deriv_r hu_pos (hode.deriv_rp ρ)]
      have hfac :
          2 * (r ρ) ^ 2 *
            (r ρ * ((1 - (rp ρ) ^ 2) / (2 * r ρ) +
              (r ρ / 4) * axJ0 (d ρ) (q0 ρ) (B ρ) (S ρ)) +
              2 * (rp ρ) ^ 2 - 5 * rp ρ + 3) / u ^ 4 =
          (2 * (r ρ / u) *
            ((r ρ * (rp ρ - 1)) * (3 * rp ρ - 7) / 2 +
              ((r ρ) ^ 3 * axJ0 (d ρ) (q0 ρ) (B ρ) (S ρ)) / 4)) * (u ^ 3)⁻¹ := by
        field_simp [hu_pos.ne', hr_pos.ne']; ring
      rw [hfac, abs_mul, abs_of_pos (inv_pos.mpr (pow_pos hu_pos 3))]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      have hr23 : (r ρ) ^ 2 ≤ (r ρ) ^ 3 := by nlinarith
      have hd_r2 : |d ρ| ≤ M_out / (r ρ) ^ 2 :=
        (hasym.outer_d_decay ρ hρ_ge).trans
          (div_le_div₀ hM_out_pos.le hM_outC (pow_pos hr_pos 2) hr23)
      have hq_r2 : |q0 ρ| ≤ M_out / (r ρ) ^ 2 :=
        (hasym.outer_q0_decay ρ hρ_ge).trans
          (div_le_div₀ hM_out_pos.le hM_outC (pow_pos hr_pos 2) hr23)
      have hJ_b := axJ0_r3_bound hM_out1 hr1
        ((hasym.outer_B_bound ρ hρ_ge).trans hM_outC)
        ((hasym.outer_S_bound ρ hρ_ge).trans hM_outC) hd_r2 hq_r2
      have hm_b : |r ρ * (rp ρ - 1)| ≤ M_out :=
        (hasym.outer_mass_bound ρ hρ_ge).trans hM_outC
      have hrp_b : |rp ρ| ≤ M_out :=
        (hasym.outer_rp_bound ρ hρ_ge).trans hM_outC
      have h3rp : |3 * rp ρ - 7| ≤ 10 * M_out := by
        have := abs_le.mp hrp_b; rw [abs_le]; constructor <;> linarith
      have ht1 : |(r ρ * (rp ρ - 1)) * (3 * rp ρ - 7) / 2| ≤ 5 * M_out ^ 2 := by
        rw [abs_div, abs_mul, h2_abs]
        calc |r ρ * (rp ρ - 1)| * |3 * rp ρ - 7| / 2
            ≤ (M_out * (10 * M_out)) / 2 :=
              div_le_div_of_nonneg_right
                (mul_le_mul hm_b h3rp (abs_nonneg _) hM_out_pos.le) zero_le_two
          _ = 5 * M_out ^ 2 := by ring
      have ht2 : |((r ρ) ^ 3 * axJ0 (d ρ) (q0 ρ) (B ρ) (S ρ)) / 4| ≤ 3 * M_out ^ 4 := by
        rw [abs_div, h4_abs]; linarith [hJ_b, pow_nonneg hM_out_pos.le 4]
      have hbr : |(r ρ * (rp ρ - 1)) * (3 * rp ρ - 7) / 2 +
          ((r ρ) ^ 3 * axJ0 (d ρ) (q0 ρ) (B ρ) (S ρ)) / 4| ≤ 8 * M_out ^ 4 :=
        (abs_add_le _ _).trans (by linarith [ht1, ht2, hM24])
      rw [abs_mul, abs_mul, h2_abs, abs_of_pos (div_pos hr_pos hu_pos)]
      calc 2 * (r ρ / u) *
            |(r ρ * (rp ρ - 1)) * (3 * rp ρ - 7) / 2 +
              ((r ρ) ^ 3 * axJ0 (d ρ) (q0 ρ) (B ρ) (S ρ)) / 4|
          ≤ (2 * (3 / 2)) * (8 * M_out ^ 4) :=
            mul_le_mul (by linarith) hbr (abs_nonneg _) (by norm_num)
        _ ≤ C₀ := by dsimp [C₀]; linarith [hM46, pow_nonneg hM_out_pos.le 6]
    · have hx_pos : 0 < ‖x‖ := lt_of_lt_of_le hR_out_pos hx
      have hx_ne : x ≠ 0 := norm_pos_iff.mp hx_pos
      obtain ⟨hρ_ge, hr1, _, _⟩ := h_outer_u hx
      let ρ := isoRhoOfRadius c_scale r ‖x‖
      have hr23 : (r ρ) ^ 2 ≤ (r ρ) ^ 3 := by nlinarith
      have hkb := (axisymmetricK3_pointwise_bounds hc hM_out1 hode hx_ne
        ((hasym.outer_rp_bound ρ hρ_ge).trans hM_outC)
        ((hasym.outer_B_bound ρ hρ_ge).trans hM_outC)
        ((hasym.outer_S_bound ρ hρ_ge).trans hM_outC)
        ((hasym.outer_dS_bound ρ hρ_ge).trans hM_outC)
        ((hasym.outer_d_decay ρ hρ_ge).trans
          (div_le_div₀ hM_out_pos.le hM_outC (pow_pos (hr.pos ρ) 2) hr23))
        ((hasym.outer_q0_decay ρ hρ_ge).trans
          (div_le_div₀ hM_out_pos.le hM_outC (pow_pos (hr.pos ρ) 2) hr23))).1 i j
      rw [div_eq_mul_inv] at hkb
      have hM36 : M_out ^ 3 ≤ M_out ^ 6 := by
        have h1 : 1 ≤ M_out ^ 3 := one_le_pow₀ hM_out1
        nlinarith
      exact hkb.trans (mul_le_mul_of_nonneg_right (by dsimp [C₀]; linarith [hM36, pow_nonneg hM_out_pos.le 6])
        (by positivity))
    · have hx_pos : 0 < ‖x‖ := lt_of_lt_of_le hR_out_pos hx
      have hx_ne : x ≠ 0 := norm_pos_iff.mp hx_pos
      obtain ⟨hρ_ge, hr1, _, _⟩ := h_outer_u hx
      let ρ := isoRhoOfRadius c_scale r ‖x‖
      have hr23 : (r ρ) ^ 2 ≤ (r ρ) ^ 3 := by nlinarith
      have hkb := (axisymmetricK3_pointwise_bounds hc hM_out1 hode hx_ne
        ((hasym.outer_rp_bound ρ hρ_ge).trans hM_outC)
        ((hasym.outer_B_bound ρ hρ_ge).trans hM_outC)
        ((hasym.outer_S_bound ρ hρ_ge).trans hM_outC)
        ((hasym.outer_dS_bound ρ hρ_ge).trans hM_outC)
        ((hasym.outer_d_decay ρ hρ_ge).trans
          (div_le_div₀ hM_out_pos.le hM_outC (pow_pos (hr.pos ρ) 2) hr23))
        ((hasym.outer_q0_decay ρ hρ_ge).trans
          (div_le_div₀ hM_out_pos.le hM_outC (pow_pos (hr.pos ρ) 2) hr23))).2 i j a
      rwa [div_eq_mul_inv] at hkb
  -- 2. `complete`
  have h_complete : IsGeodesicallyCompleteP3 g := by
    obtain ⟨r_floor, hr_floor_pos, hr_floor⟩ := hr.exists_floor
    let R_big : ℝ := max R_out (6 * M_out)
    have h1_le_big : 1 ≤ R_big := by linarith [hR_out2, le_max_left R_out (6 * M_out)]
    have hΦ_cont : ContinuousOn (axisymmetricConformalFactor c_scale r) (Ioi 0) :=
      (contDiffOn_axisymmetricConformalFactor hc hr).continuousOn
    have hsub_Ioi : Icc 1 R_big ⊆ Ioi 0 := fun u hu => lt_of_lt_of_le one_pos hu.1
    obtain ⟨u_min, hu_min_mem, hu_min⟩ :=
      isCompact_Icc.exists_isMinOn ⟨1, le_rfl, h1_le_big⟩ (hΦ_cont.mono hsub_Ioi)
    have hΦ_umin_pos : 0 < axisymmetricConformalFactor c_scale r u_min :=
      axisymmetricConformalFactor_pos hr (hsub_Ioi hu_min_mem)
    let c₂ : ℝ := min (1 / 2) (axisymmetricConformalFactor c_scale r u_min)
    refine isGeodesicallyCompleteP3_conformalMetric3 (c₁ := r_floor ^ 2) (c₂ := c₂) hΦ_cont
      (pow_pos hr_floor_pos 2) (lt_min (by norm_num) hΦ_umin_pos)
      (fun u hu _ => ?_) (fun u hu => ?_)
    · unfold axisymmetricConformalFactor
      rw [div_pow]
      exact div_le_div_of_nonneg_right
        (pow_le_pow_left₀ hr_floor_pos.le (hr_floor _) 2) (sq_nonneg u)
    · rcases le_or_gt u R_big with hle | hgt
      · exact (min_le_right _ _).trans (hu_min ⟨hu, hle⟩)
      · have hu_pos : 0 < u := lt_of_lt_of_le one_pos hu
        have hu_Rout : R_out ≤ u := (le_max_left R_out _).trans hgt.le
        have hu_6M : 6 * M_out ≤ u := (le_max_right R_out _).trans hgt.le
        have hdiff := (h_outer_u hu_Rout).2.2.2
        have hle_half : (3 * M_out) * u⁻¹ ≤ 1 / 2 := by
          rw [← div_eq_mul_inv, div_le_iff₀ hu_pos]; linarith
        have h1 := (abs_le.mp (hdiff.trans hle_half)).1
        exact (min_le_left _ _).trans (by linarith)
  -- 3. `inner_af`
  have h_inner_af : ∃ c : ℝ, 0 < c ∧
      HasStandardAFEndDecay3 (kelvinPullbackSym2_3 c g) (kelvinPullbackSym2_3 c k) :=
    exists_inner_af_axisymmetric hode hasym
  -- 4. `tendsto_energy` and `tendsto_momentum`
  have h_rho_top : Tendsto (isoRhoOfRadius c_scale r) atTop atTop :=
    tendsto_isoRhoOfRadius_atTop hc hr
  have h_ratio_one : Tendsto (fun R : ℝ => r (isoRhoOfRadius c_scale r R) / R) atTop (𝓝 1) := by
    have hdiff0 : Tendsto (fun R : ℝ => r (isoRhoOfRadius c_scale r R) / R - 1) atTop (𝓝 0) := by
      have hinv0 : Tendsto (fun R : ℝ => M_out * R⁻¹) atTop (𝓝 0) := by
        simpa using tendsto_inv_atTop_zero.const_mul M_out
      refine squeeze_zero_norm' ?_ hinv0
      filter_upwards [eventually_ge_atTop R_out] with R hR
      have hR_pos : 0 < R := lt_of_lt_of_le hR_out_pos hR
      obtain ⟨hρ_ge, _, _, _⟩ := h_outer_u hR
      rw [Real.norm_eq_abs]
      have heq : r (isoRhoOfRadius c_scale r R) / R - 1 =
          (r (isoRhoOfRadius c_scale r R) - R) / R := by field_simp [hR_pos.ne']
      rw [heq, abs_div, abs_of_pos hR_pos]
      have h1 := hasym.outer_radius_diff (isoRhoOfRadius c_scale r R) hρ_ge
      rw [isoRadiusOfRho_isoRhoOfRadius hc hr hR_pos] at h1
      calc |r (isoRhoOfRadius c_scale r R) - R| / R
          ≤ M_out / R := div_le_div_of_nonneg_right (h1.trans hM_outC) hR_pos.le
        _ = M_out * R⁻¹ := div_eq_mul_inv _ _
    have h1 := hdiff0.add (tendsto_const_nhds (x := (1 : ℝ)))
    simpa using h1
  have h_tendsto_energy : Tendsto (admEnergySphere3 g) atTop (𝓝 m_ADM) := by
    have hprod : Tendsto (fun R : ℝ =>
        (r (isoRhoOfRadius c_scale r R) / R) *
          (r (isoRhoOfRadius c_scale r R) * (1 - rp (isoRhoOfRadius c_scale r R))))
        atTop (𝓝 m_ADM) := by
      have h1 := h_ratio_one.mul (hasym.outer_tendsto_mass.comp h_rho_top)
      simpa using h1
    refine hprod.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
    dsimp [g]
    unfold axisymmetricG3
    rw [admEnergySphere3_conformalMetric3 hR
        (hasDerivAt_axisymmetricConformalFactor hc hr hode.deriv_r hR).differentiableAt,
      deriv_axisymmetricConformalFactor hc hr hode.deriv_r hR]
    field_simp [hR.ne']
    ring
  have h_tendsto_momentum : ∀ i : Fin 3, Tendsto (admMomentumSphere3 g k i) atTop (𝓝 0) :=
    tendsto_admMomentumSphere3_axisymmetric hode hasym
  refine
    { smooth_g := contDiffOn_axisymmetricG3 hc hr
      smooth_k := contDiffOn_axisymmetricK3 hc hr hode.smooth_d hode.smooth_q0 hode.smooth_B hode.smooth_S
      vacuum := satisfiesVacuumConstraints3_axisymmetric hc hode
      complete := h_complete
      outer_af := h_outer_af
      inner_af := h_inner_af
      tendsto_energy := h_tendsto_energy
      tendsto_momentum := h_tendsto_momentum
      causal_energy_momentum := by simp [hasym.m_ADM_nonneg]
      mass_eq := by simp [Real.sqrt_sq hasym.m_ADM_nonneg] }

end TruthMines.VacuumApparentHorizonPenrose
