module

public import TruthMines.Core.MeasureTheory.GaugeTheory.SU2WilsonHeatBath.VarianceBounds
public import TruthMines.Core.LinearAlgebra.PauliOperators
public import TruthMines.Core.MeasureTheory.GaugeTheory.LinkReflectionAction

/-!
# Quaternion covariance and explicit signed staple floors

Consequences of the exact von Mises–Fisher covariance theorem and its axial
Stein bound, with the native four orthonormal quaternion coordinates. These
apply to individual genuine Wilson conditional laws at every nonnegative
concentration, including a zero staple.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Core.MeasureTheory.GaugeTheory

open _root_.MeasureTheory ProbabilityTheory Filter Set Finset Matrix SU2WilsonBessel
open scoped BigOperators Matrix Topology ProbabilityTheory

private theorem halfTrace_sq_le_one (g : SUN 2) : halfTrace g ^ 2 ≤ 1 := by
  have h := halfTrace_mem_Icc g
  nlinarith [mul_nonneg (by linarith [h.1] : 0 ≤ 1 + halfTrace g)
    (by linarith [h.2] : 0 ≤ 1 - halfTrace g)]

private theorem observable_sq_le_det (A : Matrix (Fin 2) (Fin 2) ℂ)
    (h11 : A 1 1 = star (A 0 0)) (h10 : A 1 0 = -star (A 0 1))
    (V : SUN 2) : su2StapleObservable A V ^ 2 ≤ A.det.re := by
  obtain ⟨W, hW⟩ := su2_matrix_polar_of_entries A h11 h10
  let κ := Real.sqrt (‖A 0 0‖ ^ 2 + ‖A 0 1‖ ^ 2)
  have hA : A = (κ : ℂ) • W.1 := hW
  have hdet : A.det.re = κ ^ 2 := by
    rw [su2_quaternionic_det_re A h11 h10]
    exact (Real.sq_sqrt (by positivity)).symm
  have hobs := su2StapleObservable_polar W hA V
  rw [hobs, hdet, mul_pow]
  simpa using mul_le_mul_of_nonneg_left (halfTrace_sq_le_one (V * W)) (sq_nonneg κ)

/-- Direction-resolved rational lower bounds on the exact covariance:
the axial eigenvalue is bounded at order t⁻² and every transverse eigenvalue
at order t⁻¹. This retains the full direction information at all t≥0. -/
theorem su2_vmf_staple_variance_direction_ge (A : Matrix (Fin 2) (Fin 2) ℂ)
    (h11 : A 1 1 = star (A 0 0)) (h10 : A 1 0 = -star (A 0 1))
    {t : ℝ} (ht : 0 ≤ t) (V : SUN 2) :
    let a := su2StapleObservable A V
    3 / ((4 + t) * (3 + 2 * t)) * a ^ 2 +
      1 / (4 + t) * (A.det.re - a ^ 2) ≤
      Var[su2StapleObservable A; su2VmfMeasure t V] := by
  intro a
  rcases eq_or_lt_of_le ht with rfl | hp
  · rw [(su2_vmf_mean_variance_zero A h11 h10 V).2]
    norm_num
    ring_nf
    rfl
  · let R := wilsonNormalizedCoeff 1
    let c := 3 / ((4 + t) * (3 + 2 * t))
    have h3 : 0 < 3 + 2 * t := by linarith
    obtain ⟨hlow, hupp⟩ := su2_vmf_axial_transverse_bounds ht
    have hax : c ≤ deriv R t := by
      rw [← su2_vmf_axial_variance]
      change 3 / ((4+t)*(3+2*t)) ≤ _
      rw [← div_div, div_le_iff₀ h3]
      linarith
    have htr : 1 / (4+t) ≤ R t / t := by
      rw [su2_vmf_transverse_moment hp]
      calc
        _ = (3 / (4 + t)) / 3 := by ring
        _ ≤ _ := div_le_div_of_nonneg_right hlow (by norm_num)
    have ha : 0 ≤ A.det.re - a ^ 2 := sub_nonneg.mpr (observable_sq_le_det A h11 h10 V)
    have hvar := (su2_vmf_mean_variance A h11 h10 hp V).2
    change c * a^2 + 1 / (4+t) * (A.det.re-a^2) ≤ _
    exact (add_le_add (mul_le_mul_of_nonneg_right hax (sq_nonneg _))
      (mul_le_mul_of_nonneg_right htr ha)).trans_eq hvar.symm

/-- A uniform polynomial floor on the covariance quadratic form, a consequence
of the stronger direction-resolved bounds. -/
theorem su2_vmf_staple_variance_ge (A : Matrix (Fin 2) (Fin 2) ℂ)
    (h11 : A 1 1 = star (A 0 0)) (h10 : A 1 0 = -star (A 0 1))
    {t : ℝ} (ht : 0 ≤ t) (V : SUN 2) :
    3 / ((4 + t) * (3 + 2 * t)) * A.det.re ≤
      Var[su2StapleObservable A; su2VmfMeasure t V] := by
  let a := su2StapleObservable A V
  let c := 3 / ((4+t)*(3+2*t))
  have h4 : 0 < 4+t := by linarith
  have h3 : 0 < 3+2*t := by linarith
  have hct : c ≤ 1 / (4+t) :=
    (div_le_div_iff₀ (mul_pos h4 h3) h4).2 (by nlinarith)
  have ha : 0 ≤ A.det.re-a^2 := sub_nonneg.mpr (observable_sq_le_det A h11 h10 V)
  change c * A.det.re ≤ _
  calc
    _ = c * a^2 + c * (A.det.re-a^2) := by ring
    _ ≤ c * a^2 + 1/(4+t) * (A.det.re-a^2) :=
      add_le_add (le_refl _) (mul_le_mul_of_nonneg_right hct ha)
    _ ≤ _ := su2_vmf_staple_variance_direction_ge A h11 h10 ht V

/-- Twice the three customary infinitesimal SU(2) generators, together with
the identity; matrix multiplication defines the four dual quaternion tests. -/
noncomputable def su2QuaternionTest (i : Fin 4) : Matrix (Fin 2) (Fin 2) ℂ :=
  if i = 0 then TruthMines.Core.pauliMatrix i
  else Complex.I • TruthMines.Core.pauliMatrix i

private theorem su2QuaternionTest_explicit (i : Fin 4) :
    su2QuaternionTest i =
      ![!![1, 0; 0, 1], !![0, Complex.I; Complex.I, 0],
        !![0, 1; -1, 0], !![Complex.I, 0; 0, -Complex.I]] i := by
  fin_cases i <;> ext a b <;> fin_cases a <;> fin_cases b <;>
    norm_num [su2QuaternionTest, TruthMines.Core.pauliMatrix, Matrix.smul_apply,
      smul_eq_mul, Complex.I_mul_I]

/-- The canonical four real coordinates of a quaternionic matrix, given by
normalized real traces against the four dual quaternion tests. -/
noncomputable def su2Coord (A : Matrix (Fin 2) (Fin 2) ℂ) (i : Fin 4) : ℝ :=
  (A * su2QuaternionTest i).trace.re / 2

theorem su2Coord_entries (A : Matrix (Fin 2) (Fin 2) ℂ)
    (h11 : A 1 1 = star (A 0 0)) (h10 : A 1 0 = -star (A 0 1)) :
    su2Coord A = ![(A 0 0).re, -(A 0 1).im, -(A 0 1).re, -(A 0 0).im] := by
  funext i
  fin_cases i <;>
    simp [su2Coord, su2QuaternionTest_explicit, Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two,
      h11, h10, Complex.mul_re]

theorem su2Coord_quaternion_sq_sum (A : Matrix (Fin 2) (Fin 2) ℂ)
    (h11 : A 1 1 = star (A 0 0)) (h10 : A 1 0 = -star (A 0 1)) :
    ∑ i : Fin 4, su2Coord A i ^ 2 = A.det.re := by
  rw [su2Coord_entries A h11 h10, su2_quaternionic_det_re A h11 h10,
    ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, Fin.sum_univ_four]
  simp [Complex.normSq_apply]
  ring

theorem su2Coord_sun_sq_sum (g : SUN 2) : ∑ i : Fin 4, su2Coord g.1 i ^ 2 = 1 := by
  obtain ⟨h11, h10⟩ := su2_entries_conj g
  rw [su2Coord_quaternion_sq_sum g.1 h11 h10,
    (Matrix.mem_specialUnitaryGroup_iff.mp g.2).2, Complex.one_re]

/-- Exact signed-staple lower bound in the genuine four-dimensional
quaternion norm, including arbitrary real coefficients and zero concentration. -/
theorem su2_vmf_signed_staple_variance_ge {α : Type*} (S : Finset α)
    (c : α → ℝ) (F : α → SUN 2) {t : ℝ} (ht : 0 ≤ t) (V : SUN 2) :
    3 / ((4 + t) * (3 + 2 * t)) *
      (∑ i : Fin 4, su2Coord (∑ k ∈ S, (c k : ℂ) • (F k).1) i ^ 2) ≤
      Var[(fun g => ∑ k ∈ S, c k * halfTrace (g * F k)); su2VmfMeasure t V] := by
  let A := ∑ k ∈ S, (c k : ℂ) • (F k).1
  obtain ⟨h11, h10⟩ := su2_real_sum_conj_entries S c F
  change 3 / ((4+t)*(3+2*t)) * (∑ i : Fin 4, su2Coord A i ^ 2) ≤ _
  rw [su2Coord_quaternion_sq_sum A h11 h10]
  have h := su2_vmf_staple_variance_ge A h11 h10 ht V
  have he : su2StapleObservable A = fun g => ∑ k ∈ S, c k * halfTrace (g * F k) :=
    funext (su2StapleObservable_sum S c F)
  rw [he] at h
  exact h


private theorem quaternionTest_conj_entries (i : Fin 4) :
    su2QuaternionTest i 1 1 = star (su2QuaternionTest i 0 0) ∧
    su2QuaternionTest i 1 0 = -star (su2QuaternionTest i 0 1) := by
  fin_cases i <;> simp [su2QuaternionTest_explicit]

private theorem quaternionTest_exists (i : Fin 4) :
    ∃ W : SUN 2, W.1 = su2QuaternionTest i := by
  obtain ⟨h11, h10⟩ := quaternionTest_conj_entries i
  have hr : Real.sqrt (‖su2QuaternionTest i 0 0‖ ^ 2 + ‖su2QuaternionTest i 0 1‖ ^ 2) = 1 := by
    fin_cases i <;> norm_num [su2QuaternionTest_explicit, Complex.norm_I]
  obtain ⟨W, hW⟩ := su2_matrix_polar_of_entries (su2QuaternionTest i) h11 h10
  rw [hr] at hW
  exact ⟨W, by simpa using hW.symm⟩

private noncomputable def quaternionTestGroup (i : Fin 4) : SUN 2 :=
  Classical.choose (quaternionTest_exists i)

private theorem quaternionTestGroup_val (i : Fin 4) :
    (quaternionTestGroup i).1 = su2QuaternionTest i :=
  Classical.choose_spec (quaternionTest_exists i)

private theorem halfTrace_inv (g : SUN 2) : halfTrace g⁻¹ = halfTrace g := by
  unfold halfTrace
  rw [re_trace_sun_inv]

private theorem halfTrace_mul_comm (g h : SUN 2) : halfTrace (g * h) = halfTrace (h * g) := by
  unfold halfTrace
  change (g.1 * h.1).trace.re / 2 = (h.1 * g.1).trace.re / 2
  rw [Matrix.trace_mul_comm]

private theorem coord_flanked_inv_eq_observable (A B : SUN 2) (i : Fin 4) :
    (fun g : SUN 2 => su2Coord (A * g⁻¹ * B).1 i) =
      su2StapleObservable ((B * quaternionTestGroup i * A)⁻¹).1 := by
  funext g
  let T := quaternionTestGroup i
  have h1 : su2Coord (A * g⁻¹ * B).1 i = halfTrace (A * g⁻¹ * B * T) := by
    unfold su2Coord halfTrace
    rw [← quaternionTestGroup_val i]
    rfl
  rw [h1]
  change halfTrace (A * g⁻¹ * B * T) = halfTrace (g * (B * T * A)⁻¹)
  calc
    _ = halfTrace (A * (g⁻¹ * B * T)) := by simp [mul_assoc]
    _ = halfTrace (g⁻¹ * (B * T * A)) := by
      rw [halfTrace_mul_comm A (g⁻¹ * B * T)]
      simp [mul_assoc]
    _ = halfTrace ((g⁻¹ * (B * T * A))⁻¹) := (halfTrace_inv _).symm
    _ = _ := by rw [_root_.mul_inv_rev, inv_inv, halfTrace_mul_comm]

/-- The mean of every flanked inverse quaternion coordinate. The exact
covariance construction handles arbitrary mode V without a choice of axes. -/
theorem su2_vmf_flanked_coord_mean {t : ℝ} (ht : 0 ≤ t) (V A B : SUN 2) (i : Fin 4) :
    (∫ g : SUN 2, su2Coord (A * g⁻¹ * B).1 i ∂(su2VmfMeasure t V)) =
      wilsonNormalizedCoeff 1 t * su2Coord (A * V⁻¹ * B).1 i := by
  let D := (B * quaternionTestGroup i * A)⁻¹
  obtain ⟨h11, h10⟩ := su2_entries_conj D
  rw [coord_flanked_inv_eq_observable A B i]
  change (∫ g : SUN 2, su2StapleObservable D.1 g ∂(su2VmfMeasure t V)) = _
  rcases eq_or_lt_of_le ht with rfl | hp
  · rw [(su2_vmf_mean_variance_zero D.1 h11 h10 V).1,
      wilsonNormalizedCoeff_beta_zero (by decide : (1 : ℕ) ≠ 0), zero_mul]
  · have hm := (su2_vmf_mean_variance D.1 h11 h10 hp V).1
    rw [hm]
    congr 1
    exact (congrFun (coord_flanked_inv_eq_observable A B i) V).symm

/-- The exact covariance trace of flanked inverse quaternion samples, equal
to one minus the squared axial mean, and its uniform rational lower bound. -/
theorem su2_vmf_flanked_coord_trace_variance {t : ℝ} (ht : 0 ≤ t) (V A B : SUN 2) :
    (∑ i : Fin 4, Var[(fun g : SUN 2 => su2Coord (A * g⁻¹ * B).1 i); su2VmfMeasure t V]) =
      1 - wilsonNormalizedCoeff 1 t ^ 2 ∧
    3 * (4 + 2 * t) / ((4 + t) * (3 + 2 * t)) ≤
      (∑ i : Fin 4, Var[(fun g : SUN 2 => su2Coord (A * g⁻¹ * B).1 i); su2VmfMeasure t V]) := by
  let μ := su2VmfMeasure t V
  let X : Fin 4 → SUN 2 → ℝ := fun i g => su2Coord (A * g⁻¹ * B).1 i
  have hX (i : Fin 4) : Continuous (X i) := by
    change Continuous (fun g : SUN 2 => su2Coord (A * g⁻¹ * B).1 i)
    rw [coord_flanked_inv_eq_observable]
    exact continuous_su2StapleObservable _
  have hmem (i : Fin 4) : MemLp (X i) 2 μ :=
    (hX i).memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hi (i : Fin 4) : Integrable (fun g => X i g ^ 2) μ :=
    ((hX i).pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have htrace : ∑ i : Fin 4, Var[X i; μ] = 1 - wilsonNormalizedCoeff 1 t ^ 2 := by
    simp_rw [variance_eq_sub (hmem _), Pi.pow_apply]
    rw [Finset.sum_sub_distrib, ← integral_finsetSum _ (fun i _ => hi i)]
    have he : (fun g : SUN 2 => ∑ i : Fin 4, X i g ^ 2) = fun _ => 1 :=
      funext fun g => su2Coord_sun_sq_sum (A * g⁻¹ * B)
    rw [he, integral_const]
    have hm (i : Fin 4) : (∫ g : SUN 2, X i g ∂μ) =
        wilsonNormalizedCoeff 1 t * su2Coord (A * V⁻¹ * B).1 i :=
      su2_vmf_flanked_coord_mean ht V A B i
    simp_rw [hm, mul_pow, ← Finset.mul_sum, su2Coord_sun_sq_sum]
    simp [μ, Measure.real]
  change (∑ i : Fin 4, Var[X i; μ]) = _ ∧ _ ≤ (∑ i : Fin 4, Var[X i; μ])
  rw [htrace]
  refine ⟨rfl, ?_⟩
  let ν := su2VmfMeasure t 1
  have hm : MemLp halfTrace 2 ν :=
    continuous_halfTrace.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hv := variance_eq_sub hm
  simp only [Pi.pow_apply] at hv
  change Var[halfTrace; ν] = (∫ g : SUN 2, halfTrace g ^ 2 ∂ν) -
    (∫ g : SUN 2, halfTrace g ∂ν) ^ 2 at hv
  have he : (∫ g : SUN 2, (1 - halfTrace g ^ 2) ∂ν) =
      1 - ∫ g : SUN 2, halfTrace g ^ 2 ∂ν := by
    have h2 : Integrable (fun g : SUN 2 => halfTrace g ^ 2) ν :=
      (continuous_halfTrace.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    rw [integral_sub (integrable_const 1) h2, integral_const]
    simp [ν, Measure.real]
  obtain ⟨hlo, hup⟩ := su2_vmf_axial_transverse_bounds ht
  have hνlo : 3 / (4+t) ≤ (∫ g : SUN 2, (1-halfTrace g^2) ∂ν) := hlo
  have hνup : (∫ g : SUN 2, (1-halfTrace g^2) ∂ν) ≤ (3+2*t) * Var[halfTrace; ν] := hup
  have hvarlo : 3 / ((4+t)*(3+2*t)) ≤ Var[halfTrace; ν] := by
    rw [← div_div, div_le_iff₀ (by linarith : 0 < 3+2*t)]
    linarith
  have hR : (∫ g : SUN 2, halfTrace g ∂ν) = wilsonNormalizedCoeff 1 t :=
    su2_vmf_axial_mean t
  rw [hR] at hv
  calc
    _ = 3 / (4+t) + 3 / ((4+t)*(3+2*t)) := by
      field_simp [show 4+t ≠ 0 by linarith, show 3+2*t ≠ 0 by linarith]
      ring
    _ ≤ (∫ g : SUN 2, (1-halfTrace g^2) ∂ν) + Var[halfTrace; ν] :=
      add_le_add hνlo hvarlo
    _ = _ := by rw [he, hv]; ring

private theorem quaternionTest_polarization (i j : Fin 4) :
    ((su2QuaternionTest i + su2QuaternionTest j).det.re -
      (su2QuaternionTest i).det.re - (su2QuaternionTest j).det.re) / 2 =
      if i = j then 1 else 0 := by
  fin_cases i <;> fin_cases j <;>
    norm_num [su2QuaternionTest_explicit, Matrix.det_fin_two, Matrix.add_apply,
      Complex.mul_re, Complex.mul_im]

/-- The closed covariance matrix on the four concrete SU(2) quaternion
coordinates. This is the dimension-four vMF covariance formula: a multiple
of the identity plus a rank-one correction along the modal unit quaternion. -/
theorem su2_vmf_coordinate_covariance {t : ℝ} (ht : 0 < t) (V : SUN 2)
    (i j : Fin 4) :
    let R := wilsonNormalizedCoeff 1 t
    cov[(fun g : SUN 2 => su2Coord g.1 i), (fun g : SUN 2 => su2Coord g.1 j);
      su2VmfMeasure t V] =
      R/t * (if i=j then 1 else 0) +
        (1 - 4*R/t - R^2) * su2Coord V.1 i * su2Coord V.1 j := by
  intro R
  obtain ⟨hi1, hi2⟩ := quaternionTest_conj_entries i
  obtain ⟨hj1, hj2⟩ := quaternionTest_conj_entries j
  have h := su2_vmf_covariance (su2QuaternionTest i) (su2QuaternionTest j)
    hi1 hi2 hj1 hj2 ht V
  change cov[(fun g : SUN 2 => su2Coord g.1 i), (fun g : SUN 2 => su2Coord g.1 j);
    su2VmfMeasure t V] =
      deriv (wilsonNormalizedCoeff 1) t * su2Coord V.1 i * su2Coord V.1 j +
        R/t * (((su2QuaternionTest i + su2QuaternionTest j).det.re -
          (su2QuaternionTest i).det.re - (su2QuaternionTest j).det.re) / 2 -
          su2Coord V.1 i * su2Coord V.1 j) at h
  rw [quaternionTest_polarization, deriv_wilsonNormalizedCoeff_fundamental_riccati ht] at h
  rw [h]
  change _ = R/t * (if i=j then 1 else 0) + (1-4*R/t-R^2)*su2Coord V.1 i*su2Coord V.1 j
  dsimp [R]
  ring

/-- The same coordinate covariance at the Haar endpoint t=0 is exactly I/4. -/
theorem su2_vmf_coordinate_covariance_zero (V : SUN 2) (i j : Fin 4) :
    cov[(fun g : SUN 2 => su2Coord g.1 i), (fun g : SUN 2 => su2Coord g.1 j);
      su2VmfMeasure 0 V] = (if i=j then 1 else 0) / 4 := by
  obtain ⟨hi1, hi2⟩ := quaternionTest_conj_entries i
  obtain ⟨hj1, hj2⟩ := quaternionTest_conj_entries j
  have h := su2_vmf_covariance_zero (su2QuaternionTest i) (su2QuaternionTest j)
    hi1 hi2 hj1 hj2 V
  change cov[(fun g : SUN 2 => su2Coord g.1 i), (fun g : SUN 2 => su2Coord g.1 j);
    su2VmfMeasure 0 V] = _ at h
  rw [h]
  linarith [quaternionTest_polarization i j]

end TruthMines.Core.MeasureTheory.GaugeTheory
