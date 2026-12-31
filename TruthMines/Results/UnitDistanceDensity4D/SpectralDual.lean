module

public import TruthMines.Core.Geometry.TorusSpectralDual
public import TruthMines.Core.Geometry.EuclideanPeriodization
public import TruthMines.Results.UnitDistanceDensity4D.RotationalAverage

/-!
# 4D Torus Parseval Identity, Radial-Derivative Constraint, and Dual Density Synthesis

This module instantiates the dimension-generic spectral dual framework from
`TruthMines.Core.Geometry.TorusSpectralDual` at `d = 4` using the unit-quaternion rotation frame
`(quatBall, quatLeftRotMap, omega4)`.
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.UnitDistanceDensity4D

open TruthMines.Core.Geometry.EuclideanPeriodization (torusProj torusProj_sub
  exists_thickened_unit_distance_gap scaledTorusSet
  measurableSet_scaledTorusSet scaledTorusSet_disjoint_shift)
noncomputable section

open scoped ComplexConjugate ENNReal TruthMines.Core.Geometry.EuclideanPeriodization
open MeasureTheory Set Filter Topology

/-- Unit coordinate vector `e₀ = (1, 0, 0, 0) ∈ ℝ⁴`. -/
def e0 : Space4 := mk4 1 0 0 0

theorem norm_e0 : ‖e0‖ = 1 := by
  have hsq : ‖e0‖ ^ 2 = 1 := by
    rw [norm_sq_eq_four]
    simp [e0]
  nlinarith [norm_nonneg e0]

/-- Spatial frequency vector `ξ(L, n) = (2π / (L + 2)) * n ∈ ℝ⁴` associated to the torus Fourier
mode `n : Fin 4 → ℤ` at period `L + 2`. -/
abbrev freqVec (L : ℝ) (n : Fin 4 → ℤ) : Space4 :=
  TruthMines.Core.Geometry.TorusSpectralDual.freqVec L n

theorem freqVec_zero (L : ℝ) : freqVec L 0 = 0 :=
  TruthMines.Core.Geometry.TorusSpectralDual.freqVec_zero L

theorem freqVec_ne_zero {L : ℝ} (hL : 0 < L) {n : Fin 4 → ℤ} (hn : n ≠ 0) :
    freqVec L n ≠ 0 :=
  TruthMines.Core.Geometry.TorusSpectralDual.freqVec_ne_zero hL hn

theorem norm_freqVec_pos {L : ℝ} (hL : 0 < L) {n : Fin 4 → ℤ} (hn : n ≠ 0) :
    0 < ‖freqVec L n‖ :=
  TruthMines.Core.Geometry.TorusSpectralDual.norm_freqVec_pos hL hn

/-- Real part of the torus character `mFourier n` at `torusProj ((L + 2)⁻¹ • h)` equals
`cos ⟨freqVec L n, h⟩`. -/
theorem re_mFourier_torusProj_scaled (L : ℝ) (n : Fin 4 → ℤ) (h : Space4) :
    (UnitAddTorus.mFourier n (torusProj ((L + 2)⁻¹ • h))).re =
      Real.cos (inner ℝ (freqVec L n) h) :=
  TruthMines.Core.Geometry.TorusSpectralDual.re_mFourier_torusProj_scaled L n h

/-- Measure-preserving right translation on `UnitAddTorus (Fin 4)`. -/
theorem measurePreserving_torus_add_right (w : UnitAddTorus (Fin 4)) :
    MeasurePreserving (fun u : UnitAddTorus (Fin 4) => u + w) volume volume :=
  TruthMines.Core.Geometry.TorusSpectralDual.measurePreserving_torus_add_right w

/-- Fourier coefficient of a translated `L²` function on `UnitAddTorus (Fin 4)`. -/
theorem mFourierCoeff_translate (f : UnitAddTorus (Fin 4) → ℂ)
    (w : UnitAddTorus (Fin 4)) (n : Fin 4 → ℤ) :
    UnitAddTorus.mFourierCoeff (fun u => f (u + w)) n =
      UnitAddTorus.mFourier n w * UnitAddTorus.mFourierCoeff f n :=
  TruthMines.Core.Geometry.TorusSpectralDual.mFourierCoeff_translate f w n

/-- **4D Torus Parseval Autocorrelation Formula**:
For any measurable set `S ⊆ UnitAddTorus (Fin 4)` and any vector `h ∈ ℝ⁴`,
`∫ u, f_ℝ u * f_ℝ (u + torusProj ((L + 2)⁻¹ • h))`
`= ∑' n : Fin 4 → ℤ, ‖mFourierCoeff f_ℂ n‖² * cos ⟨freqVec L n, h⟩`. -/
theorem torus_autocorrelation_hasSum (L : ℝ) {S : Set (UnitAddTorus (Fin 4))}
    (hS : MeasurableSet S) (h : Space4) :
    HasSum
      (fun n : Fin 4 → ℤ =>
        ‖UnitAddTorus.mFourierCoeff (S.indicator (fun _ => (1 : ℂ))) n‖ ^ 2 *
          Real.cos (inner ℝ (freqVec L n) h))
      (∫ u : UnitAddTorus (Fin 4),
        S.indicator (fun _ => (1 : ℝ)) u *
          S.indicator (fun _ => (1 : ℝ)) (u + torusProj ((L + 2)⁻¹ • h))) :=
  TruthMines.Core.Geometry.TorusSpectralDual.torus_autocorrelation_hasSum L hS h

/-- Zero-mode and norm-square identities for `S.indicator (1 : ℂ)` on `UnitAddTorus (Fin 4)`. -/
theorem mFourierCoeff_indicator_zero {S : Set (UnitAddTorus (Fin 4))} :
    UnitAddTorus.mFourierCoeff (S.indicator (fun _ => (1 : ℂ))) 0 =
      ((∫ u : UnitAddTorus (Fin 4), S.indicator (fun _ => (1 : ℝ)) u : ℝ) : ℂ) :=
  TruthMines.Core.Geometry.TorusSpectralDual.mFourierCoeff_indicator_zero

theorem hasSum_sq_mFourierCoeff_indicator {S : Set (UnitAddTorus (Fin 4))} (hS : MeasurableSet S) :
    HasSum
      (fun n : Fin 4 → ℤ =>
        ‖UnitAddTorus.mFourierCoeff (S.indicator (fun _ => (1 : ℂ))) n‖ ^ 2)
      (∫ u : UnitAddTorus (Fin 4), S.indicator (fun _ => (1 : ℝ)) u) :=
  TruthMines.Core.Geometry.TorusSpectralDual.hasSum_sq_mFourierCoeff_indicator hS

private abbrev rotFrame4D :
    TruthMines.Core.Geometry.TorusSpectralDual.IsotropicRotationFrame 4 Space4 where
  domain := quatBall
  rotMap := quatLeftRotMap
  kernel := omega4
  measurableSet_domain := measurableSet_quatBall
  volume_domain_lt_top := volume_quatBall_lt_top
  volume_domain_toReal_pos := volume_quatBall_toReal_pos
  measurable_rotMap := measurable_quatLeftRotMap_const
  rotMap_sub _ := quatLeftRotMap_sub _
  norm_rotMap hq := quatLeftRotMap_norm hq.2
  setIntegral_cos_inner := setIntegral_cos_inner_quatLeftRotMap
  abs_kernel_le_one := abs_omega4_le_one

/-- **Isotropic 4D Torus-Rotation Correlation Formula**:
Integrating the 4-torus autocorrelation over `q ∈ quatBall = B⁴ \ {0}` yields
`∫ q in quatBall, ∫ u, f_ℝ u * f_ℝ (u + torusProj ((L + 2)⁻¹ • quatLeftRotMap q h))`
`= (volume quatBall).toReal * ∑' n, ‖f̂(n)‖² * omega4 (‖freqVec L n‖ * ‖h‖)`. -/
theorem isotropic_correlation_eq_tsum (L : ℝ) {S : Set (UnitAddTorus (Fin 4))}
    (hS : MeasurableSet S) (h : Space4) :
    (∫ q in quatBall,
      ∫ u : UnitAddTorus (Fin 4),
        S.indicator (fun _ => (1 : ℝ)) u *
          S.indicator (fun _ => (1 : ℝ))
            (u + torusProj ((L + 2)⁻¹ • quatLeftRotMap q h))) =
      (volume quatBall).toReal *
        ∑' n : Fin 4 → ℤ,
          ‖UnitAddTorus.mFourierCoeff (S.indicator (fun _ => (1 : ℂ))) n‖ ^ 2 *
            omega4 (‖freqVec L n‖ * ‖h‖) :=
  rotFrame4D.isotropic_correlation_eq_tsum L hS h

/-- Pointwise-valid quadratic configuration inequality on unit-distance-avoiding occupations in `ℝ⁴`.
Unifies general Boolean quadric cuts (which hold for all `x : Fin arity → Bool`) and rooted
unit-distance graph independence cuts such as the 121-point centered 600-cell shell inequality. -/
structure ValidAvoidingCut where
  arity : ℕ
  pts : Fin arity → Space4
  coeff : Fin arity → Fin arity → ℝ
  weight : ℝ
  weight_nonneg : 0 ≤ weight
  pointwise_nonneg : ∀ x : Fin arity → Bool,
    (∀ i j : Fin arity, x i = true → x j = true → dist (pts i) (pts j) ≠ 1) →
    0 ≤ ∑ i : Fin arity, ∑ j : Fin arity,
      if x i && x j then coeff i j else 0

/-- Radial spectral response of a configuration cut at radial frequency `t`. -/
def ValidAvoidingCut.response (C : ValidAvoidingCut) (t : ℝ) : ℝ :=
  ∑ i : Fin C.arity, ∑ j : Fin C.arity,
    C.coeff i j * omega4 (‖C.pts j - C.pts i‖ * t)

theorem ValidAvoidingCut.abs_response_le (C : ValidAvoidingCut) (t : ℝ) :
    |C.response t| ≤ ∑ i : Fin C.arity, ∑ j : Fin C.arity, |C.coeff i j| := by
  unfold ValidAvoidingCut.response
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine Finset.sum_le_sum fun i _ => ?_
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine Finset.sum_le_sum fun j _ => ?_
  rw [abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (abs_omega4_le_one _)

/-- The 4D dual spectral profile `H(t)` of a radial dual certificate `(B, a, d, cuts)`:
`H(t) = B + a * Ω₄(t) + 2 * d * J₂(t) - ∑_C w_C * R_C(t)`. -/
def dualProfile (B a d : ℝ) (cuts : List ValidAvoidingCut) (t : ℝ) : ℝ :=
  B + a * omega4 t + 2 * d * besselJ 2 t -
    (cuts.map fun C => C.weight * C.response t).sum

theorem abs_dualProfile_le (B a d : ℝ) (cuts : List ValidAvoidingCut) (t : ℝ) :
    |dualProfile B a d cuts t| ≤
      |B| + |a| + |2 * d| +
        (cuts.map fun C => C.weight * ∑ i : Fin C.arity, ∑ j : Fin C.arity, |C.coeff i j|).sum := by
  unfold dualProfile
  have h1 : |B + a * omega4 t + 2 * d * besselJ 2 t| ≤ |B| + |a| + |2 * d| := by
    have ha : |a * omega4 t| ≤ |a| := by
      rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (abs_omega4_le_one _)
    have hd : |2 * d * besselJ 2 t| ≤ |2 * d| := by
      rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (abs_besselJ_le_one 2 _)
    calc |B + a * omega4 t + 2 * d * besselJ 2 t|
      _ ≤ |B + a * omega4 t| + |2 * d * besselJ 2 t| := abs_add_le _ _
      _ ≤ |B| + |a * omega4 t| + |2 * d * besselJ 2 t| := by gcongr; exact abs_add_le _ _
      _ ≤ |B| + |a| + |2 * d| := by linarith
  have h2 : |(cuts.map fun C => C.weight * C.response t).sum| ≤
      (cuts.map fun C => C.weight * ∑ i : Fin C.arity, ∑ j : Fin C.arity, |C.coeff i j|).sum := by
    induction cuts with
    | nil => simp
    | cons C cs ih =>
      simp only [List.map_cons, List.sum_cons]
      calc |C.weight * C.response t + (cs.map fun D => D.weight * D.response t).sum|
        _ ≤ |C.weight * C.response t| + |(cs.map fun D => D.weight * D.response t).sum| :=
            abs_add_le _ _
        _ ≤ C.weight * (∑ i : Fin C.arity, ∑ j : Fin C.arity, |C.coeff i j|) +
              (cs.map fun D => D.weight * ∑ i : Fin D.arity, ∑ j : Fin D.arity, |D.coeff i j|).sum := by
            refine add_le_add ?_ ih
            rw [abs_mul, abs_of_nonneg C.weight_nonneg]
            exact mul_le_mul_of_nonneg_left (C.abs_response_le t) C.weight_nonneg
  calc |B + a * omega4 t + 2 * d * besselJ 2 t - (cuts.map fun C => C.weight * C.response t).sum|
    _ ≤ |B + a * omega4 t + 2 * d * besselJ 2 t| +
          |(cuts.map fun C => C.weight * C.response t).sum| := abs_sub _ _
    _ ≤ |B| + |a| + |2 * d| +
          (cuts.map fun C => C.weight * ∑ i : Fin C.arity, ∑ j : Fin C.arity, |C.coeff i j|).sum :=
        add_le_add h1 h2

/-- Spectral nonnegativity of any valid unit-distance-avoiding cut averaged over random translations
and unit-quaternion rotations on `S = scaledTorusSet L K ⊆ (ℝ / ℤ)⁴`. -/
theorem validAvoidingCut_spectral_nonneg {L η : ℝ} (hL : 0 < L) (hη_pos : 0 < η) (hη_lt : η < 1 / 2)
    {K : Set Space4} (hK_comp : IsCompact K) (hK_cube : K ⊆ centeredCube L)
    (hK_gap : ∀ ⦃x : Space4⦄, x ∈ K → ∀ ⦃y : Space4⦄, y ∈ K →
      dist x y ∉ Set.Ioo (1 - η) (1 + η))
    (C : ValidAvoidingCut) :
    0 ≤ ∑' n : Fin 4 → ℤ,
      ‖UnitAddTorus.mFourierCoeff ((scaledTorusSet L K).indicator (fun _ => (1 : ℂ))) n‖ ^ 2 *
        C.response ‖freqVec L n‖ := by
  let S : Set (UnitAddTorus (Fin 4)) := scaledTorusSet L K
  have hS : MeasurableSet S := measurableSet_scaledTorusSet L hK_comp
  have h1_mem_gap : (1 : ℝ) ∈ Set.Ioo (1 - η) (1 + η) := ⟨by linarith, by linarith⟩
  have h := rotFrame4D.quadric_spectral_nonneg L hS C.pts C.coeff fun q hq u => by
    classical
    let x : Fin C.arity → Bool := fun i =>
      decide (u + torusProj ((L + 2)⁻¹ • quatLeftRotMap q (C.pts i)) ∈ S)
    have havoid_x : ∀ i j : Fin C.arity, x i = true → x j = true → dist (C.pts i) (C.pts j) ≠ 1 := by
      intro i j hxi hxj hdist1
      have hiS : u + torusProj ((L + 2)⁻¹ • quatLeftRotMap q (C.pts i)) ∈ S :=
        of_decide_eq_true hxi
      have hjS : u + torusProj ((L + 2)⁻¹ • quatLeftRotMap q (C.pts j)) ∈ S :=
        of_decide_eq_true hxj
      let hvec : Space4 := quatLeftRotMap q (C.pts j - C.pts i)
      have hh_norm : ‖hvec‖ = 1 := by
        dsimp only [hvec]
        rw [quatLeftRotMap_norm hq.2, ← dist_eq_norm, dist_comm, hdist1]
      have hh_gap : ‖hvec‖ ∈ Set.Ioo (1 - η) (1 + η) := hh_norm.symm ▸ h1_mem_gap
      have hnot := scaledTorusSet_disjoint_shift hL hη_lt hK_cube hK_gap hh_gap hiS
      have hshift_eq :
          (u + torusProj ((L + 2)⁻¹ • quatLeftRotMap q (C.pts i))) +
            torusProj ((L + 2)⁻¹ • hvec) =
          u + torusProj ((L + 2)⁻¹ • quatLeftRotMap q (C.pts j)) := by
        dsimp only [hvec]
        rw [quatLeftRotMap_sub, smul_sub, torusProj_sub]
        abel
      rw [hshift_eq] at hnot
      exact hnot hjS
    have hval : ∀ i j : Fin C.arity,
        C.coeff i j *
          (S.indicator (fun _ => (1 : ℝ)) (u + torusProj ((L + 2)⁻¹ • quatLeftRotMap q (C.pts i))) *
            S.indicator (fun _ => (1 : ℝ)) (u + torusProj ((L + 2)⁻¹ • quatLeftRotMap q (C.pts j)))) =
        (if x i && x j then C.coeff i j else 0) := by
      intro i j
      dsimp only [x]
      by_cases hi : u + torusProj ((L + 2)⁻¹ • quatLeftRotMap q (C.pts i)) ∈ S <;>
        by_cases hj : u + torusProj ((L + 2)⁻¹ • quatLeftRotMap q (C.pts j)) ∈ S <;>
        simp [hi, hj]
    simp_rw [hval]
    exact C.pointwise_nonneg x havoid_x
  convert h using 1
  refine tsum_congr fun n => ?_
  congr 1
  unfold ValidAvoidingCut.response
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have hdist : ‖C.pts j - C.pts i‖ * ‖freqVec L n‖ = ‖freqVec L n‖ * dist (C.pts i) (C.pts j) := by
    rw [← dist_eq_norm, dist_comm, mul_comm]
  rw [hdist]

/-- **Master 4D Spectral Dual Bound for Compact Unit-Distance-Avoiding Sets**:
If `(B, a, d, cuts)` satisfies `0 ≤ B`, `1 ≤ dualProfile B a d cuts 0`, and
`∀ t > 0, 0 ≤ dualProfile B a d cuts t`, then every compact unit-distance-avoiding set
`K ⊆ centeredCube L` (`L > 0`) satisfies `(volume K).toReal ≤ B * (L + 2)⁴`. -/
theorem compact_volume_le_of_dualProfile {B : ℝ} (hB : 0 ≤ B) (a d : ℝ)
    (cuts : List ValidAvoidingCut)
    (h_zero : 1 ≤ dualProfile B a d cuts 0)
    (h_pos : ∀ t : ℝ, 0 < t → 0 ≤ dualProfile B a d cuts t)
    {L : ℝ} (hL : 0 < L) {K : Set Space4}
    (hK_comp : IsCompact K) (hK_cube : K ⊆ centeredCube L) (hK_avoid : IsUnitDistanceAvoiding K) :
    (volume K).toReal ≤ B * (L + 2) ^ 4 := by
  refine TruthMines.Core.Geometry.TorusSpectralDual.compact_volume_le_of_spectralDual hB
    ⟨|B| + |a| + |2 * d| +
        (cuts.map fun C => C.weight * ∑ i : Fin C.arity, ∑ j : Fin C.arity, |C.coeff i j|).sum,
      abs_dualProfile_le B a d cuts⟩
    h_zero h_pos hL hK_comp hK_cube ?_
  obtain ⟨η, hη_pos, hη_lt, hK_gap⟩ := exists_thickened_unit_distance_gap hK_comp hK_avoid
  let S : Set (UnitAddTorus (Fin 4)) := scaledTorusSet L K
  have hS_meas : MeasurableSet S := measurableSet_scaledTorusSet L hK_comp
  let fR : UnitAddTorus (Fin 4) → ℝ := S.indicator (fun _ => (1 : ℝ))
  let fC : UnitAddTorus (Fin 4) → ℂ := S.indicator (fun _ => (1 : ℂ))
  let δ : ℝ := ∫ u : UnitAddTorus (Fin 4), fR u
  let w_n : (Fin 4 → ℤ) → ℝ := fun n => ‖UnitAddTorus.mFourierCoeff fC n‖ ^ 2
  have hw_nn : ∀ n, 0 ≤ w_n n := fun _ => sq_nonneg _
  have hw_hasSum : HasSum w_n δ := hasSum_sq_mFourierCoeff_indicator hS_meas
  have hw_sum : Summable w_n := hw_hasSum.summable
  have h_radial_zero : ∀ ρ ∈ Set.Ioo (1 - η) (1 + η),
      (∑' n : Fin 4 → ℤ, w_n n * omega4 (ρ * ‖freqVec L n‖)) = 0 :=
    fun _ hρ => rotFrame4D.kernel_band_eq_zero norm_e0 hL hη_lt hK_comp hK_cube hK_gap hρ
  have h1 : (1 : ℝ) ∈ Set.Ioo (1 - η) (1 + η) := ⟨by linarith, by linarith⟩
  have h_unit_zero : (∑' n : Fin 4 → ℤ, w_n n * omega4 ‖freqVec L n‖) = 0 := by
    simpa using h_radial_zero 1 h1
  have h_j0_zero : (∑' n : Fin 4 → ℤ, w_n n * besselJ 0 ‖freqVec L n‖) = 0 := by
    have hcont_o4 : Continuous omega4 :=
      continuous_iff_continuousAt.mpr fun x => (hasDerivAt_omega4 x).continuousAt
    have hder : ∀ (t : ℝ) {ρ : ℝ}, ρ ≠ 0 →
        HasDerivAt (fun s : ℝ => omega4 (s * t))
          (2 * (besselJ 0 (ρ * t) - omega4 (ρ * t)) / ρ) ρ := by
      intro t ρ hρ
      have h := hasDerivAt_omega4_scale t hρ
      have heq : -2 * besselJ 2 (ρ * t) / ρ = 2 * (besselJ 0 (ρ * t) - omega4 (ρ * t)) / ρ := by
        rw [omega4_eq_besselJ_zero_add_two]; ring
      rwa [heq] at h
    have h := TruthMines.Core.Geometry.TorusSpectralDual.tsum_scale_deriv_transfer
      hw_nn hw_sum (fun n => ‖freqVec L n‖) (k := 2) (by norm_num)
      abs_omega4_le_one (abs_besselJ_le_one 0) hcont_o4 (continuous_besselJ 0)
      hder hη_lt h_radial_zero h1
    simpa using h
  have h_j2_zero : (∑' n : Fin 4 → ℤ, w_n n * (2 * besselJ 2 ‖freqVec L n‖)) = 0 := by
    have hsum_o4 : Summable (fun n : Fin 4 → ℤ => w_n n * omega4 ‖freqVec L n‖) := by
      refine Summable.of_norm_bounded hw_sum fun n => ?_
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hw_nn n)]
      exact mul_le_of_le_one_right (hw_nn n) (abs_omega4_le_one _)
    have hsum_j0 : Summable (fun n : Fin 4 → ℤ => w_n n * besselJ 0 ‖freqVec L n‖) := by
      refine Summable.of_norm_bounded hw_sum fun n => ?_
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hw_nn n)]
      exact mul_le_of_le_one_right (hw_nn n) (abs_besselJ_le_one 0 _)
    have hrew : (fun n : Fin 4 → ℤ => w_n n * (2 * besselJ 2 ‖freqVec L n‖)) =
        fun n => 2 * (w_n n * omega4 ‖freqVec L n‖ - w_n n * besselJ 0 ‖freqVec L n‖) := by
      ext n
      rw [omega4_eq_besselJ_zero_add_two]
      ring
    rw [hrew, tsum_mul_left, Summable.tsum_sub hsum_o4 hsum_j0, h_unit_zero, h_j0_zero,
      sub_self, mul_zero]
  have hcuts_nonneg : ∀ cs : List ValidAvoidingCut,
      0 ≤ ∑' n : Fin 4 → ℤ,
        w_n n * (cs.map fun C => C.weight * C.response ‖freqVec L n‖).sum := by
    intro cs
    induction cs with
    | nil => simp
    | cons C rest ih =>
      simp only [List.map_cons, List.sum_cons]
      have hMC : Summable (fun n : Fin 4 → ℤ =>
          w_n n * (C.weight * C.response ‖freqVec L n‖)) := by
        let BC : ℝ := C.weight * ∑ i : Fin C.arity, ∑ j : Fin C.arity, |C.coeff i j|
        refine Summable.of_norm_bounded (hw_sum.mul_right BC) fun n => ?_
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hw_nn n), abs_mul,
          abs_of_nonneg C.weight_nonneg]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (C.abs_response_le _) C.weight_nonneg) (hw_nn n)
      have hMrest : Summable (fun n : Fin 4 → ℤ =>
          w_n n * (rest.map fun D => D.weight * D.response ‖freqVec L n‖).sum) := by
        let Brest : ℝ :=
          (rest.map fun D => D.weight * ∑ i : Fin D.arity, ∑ j : Fin D.arity, |D.coeff i j|).sum
        refine Summable.of_norm_bounded (hw_sum.mul_right Brest) fun n => ?_
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hw_nn n)]
        refine mul_le_mul_of_nonneg_left ?_ (hw_nn n)
        have := abs_dualProfile_le 0 0 0 rest ‖freqVec L n‖
        simpa [dualProfile, Brest] using this
      have hsplit : (fun n : Fin 4 → ℤ =>
          w_n n * (C.weight * C.response ‖freqVec L n‖ +
            (rest.map fun D => D.weight * D.response ‖freqVec L n‖).sum)) =
          fun n => w_n n * (C.weight * C.response ‖freqVec L n‖) +
            w_n n * (rest.map fun D => D.weight * D.response ‖freqVec L n‖).sum := by
        ext n; ring
      rw [hsplit, Summable.tsum_add hMC hMrest]
      have hC0 : 0 ≤ ∑' n : Fin 4 → ℤ, w_n n * (C.weight * C.response ‖freqVec L n‖) := by
        have hmul : (fun n : Fin 4 → ℤ => w_n n * (C.weight * C.response ‖freqVec L n‖)) =
            fun n => C.weight * (w_n n * C.response ‖freqVec L n‖) := by ext n; ring
        rw [hmul, tsum_mul_left]
        exact mul_nonneg C.weight_nonneg
          (validAvoidingCut_spectral_nonneg hL hη_pos hη_lt hK_comp hK_cube hK_gap C)
      linarith
  have hsum_B : Summable (fun n : Fin 4 → ℤ => w_n n * B) := hw_sum.mul_right B
  have hsum_a : Summable (fun n : Fin 4 → ℤ => w_n n * (a * omega4 ‖freqVec L n‖)) := by
    refine Summable.of_norm_bounded (hw_sum.mul_right |a|) fun n => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hw_nn n), abs_mul]
    exact mul_le_mul_of_nonneg_left
      (mul_le_of_le_one_right (abs_nonneg _) (abs_omega4_le_one _)) (hw_nn n)
  have hsum_d : Summable (fun n : Fin 4 → ℤ => w_n n * (2 * d * besselJ 2 ‖freqVec L n‖)) := by
    refine Summable.of_norm_bounded (hw_sum.mul_right |2 * d|) fun n => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hw_nn n), abs_mul]
    exact mul_le_mul_of_nonneg_left
      (mul_le_of_le_one_right (abs_nonneg _) (abs_besselJ_le_one 2 _)) (hw_nn n)
  have hsum_cuts : Summable (fun n : Fin 4 → ℤ =>
      w_n n * (cuts.map fun C => C.weight * C.response ‖freqVec L n‖).sum) := by
    let Bc : ℝ :=
      (cuts.map fun D => D.weight * ∑ i : Fin D.arity, ∑ j : Fin D.arity, |D.coeff i j|).sum
    refine Summable.of_norm_bounded (hw_sum.mul_right Bc) fun n => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hw_nn n)]
    refine mul_le_mul_of_nonneg_left ?_ (hw_nn n)
    have := abs_dualProfile_le 0 0 0 cuts ‖freqVec L n‖
    simpa [dualProfile, Bc] using this
  have hexpand : (fun n : Fin 4 → ℤ => w_n n * dualProfile B a d cuts ‖freqVec L n‖) =
      fun n => ((w_n n * B + w_n n * (a * omega4 ‖freqVec L n‖)) +
        w_n n * (2 * d * besselJ 2 ‖freqVec L n‖)) -
        w_n n * (cuts.map fun C => C.weight * C.response ‖freqVec L n‖).sum := by
    ext n; unfold dualProfile; ring
  change (∑' n : Fin 4 → ℤ, w_n n * dualProfile B a d cuts ‖freqVec L n‖) ≤ B * δ
  rw [hexpand,
    Summable.tsum_sub ((hsum_B.add hsum_a).add hsum_d) hsum_cuts,
    Summable.tsum_add (hsum_B.add hsum_a) hsum_d,
    Summable.tsum_add hsum_B hsum_a]
  have hB_eval : (∑' n : Fin 4 → ℤ, w_n n * B) = B * δ := by
    have : (fun n : Fin 4 → ℤ => w_n n * B) = fun n => B * w_n n := by ext n; ring
    rw [this, tsum_mul_left, hw_hasSum.tsum_eq]
  have ha_eval : (∑' n : Fin 4 → ℤ, w_n n * (a * omega4 ‖freqVec L n‖)) = 0 := by
    have : (fun n : Fin 4 → ℤ => w_n n * (a * omega4 ‖freqVec L n‖)) =
        fun n => a * (w_n n * omega4 ‖freqVec L n‖) := by ext n; ring
    rw [this, tsum_mul_left, h_unit_zero, mul_zero]
  have hd_eval : (∑' n : Fin 4 → ℤ, w_n n * (2 * d * besselJ 2 ‖freqVec L n‖)) = 0 := by
    have : (fun n : Fin 4 → ℤ => w_n n * (2 * d * besselJ 2 ‖freqVec L n‖)) =
        fun n => d * (w_n n * (2 * besselJ 2 ‖freqVec L n‖)) := by ext n; ring
    rw [this, tsum_mul_left, h_j2_zero, mul_zero]
  rw [hB_eval, ha_eval, hd_eval]
  linarith [hcuts_nonneg cuts]

/-- **Supreme 4D Unit-Distance-Avoiding Density Bound from a Radial Dual Profile**:
If `(B, a, d, cuts)` satisfies `0 ≤ B`, `1 ≤ dualProfile B a d cuts 0`, and
`∀ t > 0, 0 ≤ dualProfile B a d cuts t`, then every Lebesgue-measurable unit-distance-avoiding
set `A ⊆ ℝ⁴` satisfies `upperCubeDensity A ≤ B`, and `unitDistanceSupremeDensity ≤ B`. -/
theorem upperCubeDensity_le_of_dualProfile {B : ℝ} (hB : 0 ≤ B) (a d : ℝ)
    (cuts : List ValidAvoidingCut)
    (h_zero : 1 ≤ dualProfile B a d cuts 0)
    (h_pos : ∀ t : ℝ, 0 < t → 0 ≤ dualProfile B a d cuts t)
    {A : Set Space4} (hA_meas : NullMeasurableSet A volume) (hA_avoid : IsUnitDistanceAvoiding A) :
    upperCubeDensity A ≤ B :=
  TruthMines.Core.Geometry.EuclideanPeriodization.upperCubeDensity_le_of_compact_volume_bound (d := 4)
    (fun hL _ hK_comp hK_cube hK_avoid =>
      compact_volume_le_of_dualProfile hB a d cuts h_zero h_pos hL hK_comp hK_cube hK_avoid)
    hA_meas hA_avoid

theorem unitDistanceSupremeDensity_le_of_dualProfile {B : ℝ} (hB : 0 ≤ B) (a d : ℝ)
    (cuts : List ValidAvoidingCut)
    (h_zero : 1 ≤ dualProfile B a d cuts 0)
    (h_pos : ∀ t : ℝ, 0 < t → 0 ≤ dualProfile B a d cuts t) :
    unitDistanceSupremeDensity ≤ B :=
  TruthMines.Core.Geometry.EuclideanPeriodization.unitDistanceSupremeDensity_le_of_compact_volume_bound (d := 4)
    (fun hL _ hK_comp hK_cube hK_avoid =>
      compact_volume_le_of_dualProfile hB a d cuts h_zero h_pos hL hK_comp hK_cube hK_avoid)

end

end TruthMines.UnitDistanceDensity4D
