module

public import TruthMines.Core.Geometry.TorusSpectralDual
public import TruthMines.Core.Geometry.EuclideanPeriodization
public import TruthMines.Results.UnitDistanceDensity3D.RotationalAverage

/-!
# Torus Parseval Identity, Radial-Derivative Constraint, and Dual Density Synthesis

This module instantiates the dimension-generic spectral dual framework from
`TruthMines.Core.Geometry.TorusSpectralDual` at `d = 3` using the quaternion rotation frame
`(quatBall, quatRotMap, Real.sinc)`.
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.Results.UnitDistanceDensity3D

open TruthMines.Core.Geometry.EuclideanPeriodization (torusProj
  exists_thickened_unit_distance_gap scaledTorusSet
  measurableSet_scaledTorusSet)
noncomputable section

open scoped ComplexConjugate ENNReal TruthMines.Core.Geometry.EuclideanPeriodization
open MeasureTheory Set Filter Topology
open TruthMines.Core.Geometry.QuaternionRotation

/-- Spatial frequency vector `ξ(L, n) = (2π / (L + 2)) * (n₀, n₁, n₂) ∈ ℝ³` associated to the
torus Fourier mode `n : Fin 3 → ℤ` at period `L + 2`. -/
abbrev freqVec (L : ℝ) (n : Fin 3 → ℤ) : Space3 :=
  TruthMines.Core.Geometry.TorusSpectralDual.freqVec L n

theorem freqVec_zero (L : ℝ) : freqVec L 0 = 0 :=
  TruthMines.Core.Geometry.TorusSpectralDual.freqVec_zero L

theorem freqVec_ne_zero {L : ℝ} (hL : 0 < L) {n : Fin 3 → ℤ} (hn : n ≠ 0) :
    freqVec L n ≠ 0 :=
  TruthMines.Core.Geometry.TorusSpectralDual.freqVec_ne_zero hL hn

theorem norm_freqVec_pos {L : ℝ} (hL : 0 < L) {n : Fin 3 → ℤ} (hn : n ≠ 0) :
    0 < ‖freqVec L n‖ :=
  TruthMines.Core.Geometry.TorusSpectralDual.norm_freqVec_pos hL hn

/-- Real part of the torus character `mFourier n` at `torusProj ((L + 2)⁻¹ • h)` equals
`cos ⟨freqVec L n, h⟩`. -/
theorem re_mFourier_torusProj_scaled (L : ℝ) (n : Fin 3 → ℤ) (h : Space3) :
    (UnitAddTorus.mFourier n (torusProj ((L + 2)⁻¹ • h))).re =
      Real.cos (inner ℝ (freqVec L n) h) :=
  TruthMines.Core.Geometry.TorusSpectralDual.re_mFourier_torusProj_scaled L n h

/-- Measure-preserving right translation on `UnitAddTorus (Fin 3)`. -/
theorem measurePreserving_torus_add_right (w : UnitAddTorus (Fin 3)) :
    MeasurePreserving (fun u : UnitAddTorus (Fin 3) => u + w) volume volume :=
  TruthMines.Core.Geometry.TorusSpectralDual.measurePreserving_torus_add_right w

/-- Fourier coefficient of a translated `L²` function on `UnitAddTorus (Fin 3)`. -/
theorem mFourierCoeff_translate (f : UnitAddTorus (Fin 3) → ℂ)
    (w : UnitAddTorus (Fin 3)) (n : Fin 3 → ℤ) :
    UnitAddTorus.mFourierCoeff (fun u => f (u + w)) n =
      UnitAddTorus.mFourier n w * UnitAddTorus.mFourierCoeff f n :=
  TruthMines.Core.Geometry.TorusSpectralDual.mFourierCoeff_translate f w n

/-- **Torus Parseval Autocorrelation Formula**:
For any measurable set `S ⊆ UnitAddTorus (Fin 3)` and any vector `h ∈ ℝ³`, let
`f_ℝ = S.indicator 1 : 𝕋³ → ℝ` and `f_ℂ = S.indicator 1 : 𝕋³ → ℂ`. Then
`∫ u, f_ℝ u * f_ℝ (u + torusProj ((L + 2)⁻¹ • h))`
`= ∑' n : Fin 3 → ℤ, ‖mFourierCoeff f_ℂ n‖² * cos ⟨freqVec L n, h⟩`. -/
theorem torus_autocorrelation_hasSum (L : ℝ) {S : Set (UnitAddTorus (Fin 3))}
    (hS : MeasurableSet S) (h : Space3) :
    HasSum
      (fun n : Fin 3 → ℤ =>
        ‖UnitAddTorus.mFourierCoeff (S.indicator (fun _ => (1 : ℂ))) n‖ ^ 2 *
          Real.cos (inner ℝ (freqVec L n) h))
      (∫ u : UnitAddTorus (Fin 3),
        S.indicator (fun _ => (1 : ℝ)) u *
          S.indicator (fun _ => (1 : ℝ)) (u + torusProj ((L + 2)⁻¹ • h))) :=
  TruthMines.Core.Geometry.TorusSpectralDual.torus_autocorrelation_hasSum L hS h

/-- Zero-mode and norm-square identities for `S.indicator (1 : ℂ)` on `UnitAddTorus (Fin 3)`. -/
theorem mFourierCoeff_indicator_zero {S : Set (UnitAddTorus (Fin 3))} :
    UnitAddTorus.mFourierCoeff (S.indicator (fun _ => (1 : ℂ))) 0 =
      ((∫ u : UnitAddTorus (Fin 3), S.indicator (fun _ => (1 : ℝ)) u : ℝ) : ℂ) :=
  TruthMines.Core.Geometry.TorusSpectralDual.mFourierCoeff_indicator_zero

theorem hasSum_sq_mFourierCoeff_indicator {S : Set (UnitAddTorus (Fin 3))} (hS : MeasurableSet S) :
    HasSum
      (fun n : Fin 3 → ℤ =>
        ‖UnitAddTorus.mFourierCoeff (S.indicator (fun _ => (1 : ℂ))) n‖ ^ 2)
      (∫ u : UnitAddTorus (Fin 3), S.indicator (fun _ => (1 : ℝ)) u) :=
  TruthMines.Core.Geometry.TorusSpectralDual.hasSum_sq_mFourierCoeff_indicator hS

private abbrev rotFrame3D :
    TruthMines.Core.Geometry.TorusSpectralDual.IsotropicRotationFrame 3 (EuclideanSpace ℝ (Fin 4)) where
  domain := quatBall
  rotMap := quatRotMap
  kernel := Real.sinc
  measurableSet_domain := measurableSet_quatBall
  volume_domain_lt_top := volume_quatBall_lt_top
  volume_domain_toReal_pos := volume_quatBall_toReal_pos
  measurable_rotMap := measurable_quatRotMap_const
  rotMap_sub hq := (quatRotLinearIsometry _ hq.2).map_sub
  norm_rotMap hq := quatRotMap_norm hq.2
  setIntegral_cos_inner := setIntegral_cos_inner_quatRotMap
  abs_kernel_le_one := Real.abs_sinc_le_one

/-- **Isotropic Torus-Rotation Correlation Formula**:
Integrating the torus autocorrelation over `q ∈ quatBall = B⁴ \ {0}` yields
`∫ q in quatBall, ∫ u, f_ℝ u * f_ℝ (u + torusProj ((L + 2)⁻¹ • quatRotMap q h))`
`= (volume quatBall).toReal * ∑' n, ‖f̂(n)‖² * Real.sinc (‖freqVec L n‖ * ‖h‖)`. -/
theorem isotropic_correlation_eq_tsum (L : ℝ) {S : Set (UnitAddTorus (Fin 3))}
    (hS : MeasurableSet S) (h : Space3) :
    (∫ q in quatBall,
      ∫ u : UnitAddTorus (Fin 3),
        S.indicator (fun _ => (1 : ℝ)) u *
          S.indicator (fun _ => (1 : ℝ))
            (u + torusProj ((L + 2)⁻¹ • quatRotMap q h))) =
      (volume quatBall).toReal *
        ∑' n : Fin 3 → ℤ,
          ‖UnitAddTorus.mFourierCoeff (S.indicator (fun _ => (1 : ℂ))) n‖ ^ 2 *
            Real.sinc (‖freqVec L n‖ * ‖h‖) :=
  rotFrame3D.isotropic_correlation_eq_tsum L hS h

/-- Pointwise-valid Boolean quadric inequality on `ℝ³`. -/
structure ValidRealCut where
  arity : ℕ
  pts : Fin arity → Space3
  coeff : Fin arity → Fin arity → ℝ
  weight : ℝ
  weight_nonneg : 0 ≤ weight
  pointwise_nonneg : ∀ x : Fin arity → Bool,
    0 ≤ ∑ i : Fin arity, ∑ j : Fin arity,
      if x i && x j then coeff i j else 0

/-- Radial spectral response of a Boolean quadric cut at radial frequency `t`. -/
def ValidRealCut.response (C : ValidRealCut) (t : ℝ) : ℝ :=
  ∑ i : Fin C.arity, ∑ j : Fin C.arity,
    C.coeff i j * Real.sinc (‖C.pts j - C.pts i‖ * t)

theorem ValidRealCut.abs_response_le (C : ValidRealCut) (t : ℝ) :
    |C.response t| ≤ ∑ i : Fin C.arity, ∑ j : Fin C.arity, |C.coeff i j| := by
  unfold ValidRealCut.response
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine Finset.sum_le_sum fun i _ => ?_
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine Finset.sum_le_sum fun j _ => ?_
  rw [abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sinc_le_one _)

/-- The dual spectral profile `H(t)` of a radial dual certificate `(B, a, b, cuts)`.
At `t = 0`, `dualProfile B a b cuts 0` equals `B + a + b - ∑_C w_C ∑_{i, j} coeff_{C, i, j}`;
for `t > 0`, it equals `z + a sinc(t) + b cos(t) + ∑_{r > 0} d_r sinc(r t)`. -/
def dualProfile (B a b : ℝ) (cuts : List ValidRealCut) (t : ℝ) : ℝ :=
  B + a * Real.sinc t + b * Real.cos t -
    (cuts.map fun C => C.weight * C.response t).sum

theorem abs_dualProfile_le (B a b : ℝ) (cuts : List ValidRealCut) (t : ℝ) :
    |dualProfile B a b cuts t| ≤
      |B| + |a| + |b| +
        (cuts.map fun C => C.weight * ∑ i : Fin C.arity, ∑ j : Fin C.arity, |C.coeff i j|).sum := by
  unfold dualProfile
  have h1 : |B + a * Real.sinc t + b * Real.cos t| ≤ |B| + |a| + |b| := by
    have ha : |a * Real.sinc t| ≤ |a| := by
      rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sinc_le_one _)
    have hb : |b * Real.cos t| ≤ |b| := by
      rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)
    calc |B + a * Real.sinc t + b * Real.cos t|
      _ ≤ |B + a * Real.sinc t| + |b * Real.cos t| := abs_add_le _ _
      _ ≤ |B| + |a * Real.sinc t| + |b * Real.cos t| := by gcongr; exact abs_add_le _ _
      _ ≤ |B| + |a| + |b| := by linarith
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
  calc |B + a * Real.sinc t + b * Real.cos t - (cuts.map fun C => C.weight * C.response t).sum|
    _ ≤ |B + a * Real.sinc t + b * Real.cos t| +
          |(cuts.map fun C => C.weight * C.response t).sum| := abs_sub _ _
    _ ≤ |B| + |a| + |b| +
          (cuts.map fun C => C.weight * ∑ i : Fin C.arity, ∑ j : Fin C.arity, |C.coeff i j|).sum :=
        add_le_add h1 h2

/-- Spectral nonnegativity of any valid Boolean quadric cut averaged over random translations and
rotations on `(ℝ / ℤ)³`. -/
theorem validRealCut_spectral_nonneg (L : ℝ) {S : Set (UnitAddTorus (Fin 3))}
    (hS : MeasurableSet S) (C : ValidRealCut) :
    0 ≤ ∑' n : Fin 3 → ℤ,
      ‖UnitAddTorus.mFourierCoeff (S.indicator (fun _ => (1 : ℂ))) n‖ ^ 2 *
        C.response ‖freqVec L n‖ := by
  have h := rotFrame3D.quadric_spectral_nonneg L hS C.pts C.coeff fun q _ u => by
    classical
    let x : Fin C.arity → Bool := fun i =>
      decide (u + torusProj ((L + 2)⁻¹ • quatRotMap q (C.pts i)) ∈ S)
    have hval : ∀ i j : Fin C.arity,
        C.coeff i j *
          (S.indicator (fun _ => (1 : ℝ)) (u + torusProj ((L + 2)⁻¹ • quatRotMap q (C.pts i))) *
            S.indicator (fun _ => (1 : ℝ)) (u + torusProj ((L + 2)⁻¹ • quatRotMap q (C.pts j)))) =
        (if x i && x j then C.coeff i j else 0) := by
      intro i j
      dsimp only [x]
      by_cases hi : u + torusProj ((L + 2)⁻¹ • quatRotMap q (C.pts i)) ∈ S <;>
        by_cases hj : u + torusProj ((L + 2)⁻¹ • quatRotMap q (C.pts j)) ∈ S <;>
        simp [hi, hj]
    simp_rw [hval]
    exact C.pointwise_nonneg x
  convert h using 1
  refine tsum_congr fun n => ?_
  congr 1
  unfold ValidRealCut.response
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have hdist : ‖C.pts j - C.pts i‖ * ‖freqVec L n‖ = ‖freqVec L n‖ * dist (C.pts i) (C.pts j) := by
    rw [← dist_eq_norm, dist_comm, mul_comm]
  rw [hdist]

/-- **Master Spectral Dual Bound for Compact Unit-Distance-Avoiding Sets**:
If `(B, a, b, cuts)` satisfies `0 ≤ B`, `1 ≤ dualProfile B a b cuts 0`, and
`∀ t > 0, 0 ≤ dualProfile B a b cuts t`, then every compact unit-distance-avoiding set
`K ⊆ centeredCube L` (`L > 0`) satisfies `(volume K).toReal ≤ B * (L + 2)³`. -/
theorem compact_volume_le_of_dualProfile {B : ℝ} (hB : 0 ≤ B) (a b : ℝ)
    (cuts : List ValidRealCut)
    (h_zero : 1 ≤ dualProfile B a b cuts 0)
    (h_pos : ∀ t : ℝ, 0 < t → 0 ≤ dualProfile B a b cuts t)
    {L : ℝ} (hL : 0 < L) {K : Set Space3}
    (hK_comp : IsCompact K) (hK_cube : K ⊆ centeredCube L) (hK_avoid : IsUnitDistanceAvoiding K) :
    (volume K).toReal ≤ B * (L + 2) ^ 3 := by
  refine TruthMines.Core.Geometry.TorusSpectralDual.compact_volume_le_of_spectralDual hB
    ⟨|B| + |a| + |b| +
        (cuts.map fun C => C.weight * ∑ i : Fin C.arity, ∑ j : Fin C.arity, |C.coeff i j|).sum,
      abs_dualProfile_le B a b cuts⟩
    h_zero h_pos hL hK_comp hK_cube ?_
  obtain ⟨η, hη_pos, hη_lt, hK_gap⟩ := exists_thickened_unit_distance_gap hK_comp hK_avoid
  let S : Set (UnitAddTorus (Fin 3)) := scaledTorusSet L K
  have hS_meas : MeasurableSet S := measurableSet_scaledTorusSet L hK_comp
  let fR : UnitAddTorus (Fin 3) → ℝ := S.indicator (fun _ => (1 : ℝ))
  let fC : UnitAddTorus (Fin 3) → ℂ := S.indicator (fun _ => (1 : ℂ))
  let δ : ℝ := ∫ u : UnitAddTorus (Fin 3), fR u
  let w_n : (Fin 3 → ℤ) → ℝ := fun n => ‖UnitAddTorus.mFourierCoeff fC n‖ ^ 2
  have hw_nn : ∀ n, 0 ≤ w_n n := fun _ => sq_nonneg _
  have hw_hasSum : HasSum w_n δ := hasSum_sq_mFourierCoeff_indicator hS_meas
  have hw_sum : Summable w_n := hw_hasSum.summable
  have h_radial_zero : ∀ ρ ∈ Set.Ioo (1 - η) (1 + η),
      (∑' n : Fin 3 → ℤ, w_n n * Real.sinc (ρ * ‖freqVec L n‖)) = 0 :=
    fun _ hρ => rotFrame3D.kernel_band_eq_zero norm_e3 hL hη_lt hK_comp hK_cube hK_gap hρ
  have h1 : (1 : ℝ) ∈ Set.Ioo (1 - η) (1 + η) := ⟨by linarith, by linarith⟩
  have h_unit_zero : (∑' n : Fin 3 → ℤ, w_n n * Real.sinc ‖freqVec L n‖) = 0 := by
    simpa using h_radial_zero 1 h1
  have h_cos_zero : (∑' n : Fin 3 → ℤ, w_n n * Real.cos ‖freqVec L n‖) = 0 := by
    have h := TruthMines.Core.Geometry.TorusSpectralDual.tsum_scale_deriv_transfer
      hw_nn hw_sum (fun n => ‖freqVec L n‖) (k := 1) one_ne_zero
      Real.abs_sinc_le_one Real.abs_cos_le_one Real.continuous_sinc Real.continuous_cos
      (fun t {ρ} hρ => by simpa [one_mul] using hasDerivAt_sinc_scale t hρ)
      hη_lt h_radial_zero h1
    simpa using h
  have hcuts_nonneg : ∀ cs : List ValidRealCut,
      0 ≤ ∑' n : Fin 3 → ℤ,
        w_n n * (cs.map fun C => C.weight * C.response ‖freqVec L n‖).sum := by
    intro cs
    induction cs with
    | nil => simp
    | cons C rest ih =>
      simp only [List.map_cons, List.sum_cons]
      have hMC : Summable (fun n : Fin 3 → ℤ =>
          w_n n * (C.weight * C.response ‖freqVec L n‖)) := by
        let BC : ℝ := C.weight * ∑ i : Fin C.arity, ∑ j : Fin C.arity, |C.coeff i j|
        refine Summable.of_norm_bounded (hw_sum.mul_right BC) fun n => ?_
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hw_nn n), abs_mul,
          abs_of_nonneg C.weight_nonneg]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (C.abs_response_le _) C.weight_nonneg) (hw_nn n)
      have hMrest : Summable (fun n : Fin 3 → ℤ =>
          w_n n * (rest.map fun D => D.weight * D.response ‖freqVec L n‖).sum) := by
        let Brest : ℝ :=
          (rest.map fun D => D.weight * ∑ i : Fin D.arity, ∑ j : Fin D.arity, |D.coeff i j|).sum
        refine Summable.of_norm_bounded (hw_sum.mul_right Brest) fun n => ?_
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hw_nn n)]
        refine mul_le_mul_of_nonneg_left ?_ (hw_nn n)
        have := abs_dualProfile_le 0 0 0 rest ‖freqVec L n‖
        simpa [dualProfile, Brest] using this
      have hsplit : (fun n : Fin 3 → ℤ =>
          w_n n * (C.weight * C.response ‖freqVec L n‖ +
            (rest.map fun D => D.weight * D.response ‖freqVec L n‖).sum)) =
          fun n => w_n n * (C.weight * C.response ‖freqVec L n‖) +
            w_n n * (rest.map fun D => D.weight * D.response ‖freqVec L n‖).sum := by
        ext n; ring
      rw [hsplit, Summable.tsum_add hMC hMrest]
      have hC0 : 0 ≤ ∑' n : Fin 3 → ℤ, w_n n * (C.weight * C.response ‖freqVec L n‖) := by
        have hmul : (fun n : Fin 3 → ℤ => w_n n * (C.weight * C.response ‖freqVec L n‖)) =
            fun n => C.weight * (w_n n * C.response ‖freqVec L n‖) := by ext n; ring
        rw [hmul, tsum_mul_left]
        exact mul_nonneg C.weight_nonneg (validRealCut_spectral_nonneg L hS_meas C)
      linarith
  have hsum_B : Summable (fun n : Fin 3 → ℤ => w_n n * B) := hw_sum.mul_right B
  have hsum_a : Summable (fun n : Fin 3 → ℤ => w_n n * (a * Real.sinc ‖freqVec L n‖)) := by
    refine Summable.of_norm_bounded (hw_sum.mul_right |a|) fun n => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hw_nn n), abs_mul]
    exact mul_le_mul_of_nonneg_left
      (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sinc_le_one _)) (hw_nn n)
  have hsum_b : Summable (fun n : Fin 3 → ℤ => w_n n * (b * Real.cos ‖freqVec L n‖)) := by
    refine Summable.of_norm_bounded (hw_sum.mul_right |b|) fun n => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hw_nn n), abs_mul]
    exact mul_le_mul_of_nonneg_left
      (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)) (hw_nn n)
  have hsum_cuts : Summable (fun n : Fin 3 → ℤ =>
      w_n n * (cuts.map fun C => C.weight * C.response ‖freqVec L n‖).sum) := by
    let Bc : ℝ :=
      (cuts.map fun D => D.weight * ∑ i : Fin D.arity, ∑ j : Fin D.arity, |D.coeff i j|).sum
    refine Summable.of_norm_bounded (hw_sum.mul_right Bc) fun n => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hw_nn n)]
    refine mul_le_mul_of_nonneg_left ?_ (hw_nn n)
    have := abs_dualProfile_le 0 0 0 cuts ‖freqVec L n‖
    simpa [dualProfile, Bc] using this
  have hexpand : (fun n : Fin 3 → ℤ => w_n n * dualProfile B a b cuts ‖freqVec L n‖) =
      fun n => ((w_n n * B + w_n n * (a * Real.sinc ‖freqVec L n‖)) +
        w_n n * (b * Real.cos ‖freqVec L n‖)) -
        w_n n * (cuts.map fun C => C.weight * C.response ‖freqVec L n‖).sum := by
    ext n; unfold dualProfile; ring
  change (∑' n : Fin 3 → ℤ, w_n n * dualProfile B a b cuts ‖freqVec L n‖) ≤ B * δ
  rw [hexpand,
    Summable.tsum_sub ((hsum_B.add hsum_a).add hsum_b) hsum_cuts,
    Summable.tsum_add (hsum_B.add hsum_a) hsum_b,
    Summable.tsum_add hsum_B hsum_a]
  have hB_eval : (∑' n : Fin 3 → ℤ, w_n n * B) = B * δ := by
    have : (fun n : Fin 3 → ℤ => w_n n * B) = fun n => B * w_n n := by ext n; ring
    rw [this, tsum_mul_left, hw_hasSum.tsum_eq]
  have ha_eval : (∑' n : Fin 3 → ℤ, w_n n * (a * Real.sinc ‖freqVec L n‖)) = 0 := by
    have : (fun n : Fin 3 → ℤ => w_n n * (a * Real.sinc ‖freqVec L n‖)) =
        fun n => a * (w_n n * Real.sinc ‖freqVec L n‖) := by ext n; ring
    rw [this, tsum_mul_left, h_unit_zero, mul_zero]
  have hb_eval : (∑' n : Fin 3 → ℤ, w_n n * (b * Real.cos ‖freqVec L n‖)) = 0 := by
    have : (fun n : Fin 3 → ℤ => w_n n * (b * Real.cos ‖freqVec L n‖)) =
        fun n => b * (w_n n * Real.cos ‖freqVec L n‖) := by ext n; ring
    rw [this, tsum_mul_left, h_cos_zero, mul_zero]
  rw [hB_eval, ha_eval, hb_eval]
  linarith [hcuts_nonneg cuts]

/-- **Supreme 3D Unit-Distance-Avoiding Density Bound from a Radial Dual Profile**:
If `(B, a, b, cuts)` satisfies `0 ≤ B`, `1 ≤ dualProfile B a b cuts 0`, and
`∀ t > 0, 0 ≤ dualProfile B a b cuts t`, then every Lebesgue-measurable unit-distance-avoiding
set `A ⊆ ℝ³` satisfies `upperCubeDensity A ≤ B`, and `unitDistanceSupremeDensity ≤ B`. -/
theorem upperCubeDensity_le_of_dualProfile {B : ℝ} (hB : 0 ≤ B) (a b : ℝ)
    (cuts : List ValidRealCut)
    (h_zero : 1 ≤ dualProfile B a b cuts 0)
    (h_pos : ∀ t : ℝ, 0 < t → 0 ≤ dualProfile B a b cuts t)
    {A : Set Space3} (hA_meas : NullMeasurableSet A volume) (hA_avoid : IsUnitDistanceAvoiding A) :
    upperCubeDensity A ≤ B :=
  TruthMines.Core.Geometry.EuclideanPeriodization.upperCubeDensity_le_of_compact_volume_bound (d := 3)
    (fun hL _ hK_comp hK_cube hK_avoid =>
      compact_volume_le_of_dualProfile hB a b cuts h_zero h_pos hL hK_comp hK_cube hK_avoid)
    hA_meas hA_avoid

theorem unitDistanceSupremeDensity_le_of_dualProfile {B : ℝ} (hB : 0 ≤ B) (a b : ℝ)
    (cuts : List ValidRealCut)
    (h_zero : 1 ≤ dualProfile B a b cuts 0)
    (h_pos : ∀ t : ℝ, 0 < t → 0 ≤ dualProfile B a b cuts t) :
    unitDistanceSupremeDensity ≤ B :=
  TruthMines.Core.Geometry.EuclideanPeriodization.unitDistanceSupremeDensity_le_of_compact_volume_bound (d := 3)
    (fun hL _ hK_comp hK_cube hK_avoid =>
      compact_volume_le_of_dualProfile hB a b cuts h_zero h_pos hL hK_comp hK_cube hK_avoid)

end

end TruthMines.Results.UnitDistanceDensity3D
