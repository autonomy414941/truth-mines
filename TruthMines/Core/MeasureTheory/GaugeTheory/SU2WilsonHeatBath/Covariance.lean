module

public import TruthMines.Core.Probability.VonMisesFisherBessel
public import TruthMines.Core.MeasureTheory.GaugeTheory.SUNWilsonCharacter.BesselLaurent
public import Mathlib.Probability.Moments.Tilted
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import TruthMines.Core.MeasureTheory.GaugeTheory.SU2WilsonHeatBath.RadialLaw
public import TruthMines.Core.MeasureTheory.GaugeTheory.SU2WilsonBessel.CharacterExpansion

/-!
# Exact von Mises–Fisher covariance for SU(2) staples

The genuine normalized Wilson single-link law is an exponential tilt of compact
Haar measure. Its covariance is the Hessian of the logarithmic normalizer, with
the axial and transverse coefficients of the von Mises–Fisher model.
See Hornik and Grün, J. Stat. Planning and Inference 143 (2013), §2.2–2.3, p. 996.
The scalar logarithmic moment generating function and its derivatives are the
native probability-theory definitions.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Core.MeasureTheory.GaugeTheory

open _root_.MeasureTheory ProbabilityTheory Filter Set Finset Matrix SU2WilsonBessel
open scoped BigOperators Matrix Topology ProbabilityTheory

/-- The true vMF probability measure on SU(2) with tilt direction V and real
parameter t, using the existing exponential tilting construction. V is its
mode for t>0, the antipodal mode holds for t<0, and t=0 is uniform. -/
noncomputable def su2VmfMeasure (t : ℝ) (V : SUN 2) : Measure (SUN 2) :=
  (sunHaar 2).tilted (fun g => t * halfTrace (g * V⁻¹))

private theorem continuous_vmfExponent (t : ℝ) (V : SUN 2) :
    Continuous (fun g : SUN 2 => t * halfTrace (g * V⁻¹)) :=
  continuous_const.mul (continuous_halfTrace.comp (continuous_id.mul continuous_const))

instance su2VmfMeasure.isProbabilityMeasure (t : ℝ) (V : SUN 2) :
    IsProbabilityMeasure (su2VmfMeasure t V) :=
  isProbabilityMeasure_tilted
    ((Real.continuous_exp.comp (continuous_vmfExponent t V)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))

/-- The actual one-link conditional distribution, in canonical vMF notation.
The tilt direction is the inverse of the normalized staple; it is the
mode at positive concentration. -/
theorem su2_singleton_blockHeatBathMeasure_eq_tilted {L : Fin 4 → ℕ}
    [∀ μ, NeZero (L μ)] (hge2 : ∀ μ, 2 ≤ L μ) (β : ℝ)
    (e : Link4D L) (U : GaugeConfig 2 L) :
    Measure.map (fun X : GaugeConfig 2 L => X e) (blockHeatBathMeasure 2 β {e} U) =
      su2VmfMeasure (β * su2StapleScale U e) (su2StapleDirection U e)⁻¹ := by
  rw [su2_singleton_blockHeatBathMeasure_eq_vmf hge2]
  simp only [su2VmfMeasure, Measure.tilted, inv_inv]

/-- A genuine linear observable of a link, with an arbitrary complex matrix
staple. It is the exponent per unit coupling in `stapleWeight`. -/
noncomputable def su2StapleObservable (A : Matrix (Fin 2) (Fin 2) ℂ) (g : SUN 2) : ℝ :=
  (g.1 * A).trace.re / 2

theorem continuous_su2StapleObservable (A : Matrix (Fin 2) (Fin 2) ℂ) :
    Continuous (su2StapleObservable A) := by
  unfold su2StapleObservable
  exact (Complex.continuous_re.comp
    ((continuous_subtype_val.mul continuous_const : Continuous fun g : SUN 2 =>
      g.1 * A).matrix_trace)).div_const _

@[simp] theorem su2StapleObservable_one : su2StapleObservable 1 = halfTrace := by
  funext g
  simp [su2StapleObservable, halfTrace]

/-- The determinant of a quaternionic matrix is its squared Euclidean
quaternion norm. In particular the bilinear polarization in the covariance
identity below is the ordinary real inner product on the four coordinates. -/
theorem su2_quaternionic_det_re (A : Matrix (Fin 2) (Fin 2) ℂ)
    (h11 : A 1 1 = star (A 0 0)) (h10 : A 1 0 = -star (A 0 1)) :
    A.det.re = ‖A 0 0‖ ^ 2 + ‖A 0 1‖ ^ 2 := by
  rw [Matrix.det_fin_two, h11, h10, mul_neg, sub_neg_eq_add]
  simp only [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq,
    Complex.add_re, Complex.ofReal_re]


open TruthMines.Core.Probability.VonMisesFisher
open TruthMines.Core.MeasureTheory.SphereMeasure
open TruthMines.Core.Analysis.ModifiedBessel
local notation "E₄" => EuclideanSpace ℝ (Fin 4)
local notation "S₃" => Metric.sphere (0 : E₄) 1

/-- The real vector of the linear trace functional on the actual quaternionic
coordinates. In the fixed convention, its spatial coordinates are negated
relative to the matrix quaternion itself. -/
noncomputable def su2StapleVector (A : Matrix (Fin 2) (Fin 2) ℂ) : E₄ :=
  WithLp.toLp 2 ![(A 0 0).re, -(A 0 1).im, -(A 0 1).re, -(A 0 0).im]

theorem su2StapleObservable_eq_projection (A : Matrix (Fin 2) (Fin 2) ℂ)
    (h11 : A 1 1 = star (A 0 0)) (h10 : A 1 0 = -star (A 0 1)) (g : SUN 2) :
    su2StapleObservable A g = projection 4 (su2StapleVector A) (su2SphereCoordinate g) := by
  obtain ⟨g11, g10⟩ := su2_entries_conj g
  unfold su2StapleObservable projection
  rw [PiLp.inner_apply, Fin.sum_univ_four]
  simp [su2StapleVector, su2SphereCoordinate_apply, Matrix.trace_fin_two,
    Matrix.mul_apply, Fin.sum_univ_two, h11, h10, g11, g10, Complex.mul_re]
  ring

theorem su2StapleVector_norm_sq (A : Matrix (Fin 2) (Fin 2) ℂ)
    (h11 : A 1 1 = star (A 0 0)) (h10 : A 1 0 = -star (A 0 1)) :
    ‖su2StapleVector A‖ ^ 2 = A.det.re := by
  rw [TruthMines.Core.OrthogonalHaar.norm_sq_eq_sum, Fin.sum_univ_four,
    su2_quaternionic_det_re A h11 h10, ← Complex.normSq_eq_norm_sq,
    ← Complex.normSq_eq_norm_sq]
  simp [su2StapleVector, Complex.normSq_apply]
  ring

private theorem stapleVector_inv (V : SUN 2) :
    su2StapleVector (V⁻¹).1 = (su2SphereCoordinate V).1 := by
  obtain ⟨h11, h10⟩ := su2_entries_conj V
  have hstar : (V⁻¹).1 = V.1ᴴ := rfl
  apply WithLp.ofLp_injective 2
  funext i
  rw [hstar]
  fin_cases i <;> simp [su2StapleVector, su2SphereCoordinate_apply,
    Matrix.conjTranspose_apply, h10]

theorem projection_mode_eq_halfTrace (V g : SUN 2) :
    projection 4 (su2SphereCoordinate V).1 (su2SphereCoordinate g) =
      halfTrace (g * V⁻¹) := by
  obtain ⟨h11, h10⟩ := su2_entries_conj (V⁻¹)
  rw [← stapleVector_inv V, ← su2StapleObservable_eq_projection _ h11 h10]
  rfl

/-- The canonical general vMF measure specializes to the concrete Wilson
single-link SU(2) law, after the actual quaternion-coordinate pushforward. -/
theorem su2_vmf_map_sphereCoordinate (t : ℝ) (V : SUN 2) :
    (su2VmfMeasure t V).map su2SphereCoordinate =
      vmf 4 (t • (su2SphereCoordinate V).1) := by
  let f := projection 4 (t • (su2SphereCoordinate V).1)
  let ν := sunHaar 2
  have hf : Continuous f := continuous_projection 4 _
  have he : (fun g : SUN 2 => t * halfTrace (g * V⁻¹)) = f ∘ su2SphereCoordinate := by
    funext g
    simp only [f, Function.comp_apply, projection]
    rw [real_inner_smul_left]
    change _ = t * projection 4 (su2SphereCoordinate V).1 (su2SphereCoordinate g)
    rw [projection_mode_eq_halfTrace]
  have hm := continuous_su2SphereCoordinate.measurable
  have hmap := sunHaar_two_map_sphereCoordinate
  ext s hs
  rw [su2VmfMeasure, he, Measure.map_apply hm hs,
    tilted_apply_eq_ofReal_integral' _ (hm hs), vmf,
    tilted_apply_eq_ofReal_integral' _ hs, ← hmap]
  have hnorm : (∫ x : S₃, Real.exp (f x) ∂ν.map su2SphereCoordinate) =
      ∫ g : SUN 2, Real.exp ((f ∘ su2SphereCoordinate) g) ∂ν :=
    integral_map hm.aemeasurable (Real.continuous_exp.comp hf).aestronglyMeasurable
  rw [show projection 4 (t • (su2SphereCoordinate V).1) = f from rfl, hnorm,
    setIntegral_map hs (show AEStronglyMeasurable (fun x : S₃ => Real.exp (f x) /
      ∫ g : SUN 2, Real.exp ((f ∘ su2SphereCoordinate) g) ∂ν) _ from
      ((Real.continuous_exp.comp hf).div_const _).aestronglyMeasurable) hm.aemeasurable]
  rfl


/-- The actual single-link updated Wilson configuration, in quaternion
coordinates, has precisely the general four-dimensional vMF law. -/
theorem su2_singleton_blockHeatBath_sphere {L : Fin 4 → ℕ}
    [∀ μ, NeZero (L μ)] (hge2 : ∀ μ, 2 ≤ L μ) (β : ℝ)
    (e : Link4D L) (U : GaugeConfig 2 L) :
    Measure.map (fun X : GaugeConfig 2 L => su2SphereCoordinate (X e))
      (blockHeatBathMeasure 2 β {e} U) =
      vmf 4 ((β * su2StapleScale U e) • (su2SphereCoordinate (su2StapleDirection U e)⁻¹).1) := by
  change Measure.map (su2SphereCoordinate ∘ fun X : GaugeConfig 2 L => X e) _ = _
  rw [← Measure.map_map continuous_su2SphereCoordinate.measurable (continuous_apply e).measurable,
    su2_singleton_blockHeatBathMeasure_eq_tilted hge2, su2_vmf_map_sphereCoordinate]

/-- Exact canonical Bessel mean and covariance directly under the actual
single-link Wilson update at positive concentration. For the uniform
endpoint, see the following theorem. -/
theorem su2_singleton_blockHeatBath_mean_covariance {L : Fin 4 → ℕ}
    [∀ μ, NeZero (L μ)] (hge2 : ∀ μ, 2 ≤ L μ) (β : ℝ)
    (e : Link4D L) (U : GaugeConfig 2 L) (A B : Matrix (Fin 2) (Fin 2) ℂ)
    (ha11 : A 1 1 = star (A 0 0)) (ha10 : A 1 0 = -star (A 0 1))
    (hb11 : B 1 1 = star (B 0 0)) (hb10 : B 1 0 = -star (B 0 1))
    (ht : 0 < β * su2StapleScale U e) :
    let t := β * su2StapleScale U e
    let V := (su2StapleDirection U e)⁻¹
    let R := modifiedBesselI 2 t / modifiedBesselI 1 t
    let a := su2StapleObservable A V
    let b := su2StapleObservable B V
    let μ := blockHeatBathMeasure 2 β {e} U
    (∫ X : GaugeConfig 2 L, su2StapleObservable A (X e) ∂μ) = R*a ∧
      cov[(fun X : GaugeConfig 2 L => su2StapleObservable A (X e)),
          (fun X : GaugeConfig 2 L => su2StapleObservable B (X e)); μ] =
        R/t * inner ℝ (su2StapleVector A) (su2StapleVector B) +
          (1 - 4*R/t - R^2)*a*b := by
  intro t V R a b μ
  let q := fun X : GaugeConfig 2 L => su2SphereCoordinate (X e)
  let W := (su2SphereCoordinate V).1
  let A' := su2StapleVector A
  let B' := su2StapleVector B
  have hmap : μ.map q = vmf 4 (t • W) := su2_singleton_blockHeatBath_sphere hge2 β e U
  have hm : Measurable q := continuous_su2SphereCoordinate.measurable.comp (continuous_apply e).measurable
  have ha : inner ℝ W A' = a := by
    rw [real_inner_comm]
    exact (su2StapleObservable_eq_projection A ha11 ha10 V).symm
  have hb : inner ℝ W B' = b := by
    rw [real_inner_comm]
    exact (su2StapleObservable_eq_projection B hb11 hb10 V).symm
  have h := mean_covariance_bessel 4 (by decide) W A' B'
    (sphere_norm 4 (su2SphereCoordinate V)) ht
  dsimp only at h
  norm_num at h
  have hI1 : modifiedBesselIReal 1 t = modifiedBesselI 1 t := by
    simpa using SUNWilsonCharacter.modifiedBesselIReal_nat 1 t
  have hI2 : modifiedBesselIReal 2 t = modifiedBesselI 2 t := by
    simpa using SUNWilsonCharacter.modifiedBesselIReal_nat 2 t
  rw [hI1, hI2, ha, hb, ← hmap, integral_map hm.aemeasurable
    (continuous_projection 4 A').aestronglyMeasurable,
    covariance_map_fun (continuous_projection 4 A').aestronglyMeasurable
      (continuous_projection 4 B').aestronglyMeasurable hm.aemeasurable] at h
  have heA (X : GaugeConfig 2 L) : projection 4 A' (q X) = su2StapleObservable A (X e) :=
    (su2StapleObservable_eq_projection A ha11 ha10 (X e)).symm
  have heB (X : GaugeConfig 2 L) : projection 4 B' (q X) = su2StapleObservable B (X e) :=
    (su2StapleObservable_eq_projection B hb11 hb10 (X e)).symm
  simpa only [heA, heB, R, t] using h

/-- The zero-concentration physical endpoint, including a zero staple:
the exact covariance is the quaternionic Euclidean inner product over four. -/
theorem su2_singleton_blockHeatBath_mean_covariance_zero {L : Fin 4 → ℕ}
    [∀ μ, NeZero (L μ)] (hge2 : ∀ μ, 2 ≤ L μ) (β : ℝ)
    (e : Link4D L) (U : GaugeConfig 2 L) (A B : Matrix (Fin 2) (Fin 2) ℂ)
    (ha11 : A 1 1 = star (A 0 0)) (ha10 : A 1 0 = -star (A 0 1))
    (hb11 : B 1 1 = star (B 0 0)) (hb10 : B 1 0 = -star (B 0 1))
    (ht : β * su2StapleScale U e = 0) :
    let μ := blockHeatBathMeasure 2 β {e} U
    (∫ X : GaugeConfig 2 L, su2StapleObservable A (X e) ∂μ) = 0 ∧
      cov[(fun X : GaugeConfig 2 L => su2StapleObservable A (X e)),
          (fun X : GaugeConfig 2 L => su2StapleObservable B (X e)); μ] =
        inner ℝ (su2StapleVector A) (su2StapleVector B) / 4 := by
  intro μ
  let q := fun X : GaugeConfig 2 L => su2SphereCoordinate (X e)
  let A' := su2StapleVector A
  let B' := su2StapleVector B
  have hmap := su2_singleton_blockHeatBath_sphere hge2 β e U
  rw [ht, zero_smul] at hmap
  change μ.map q = vmf 4 0 at hmap
  have hm : Measurable q := continuous_su2SphereCoordinate.measurable.comp (continuous_apply e).measurable
  have hA := (mean_variance_zero 4 (by decide) A').1
  have hAB := covariance_zero 4 (by decide) A' B'
  rw [← hmap, integral_map hm.aemeasurable (continuous_projection 4 A').aestronglyMeasurable] at hA
  rw [← hmap, covariance_map_fun (continuous_projection 4 A').aestronglyMeasurable
      (continuous_projection 4 B').aestronglyMeasurable hm.aemeasurable] at hAB
  have heA (X : GaugeConfig 2 L) : projection 4 A' (q X) = su2StapleObservable A (X e) :=
    (su2StapleObservable_eq_projection A ha11 ha10 (X e)).symm
  have heB (X : GaugeConfig 2 L) : projection 4 B' (q X) = su2StapleObservable B (X e) :=
    (su2StapleObservable_eq_projection B hb11 hb10 (X e)).symm
  norm_num at hAB
  exact ⟨by simpa only [heA] using hA, by simpa only [heA, heB, A', B'] using hAB⟩

end TruthMines.Core.MeasureTheory.GaugeTheory
