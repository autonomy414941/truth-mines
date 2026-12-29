module

public import TruthMines.Core.Probability.VonMisesFisherBessel
public import Mathlib.Probability.Moments.Tilted
public import TruthMines.Core.MeasureTheory.GaugeTheory.SU2WilsonHeatBath.RadialLaw

/-!
# The Wilson single-link law as the canonical von Mises–Fisher law

The quaternionic coordinate pushforward identifies the genuine normalized
Wilson single-link probability with the general spherical exponential tilt.
It supplies interoperability for the full density and covariance theorem;
the standard Creutz conditional law is Bazavov–Berg, hep-lat/0503006,
Eqs. (3)–(7).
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

/-- Linear trace coordinate used to match quaternion and sphere conventions. -/
private noncomputable def su2StapleObservable (A : Matrix (Fin 2) (Fin 2) ℂ)
    (g : SUN 2) : ℝ :=
  (g.1 * A).trace.re / 2

open TruthMines.Core.Probability.VonMisesFisher
open TruthMines.Core.MeasureTheory.SphereMeasure
local notation "E₄" => EuclideanSpace ℝ (Fin 4)
local notation "S₃" => Metric.sphere (0 : E₄) 1

/-- For a quaternionic matrix (whose second row is determined by the
first), the real vector representing its trace coordinate. The spatial
coordinates are negated in the fixed convention. -/
private noncomputable def su2StapleVector (A : Matrix (Fin 2) (Fin 2) ℂ) : E₄ :=
  WithLp.toLp 2 ![(A 0 0).re, -(A 0 1).im, -(A 0 1).re, -(A 0 0).im]

private theorem su2StapleObservable_eq_projection (A : Matrix (Fin 2) (Fin 2) ℂ)
    (h11 : A 1 1 = star (A 0 0)) (h10 : A 1 0 = -star (A 0 1)) (g : SUN 2) :
    su2StapleObservable A g = projection 4 (su2StapleVector A) (su2SphereCoordinate g) := by
  obtain ⟨g11, g10⟩ := su2_entries_conj g
  unfold su2StapleObservable projection
  rw [PiLp.inner_apply, Fin.sum_univ_four]
  simp [su2StapleVector, su2SphereCoordinate_apply, Matrix.trace_fin_two,
    Matrix.mul_apply, Fin.sum_univ_two, h11, h10, g11, g10, Complex.mul_re]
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

end TruthMines.Core.MeasureTheory.GaugeTheory
