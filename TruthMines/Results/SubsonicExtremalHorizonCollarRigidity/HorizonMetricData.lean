/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.SubsonicExtremalHorizonCollarRigidity.GaussianNullChart
public import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# Actual angular metric and initial Gaussian-null constraints

The positive angular block and the vanishing horizon time and mixed
components are derived from the frozen geometrical conditions in the
actual normal coordinates. The inverse matrix is the native matrix
inverse; the radius-zero lapse derivative is also the actual derivative
of the pulled-back metric.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open Filter Set Matrix Finset
open scoped ContDiff Topology

namespace TruthMines.Results.SubsonicExtremalHorizonCollarRigidity

/-- Insert the two zero null-coordinate components of an angular vector. -/
def angularLift (u : Fin 3 → ℝ) : E := embed4 0 (Fin.cases 0 u)

/-- The spatial angular coordinate index in the actual normal chart. -/
def angularIndex (a : Fin 3) : I := a.succ.succ

@[simp] lemma angularLift_zero (u : Fin 3 → ℝ) : angularLift u 0 = 0 := rfl
@[simp] lemma angularLift_one (u : Fin 3 → ℝ) : angularLift u 1 = 0 := rfl
@[simp] lemma angularLift_angular (u : Fin 3 → ℝ) (a : Fin 3) :
    angularLift u (angularIndex a) = u a := rfl

lemma angularLift_ne_zero {u : Fin 3 → ℝ} (hu : u ≠ 0) : angularLift u ≠ 0 := by
  intro h
  apply hu
  funext a
  exact congrFun h (angularIndex a)

namespace NormalChart4

variable {S : HorizonShell4} (c : NormalChart4 S)

lemma inverse_horizon {z : E} (hz : z ∈ c.spacetimeDomain) (h0 : z 1 = 0) :
    c.spacetimeInverse z ∈ S.horizon := by
  refine ⟨c.inverse_mem_shell hz, ?_⟩
  change S.r_fn (c.coord.symm (proj4 z)) = 0
  rw [c.inverse_radius hz]
  exact h0

lemma inverse_fderiv_angular {z : E} (hz : z ∈ c.spacetimeDomain) (u : E)
    (hu0 : u 0 = 0) (hu1 : u 1 = 0) :
    ∃ w : E4, fderiv ℝ c.spacetimeInverse z u = embed4 0 w ∧
      dot4 (S.gradR (proj4 (c.spacetimeInverse z))) w = 0 ∧
      (u ≠ 0 → w ≠ 0) := by
  let w := fderiv ℝ (c.coord.symm : E4 → E4) (proj4 z) (proj4 u)
  have hw : fderiv ℝ c.spacetimeInverse z u = embed4 0 w := by
    rw [c.spacetimeInverse_fderiv hz, hu0]
  refine ⟨w, hw, ?_, ?_⟩
  · change dot4 (S.gradR (c.coord.symm (proj4 z))) w = 0
    rw [c.inverse_fderiv_tangent hz]
    exact hu1
  · intro hne hw0
    apply hne
    apply c.spacetimeInverse_fderiv_injective hz
    rw [hw, hw0, embed4_zero_zero, map_zero]

lemma jacobian_spacetimeInverse_mulVec {z : E} (hz : z ∈ c.spacetimeDomain) (u : E) :
    (TruthMines.Core.Geometry.Lorentzian.Coordinate.jacobian e
      (fun i : I => (ContinuousLinearMap.proj i : E →L[ℝ] ℝ)) c.spacetimeInverse z) *ᵥ u =
      fderiv ℝ c.spacetimeInverse z u := by
  funext i
  calc
    _ = ∑ j : I, u j * fderiv ℝ c.spacetimeInverse z (e j) i := by
      simp only [Matrix.mulVec, dotProduct, c.jacobian_spacetimeInverse hz]
      apply Finset.sum_congr rfl
      intro j _
      ring
    _ = fderiv ℝ c.spacetimeInverse z (∑ j : I, u j • e j) i := by
      simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    _ = _ := by rw [sum_e]

lemma metric_form_eq (g : MetricField) {z : E} (hz : z ∈ c.spacetimeDomain) (u v : E) :
    form (c.metric g z) u v = form (g (c.spacetimeInverse z))
      (fderiv ℝ c.spacetimeInverse z u) (fderiv ℝ c.spacetimeInverse z v) := by
  rw [form_eq_dotProduct, form_eq_dotProduct, c.metric_eq_pullback_matrix g hz,
    ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
    Matrix.vecMul_transpose, c.jacobian_spacetimeInverse_mulVec hz,
    c.jacobian_spacetimeInverse_mulVec hz]

/-- Literal restriction of the pulled-back metric to the three
angular coordinates. -/
def angularMetric (g : MetricField) (z : E) : Matrix (Fin 3) (Fin 3) ℝ :=
  fun a b => c.metric g z (angularIndex a) (angularIndex b)

lemma angularMetric_form (g : MetricField) (z : E) (u v : Fin 3 → ℝ) :
    form (c.metric g z) (angularLift u) (angularLift v) =
      u ⬝ᵥ (c.angularMetric g z *ᵥ v) := by
  simp only [form, angularMetric, dotProduct, Matrix.mulVec, Fin.sum_univ_five,
    Fin.sum_univ_three, show (2 : I) = angularIndex 0 from rfl,
    show (3 : I) = angularIndex 1 from rfl, show (4 : I) = angularIndex 2 from rfl,
    angularLift_zero, angularLift_one, angularLift_angular, mul_zero, zero_mul, zero_add, add_zero]
  ring

theorem angularMetric_posDef {Ω : ℝ} {g : MetricField}
    (hg : GaussianNullVacuumData4 S Ω g) {z : E}
    (hz : z ∈ c.spacetimeDomain) : (c.angularMetric g z).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨?_, ?_⟩
  · ext i j
    have hs := congrFun (congrFun (c.metric_symmetric hg hz) (angularIndex i)) (angularIndex j)
    simpa [Matrix.conjTranspose_apply, angularMetric] using hs
  · intro u hu
    obtain ⟨w, hw, ht, hn⟩ := c.inverse_fderiv_angular hz (angularLift u) (angularLift_zero u) (angularLift_one u)
    have hpos := hg.section_spacelike _ (c.spacetimeInverse_mapsTo hz) w ht (hn (angularLift_ne_zero hu))
    rw [← hw, ← c.metric_form_eq g hz, c.angularMetric_form] at hpos
    simpa only [star_trivial] using hpos

lemma metric_time_time {z : E} (hz : z ∈ c.spacetimeDomain) (g : MetricField) :
    c.metric g z 0 0 = g (c.spacetimeInverse z) 0 0 := by
  unfold metric
  rw [c.spacetimeInverse_fderiv_time hz, form_basis]

lemma metric_horizon_time_time {Ω : ℝ} {g : MetricField}
    (hg : GaussianNullVacuumData4 S Ω g) {z : E}
    (hz : z ∈ c.spacetimeDomain) (h0 : z 1 = 0) :
    c.metric g z 0 0 = 0 := by
  rw [c.metric_time_time hz]
  exact hg.horizon_null _ (c.inverse_horizon hz h0)

lemma metric_horizon_time_angular {Ω : ℝ} {g : MetricField}
    (hg : GaussianNullVacuumData4 S Ω g) {z : E}
    (hz : z ∈ c.spacetimeDomain) (h0 : z 1 = 0) (a : Fin 3) :
    c.metric g z 0 (angularIndex a) = 0 := by
  have h0' : e (angularIndex a) 0 = 0 := by simp [e, angularIndex]
  have h1' : e (angularIndex a) 1 = 0 := by
    fin_cases a <;> simp [e, angularIndex]
  obtain ⟨w, hw, ht, _⟩ := c.inverse_fderiv_angular hz (e (angularIndex a)) h0' h1'
  unfold metric
  rw [c.spacetimeInverse_fderiv_time hz, hw]
  exact hg.horizon_orthog _ (c.inverse_horizon hz h0) w ht

theorem metric_radial_time_time_deriv {Ω : ℝ} {g : MetricField}
    (hg : GaussianNullVacuumData4 S Ω g) {z : E}
    (hz : z ∈ c.spacetimeDomain) :
    D 1 (fun y => c.metric g y 0 0) z =
      S.radialDeriv (fun y => g y 0 0) (c.spacetimeInverse z) := by
  have he : (fun y => c.metric g y 0 0) =ᶠ[𝓝 z] (fun y => g (c.spacetimeInverse y) 0 0) := by
    filter_upwards [c.spacetimeDomain_open.mem_nhds hz] with y hy
    exact c.metric_time_time hy g
  have hF := (c.spacetimeInverse_smooth.contDiffAt (c.spacetimeDomain_open.mem_nhds hz)).differentiableAt
    (by simp)
  have hg' := ((hg.smooth 0 0).contDiffAt ((S.collar_isOpen S.r₀).mem_nhds
    (c.spacetimeInverse_mapsTo hz))).differentiableAt (by simp)
  unfold D TruthMines.Core.Geometry.Lorentzian.Coordinate.partialAlong
  rw [he.fderiv_eq, S.radialDeriv_eq_fderiv]
  have h := (fderiv_comp z hg' hF)
  change fderiv ℝ (fun y => g (c.spacetimeInverse y) 0 0) z =
    (fderiv ℝ (fun y => g y 0 0) (c.spacetimeInverse z)).comp
      (fderiv ℝ c.spacetimeInverse z) at h
  rw [h, ContinuousLinearMap.comp_apply, c.spacetimeInverse_fderiv_radial hz]

theorem metric_horizon_radial_lapse_zero {Ω : ℝ} {g : MetricField}
    (hg : GaussianNullVacuumData4 S Ω g) {z : E}
    (hz : z ∈ c.spacetimeDomain) (h0 : z 1 = 0) :
    D 1 (fun y => c.metric g y 0 0) z = 0 := by
  rw [c.metric_radial_time_time_deriv hg hz]
  exact hg.zero_surface_gravity _ (c.inverse_horizon hz h0)

/-- Literal initial inverse row: the Gaussian-null radial row of the
metric is the first standard covector, so the inverse sends it back
to the radial vector. -/
lemma metric_inverse_time_column {Ω : ℝ} {g : MetricField}
    (hg : GaussianNullVacuumData4 S Ω g) {z : E}
    (hz : z ∈ c.spacetimeDomain) : (c.metric g z)⁻¹ *ᵥ e 0 = e 1 := by
  have hG : (c.metric g z) *ᵥ e 1 = e 0 := by
    funext i
    have hs : c.metric g z i 1 = c.metric g z 1 i :=
      congrFun (congrFun (c.metric_symmetric hg hz) 1) i
    simp only [Matrix.mulVec, dotProduct, e, Pi.single_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rw [hs]
    rw [c.metric_radial_row hg hz]
    by_cases hi : i = 0
    · subst i
      rfl
    · simp [e, hi, Ne.symm hi]
  rw [← hG, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr
    (c.metric_det_ne_zero hg hz)), Matrix.one_mulVec]

end NormalChart4
end TruthMines.Results.SubsonicExtremalHorizonCollarRigidity
