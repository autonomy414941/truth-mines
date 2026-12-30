/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.SubsonicExtremalHorizonCollarRigidity.HorizonMetricData
public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.PullbackCurvature5

/-!
# The existing Gaussian-null block inverse on the actual local chart

The angular block is the positive definite restriction proved above.
We reuse the already verified five-dimensional Gaussian-null matrix
and inverse, now on the genuine arbitrary-section normal charts.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open Filter Set Matrix Finset
open scoped ContDiff Topology

namespace TruthMines.Results.SubsonicExtremalHorizonCollarRigidity
namespace NormalChart4

variable {S : HorizonShell4} (c : NormalChart4 S)

local notation "GN" => TruthMines.Results.FiveDimDegenerateHawkingRigidity.gncBlockMat5
local notation "GNI" => TruthMines.Results.FiveDimDegenerateHawkingRigidity.gncBlockInvMat5

/-- Actual time-angular mixed metric components. -/
def mixedMetric (g : MetricField) (z : E) : Fin 3 → ℝ :=
  fun a => c.metric g z 0 (angularIndex a)

lemma angularMetric_symmetric {Ω δ : ℝ} {g : MetricField} {Γ : E4 → ℝ} {k : E4 → E4}
    (hg : SubsonicExtremalCollarVacuum S Ω g Γ k δ) {z : E}
    (hz : z ∈ c.spacetimeDomain) : (c.angularMetric g z).IsSymm := by
  ext i j
  exact congrFun (congrFun (c.metric_symmetric hg hz) (angularIndex i)) (angularIndex j)

lemma metric_eq_GN {Ω δ : ℝ} {g : MetricField} {Γ : E4 → ℝ} {k : E4 → E4}
    (hg : SubsonicExtremalCollarVacuum S Ω g Γ k δ) {z : E}
    (hz : z ∈ c.spacetimeDomain) :
    c.metric g z = GN (c.metric g z 0 0) (c.mixedMetric g z) (c.angularMetric g z) := by
  have hs (i j : I) : c.metric g z i j = c.metric g z j i :=
    congrFun (congrFun (c.metric_symmetric hg hz) j) i
  have hr (i : I) : c.metric g z 1 i = (e i) 0 := c.metric_radial_row hg hz i
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [TruthMines.Results.FiveDimDegenerateHawkingRigidity.gncBlockMat5,
      mixedMetric, angularMetric, angularIndex, Fin.isValue, Fin.zero_eta, Fin.mk_one,
      Fin.reduceFinMk, Fin.reduceEq]
  all_goals first
    | exact hr _
    | rw [hs _ 1, hr]; rfl
    | exact hs _ _
    | rfl

lemma metric_inverse_eq_GNI {Ω δ : ℝ} {g : MetricField} {Γ : E4 → ℝ} {k : E4 → E4}
    (hg : SubsonicExtremalCollarVacuum S Ω g Γ k δ) {z : E}
    (hz : z ∈ c.spacetimeDomain) :
    (c.metric g z)⁻¹ =
      GNI (c.metric g z 0 0) (c.mixedMetric g z) (c.angularMetric g z)⁻¹ := by
  nth_rw 1 [c.metric_eq_GN hg hz]
  exact TruthMines.Results.FiveDimDegenerateHawkingRigidity.gncBlockMat5_inv_eq _ _ _
    (c.angularMetric_symmetric hg hz) (isUnit_iff_ne_zero.mp
      (Matrix.isUnit_iff_isUnit_det.mp (c.angularMetric_posDef hg hz).isUnit))

lemma metric_inverse_horizon {Ω δ : ℝ} {g : MetricField} {Γ : E4 → ℝ} {k : E4 → E4}
    (hg : SubsonicExtremalCollarVacuum S Ω g Γ k δ) {z : E}
    (hz : z ∈ c.spacetimeDomain) (h0 : z 1 = 0) :
    (c.metric g z)⁻¹ = GNI 0 0 (c.angularMetric g z)⁻¹ := by
  have hb : c.mixedMetric g z = 0 := by
    funext a
    exact c.metric_horizon_time_angular hg hz h0 a
  rw [c.metric_inverse_eq_GNI hg hz, c.metric_horizon_time_time hg hz h0, hb]

lemma metric_inverse_radial_radial {Ω δ : ℝ} {g : MetricField} {Γ : E4 → ℝ} {k : E4 → E4}
    (hg : SubsonicExtremalCollarVacuum S Ω g Γ k δ) {z : E}
    (hz : z ∈ c.spacetimeDomain) :
    (c.metric g z)⁻¹ 1 1 = -c.metric g z 0 0 +
      ∑ a : Fin 3, c.mixedMetric g z a *
        ∑ b : Fin 3, (c.angularMetric g z)⁻¹ a b * c.mixedMetric g z b := by
  rw [c.metric_inverse_eq_GNI hg hz]
  rfl

lemma angularInverse_smooth {Ω δ : ℝ} {g : MetricField} {Γ : E4 → ℝ} {k : E4 → E4}
    (hg : SubsonicExtremalCollarVacuum S Ω g Γ k δ) (a b : Fin 3) :
    ContDiffOn ℝ ∞ (fun z => (c.angularMetric g z)⁻¹ a b) c.spacetimeDomain :=
  TruthMines.Core.Geometry.Lorentzian.Coordinate.smooth_inv
    (fun i j => c.metric_smooth hg (angularIndex i) (angularIndex j))
    (fun z hz => isUnit_iff_ne_zero.mp (Matrix.isUnit_iff_isUnit_det.mp
      (c.angularMetric_posDef hg hz).isUnit)) a b

/-- The radial inverse coefficient has a double zero at the actual
degenerate horizon. The first derivative uses the literal product
rule and zero initial mixed components. -/
lemma metric_inverse_radial_radial_deriv_zero {Ω δ : ℝ} {g : MetricField}
    {Γ : E4 → ℝ} {k : E4 → E4}
    (hg : SubsonicExtremalCollarVacuum S Ω g Γ k δ) {z : E}
    (hz : z ∈ c.spacetimeDomain) (h0 : z 1 = 0) :
    D 1 (fun y => (c.metric g y)⁻¹ 1 1) z = 0 := by
  let b := fun a : Fin 3 => fun y : E => c.mixedMetric g y a
  let A := fun a d : Fin 3 => fun y : E => (c.angularMetric g y)⁻¹ a d
  have hzero (a : Fin 3) : b a z = 0 := c.metric_horizon_time_angular hg hz h0 a
  have hb (a : Fin 3) : DifferentiableAt ℝ (b a) z :=
    ((c.metric_smooth hg 0 (angularIndex a)).contDiffAt
      (c.spacetimeDomain_open.mem_nhds hz)).differentiableAt (by simp)
  have hA (a d : Fin 3) : DifferentiableAt ℝ (A a d) z :=
    ((c.angularInverse_smooth hg a d).contDiffAt
      (c.spacetimeDomain_open.mem_nhds hz)).differentiableAt (by simp)
  have hF : DifferentiableAt ℝ (fun y => c.metric g y 0 0) z :=
    ((c.metric_smooth hg 0 0).contDiffAt
      (c.spacetimeDomain_open.mem_nhds hz)).differentiableAt (by simp)
  have he : (fun y => (c.metric g y)⁻¹ 1 1) =ᶠ[𝓝 z]
      (fun y => -c.metric g y 0 0 + ∑ a : Fin 3, b a y * ∑ d : Fin 3, A a d y * b d y) := by
    filter_upwards [c.spacetimeDomain_open.mem_nhds hz] with y hy
    exact c.metric_inverse_radial_radial hg hy
  have hd (a : Fin 3) : DifferentiableAt ℝ (fun y => ∑ d : Fin 3, A a d y * b d y) z :=
    DifferentiableAt.sum fun d _ => (hA a d).mul (hb d)
  have hd0 (a : Fin 3) : (∑ d : Fin 3, A a d z * b d z) = 0 := by
    simp [hzero]
  have hm (a : Fin 3) : HasFDerivAt (fun y => b a y * ∑ d : Fin 3, A a d y * b d y)
      (0 : E →L[ℝ] ℝ) z := by
    have h := (hb a).hasFDerivAt.mul (hd a).hasFDerivAt
    simpa only [hzero, hd0, zero_smul, add_zero] using h
  have hs : HasFDerivAt (fun y => ∑ a : Fin 3, b a y * ∑ d : Fin 3, A a d y * b d y)
      (0 : E →L[ℝ] ℝ) z := by
    simpa using HasFDerivAt.sum (s := Finset.univ) (fun a _ => hm a)
  have h := hF.hasFDerivAt.neg.add hs
  change D 1 (fun y => (c.metric g y)⁻¹ 1 1) z = 0
  unfold D TruthMines.Core.Geometry.Lorentzian.Coordinate.partialAlong
  rw [he.fderiv_eq, h.fderiv, add_zero, ContinuousLinearMap.neg_apply]
  exact neg_eq_zero.mpr (c.metric_horizon_radial_lapse_zero hg hz h0)

end NormalChart4
end TruthMines.Results.SubsonicExtremalHorizonCollarRigidity
