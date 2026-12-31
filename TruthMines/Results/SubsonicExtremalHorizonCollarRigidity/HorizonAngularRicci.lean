/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.SubsonicExtremalHorizonCollarRigidity.HorizonInvariantCalculus

/-!
# Angular horizon Ricci equation and its periodic radial-jet consequence

In the genuine normal chart the angular metric is positive definite.
Its connection and curvature use the actual angular coordinate
partials in the chart, not a comparison metric. The affine
Gaussian-null identities reduce the spacetime angular Ricci equation
to the intrinsic angular Ricci term, the symmetric covariant twist
derivative, the quadratic twist term, and the mixed generator-radial
derivative of the angular metric.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open Filter Set Matrix Finset
open scoped ContDiff Topology

namespace TruthMines.Results.SubsonicExtremalHorizonCollarRigidity
namespace NormalChart4

open TruthMines.Core.Geometry.Lorentzian

variable {S : HorizonShell4} (c : NormalChart4 S)

/-- The literal angular coordinate derivatives in the normal chart. -/
def angularD (a : Fin 3) : (E → ℝ) → E → ℝ := D (angularIndex a)

/-- Exact induced angular connection, computed at fixed null coordinates. -/
def angularConnection (g : MetricField) :=
  Coordinate.christoffel angularD (c.angularMetric g)

def angularRicci (g : MetricField) :=
  Coordinate.ricci (Coordinate.riemann angularD (c.angularConnection g))

/-- Literal radial twist jet in the derived normal chart. -/
def horizonTwist (g : MetricField) (a : Fin 3) : E → ℝ :=
  D 1 (fun z => c.metric g z 0 (angularIndex a))

def angularHorizonSource (g : MetricField) (z : E) (a b : Fin 3) : ℝ :=
  c.angularRicci g z a b +
    (1 / 2 : ℝ) * (angularD a (c.horizonTwist g b) z + angularD b (c.horizonTwist g a) z) -
    (∑ d : Fin 3, c.angularConnection g z d a b * c.horizonTwist g d z) -
    (1 / 2 : ℝ) * c.horizonTwist g a z * c.horizonTwist g b z

lemma angularConnection_smooth {Ω : ℝ} {g : MetricField}
    (hg : GaussianNullVacuumData4 S Ω g) (a i j : Fin 3) :
    ContDiffOn ℝ ∞ (fun z => c.angularConnection g z a i j) c.spacetimeDomain :=
  Coordinate.smooth_christoffel (fun a : Fin 3 => e (angularIndex a)) c.spacetimeDomain_open
    (fun i j => c.metric_smooth hg (angularIndex i) (angularIndex j))
    (fun _ hz => isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp
      (c.angularMetric_posDef hg hz).isUnit)) a i j

lemma horizonTwist_smooth {Ω : ℝ} {g : MetricField} (hg : GaussianNullVacuumData4 S Ω g)
    (a : Fin 3) : ContDiffOn ℝ ∞ (c.horizonTwist g a) c.spacetimeDomain :=
  D_smooth c.spacetimeDomain_open (c.metric_smooth hg 0 (angularIndex a)) 1

lemma angularIndex_ne_radial (a : Fin 3) : angularIndex a ≠ 1 := by fin_cases a <;> decide

lemma horizon_connection_angular_eq {Ω : ℝ} {g : MetricField}
    (hg : GaussianNullVacuumData4 S Ω g) {z : E}
    (hz : z ∈ c.spacetimeDomain) (h0 : z 1 = 0) (a b d : Fin 3) :
    c.Γc g z (angularIndex a) (angularIndex b) (angularIndex d) =
      c.angularConnection g z a b d := by
  have hI0 : (c.metric g z)⁻¹ (angularIndex a) 0 = 0 := by
    rw [c.metric_inverse_horizon hg hz h0]
    fin_cases a <;> rfl
  have hI1 : (c.metric g z)⁻¹ (angularIndex a) 1 = 0 := by
    rw [c.metric_inverse_horizon hg hz h0]
    fin_cases a <;> simp [TruthMines.Results.FiveDimDegenerateHawkingRigidity.gncBlockInvMat5,
      angularIndex]
  have hI (i : Fin 3) : (c.metric g z)⁻¹ (angularIndex a) (angularIndex i) =
      (c.angularMetric g z)⁻¹ a i := by
    rw [c.metric_inverse_horizon hg hz h0]
    fin_cases a <;> fin_cases i <;> rfl
  unfold Γc angularConnection Coordinate.christoffel angularD angularMetric
  rw [Fin.sum_univ_five, Fin.sum_univ_three]
  rw [show (2 : I) = angularIndex 0 from rfl, show (3 : I) = angularIndex 1 from rfl,
    show (4 : I) = angularIndex 2 from rfl]
  simp only [hI0, hI1, zero_mul, zero_add, hI]
  rfl

lemma horizon_connection_radial_mixed_eq {Ω : ℝ} {g : MetricField}
    (hg : GaussianNullVacuumData4 S Ω g) {z : E}
    (hz : z ∈ c.spacetimeDomain) (h0 : z 1 = 0) (a : Fin 3) :
    c.Γc g z 1 (angularIndex a) 1 = (1 / 2 : ℝ) * c.horizonTwist g a z := by
  unfold Γc Coordinate.christoffel horizonTwist
  rw [Fin.sum_univ_five]
  simp only [c.horizon_inverse_radial_row hg hz h0, e, Pi.single_apply, Fin.isValue,
    Fin.reduceEq, ite_true, ite_false, one_mul, zero_mul, zero_add, add_zero,
    (c.metric_radial_deriv_zero hg hz (angularIndex a) 0).1,
    (c.metric_radial_deriv_zero hg hz 0 (angularIndex a)).2,
    c.metric_deriv_symm hg hz 1 (angularIndex a) 0, sub_zero]

lemma horizon_angular_trace_eq {Ω : ℝ} {g : MetricField}
    (hg : GaussianNullVacuumData4 S Ω g) {z : E}
    (hz : z ∈ c.spacetimeDomain) (h0 : z 1 = 0) (a : Fin 3) :
    (∑ i : I, c.Γc g z i i (angularIndex a)) =
      ∑ d : Fin 3, c.angularConnection g z d d a := by
  rw [Fin.sum_univ_five, Fin.sum_univ_three]
  rw [show (2 : I) = angularIndex 0 from rfl, show (3 : I) = angularIndex 1 from rfl,
    show (4 : I) = angularIndex 2 from rfl]
  rw [c.connection_upper_time_eq_radial hg hz 0 (angularIndex a),
    c.connection_symm_lower hg hz 1 1 (angularIndex a), c.horizon_connection_radial_mixed_eq hg hz h0 a]
  simp only [c.horizon_connection_angular_eq hg hz h0, horizonTwist]
  ring

/-- First radial derivative of the radial-angular inverse coefficient,
using the already verified block inverse formula. -/
lemma horizon_radial_inverse_mixed_deriv {Ω : ℝ} {g : MetricField}
    (hg : GaussianNullVacuumData4 S Ω g) {z : E}
    (hz : z ∈ c.spacetimeDomain) (h0 : z 1 = 0) (a : Fin 3) :
    D 1 (fun y => (c.metric g y)⁻¹ 1 (angularIndex a)) z =
      -(∑ d : Fin 3, c.horizonTwist g d z * (c.angularMetric g z)⁻¹ d a) := by
  let b := fun d : Fin 3 => fun y : E => c.mixedMetric g y d
  let A := fun d : Fin 3 => fun y : E => (c.angularMetric g y)⁻¹ d a
  have he : (fun y => (c.metric g y)⁻¹ 1 (angularIndex a)) =ᶠ[𝓝 z]
      fun y => -(∑ d : Fin 3, b d y * A d y) := by
    filter_upwards [c.spacetimeDomain_open.mem_nhds hz] with y hy
    rw [c.metric_inverse_eq_GNI hg hy]
    fin_cases a <;> rfl
  have hb (d : Fin 3) : DifferentiableAt ℝ (b d) z :=
    ((c.metric_smooth hg 0 (angularIndex d)).contDiffAt
      (c.spacetimeDomain_open.mem_nhds hz)).differentiableAt (by simp)
  have hA (d : Fin 3) : DifferentiableAt ℝ (A d) z :=
    ((c.angularInverse_smooth hg d a).contDiffAt
      (c.spacetimeDomain_open.mem_nhds hz)).differentiableAt (by simp)
  have hzero (d : Fin 3) : b d z = 0 := c.metric_horizon_time_angular hg hz h0 d
  have hd (d : Fin 3) : D 1 (b d) z = c.horizonTwist g d z := rfl
  have hs : D 1 (fun y => ∑ d : Fin 3, b d y * A d y) z =
      ∑ d : Fin 3, c.horizonTwist g d z * A d z := by
    change Coordinate.partialAlong e 1 (fun y => ∑ d : Fin 3, b d y * A d y) z = _
    rw [Coordinate.partialAlong_sum e Finset.univ (fun d _ => (hb d).fun_mul (hA d))]
    simp_rw [Coordinate.partialAlong_mul e (hb _) (hA _)]
    change (∑ d : Fin 3, (D 1 (b d) z * A d z + b d z * D 1 (A d) z)) = _
    simp only [hd, hzero, zero_mul, add_zero]
  rw [D_congr_nhds he]
  unfold D Coordinate.partialAlong
  rw [fderiv_fun_neg, _root_.neg_apply]
  exact congrArg Neg.neg hs

/-- Radial derivative of the upper-radial angular connection at the
radius-zero horizon. All contributions from the radial inverse
coefficient vanish to the required order. -/
lemma horizon_radial_deriv_angular_connection {Ω : ℝ} {g : MetricField}
    (hg : GaussianNullVacuumData4 S Ω g) (hΩ : Ω ≠ 0)
    {z : E} (hz : z ∈ c.spacetimeDomain) (h0 : z 1 = 0) (a b : Fin 3) :
    D 1 (fun y => c.Γc g y 1 (angularIndex a) (angularIndex b)) z =
      (1 / 2 : ℝ) * (angularD a (c.horizonTwist g b) z +
        angularD b (c.horizonTwist g a) z -
        D 0 (D 1 (fun y => c.metric g y (angularIndex a) (angularIndex b))) z) -
      ∑ d : Fin 3, c.angularConnection g z d a b * c.horizonTwist g d z := by
  let A := angularIndex a
  let B := angularIndex b
  let F := fun i : I => fun y : E =>
    D A (fun x => c.metric g x B i) y +
      D B (fun x => c.metric g x A i) y - D i (fun x => c.metric g x A B) y
  let M := fun i : I => fun y : E => (c.metric g y)⁻¹ 1 i
  let T := angularD a (c.horizonTwist g b) z + angularD b (c.horizonTwist g a) z -
    D 0 (D 1 (fun y => c.metric g y A B)) z
  let C := ∑ d : Fin 3, c.angularConnection g z d a b * c.horizonTwist g d z
  have hA : A ≠ 1 := angularIndex_ne_radial a
  have hB : B ≠ 1 := angularIndex_ne_radial b
  have hF0 : F 0 z = 0 := by
    have hq : D 0 (fun y => c.metric g y A B) z = 0 :=
      congrFun (congrFun (c.angularTimeDerivative_horizon_zero hg hΩ hz h0) a) b
    have hAB : D A (fun y => c.metric g y 0 B) z = 0 :=
      (c.metric_horizon_time_tangent_deriv_zero hg hz h0 hA).2 b
    have hBA : D B (fun y => c.metric g y 0 A) z = 0 :=
      (c.metric_horizon_time_tangent_deriv_zero hg hz h0 hB).2 a
    simp [F, c.metric_deriv_symm hg hz A B 0, c.metric_deriv_symm hg hz B A 0, hq, hAB, hBA]
  have hGsm (i j l : I) : ContDiffOn ℝ ∞ (D i (fun y => c.metric g y j l)) c.spacetimeDomain :=
    D_smooth c.spacetimeDomain_open (c.metric_smooth hg j l) i
  have hGd (i j l : I) : DifferentiableAt ℝ (D i (fun y => c.metric g y j l)) z :=
    ((hGsm i j l).contDiffAt (c.spacetimeDomain_open.mem_nhds hz)).differentiableAt (by simp)
  have hF (i : I) : ContDiffOn ℝ ∞ (F i) c.spacetimeDomain :=
    ((hGsm A B i).add (hGsm B A i)).sub (hGsm i A B)
  have hM (i : I) : ContDiffOn ℝ ∞ (M i) c.spacetimeDomain :=
    Coordinate.smooth_inv (c.metric_smooth hg) (fun _ hx => c.metric_det_ne_zero hg hx) 1 i
  have hDF (i : I) : DifferentiableAt ℝ (F i) z :=
    ((hF i).contDiffAt (c.spacetimeDomain_open.mem_nhds hz)).differentiableAt (by simp)
  have hDM (i : I) : DifferentiableAt ℝ (M i) z :=
    ((hM i).contDiffAt (c.spacetimeDomain_open.mem_nhds hz)).differentiableAt (by simp)
  have hDF0 : D 1 (F 0) z = T := by
    have he0 : (D A (fun y => c.metric g y B 0)) =ᶠ[𝓝 z]
        (D A (fun y => c.metric g y 0 B)) := by
      filter_upwards [c.spacetimeDomain_open.mem_nhds hz] with y hy
      exact c.metric_deriv_symm hg hy A B 0
    have he1 : (D B (fun y => c.metric g y A 0)) =ᶠ[𝓝 z]
        (D B (fun y => c.metric g y 0 A)) := by
      filter_upwards [c.spacetimeDomain_open.mem_nhds hz] with y hy
      exact c.metric_deriv_symm hg hy B A 0
    have he : F 0 =ᶠ[𝓝 z] fun y => D A (fun x => c.metric g x 0 B) y +
        D B (fun x => c.metric g x 0 A) y - D 0 (fun x => c.metric g x A B) y := by
      filter_upwards [he0, he1] with y h0' h1'
      simp only [F, h0', h1']
    rw [D_congr_nhds he]
    change Coordinate.partialAlong e 1 (fun y => D A (fun x => c.metric g x 0 B) y +
        D B (fun x => c.metric g x 0 A) y - D 0 (fun x => c.metric g x A B) y) z = T
    rw [Coordinate.partialAlong_sub e ((hGd A 0 B).fun_add (hGd B 0 A)) (hGd 0 A B),
      Coordinate.partialAlong_add e (hGd A 0 B) (hGd B 0 A)]
    change D 1 (D A (fun x => c.metric g x 0 B)) z +
      D 1 (D B (fun x => c.metric g x 0 A)) z -
      D 1 (D 0 (fun x => c.metric g x A B)) z = T
    rw [D_commute c.spacetimeDomain_open (c.metric_smooth hg 0 B) hz 1 A,
      D_commute c.spacetimeDomain_open (c.metric_smooth hg 0 A) hz 1 B,
      D_commute c.spacetimeDomain_open (c.metric_smooth hg A B) hz 1 0]
    rfl
  have hDM1 : D 1 (M 1) z = 0 := c.metric_inverse_radial_radial_deriv_zero hg hz h0
  have hMz (i : I) : M i z = (e i) 0 := c.horizon_inverse_radial_row hg hz h0 i
  have hDMa (d : Fin 3) : D 1 (M (angularIndex d)) z =
      -(∑ l : Fin 3, c.horizonTwist g l z * (c.angularMetric g z)⁻¹ l d) :=
    c.horizon_radial_inverse_mixed_deriv hg hz h0 d
  have hsumA : (∑ d : Fin 3, D 1 (M (angularIndex d)) z * F (angularIndex d) z) =
      -(2 : ℝ) * C := by
    simp_rw [hDMa]
    unfold C angularConnection Coordinate.christoffel angularD angularMetric F
    simp only [Fin.sum_univ_three]
    ring
  have hsum : D 1 (fun y => ∑ i : I, M i y * F i y) z = T - 2 * C := by
    change Coordinate.partialAlong e 1 (fun y => ∑ i : I, M i y * F i y) z = _
    rw [Coordinate.partialAlong_sum e Finset.univ (fun i _ => (hDM i).fun_mul (hDF i))]
    simp_rw [Coordinate.partialAlong_mul e (hDM _) (hDF _)]
    change (∑ i : I, (D 1 (M i) z * F i z + M i z * D 1 (F i) z)) = _
    rw [Finset.sum_add_distrib]
    have hfirst : (∑ i : I, D 1 (M i) z * F i z) = -2 * C := by
      rw [Fin.sum_univ_five, show (2 : I) = angularIndex 0 from rfl,
        show (3 : I) = angularIndex 1 from rfl, show (4 : I) = angularIndex 2 from rfl]
      simp only [hF0, hDM1, mul_zero, zero_mul, zero_add]
      simpa only [Fin.sum_univ_three] using hsumA
    have hsecond : (∑ i : I, M i z * D 1 (F i) z) = T := by
      rw [Fin.sum_univ_five]
      simp [hMz, e, hDF0]
    rw [hfirst, hsecond]
    ring
  have hs : DifferentiableAt ℝ (fun y => ∑ i : I, M i y * F i y) z :=
    DifferentiableAt.fun_sum fun i _ => (hDM i).fun_mul (hDF i)
  change D 1 (fun y => (1 / 2 : ℝ) * ∑ i : I, M i y * F i y) z = (1 / 2 : ℝ) * T - C
  change Coordinate.partialAlong e 1 (fun y => (1 / 2 : ℝ) * ∑ i : I, M i y * F i y) z = _
  rw [Coordinate.partialAlong_mul e (differentiableAt_const _) hs, Coordinate.partialAlong_const]
  change 0 * (∑ i : I, M i z * F i z) + (1 / 2 : ℝ) * D 1 (fun y => ∑ i : I, M i y * F i y) z = _
  rw [hsum]
  ring

theorem D_tangent_congr {U : Set E} (hU : IsOpen U)
    {f g : E → ℝ} (hf : ContDiffOn ℝ ∞ f U) (hg : ContDiffOn ℝ ∞ g U)
    (he : ∀ x ∈ U, x 1 = 0 → f x = g x) {z : E} (hz : z ∈ U) (h0 : z 1 = 0)
    {i : I} (hi : i ≠ 1) : D i f z = D i g z := by
  have hd := D_tangent_zero hU (hf.sub hg) (fun x hx hx0 => sub_eq_zero.mpr (he x hx hx0)) hz h0 hi
  have hf' := (hf.contDiffAt (hU.mem_nhds hz)).differentiableAt (by simp)
  have hg' := (hg.contDiffAt (hU.mem_nhds hz)).differentiableAt (by simp)
  change Coordinate.partialAlong e i (fun y => f y - g y) z = 0 at hd
  rw [Coordinate.partialAlong_sub e hf' hg'] at hd
  exact sub_eq_zero.mp hd

/-- The angular vacuum equations at radius zero, with the actual
induced angular Ricci tensor and twist, give the generator derivative
of the first radial angular jet. -/
theorem horizon_angular_Ricci_eq {Ω : ℝ} {g : MetricField}
    (hg : GaussianNullVacuumData4 S Ω g) (hΩ : Ω ≠ 0)
    {z : E} (hz : z ∈ c.spacetimeDomain) (h0 : z 1 = 0) (a b : Fin 3) :
    D 0 (D 1 (fun y => c.metric g y (angularIndex b) (angularIndex a))) z =
      c.angularHorizonSource g z a b := by
  let A := angularIndex a
  let B := angularIndex b
  let P := D 0 (D 1 (fun y => c.metric g y B A)) z
  let T := angularD a (c.horizonTwist g b) z + angularD b (c.horizonTwist g a) z
  let C := ∑ d : Fin 3, c.angularConnection g z d a b * c.horizonTwist g d z
  let J := fun d : Fin 3 => angularD d (fun y => c.angularConnection g y d b a) z
  let L := fun d : Fin 3 => angularD b (fun y => c.angularConnection g y d d a) z
  let P1 := ∑ d : Fin 3, ∑ l : Fin 3, c.angularConnection g z d d l * c.angularConnection g z l b a
  let P2 := ∑ d : Fin 3, ∑ l : Fin 3, c.angularConnection g z d b l * c.angularConnection g z l d a
  have hB : B ≠ 1 := angularIndex_ne_radial b
  have hSymm_ang (d : Fin 3) :
      c.angularConnection g z d b a = c.angularConnection g z d a b :=
    Coordinate.christoffel_symm (fun i : Fin 3 => e (angularIndex i)) c.spacetimeDomain_open
      (fun _ h => c.angularMetric_symmetric hg h) hz d b a
  have hd0 : D 0 (fun y => c.Γc g y 0 B A) z = -(1 / 2 : ℝ) * P := by
    have he : (fun y => c.Γc g y 0 B A) =ᶠ[𝓝 z]
        fun y => -(1 / 2 : ℝ) * D 1 (fun x => c.metric g x B A) y := by
      filter_upwards [c.spacetimeDomain_open.mem_nhds hz] with y hy
      exact c.connection_upper_time_eq_radial hg hy B A
    rw [D_congr_nhds he]
    have hd := ((D_smooth c.spacetimeDomain_open (c.metric_smooth hg B A) 1).contDiffAt
      (c.spacetimeDomain_open.mem_nhds hz)).differentiableAt (by simp)
    change Coordinate.partialAlong e 0 (fun y => -(1 / 2 : ℝ) *
      D 1 (fun x => c.metric g x B A) y) z = _
    rw [Coordinate.partialAlong_mul e (differentiableAt_const _) hd, Coordinate.partialAlong_const,
      zero_mul, zero_add]
    rfl
  have hd1 : D 1 (fun y => c.Γc g y 1 B A) z = (1 / 2 : ℝ) * (T - P) - C := by
    have h := c.horizon_radial_deriv_angular_connection hg hΩ hz h0 b a
    simp_rw [hSymm_ang] at h
    simpa only [T, P, C, add_comm] using h
  have hdA (d : Fin 3) : D (angularIndex d) (fun y => c.Γc g y (angularIndex d) B A) z = J d :=
    D_tangent_congr c.spacetimeDomain_open (c.connection_smooth hg (angularIndex d) B A)
      (c.angularConnection_smooth hg d b a)
      (fun _ hy h => c.horizon_connection_angular_eq hg hy h d b a) hz h0
      (angularIndex_ne_radial d)
  have hDsum : (∑ i : I, D i (fun y => c.Γc g y i B A) z) =
      -(1 / 2 : ℝ) * P + ((1 / 2 : ℝ) * (T - P) - C) + ∑ d : Fin 3, J d := by
    rw [Fin.sum_univ_five, Fin.sum_univ_three, show (2 : I) = angularIndex 0 from rfl,
      show (3 : I) = angularIndex 1 from rfl, show (4 : I) = angularIndex 2 from rfl,
      hd0, hd1, hdA 0, hdA 1, hdA 2]
    ring
  have htraceD : (∑ i : I, D B (fun y => c.Γc g y i i A) z) = ∑ d : Fin 3, L d := by
    have hs1 : ContDiffOn ℝ ∞ (fun y => ∑ i : I, c.Γc g y i i A) c.spacetimeDomain :=
      ContDiffOn.sum fun i _ => c.connection_smooth hg i i A
    have hs2 : ContDiffOn ℝ ∞ (fun y => ∑ i : Fin 3, c.angularConnection g y i i a)
        c.spacetimeDomain :=
      ContDiffOn.sum fun i _ => c.angularConnection_smooth hg i i a
    have h := D_tangent_congr c.spacetimeDomain_open hs1 hs2
      (fun _ hy hr => c.horizon_angular_trace_eq hg hy hr a) hz h0 hB
    change Coordinate.partialAlong e B (fun y => ∑ i : I, c.Γc g y i i A) z =
      Coordinate.partialAlong e B (fun y => ∑ i : Fin 3, c.angularConnection g y i i a) z at h
    rw [Coordinate.partialAlong_sum e Finset.univ (fun i _ =>
      ((c.connection_smooth hg i i A).contDiffAt (c.spacetimeDomain_open.mem_nhds hz)).differentiableAt (by simp))] at h
    rw [Coordinate.partialAlong_sum e Finset.univ (fun i _ =>
      ((c.angularConnection_smooth hg i i a).contDiffAt (c.spacetimeDomain_open.mem_nhds hz)).differentiableAt (by simp))] at h
    exact h
  have hprod1 : (∑ i : I, ∑ j : I, c.Γc g z i i j * c.Γc g z j B A) = P1 := by
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_mul]
    rw [Fin.sum_univ_five, show (2 : I) = angularIndex 0 from rfl,
      show (3 : I) = angularIndex 1 from rfl, show (4 : I) = angularIndex 2 from rfl]
    rw [show (∑ i : I, c.Γc g z i i 0) = c.generatorExpansion g z from rfl]
    simp only [A, B, c.horizon_expansion_zero hg hΩ hz h0,
      c.horizon_connection_radial_angular_zero hg hΩ hz h0,
      zero_mul, mul_zero, zero_add, c.horizon_angular_trace_eq hg hz h0,
      c.horizon_connection_angular_eq hg hz h0]
    unfold P1
    rw [Finset.sum_comm, Fin.sum_univ_three]
    simp_rw [← Finset.sum_mul]
    simp only [Fin.sum_univ_three]
  have hprod2 : (∑ i : I, ∑ j : I, c.Γc g z i B j * c.Γc g z j i A) =
      (1 / 2 : ℝ) * c.horizonTwist g a z * c.horizonTwist g b z + P2 := by
    have h1 (d : Fin 3) : c.Γc g z 1 1 (angularIndex d) =
        (1 / 2 : ℝ) * c.horizonTwist g d z := by
      rw [c.connection_symm_lower hg hz 1 1 (angularIndex d),
        c.horizon_connection_radial_mixed_eq hg hz h0]
    have h2 (d : Fin 3) : c.Γc g z 0 0 (angularIndex d) =
        -(1 / 2 : ℝ) * c.horizonTwist g d z := by
      rw [c.connection_upper_time_eq_radial hg hz]
      rfl
    have h3 (d : Fin 3) : c.Γc g z 0 (angularIndex d) 0 =
        -(1 / 2 : ℝ) * c.horizonTwist g d z := by
      rw [c.connection_symm_lower hg hz 0 (angularIndex d) 0, h2]
    have h4 (i j : Fin 3) : c.Γc g z (angularIndex i) (angularIndex j) 0 = 0 := by
      rw [c.connection_symm_lower hg hz (angularIndex i) (angularIndex j) 0]
      exact c.horizon_connection_angular_time_zero hg hΩ hz h0 i j
    have h5 (d : Fin 3) : c.Γc g z 1 (angularIndex d) 0 = 0 := by
      rw [c.connection_symm_lower hg hz 1 (angularIndex d) 0]
      exact c.horizon_connection_radial_time_zero hg hz h0 (angularIndex d)
    have h6 (d : Fin 3) : c.Γc g z 0 1 (angularIndex d) = 0 := by
      rw [c.connection_symm_lower hg hz 0 1 (angularIndex d)]
      exact c.horizon_connection_time_radial_zero hg hz (angularIndex d)
    rw [Fin.sum_univ_five]
    simp_rw [Fin.sum_univ_five]
    rw [show (2 : I) = angularIndex 0 from rfl, show (3 : I) = angularIndex 1 from rfl,
      show (4 : I) = angularIndex 2 from rfl]
    simp only [A, B, h1, h2, h3, h4, h5, h6, c.horizon_connection_time_radial_zero hg hz,
      c.horizon_connection_radial_time_zero hg hz h0, c.horizon_connection_radial_angular_zero hg hΩ hz h0,
      c.horizon_connection_angular_time_zero hg hΩ hz h0,
      c.horizon_connection_radial_mixed_eq hg hz h0, c.horizon_connection_angular_eq hg hz h0,
      zero_mul, mul_zero, zero_add, add_zero]
    unfold P2
    simp only [Fin.sum_univ_three]
    ring
  have hRic : c.angularRicci g z a b = (∑ d : Fin 3, J d) - (∑ d : Fin 3, L d) + P1 - P2 := by
    unfold angularRicci Coordinate.ricci Coordinate.riemann J L P1 P2
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
    ring
  have hvac := c.metric_vacuum hg hz A B
  change (∑ i : I, ((D i (fun y => c.Γc g y i B A) z - D B (fun y => c.Γc g y i i A) z) +
      ∑ j : I, (c.Γc g z i i j * c.Γc g z j B A -
        c.Γc g z i B j * c.Γc g z j i A))) = 0 at hvac
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, hDsum, htraceD, hprod1, hprod2] at hvac
  change P = c.angularRicci g z a b + (1 / 2 : ℝ) * T - C -
    (1 / 2 : ℝ) * c.horizonTwist g a z * c.horizonTwist g b z
  rw [hRic]
  linarith

end NormalChart4
end TruthMines.Results.SubsonicExtremalHorizonCollarRigidity
