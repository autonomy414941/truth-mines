/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.SubsonicExtremalHorizonCollarRigidity.HorizonAngularFlat

/-!
# The affine vacuum horizon lapse

The mixed null Ricci equation fixes the second radial lapse jet
from the actual angular metric and the actual first radial twist.
No analyticity, field equation at a comparison metric, or
near-horizon lapse calibration is assumed.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open Filter Set Matrix Finset
open scoped ContDiff Topology

namespace TruthMines.Results.SubsonicExtremalHorizonCollarRigidity
namespace NormalChart4

open TruthMines.Core.Geometry.Lorentzian

variable {S : HorizonShell4} (c : NormalChart4 S)

def raisedHorizonTwist (g : MetricField) (a : Fin 3) (z : E) : ℝ :=
  ∑ d : Fin 3, (c.angularMetric g z)⁻¹ a d * c.horizonTwist g d z

def horizonTwistDivergence (g : MetricField) (z : E) : ℝ :=
  (∑ a : Fin 3, angularD a (c.raisedHorizonTwist g a) z) +
    ∑ a : Fin 3, (∑ b : Fin 3, c.angularConnection g z b b a) *
      c.raisedHorizonTwist g a z

def horizonTwistNormSq (g : MetricField) (z : E) : ℝ :=
  ∑ a : Fin 3, c.horizonTwist g a z * c.raisedHorizonTwist g a z

lemma raisedHorizonTwist_smooth {Ω : ℝ} {g : MetricField}
    (hg : GaussianNullVacuumData4 S Ω g) (a : Fin 3) :
    ContDiffOn ℝ ∞ (c.raisedHorizonTwist g a) c.spacetimeDomain :=
  ContDiffOn.sum fun d _ => (c.angularInverse_smooth hg a d).mul (c.horizonTwist_smooth hg d)

lemma metric_inverse_symmetric {Ω : ℝ} {g : MetricField}
    (hg : GaussianNullVacuumData4 S Ω g) {z : E} (hz : z ∈ c.spacetimeDomain)
    (a b : I) : (c.metric g z)⁻¹ a b = (c.metric g z)⁻¹ b a := by
  have hs : (c.metric g z).IsSymm := by
    ext i j
    exact congrFun (congrFun (c.metric_symmetric hg hz) i) j
  exact congrFun (congrFun hs.inv b) a

lemma angularInverse_symmetric {Ω : ℝ} {g : MetricField}
    (hg : GaussianNullVacuumData4 S Ω g) {z : E} (hz : z ∈ c.spacetimeDomain)
    (a b : Fin 3) : (c.angularMetric g z)⁻¹ a b = (c.angularMetric g z)⁻¹ b a :=
  congrFun (congrFun (c.angularMetric_symmetric hg hz).inv b) a

/-- The generator connection trace reduces to the angular block
throughout the actual affine Gaussian-null chart. -/
lemma expansion_angular_trace {Ω : ℝ} {g : MetricField}
    (hg : GaussianNullVacuumData4 S Ω g) {z : E} (hz : z ∈ c.spacetimeDomain) :
    c.generatorExpansion g z = (1 / 2 : ℝ) * ∑ a : Fin 3, ∑ b : Fin 3,
      (c.angularMetric g z)⁻¹ a b *
        D 0 (fun y => c.metric g y (angularIndex a) (angularIndex b)) z := by
  have ht : c.generatorExpansion g z = (1 / 2 : ℝ) * ∑ i : I, ∑ j : I,
      (c.metric g z)⁻¹ i j * D 0 (fun y => c.metric g y i j) z := by
    unfold generatorExpansion Γc Coordinate.christoffel
    rw [← Finset.mul_sum]
    simp_rw [mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    have he : (∑ i : I, ∑ j : I, (c.metric g z)⁻¹ i j *
        D i (fun y => c.metric g y 0 j) z) =
        ∑ i : I, ∑ j : I, (c.metric g z)⁻¹ i j *
          D j (fun y => c.metric g y i 0) z := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [c.metric_inverse_symmetric hg hz j i, c.metric_deriv_symm hg hz j 0 i]
    rw [he]
    ring
  rw [ht]
  have h0 (a : Fin 3) : (c.metric g z)⁻¹ (angularIndex a) 0 = 0 := by
    rw [c.metric_inverse_symmetric hg hz, c.metric_inverse_time_row hg hz]
    fin_cases a <;> simp [e, angularIndex]
  have hA (a b : Fin 3) : (c.metric g z)⁻¹ (angularIndex a) (angularIndex b) =
      (c.angularMetric g z)⁻¹ a b := by
    rw [c.metric_inverse_eq_GNI hg hz]
    fin_cases a <;> fin_cases b <;> rfl
  simp only [Fin.sum_univ_five, Fin.sum_univ_three, c.metric_inverse_time_row hg hz,
    show (2 : I) = angularIndex 0 from rfl, show (3 : I) = angularIndex 1 from rfl,
    show (4 : I) = angularIndex 2 from rfl, e, Pi.single_apply]
  simp only [Fin.isValue, Fin.reduceEq, ite_true, ite_false, zero_mul, one_mul,
    c.metric_radial_deriv_zero hg hz 0, h0, hA, zero_add, add_zero]
  simp only [show (1 : I) ≠ angularIndex 0 from by decide,
    show (1 : I) ≠ angularIndex 1 from by decide, show (1 : I) ≠ angularIndex 2 from by decide,
    ite_false, zero_mul, mul_zero, zero_add, add_zero]

lemma horizon_radial_expansion_derivative_zero {Ω : ℝ} {g : MetricField}
    (hg : GaussianNullVacuumData4 S Ω g) (hΩ : Ω ≠ 0) {z : E}
    (hz : z ∈ c.spacetimeDomain) (h0 : z 1 = 0) :
    D 1 (c.generatorExpansion g) z = 0 := by
  let q := fun a b : Fin 3 => fun y : E => (c.angularMetric g y)⁻¹ a b
  let P := fun a b : Fin 3 => D 0 (fun y => c.metric g y (angularIndex a) (angularIndex b))
  have hP (a b : Fin 3) : P a b z = 0 :=
    congrFun (congrFun (c.angularTimeDerivative_horizon_zero hg hΩ hz h0) a) b
  have hdP (a b : Fin 3) : D 1 (P a b) z = 0 := by
    unfold P
    rw [D_commute c.spacetimeDomain_open (c.metric_smooth hg (angularIndex a) (angularIndex b)) hz 1 0]
    exact c.horizon_angular_radial_generator_zero hg hΩ hz h0 a b
  have hq (a b : Fin 3) : DifferentiableAt ℝ (q a b) z :=
    ((c.angularInverse_smooth hg a b).contDiffAt
      (c.spacetimeDomain_open.mem_nhds hz)).differentiableAt (by simp)
  have hPd (a b : Fin 3) : DifferentiableAt ℝ (P a b) z :=
    ((D_smooth c.spacetimeDomain_open (c.metric_smooth hg (angularIndex a) (angularIndex b)) 0).contDiffAt
      (c.spacetimeDomain_open.mem_nhds hz)).differentiableAt (by simp)
  have hprod (a b : Fin 3) : D 1 (fun y => q a b y * P a b y) z = 0 := by
    change Coordinate.partialAlong e 1 (fun y => q a b y * P a b y) z = 0
    rw [Coordinate.partialAlong_mul e (hq a b) (hPd a b)]
    change D 1 (q a b) z * P a b z + q a b z * D 1 (P a b) z = 0
    rw [hP, hdP, mul_zero, mul_zero, add_zero]
  have hsum (a : Fin 3) : DifferentiableAt ℝ (fun y => ∑ b : Fin 3, q a b y * P a b y) z :=
    DifferentiableAt.fun_sum fun b _ => (hq a b).fun_mul (hPd a b)
  have hsum' : DifferentiableAt ℝ (fun y => ∑ a : Fin 3, ∑ b : Fin 3, q a b y * P a b y) z :=
    DifferentiableAt.fun_sum fun a _ => hsum a
  have he : c.generatorExpansion g =ᶠ[𝓝 z] fun y =>
      (1 / 2 : ℝ) * ∑ a : Fin 3, ∑ b : Fin 3, q a b y * P a b y := by
    filter_upwards [c.spacetimeDomain_open.mem_nhds hz] with y hy
    exact c.expansion_angular_trace hg hy
  rw [D_congr_nhds he]
  change Coordinate.partialAlong e 1 (fun y => (1 / 2 : ℝ) *
    ∑ a : Fin 3, ∑ b : Fin 3, q a b y * P a b y) z = 0
  rw [Coordinate.partialAlong_mul e (differentiableAt_const _) hsum', Coordinate.partialAlong_const,
    zero_mul, zero_add, Coordinate.partialAlong_sum e Finset.univ (fun a _ => hsum a)]
  have hsumD (a : Fin 3) : D 1 (fun y => ∑ b : Fin 3, q a b y * P a b y) z = 0 := by
    change Coordinate.partialAlong e 1 (fun y => ∑ b : Fin 3, q a b y * P a b y) z = 0
    rw [Coordinate.partialAlong_sum e Finset.univ (fun b _ => (hq a b).fun_mul (hPd a b))]
    exact Finset.sum_eq_zero fun b _ => hprod a b
  change (1 / 2 : ℝ) * ∑ a : Fin 3, D 1 (fun y => ∑ b : Fin 3, q a b y * P a b y) z = 0
  simp [hsumD]

/-- Exact mixed null connection, using the constant radial row. -/
lemma connection_mixed_null {Ω : ℝ} {g : MetricField}
    (hg : GaussianNullVacuumData4 S Ω g) {z : E} (hz : z ∈ c.spacetimeDomain)
    (a : I) :
    c.Γc g z a 1 0 = (1 / 2 : ℝ) * ∑ i : I,
      (c.metric g z)⁻¹ a i * D 1 (fun y => c.metric g y 0 i) z := by
  unfold Γc Coordinate.christoffel
  have h (i : I) : D i (fun y => c.metric g y 1 0) z = 0 :=
    (c.metric_radial_deriv_zero hg hz i 0).1
  simp only [(c.metric_radial_deriv_zero hg hz 0 _).1, h, add_zero, sub_zero]

lemma horizon_connection_mixed_null_angular {Ω : ℝ} {g : MetricField}
    (hg : GaussianNullVacuumData4 S Ω g) {z : E} (hz : z ∈ c.spacetimeDomain)
    (h0 : z 1 = 0) (a : Fin 3) :
    c.Γc g z (angularIndex a) 1 0 = (1 / 2 : ℝ) * c.raisedHorizonTwist g a z := by
  have hA (b : Fin 3) : (c.metric g z)⁻¹ (angularIndex a) (angularIndex b) =
      (c.angularMetric g z)⁻¹ a b := by
    rw [c.metric_inverse_eq_GNI hg hz]
    fin_cases a <;> fin_cases b <;> rfl
  rw [c.connection_mixed_null hg hz, raisedHorizonTwist, Fin.sum_univ_five, Fin.sum_univ_three]
  simp only [show (2 : I) = angularIndex 0 from rfl, show (3 : I) = angularIndex 1 from rfl,
    show (4 : I) = angularIndex 2 from rfl, hA, horizonTwist,
    c.horizon_metric_lapse_derivatives hg hz h0 1, (c.metric_radial_deriv_zero hg hz 1 0).2,
    mul_zero, zero_add]

lemma horizon_radial_deriv_mixed_null {Ω : ℝ} {g : MetricField}
    (hg : GaussianNullVacuumData4 S Ω g) {z : E} (hz : z ∈ c.spacetimeDomain)
    (h0 : z 1 = 0) :
    D 1 (fun y => c.Γc g y 1 1 0) z =
      (1 / 2 : ℝ) * (D 1 (D 1 (fun y => c.metric g y 0 0)) z - c.horizonTwistNormSq g z) := by
  let M := fun i : I => fun y : E => (c.metric g y)⁻¹ 1 i
  let F := fun i : I => D 1 (fun y => c.metric g y 0 i)
  have hM (i : I) : DifferentiableAt ℝ (M i) z :=
    ((Coordinate.smooth_inv (c.metric_smooth hg) (fun _ h => c.metric_det_ne_zero hg h) 1 i).contDiffAt
      (c.spacetimeDomain_open.mem_nhds hz)).differentiableAt (by simp)
  have hF (i : I) : DifferentiableAt ℝ (F i) z :=
    ((D_smooth c.spacetimeDomain_open (c.metric_smooth hg 0 i) 1).contDiffAt
      (c.spacetimeDomain_open.mem_nhds hz)).differentiableAt (by simp)
  have he : (fun y => c.Γc g y 1 1 0) =ᶠ[𝓝 z] fun y => (1 / 2 : ℝ) *
      ∑ i : I, M i y * F i y := by
    filter_upwards [c.spacetimeDomain_open.mem_nhds hz] with y hy
    exact c.connection_mixed_null hg hy 1
  have hs : DifferentiableAt ℝ (fun y => ∑ i : I, M i y * F i y) z :=
    DifferentiableAt.fun_sum fun i _ => (hM i).fun_mul (hF i)
  have hF0 : F 0 z = 0 := c.metric_horizon_radial_lapse_zero hg hz h0
  have hF1 : F 1 z = 0 := (c.metric_radial_deriv_zero hg hz 1 0).2
  have hMz (i : I) : M i z = e i 0 := c.horizon_inverse_radial_row hg hz h0 i
  have hDMa (a : Fin 3) : D 1 (M (angularIndex a)) z = -c.raisedHorizonTwist g a z := by
    rw [c.horizon_radial_inverse_mixed_deriv hg hz h0]
    unfold raisedHorizonTwist
    congr 1
    exact Finset.sum_congr rfl fun i _ => by rw [c.angularInverse_symmetric hg hz i a, mul_comm]
  rw [D_congr_nhds he]
  change Coordinate.partialAlong e 1 (fun y => (1 / 2 : ℝ) * ∑ i : I, M i y * F i y) z = _
  rw [Coordinate.partialAlong_mul e (differentiableAt_const _) hs, Coordinate.partialAlong_const,
    zero_mul, zero_add, Coordinate.partialAlong_sum e Finset.univ (fun i _ => (hM i).fun_mul (hF i))]
  simp_rw [Coordinate.partialAlong_mul e (hM _) (hF _)]
  change (1 / 2 : ℝ) * (∑ i : I, (D 1 (M i) z * F i z + M i z * D 1 (F i) z)) = _
  simp only [Fin.sum_univ_five, show (2 : I) = angularIndex 0 from rfl,
    show (3 : I) = angularIndex 1 from rfl, show (4 : I) = angularIndex 2 from rfl,
    hMz, e, Pi.single_apply, Fin.isValue, Fin.reduceEq, ite_true, ite_false, hF0, hF1, hDMa,
    mul_zero, zero_mul, one_mul, zero_add, add_zero]
  unfold horizonTwistNormSq
  rw [Fin.sum_univ_three]
  simp only [F, horizonTwist, show (0 : I) ≠ angularIndex 0 from by decide,
    show (0 : I) ≠ angularIndex 1 from by decide, show (0 : I) ≠ angularIndex 2 from by decide,
    ite_false, zero_mul, add_zero]
  ring

/-- The calibrated horizon lapse equation derived from the literal
vacuum Ricci equation. In the sign convention of the actual mixed
metric jet, `∂r²g_vv = |h|² − div h`. -/
theorem horizon_radial_lapse_eq {Ω : ℝ} {g : MetricField}
    (hg : GaussianNullVacuumData4 S Ω g) (hΩ : Ω ≠ 0)
    {z : E} (hz : z ∈ c.spacetimeDomain) (h0 : z 1 = 0) :
    D 1 (D 1 (fun y => c.metric g y 0 0)) z =
      c.horizonTwistNormSq g z - c.horizonTwistDivergence g z := by
  let F := D 1 (D 1 (fun y => c.metric g y 0 0)) z
  let h := fun a : Fin 3 => c.horizonTwist g a z
  let k := fun a : Fin 3 => c.raisedHorizonTwist g a z
  let J := fun a : Fin 3 => angularD a (c.raisedHorizonTwist g a) z
  let T := fun a : Fin 3 => ∑ b : Fin 3, c.angularConnection g z b b a
  have h01 : c.Γc g z 0 1 0 = 0 := by
    rw [c.connection_symm_lower hg hz 0 1 0]
    exact c.horizon_connection_time_radial_zero hg hz 0
  have h11 : c.Γc g z 1 1 0 = 0 := by
    rw [c.connection_symm_lower hg hz 1 1 0]
    exact c.horizon_connection_radial_time_zero hg hz h0 1
  have hA (a : Fin 3) : c.Γc g z (angularIndex a) 1 0 = (1 / 2 : ℝ) * k a :=
    c.horizon_connection_mixed_null_angular hg hz h0 a
  have hd0 : D 0 (fun y => c.Γc g y 0 1 0) z = 0 :=
    D_const_on_open c.spacetimeDomain_open (fun y hy => by
      rw [c.connection_symm_lower hg hy 0 1 0]
      exact c.horizon_connection_time_radial_zero hg hy 0) hz 0
  have hd1 : D 1 (fun y => c.Γc g y 1 1 0) z =
      (1 / 2 : ℝ) * (F - ∑ a : Fin 3, h a * k a) :=
    c.horizon_radial_deriv_mixed_null hg hz h0
  have hdA (a : Fin 3) : D (angularIndex a) (fun y => c.Γc g y (angularIndex a) 1 0) z =
      (1 / 2 : ℝ) * J a := by
    have he := D_tangent_congr c.spacetimeDomain_open
      (c.connection_smooth hg (angularIndex a) 1 0)
      (contDiffOn_const.mul (c.raisedHorizonTwist_smooth hg a))
      (fun _ hy hr => c.horizon_connection_mixed_null_angular hg hy hr a) hz h0
      (angularIndex_ne_radial a)
    have hd := ((c.raisedHorizonTwist_smooth hg a).contDiffAt
      (c.spacetimeDomain_open.mem_nhds hz)).differentiableAt (by simp)
    rw [he]
    change Coordinate.partialAlong e (angularIndex a) (fun y => (1 / 2 : ℝ) *
      c.raisedHorizonTwist g a y) z = _
    rw [Coordinate.partialAlong_mul e (differentiableAt_const _) hd, Coordinate.partialAlong_const,
      zero_mul, zero_add]
    rfl
  have hDsum : (∑ i : I, D i (fun y => c.Γc g y i 1 0) z) =
      (1 / 2 : ℝ) * (F - ∑ a : Fin 3, h a * k a + ∑ a : Fin 3, J a) := by
    rw [Fin.sum_univ_five, Fin.sum_univ_three, show (2 : I) = angularIndex 0 from rfl,
      show (3 : I) = angularIndex 1 from rfl, show (4 : I) = angularIndex 2 from rfl,
      hd0, hd1, hdA 0, hdA 1, hdA 2]
    simp only [Fin.sum_univ_three]
    ring
  have htraceD : (∑ i : I, D 1 (fun y => c.Γc g y i i 0) z) = 0 := by
    have hh := c.horizon_radial_expansion_derivative_zero hg hΩ hz h0
    change Coordinate.partialAlong e 1 (fun y => ∑ i : I, c.Γc g y i i 0) z = 0 at hh
    rw [Coordinate.partialAlong_sum e Finset.univ (fun i _ =>
      ((c.connection_smooth hg i i 0).contDiffAt
        (c.spacetimeDomain_open.mem_nhds hz)).differentiableAt (by simp))] at hh
    exact hh
  have hprod1 : (∑ i : I, ∑ j : I, c.Γc g z i i j * c.Γc g z j 1 0) =
      (1 / 2 : ℝ) * ∑ a : Fin 3, T a * k a := by
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_mul]
    rw [Fin.sum_univ_five, Fin.sum_univ_three, show (2 : I) = angularIndex 0 from rfl,
      show (3 : I) = angularIndex 1 from rfl, show (4 : I) = angularIndex 2 from rfl]
    simp only [h01, h11, hA, c.horizon_angular_trace_eq hg hz h0, mul_zero, zero_add, T]
    ring
  have hprod2 : (∑ i : I, ∑ j : I, c.Γc g z i 1 j * c.Γc g z j i 0) = 0 := by
    have hA0 (a : Fin 3) : c.Γc g z 0 (angularIndex a) 0 = -(1 / 2 : ℝ) * h a := by
      rw [c.connection_symm_lower hg hz 0 (angularIndex a) 0,
        c.connection_upper_time_eq_radial hg hz]
      rfl
    have h01' : ∀ j : I, c.Γc g z 0 1 j = 0 := fun j => by
      rw [c.connection_symm_lower hg hz 0 1 j]
      exact c.horizon_connection_time_radial_zero hg hz j
    have h1A (a : Fin 3) : c.Γc g z 1 1 (angularIndex a) = (1 / 2 : ℝ) * h a := by
      rw [c.connection_symm_lower hg hz 1 1 (angularIndex a)]
      exact c.horizon_connection_radial_mixed_eq hg hz h0 a
    have hAA (a b : Fin 3) : c.Γc g z (angularIndex a) (angularIndex b) 0 = 0 := by
      rw [c.connection_symm_lower hg hz (angularIndex a) (angularIndex b) 0]
      exact c.horizon_connection_angular_time_zero hg hΩ hz h0 a b
    have h10 (a : Fin 3) : c.Γc g z 1 (angularIndex a) 0 = 0 := by
      rw [c.connection_symm_lower hg hz 1 (angularIndex a) 0]
      exact c.horizon_connection_radial_time_zero hg hz h0 (angularIndex a)
    simp only [Fin.sum_univ_five, show (2 : I) = angularIndex 0 from rfl,
      show (3 : I) = angularIndex 1 from rfl, show (4 : I) = angularIndex 2 from rfl,
      h01', h11, hA, hA0, h1A, hAA, h10, zero_mul, mul_zero, zero_add, add_zero]
    ring
  have hvac := c.metric_vacuum hg hz 0 1
  change (∑ i : I, ((D i (fun y => c.Γc g y i 1 0) z - D 1 (fun y => c.Γc g y i i 0) z) +
      ∑ j : I, (c.Γc g z i i j * c.Γc g z j 1 0 -
        c.Γc g z i 1 j * c.Γc g z j i 0))) = 0 at hvac
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, hDsum, htraceD, hprod1, hprod2] at hvac
  change F = (∑ a : Fin 3, h a * k a) - ((∑ a : Fin 3, J a) + ∑ a : Fin 3, T a * k a)
  linarith

end NormalChart4
end TruthMines.Results.SubsonicExtremalHorizonCollarRigidity
