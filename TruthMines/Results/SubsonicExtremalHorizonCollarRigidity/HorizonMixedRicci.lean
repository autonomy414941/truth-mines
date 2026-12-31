/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.SubsonicExtremalHorizonCollarRigidity.HorizonRaychaudhuri

/-!
# The mixed horizon vacuum equation in actual normal coordinates

After periodic Raychaudhuri has set the angular generator derivatives
to zero, the remaining mixed horizon Ricci equation is exactly the
generator derivative of the true radial twist. The affine horizon
condition is used in the radial inverse coefficient and its derivative.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open Filter Set Matrix Finset
open scoped ContDiff Topology

namespace TruthMines.Results.SubsonicExtremalHorizonCollarRigidity
namespace NormalChart4

open TruthMines.Core.Geometry.Lorentzian

variable {S : HorizonShell4} (c : NormalChart4 S)

lemma metric_inverse_time_row {Ω : ℝ} {g : MetricField}
    (hg : GaussianNullVacuumData4 S Ω g) {z : E}
    (hz : z ∈ c.spacetimeDomain) (i : I) :
    (c.metric g z)⁻¹ 0 i = (e i) 1 := by
  rw [c.metric_inverse_eq_GNI hg hz]
  fin_cases i <;> simp [TruthMines.Results.FiveDimDegenerateHawkingRigidity.gncBlockInvMat5,
    e]

lemma connection_upper_time_eq_radial {Ω : ℝ} {g : MetricField}
    (hg : GaussianNullVacuumData4 S Ω g) {z : E}
    (hz : z ∈ c.spacetimeDomain) (i j : I) :
    c.Γc g z 0 i j = -(1 / 2 : ℝ) * D 1 (fun y => c.metric g y i j) z := by
  unfold Γc Coordinate.christoffel
  rw [Fin.sum_univ_five]
  simp only [c.metric_inverse_time_row hg hz, e, Pi.single_apply, Fin.isValue,
    Fin.reduceEq, ite_true, ite_false, one_mul, zero_mul, zero_add, add_zero,
    (c.metric_radial_deriv_zero hg hz i j).2, (c.metric_radial_deriv_zero hg hz j i).2, zero_sub]
  ring

lemma connection_symm_lower {Ω : ℝ} {g : MetricField}
    (hg : GaussianNullVacuumData4 S Ω g) {z : E}
    (hz : z ∈ c.spacetimeDomain) (a i j : I) :
    c.Γc g z a i j = c.Γc g z a j i :=
  Coordinate.christoffel_symm e c.spacetimeDomain_open (fun _ h => c.metric_symmetric hg h) hz a i j

lemma horizon_connection_angular_time_zero {Ω : ℝ} {g : MetricField}
    (hg : GaussianNullVacuumData4 S Ω g) (hΩ : Ω ≠ 0) {z : E}
    (hz : z ∈ c.spacetimeDomain) (h0 : z 1 = 0) (a b : Fin 3) :
    c.Γc g z (angularIndex a) 0 (angularIndex b) = 0 := by
  rw [c.horizon_connection_upper_angular hg hz h0, opticalMatrix,
    c.angularTimeDerivative_horizon_zero hg hΩ hz h0, Matrix.mul_zero, smul_zero, Matrix.zero_apply]

lemma horizon_connection_radial_angular_zero {Ω : ℝ} {g : MetricField}
    (hg : GaussianNullVacuumData4 S Ω g) (hΩ : Ω ≠ 0) {z : E}
    (hz : z ∈ c.spacetimeDomain) (h0 : z 1 = 0) (a b : Fin 3) :
    c.Γc g z 1 (angularIndex a) (angularIndex b) = 0 := by
  have hne (i : Fin 3) : angularIndex i ≠ 1 := by fin_cases i <;> decide
  have hmix (i j : Fin 3) : D (angularIndex i) (fun y => c.metric g y (angularIndex j) 0) z = 0 := by
    rw [c.metric_deriv_symm hg hz (angularIndex i) (angularIndex j) 0]
    exact (c.metric_horizon_time_tangent_deriv_zero hg hz h0 (hne i)).2 j
  have hq : D 0 (fun y => c.metric g y (angularIndex a) (angularIndex b)) z = 0 :=
    congrFun (congrFun (c.angularTimeDerivative_horizon_zero hg hΩ hz h0) a) b
  unfold Γc Coordinate.christoffel
  rw [Fin.sum_univ_five]
  simp only [c.horizon_inverse_radial_row hg hz h0, e, Pi.single_apply, Fin.isValue,
    Fin.reduceEq, ite_true, ite_false, zero_mul, add_zero,
    hmix a b, hmix b a, hq, sub_zero, mul_zero]

lemma horizon_expansion_zero {Ω : ℝ} {g : MetricField}
    (hg : GaussianNullVacuumData4 S Ω g) (hΩ : Ω ≠ 0) {z : E}
    (hz : z ∈ c.spacetimeDomain) (h0 : z 1 = 0) :
    c.generatorExpansion g z = 0 := by
  unfold generatorExpansion
  rw [Fin.sum_univ_five]
  rw [show (2 : I) = angularIndex 0 from rfl, show (3 : I) = angularIndex 1 from rfl,
    show (4 : I) = angularIndex 2 from rfl]
  simp only [c.horizon_connection_generator_zero hg hz h0,
    c.connection_symm_lower hg hz 1 1 0, c.horizon_connection_radial_time_zero hg hz h0,
    c.connection_symm_lower hg hz (angularIndex 0) (angularIndex 0) 0,
    c.connection_symm_lower hg hz (angularIndex 1) (angularIndex 1) 0,
    c.connection_symm_lower hg hz (angularIndex 2) (angularIndex 2) 0,
    c.horizon_connection_angular_time_zero hg hΩ hz h0, add_zero]

lemma horizon_inverse_angular_radial_row_zero {Ω : ℝ} {g : MetricField}
    (hg : GaussianNullVacuumData4 S Ω g) {z : E}
    (hz : z ∈ c.spacetimeDomain) (h0 : z 1 = 0) (a : Fin 3) :
    (c.metric g z)⁻¹ 1 (angularIndex a) = 0 := by
  rw [c.metric_inverse_horizon hg hz h0]
  fin_cases a <;> simp [TruthMines.Results.FiveDimDegenerateHawkingRigidity.gncBlockInvMat5,
    angularIndex]

/-- The radial derivative of the upper-radial, generator-angular
connection is zero at the affinely parametrized degenerate horizon. -/
lemma horizon_radial_deriv_connection_radial_time_angular_zero
    {Ω : ℝ} {g : MetricField} (hg : GaussianNullVacuumData4 S Ω g) (hΩ : Ω ≠ 0)
    {z : E} (hz : z ∈ c.spacetimeDomain) (h0 : z 1 = 0) (a : Fin 3) :
    D 1 (fun y => c.Γc g y 1 0 (angularIndex a)) z = 0 := by
  let B := angularIndex a
  let F := fun i : I => fun y : E => D 0 (fun x => c.metric g x B i) y +
    D B (fun x => c.metric g x 0 i) y - D i (fun x => c.metric g x 0 B) y
  let M := fun i : I => fun y : E => (c.metric g y)⁻¹ 1 i
  have hB : B ≠ 1 := by fin_cases a <;> decide
  have hF0 : F 0 z = 0 := by
    simp [F, c.metric_deriv_symm hg hz 0 B 0, c.horizon_metric_lapse_derivatives hg hz h0 B]
  have hFa (d : Fin 3) : F (angularIndex d) z = 0 := by
    have hd : angularIndex d ≠ 1 := by fin_cases d <;> decide
    have hq : D 0 (fun y => c.metric g y B (angularIndex d)) z = 0 :=
      congrFun (congrFun (c.angularTimeDerivative_horizon_zero hg hΩ hz h0) a) d
    have hBd : D (angularIndex d) (fun y => c.metric g y 0 B) z = 0 :=
      (c.metric_horizon_time_tangent_deriv_zero hg hz h0 hd).2 a
    simp [F, hq, (c.metric_horizon_time_tangent_deriv_zero hg hz h0 hB).2 d, hBd]
  have hF (i : I) : ContDiffOn ℝ ∞ (F i) c.spacetimeDomain :=
    ((D_smooth c.spacetimeDomain_open (c.metric_smooth hg B i) 0).add
      (D_smooth c.spacetimeDomain_open (c.metric_smooth hg 0 i) B)).sub
      (D_smooth c.spacetimeDomain_open (c.metric_smooth hg 0 B) i)
  have hM (i : I) : ContDiffOn ℝ ∞ (M i) c.spacetimeDomain :=
    Coordinate.smooth_inv (c.metric_smooth hg) (fun _ hx => c.metric_det_ne_zero hg hx) 1 i
  have hDF (i : I) : DifferentiableAt ℝ (F i) z :=
    ((hF i).contDiffAt (c.spacetimeDomain_open.mem_nhds hz)).differentiableAt (by simp)
  have hDM (i : I) : DifferentiableAt ℝ (M i) z :=
    ((hM i).contDiffAt (c.spacetimeDomain_open.mem_nhds hz)).differentiableAt (by simp)
  have hdF0 : D 1 (F 0) z = 0 := by
    have he : F 0 =ᶠ[𝓝 z] fun y => D B (fun x => c.metric g x 0 0) y := by
      filter_upwards [c.spacetimeDomain_open.mem_nhds hz] with y hy
      simp [F, c.metric_deriv_symm hg hy 0 B 0, add_comm]
    rw [D_congr_nhds he, D_commute c.spacetimeDomain_open (c.metric_smooth hg 0 0) hz 1 B]
    exact D_tangent_zero c.spacetimeDomain_open
      (D_smooth c.spacetimeDomain_open (c.metric_smooth hg 0 0) 1)
      (fun _ hy h => c.metric_horizon_radial_lapse_zero hg hy h) hz h0 hB
  have hDM1 : D 1 (M 1) z = 0 := c.metric_inverse_radial_radial_deriv_zero hg hz h0
  have hMz (i : I) : M i z = (e i) 0 := c.horizon_inverse_radial_row hg hz h0 i
  have hsum : D 1 (fun y => ∑ i : I, M i y * F i y) z = 0 := by
    change Coordinate.partialAlong e 1 (fun y => ∑ i : I, M i y * F i y) z = 0
    rw [Coordinate.partialAlong_sum e Finset.univ (fun i _ => (hDM i).fun_mul (hDF i))]
    simp_rw [Coordinate.partialAlong_mul e (hDM _) (hDF _)]
    change (∑ i : I, ((D 1 (M i) z * F i z + M i z * D 1 (F i) z))) = 0
    rw [Fin.sum_univ_five, show (2 : I) = angularIndex 0 from rfl,
      show (3 : I) = angularIndex 1 from rfl, show (4 : I) = angularIndex 2 from rfl]
    simp only [hF0, hdF0, hDM1, hFa, hMz, mul_zero, zero_mul, zero_add, add_zero]
    norm_num [e, angularIndex, Pi.single_apply]
  have hs : DifferentiableAt ℝ (fun y => ∑ i : I, M i y * F i y) z :=
    DifferentiableAt.fun_sum fun i _ => (hDM i).fun_mul (hDF i)
  change D 1 (fun y => (1 / 2 : ℝ) * ∑ i : I, M i y * F i y) z = 0
  change Coordinate.partialAlong e 1 (fun y => (1 / 2 : ℝ) * ∑ i : I, M i y * F i y) z = 0
  rw [Coordinate.partialAlong_mul e (differentiableAt_const _) hs, Coordinate.partialAlong_const]
  change 0 * (∑ i : I, M i z * F i z) + (1 / 2 : ℝ) * D 1 (fun y => ∑ i : I, M i y * F i y) z = 0
  rw [hsum, mul_zero, zero_mul, zero_add]

/-- The actual mixed vacuum Ricci identity forces invariance of the
first radial time-angular metric jets at the horizon. -/
theorem horizon_twist_generator_deriv_zero {Ω : ℝ} {g : MetricField}
    (hg : GaussianNullVacuumData4 S Ω g) (hΩ : Ω ≠ 0)
    {z : E} (hz : z ∈ c.spacetimeDomain) (h0 : z 1 = 0) (a : Fin 3) :
    D 0 (D 1 (fun y => c.metric g y 0 (angularIndex a))) z = 0 := by
  let B := angularIndex a
  have hB : B ≠ 1 := by fin_cases a <;> decide
  have he0 : (fun y => c.Γc g y 0 B 0) =ᶠ[𝓝 z]
      (fun y => -(1 / 2 : ℝ) * D 1 (fun x => c.metric g x 0 B) y) := by
    filter_upwards [c.spacetimeDomain_open.mem_nhds hz] with y hy
    rw [c.connection_upper_time_eq_radial hg hy, c.metric_deriv_symm hg hy 1 B 0]
  have hd0 : D 0 (fun y => c.Γc g y 0 B 0) z =
      -(1 / 2 : ℝ) * D 0 (D 1 (fun y => c.metric g y 0 B)) z := by
    rw [D_congr_nhds he0]
    have hs := D_smooth c.spacetimeDomain_open (c.metric_smooth hg 0 B) 1
    have hd := (hs.contDiffAt (c.spacetimeDomain_open.mem_nhds hz)).differentiableAt (by simp)
    change Coordinate.partialAlong e 0 (fun y => -(1 / 2 : ℝ) *
      D 1 (fun x => c.metric g x 0 B) y) z = _
    rw [Coordinate.partialAlong_mul e (differentiableAt_const _) hd, Coordinate.partialAlong_const,
      zero_mul, zero_add]
    rfl
  have hd1 : D 1 (fun y => c.Γc g y 1 B 0) z = 0 := by
    have he : (fun y => c.Γc g y 1 B 0) =ᶠ[𝓝 z] (fun y => c.Γc g y 1 0 B) := by
      filter_upwards [c.spacetimeDomain_open.mem_nhds hz] with y hy
      exact c.connection_symm_lower hg hy 1 B 0
    rw [D_congr_nhds he]
    exact c.horizon_radial_deriv_connection_radial_time_angular_zero hg hΩ hz h0 a
  have hdA (d : Fin 3) : D (angularIndex d) (fun y => c.Γc g y (angularIndex d) B 0) z = 0 := by
    apply D_tangent_zero c.spacetimeDomain_open (c.connection_smooth hg (angularIndex d) B 0)
      _ hz h0 (by fin_cases d <;> decide)
    intro y hy hy0
    rw [c.connection_symm_lower hg hy (angularIndex d) B 0]
    exact c.horizon_connection_angular_time_zero hg hΩ hy hy0 d a
  have hsum : (∑ i : I, D i (fun y => c.Γc g y i B 0) z) =
      -(1 / 2 : ℝ) * D 0 (D 1 (fun y => c.metric g y 0 B)) z := by
    rw [Fin.sum_univ_five, show (2 : I) = angularIndex 0 from rfl,
      show (3 : I) = angularIndex 1 from rfl, show (4 : I) = angularIndex 2 from rfl]
    simp only [hd0, hd1, hdA, add_zero]
  have htraceD : (∑ i : I, D B (fun y => c.Γc g y i i 0) z) = 0 := by
    have h := Coordinate.partialAlong_sum e Finset.univ
      (fun i _ => ((c.connection_smooth hg i i 0).contDiffAt
        (c.spacetimeDomain_open.mem_nhds hz)).differentiableAt (by simp)) B
    change D B (c.generatorExpansion g) z = ∑ i : I, D B (fun y => c.Γc g y i i 0) z at h
    rw [← h]
    exact D_tangent_zero c.spacetimeDomain_open (c.expansion_smooth hg)
      (fun _ hy hy0 => c.horizon_expansion_zero hg hΩ hy hy0) hz h0 hB
  have hrad (j : I) : c.Γc g z 1 j 0 = 0 := by
    rw [c.connection_symm_lower hg hz 1 j 0]
    exact c.horizon_connection_radial_time_zero hg hz h0 j
  have hang (i j : Fin 3) : c.Γc g z (angularIndex i) (angularIndex j) 0 = 0 := by
    rw [c.connection_symm_lower hg hz (angularIndex i) (angularIndex j) 0]
    exact c.horizon_connection_angular_time_zero hg hΩ hz h0 i j
  have hprod1 : (∑ i : I, ∑ j : I, c.Γc g z i i j * c.Γc g z j B 0) = 0 := by
    rw [Finset.sum_comm, Fin.sum_univ_five,
      show (2 : I) = angularIndex 0 from rfl, show (3 : I) = angularIndex 1 from rfl,
      show (4 : I) = angularIndex 2 from rfl]
    simp only [B, hrad, hang, mul_zero, Finset.sum_const_zero, add_zero]
    rw [← Finset.sum_mul, show (∑ i : I, c.Γc g z i i 0) = c.generatorExpansion g z from rfl,
      c.horizon_expansion_zero hg hΩ hz h0, zero_mul]
  have hprod2 : (∑ i : I, ∑ j : I, c.Γc g z i B j * c.Γc g z j i 0) = 0 := by
    rw [Fin.sum_univ_five]
    simp_rw [Fin.sum_univ_five]
    rw [show (2 : I) = angularIndex 0 from rfl, show (3 : I) = angularIndex 1 from rfl,
      show (4 : I) = angularIndex 2 from rfl]
    simp only [B, c.horizon_connection_generator_zero hg hz h0, hrad, hang,
      c.horizon_connection_radial_angular_zero hg hΩ hz h0,
      mul_zero, zero_mul, add_zero]
  have hvac := c.metric_vacuum hg hz 0 B
  change (∑ i : I, ((D i (fun y => c.Γc g y i B 0) z -
      D B (fun y => c.Γc g y i i 0) z) +
      ∑ j : I, (c.Γc g z i i j * c.Γc g z j B 0 -
        c.Γc g z i B j * c.Γc g z j i 0))) = 0 at hvac
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, hsum, htraceD,
    hprod1, hprod2, sub_zero, add_zero] at hvac
  linarith

end NormalChart4
end TruthMines.Results.SubsonicExtremalHorizonCollarRigidity
