/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.SubsonicExtremalHorizonCollarRigidity.SubsonicHelicalFrameNaturality
public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.NativeTensorFrame5

/-!
# Helical transformation of all genuine mixed curvature slots

The native coordinate curvature obeys the actual helical pullback.
Changing to the genuinely parallel boosted frame preserves this
intertwiner with the angular block of the Jacobian. The two radial
scalings commute with that block, with their coefficients determined
by the radius and the invariant calibration on the section.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open Filter Set Finset Matrix
open scoped ContDiff Topology
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Core.Geometry.Lorentzian.CoordinateTensor
open TruthMines.Results.FiveDimDegenerateHawkingRigidity

namespace TruthMines.Results.SubsonicExtremalHorizonCollarRigidity
namespace NormalChart4

variable {S : HorizonShell4} (c d : NormalChart4 S)

lemma helicalJacobian_det_ne_zero {Ω : ℝ} {g : MetricField}
    (hg : GaussianNullVacuumData4 S Ω g) (s : ℝ) {z : E}
    (hz : z ∈ c.helicalOverlap d Ω s) :
    (c.helicalJacobian d Ω s z).det ≠ 0 := by
  intro h
  have he := congrArg Matrix.det (c.helical_metric_pullback d hg s hz)
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, h, zero_mul, zero_mul] at he
  exact c.metric_det_ne_zero hg hz.1 he

lemma helicalJacobian_time_row {Ω : ℝ} {g : MetricField}
    (hg : GaussianNullVacuumData4 S Ω g) (s : ℝ) {U : Set E} (hU : IsOpen U)
    (hov : U ⊆ c.helicalOverlap d Ω s) (hstrip : ∀ z ∈ U, c.helicalStripPoint z)
    {z : E} (hz : z ∈ U) (b : I) :
    c.helicalJacobian d Ω s z 0 b = e 0 b := by
  rw [c.helicalJacobian_entry d Ω s (hov hz),
    c.helicalChartMap_fderiv d hg s hU hstrip hz]
  change e b 0 = e 0 b
  fin_cases b <;> simp [e]

lemma helicalJacobian_radial_row {Ω : ℝ} {g : MetricField}
    (hg : GaussianNullVacuumData4 S Ω g) (s : ℝ) {U : Set E} (hU : IsOpen U)
    (hov : U ⊆ c.helicalOverlap d Ω s) (hstrip : ∀ z ∈ U, c.helicalStripPoint z)
    {z : E} (hz : z ∈ U) (b : I) :
    c.helicalJacobian d Ω s z 1 b = e 1 b := by
  rw [c.helicalJacobian_entry d Ω s (hov hz),
    c.helicalChartMap_fderiv d hg s hU hstrip hz]
  change e b 1 = e 1 b
  fin_cases b <;> simp [e]

lemma helicalJacobian_time_column {Ω : ℝ} {g : MetricField}
    (hg : GaussianNullVacuumData4 S Ω g) (s : ℝ) {U : Set E} (hU : IsOpen U)
    (hov : U ⊆ c.helicalOverlap d Ω s) (hstrip : ∀ z ∈ U, c.helicalStripPoint z)
    {z : E} (hz : z ∈ U) (a : I) :
    c.helicalJacobian d Ω s z a 0 = e 0 a := by
  rw [c.helicalJacobian_entry d Ω s (hov hz),
    c.helicalChartMap_fderiv d hg s hU hstrip hz,
    c.helicalBlockDerivative_time d Ω s]

def boostDiagonal (α β : ℝ) : Matrix I I ℝ :=
  Matrix.diagonal fun i => if i = 0 then α else if i = 1 then β else 1

lemma helicalJacobian_commutes_boostDiagonal {Ω : ℝ} {g : MetricField}
    (hg : GaussianNullVacuumData4 S Ω g) (s : ℝ) {U : Set E} (hU : IsOpen U)
    (hov : U ⊆ c.helicalOverlap d Ω s) (hstrip : ∀ z ∈ U, c.helicalStripPoint z)
    {z : E} (hz : z ∈ U) (α β : ℝ) :
    c.helicalJacobian d Ω s z * boostDiagonal α β =
      boostDiagonal α β * c.helicalJacobian d Ω s z := by
  have h0r := c.helicalJacobian_time_row d hg s hU hov hstrip hz
  have h1r := c.helicalJacobian_radial_row d hg s hU hov hstrip hz
  have h0c := c.helicalJacobian_time_column d hg s hU hov hstrip hz
  have h1c := c.helicalJacobian_radial_column d hg s hU hov hstrip hz
  ext i j
  rw [boostDiagonal, Matrix.mul_diagonal, Matrix.diagonal_mul]
  fin_cases i <;> fin_cases j <;> simp [h0r, h1r, h0c, h1c, e, mul_comm]

/-- The signed boost diagonal used on either side of the degenerate
horizon, evaluated on the true base point of the normal ray. -/
def calibratedBoost (Γ : E4 → ℝ) (z : E) : Matrix I I ℝ :=
  boostDiagonal (Γ (S.normalProjection (proj4 (c.spacetimeInverse z))) / z 1) (z 1)

theorem helical_calibratedBoost {Ω : ℝ} {g : MetricField}
    (hg : GaussianNullVacuumData4 S Ω g) {Γ : E4 → ℝ}
    (hΓ : ∀ θ, ∀ q ∈ S.crossSection, Γ (S.rotFlow θ q) = Γ q)
    (s : ℝ) {z : E} (hz : z ∈ c.helicalOverlap d Ω s) :
    d.calibratedBoost Γ (c.helicalChartMap d Ω s z) = c.calibratedBoost Γ z := by
  let X := c.coord.symm (proj4 z)
  have hX : X ∈ S.U_shell := c.inverse_mem_shell hz.1
  have hr : c.helicalChartMap d Ω s z 1 = z 1 := by
    change d.coord (S.rotFlow (s * Ω) X) 0 = z 1
    rw [d.fromNormal, HorizonShell4.normalCoordinates_zero,
      S.rot_preserves_r _ _ hX, c.inverse_radius hz.1]
    rfl
  unfold calibratedBoost
  rw [c.helicalChartMap_inverse d Ω s hz, hr]
  simp only [HorizonShell4.stationaryFlow, spacetimeInverse, proj4_embed4]
  rw [S.normalProjection_rotFlow hg s hX, hΓ _ _ (S.normalProjection_mem hX)]

/-- All boost coefficients are invariant, and the actual helical
Jacobian commutes with the boost at the initial normal chart. -/
theorem helical_boosted_frame_intertwine {Ω : ℝ} {g : MetricField}
    (hg : GaussianNullVacuumData4 S Ω g) {Γ : E4 → ℝ}
    (hΓ : ∀ θ, ∀ q ∈ S.crossSection, Γ (S.rotFlow θ q) = Γ q)
    (s : ℝ) {U : Set E} (hU : IsOpen U) (hov : U ⊆ c.helicalOverlap d Ω s)
    (hstrip : ∀ z ∈ U, c.helicalStripPoint z) {z z₀ : E}
    (hz : z ∈ U) (hz₀ : z₀ ∈ U) {B C : Matrix I I ℝ}
    (hB : c.helicalJacobian d Ω s z * B = C * c.helicalJacobian d Ω s z₀) :
    c.helicalJacobian d Ω s z * (B * c.calibratedBoost Γ z) =
      (C * d.calibratedBoost Γ (c.helicalChartMap d Ω s z)) *
        c.helicalJacobian d Ω s z₀ := by
  rw [← Matrix.mul_assoc, hB, Matrix.mul_assoc,
    c.helical_calibratedBoost d hg hΓ s (hov hz)]
  unfold calibratedBoost
  rw [c.helicalJacobian_commutes_boostDiagonal d hg s hU hov hstrip hz₀,
    ← Matrix.mul_assoc]

/-- Actual mixed coordinate Riemann tensor in this normal chart. The
first lower index is the acted-on vector. -/
def affineRiemann (g : MetricField) (z : E) (a : I) (js : Fin 3 → I) : ℝ :=
  Coordinate.riemann D (c.Γc g) z a (js 0) (js 1) (js 2)

def affineFrameRiemann (g : MetricField) (B : Matrix I I ℝ) (z : E) :
    I → (Fin 3 → I) → ℝ := frameTensor B (c.affineRiemann g z)

theorem helical_affineRiemann_intertwine {Ω : ℝ} {g : MetricField}
    (hg : GaussianNullVacuumData4 S Ω g) (s : ℝ) {z : E}
    (hz : z ∈ c.helicalOverlap d Ω s) :
    vectorPush (fun a b => c.helicalJacobian d Ω s z a b) (c.affineRiemann g z) =
      lowerPull (fun a b => c.helicalJacobian d Ω s z a b)
        (d.affineRiemann g (c.helicalChartMap d Ω s z)) := by
  classical
  funext k i
  have h := c.helical_riemann_pullback d hg s hz k (i 0) (i 1) (i 2)
  unfold vectorPush lowerPull affineRiemann
  rw [h]
  simp_rw [sum_fin_cons]
  have hzero (f : (Fin 0 → I) → ℝ) : (∑ j, f j) = f (fun i => Fin.elim0 i) :=
    Fintype.sum_unique _
  simp_rw [hzero]
  unfold lowerWeight
  simp only [Fin.prod_univ_three]
  let J := c.helicalJacobian d Ω s z
  change (∑ p, ∑ l, ∑ q, J p (i 1) * J l (i 2) * J q (i 0) *
      Coordinate.riemann D (d.Γc g) (c.helicalChartMap d Ω s z) k q p l) =
    ∑ q, ∑ p, ∑ l, J q (i 0) * J p (i 1) * J l (i 2) *
      Coordinate.riemann D (d.Γc g) (c.helicalChartMap d Ω s z) k q p l
  calc
    _ = ∑ p, ∑ q, ∑ l, J p (i 1) * J l (i 2) * J q (i 0) *
        Coordinate.riemann D (d.Γc g) (c.helicalChartMap d Ω s z) k q p l :=
      Finset.sum_congr rfl fun p _ => Finset.sum_comm
    _ = _ := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun p _ =>
        Finset.sum_congr rfl fun l _ => by ring

/-- Transfer the genuine coordinate curvature intertwiner to the
actual frame matrices. The source and target frames may be boosted;
their exact transport equation is supplied by the parallel-frame and
boost theorems above. -/
theorem helical_affineFrameRiemann_intertwine {Ω : ℝ} {g : MetricField}
    (hg : GaussianNullVacuumData4 S Ω g) (s : ℝ) {z : E}
    (hz : z ∈ c.helicalOverlap d Ω s) {B C Q : Matrix I I ℝ}
    (hB : B.det ≠ 0) (hC : C.det ≠ 0) (hQ : Q.det ≠ 0)
    (hframe : c.helicalJacobian d Ω s z * B = C * Q) :
    vectorPush (fun a b => Q a b) (c.affineFrameRiemann g B z) =
      lowerPull (fun a b => Q a b)
        (d.affineFrameRiemann g C (c.helicalChartMap d Ω s z)) := by
  let J := c.helicalJacobian d Ω s z
  let T := c.affineFrameRiemann g B z
  let V := d.affineRiemann g (c.helicalChartMap d Ω s z)
  have hsource : vectorPush (fun a b => B a b) T =
      lowerPull (fun a b => B a b) (c.affineRiemann g z) := by
    funext k i
    exact vectorPush_mixedPull B hB _ k i
  have h := congrArg (vectorPush (fun a b => J a b)) hsource
  rw [← vectorPush_matrix_mul, vectorPush_lowerPull_comm,
    c.helical_affineRiemann_intertwine d hg s hz, ← lowerPull_matrix_mul] at h
  have hh := frameTensor_transfer C Q (J * B) T V hC hQ hframe h
  have h' := congrArg (lowerPull (fun a b => Q a b)) hh
  rw [← lowerPull_matrix_mul, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hQ),
    lowerPull_one] at h'
  exact h'.symm

end NormalChart4
end TruthMines.Results.SubsonicExtremalHorizonCollarRigidity
