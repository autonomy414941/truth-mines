import TruthMines.UnitEquilateralTriangleDensity.HorizontalStripLowerBound
import TruthMines.UnitEquilateralTriangleDensity.PeriodicTorusReduction
import TruthMines.UnitEquilateralTriangleDensity.SpectralDualBound
import TruthMines.UnitEquilateralTriangleDensity.SpectralFloorCertificate
import TruthMines.UnitEquilateralTriangleDensity.MaskZetaChecker
import TruthMines.UnitEquilateralTriangleDensity.IsometryDecompCert
import TruthMines.UnitEquilateralTriangleDensity.MaskBoundCert

/-!
# Main Bounds on the Unit Equilateral Triangle Avoiding Density (`1 / 2 ≤ C₁₀₀ ≤ 1726 / 3125`)

Synthesizes the periodic horizontal-strip lower bound (`1 / 2 ≤ C₁₀₀`), the periodic torus
reduction, the Fourier-Bessel spectral dual inequality (`H(t) ≥ -46382200` for all `t > 0`),
and the `23`-point coupled Moser-spindle inclusion-exclusion and planar-isometry orbit
certificates (`K = 100000000`, `H(0) = 337370859`, `B = 146680780`) to establish
`1 / 2 ≤ unitEquilateralSupremeDensity ≤ 1726 / 3125 = 0.55232`.
-/

set_option autoImplicit false

namespace TruthMines.UnitEquilateralTriangleDensity

open MeasureTheory

private lemma coupledSpindleRwList_weight_sum :
    (coupledSpindleRwList.map fun rw => rw.2).sum = (337370859 : ℝ) := by
  unfold coupledSpindleRwList coupledSpindlePairSpec
  norm_num

/-- Every measurable subset `S ⊆ (ℝ / ℤ)²` avoiding scaled unit equilateral triangles of side
`1 / L` (`L > 0`) has Haar volume at most `1726 / 3125 = 0.55232`. -/
theorem torus_volume_le_1726_div_3125 {L : ℝ} (hL : 0 < L)
    {S : Set Torus2} (hS : MeasurableSet S) (hAvoid : AvoidsTorusEquilateralTriangle L S) :
    (volume S).toReal ≤ 1726 / 3125 := by
  refine volume_torus_le_of_spectral_certificate hL hS hAvoid
    coupledSpindlePoint coupledSpindleFinTriangles coupledSpindleFinTriangles_equilateral
    coupledSpindleMons coupledSpindleRwList
    (K := 100000000) (B := 146680780) (a := -46382200) (u_bound := 1726 / 3125)
    (coupledSpindle_mask_bound
      coupledSpindle_baseRawEquiv_ok
      coupledSpindle_isoEquiv_ok
      coupledSpindlePolyTree_wf_ok
      coupledSpindle_allBaseSlices_ok)
    (coupledSpindle_torus_decomp coupledSpindleIsoTree_decomp_ok hL hS)
    spectral_floor_coupledSpindle
    (by norm_num) (by norm_num) ?_ ?_
  · rw [coupledSpindleRwList_weight_sum]; norm_num
  · rw [coupledSpindleRwList_weight_sum]; norm_num

/-- Every Lebesgue-measurable subset `E ⊆ ℝ²` avoiding unit equilateral triangles has upper
Banach density at most `1726 / 3125 = 0.55232`. -/
theorem upperBanachDensity_le_1726_div_3125 {E : Set Plane}
    (hEm : MeasurableSet E) (hEa : AvoidsUnitEquilateralTriangle E) :
    upperBanachDensity E ≤ 1726 / 3125 :=
  upperBanachDensity_le_of_torus_bound
    (fun hL4 _ hSm hSa => torus_volume_le_1726_div_3125 (by linarith) hSm hSa) hEm hEa

/-- **New Upper Bound on Optimization Constant `C₁₀₀`:**
`unitEquilateralSupremeDensity ≤ 1726 / 3125 = 0.55232`. -/
theorem unitEquilateralSupremeDensity_le_1726_div_3125 :
    unitEquilateralSupremeDensity ≤ 1726 / 3125 :=
  unitEquilateralSupremeDensity_le_of_torus_bound
    (fun hL4 _ hSm hSa => torus_volume_le_1726_div_3125 (by linarith) hSm hSa)

/-- **Two-Sided Bounds on `C₁₀₀` (`1 / 2 ≤ C₁₀₀ ≤ 1726 / 3125 = 0.55232`):**
Combines the Erdős et al. (1973) periodic horizontal-strip lower bound `1 / 2` with the
`23`-point coupled Moser-spindle spectral-inclusion-exclusion upper bound `1726 / 3125`. -/
theorem unitEquilateralSupremeDensity_bounds :
    (1 / 2 : ℝ) ≤ unitEquilateralSupremeDensity ∧
      unitEquilateralSupremeDensity ≤ 1726 / 3125 :=
  ⟨half_le_unitEquilateralSupremeDensity, unitEquilateralSupremeDensity_le_1726_div_3125⟩

end TruthMines.UnitEquilateralTriangleDensity
