module
public import TruthMines.Results.MyersPerryRigidity.ReferenceVacuum
public import TruthMines.Results.MyersPerryRigidity.ReferenceFamily
import TruthMines.Core.Geometry.Lorentzian.CoordinateCurvaturePullback

/-! Joint satisfiability of the metric hypotheses for every spin pair. -/

@[expose] public noncomputable section
open TruthMines.Results.FiveDimDegenerateHawkingRigidity
open scoped ContDiff
open Set Filter Topology
namespace TruthMines.Results.MyersPerryRigidity

open TruthMines.Core.Geometry.Lorentzian

theorem reference_stationaryVacuum (a b : ℝ) :
    StationaryVacuum (reference a b) {x | 0 < r x} where
  domain := Ref.open_domain
  covers _ hx := lt_of_lt_of_le zero_lt_one hx
  invariant t x hx := by
    change 0 < r (shift t x)
    rwa [Ref.r_shift]
  stationary t x _ := Ref.stationary a b t x
  smooth := Ref.smooth a b
  symmetric x _ := Ref.symmetric a b x
  determinant _ hx := Ref.det_neg a b hx
  spatial _ hx := Ref.spatial a b hx
  vacuum x hx i j := by
    have hs (i j : I) : ContDiffOn ℝ ∞
        (fun w => (reference a b ∘ coords) w i j) Ref.domain :=
      (Ref.smooth a b i j).comp coords.contDiff.contDiffOn (fun _ hw => hw)
    have he : coords.symm x ∈ Ref.domain := by simpa [Ref.domain] using hx
    have hv := Coordinate.ricci_eq_zero_of_dense_chart_pullback basisVec5 proj5CLM
      (fun u => by
        simpa [basisVec5, proj5CLM] using
          ((EuclideanSpace.basisFun (Fin 5) ℝ).sum_repr u).symm)
      Ref.open_belt Ref.open_ref Ref.smooth_ingoing Ref.maps Ref.dense hs
      (fun w _ => Ref.symmetric a b (coords w)) (Ref.smooth_model a b (Ref.mass a b))
      (Ref.pullback a b) (fun _ hw => Ref.model_det_ne a b _ hw)
      (fun _ hw => (Ref.det_neg a b hw).ne)
      (fun _ hw => Ref.ricci_model a b _ hw) (coords.symm x) he i j
    change ricci5 (reference a b ∘ coords) (coords.symm x) i j = 0 at hv
    simpa only [ricci_coords, ContinuousLinearEquiv.apply_symm_apply] using hv
  null _ hx := Ref.null a b hx

/-- A full parameter neighborhood consists of actual comparison metrics,
even when one spin is zero. -/
theorem reference_nearby (a b : ℝ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ q : ℝ × ℝ in 𝓝 (a,b), StationaryVacuum (reference q.1 q.2) {x | 0 < r x} ∧
      Close (reference q.1 q.2) (reference a b) (2+(1+a^2)*(1+b^2)) ε :=
  (Ref.family_close a b he).mono fun _ h => ⟨reference_stationaryVacuum _ _,h⟩

theorem reference_witness (a b : ℝ) {ε : ℝ} (he : 0 < ε) :
    StationaryVacuum (reference a b) {x | 0 < r x} ∧
      Close (reference a b) (reference a b) (2+(1+a^2)*(1+b^2)) ε :=
  (reference_nearby a b he).self_of_nhds

end TruthMines.Results.MyersPerryRigidity
