module
public import TruthMines.Results.MyersPerryRigidity.ReferenceVacuum
public import TruthMines.Results.MyersPerryRigidity.ReferenceRadial

/-! Joint satisfiability of the metric hypotheses for every spin pair. -/

@[expose] public noncomputable section
open TruthMines.Results.FiveDimDegenerateHawkingRigidity
open scoped ContDiff
open Set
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
    have hv := ricci5_eq_zero_of_dense_chart_pullback
      Ref.open_belt Ref.open_ref Ref.smooth_ingoing Ref.maps Ref.dense hs
      (fun w _ => Ref.symmetric a b (coords w)) (Ref.smooth_model a b (Ref.mass a b))
      (Ref.pullback a b) (fun _ hw => Ref.model_det_ne a b _ hw)
      (fun _ hw => (Ref.det_neg a b hw).ne)
      (fun _ hw => Ref.ricci_model a b _ hw) (coords.symm x) he i j
    simpa only [ricci_coords, ContinuousLinearEquiv.apply_symm_apply] using hv
  null _ hx := Ref.null a b hx

theorem reference_witness (a b : ℝ) {ε : ℝ} (he : 0 < ε) :
    StationaryVacuum (reference a b) {x | 0 < r x} ∧
      Close (reference a b) (reference a b) (2+(1+a^2)*(1+b^2)) ε := by
  refine ⟨reference_stationaryVacuum a b, ?_⟩
  intro x _ i j
  have hd (k : I) : D k (fun _ => 0) = fun _ => 0 := by
    funext w
    simp [D, Coordinate.partialAlong]
  simp [hd, he]
end TruthMines.Results.MyersPerryRigidity
