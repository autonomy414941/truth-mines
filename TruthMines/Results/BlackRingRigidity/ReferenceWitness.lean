/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.BlackRingRigidity.ReferenceNormal
public import TruthMines.Results.BlackRingRigidity.CanonicalRingVacuum
import TruthMines.Core.Geometry.Lorentzian.CoordinateCurvaturePullback
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity

/-! Actual non-vacuity of the fixed balanced black-ring exterior.
Ricci-flatness is transported from the canonical two-variable metric
on its dense chart, then extended to both axes and the horizon by
continuity. -/

@[expose] public noncomputable section
open Set Matrix TruthMines.Core.Geometry.Lorentzian
open scoped ContDiff
namespace TruthMines.Results.BlackRingRigidity.RingModel

private def pcoord (i : I) : E →L[ℝ] ℝ := ContinuousLinearMap.proj i

private theorem coordinate_frame (u : E) :
    u=∑ i, pcoord i u • e i := by
  ext j
  simp [pcoord,e,Finset.sum_apply,Pi.single_apply]

theorem metric_smooth (ν : ℝ) (i j : I) : ContDiffOn ℝ ∞ (fun x => metric ν x i j) (belt ν) :=
  ((table ν i j).smooth_on (fun _ hx => table_defined hx i j)).congr
    (fun x _ => (table_value ν x i j).symm)

theorem metric_symmetric (ν : ℝ) (x : E) : (metric ν x).IsSymm := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

theorem metric_det_ne {ν : ℝ} (hν : 0<ν) (hν1 : ν<1) {x : E} (hx : x∈belt ν) :
    (metric ν x).det≠0 := by
  rcases hx with ⟨hF1,hF2,hG1,hG2,hD⟩
  obtain ⟨hR,hK⟩ := nonzero_scales hν hν1
  rw [metric,canonical_det_raw hF1 hF2 hG1 hG2 hD]
  exact div_ne_zero (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero _ hR))
    (pow_ne_zero _ hK)) (pow_ne_zero _ hF1)) (pow_ne_zero _ hD)

theorem reference_ricci_slit {ν : ℝ} (hν : 0<ν) (hν1 : ν<1) {x : E}
    (hx : x∈slit ν) (i j : I) :
    Coordinate.ricci (Coordinate.riemann D (Coordinate.christoffel D (reference ν))) x i j=0 := by
  have hpb (y : E) (hy : y∈slit ν) :
      reference ν y= (Coordinate.jacobian e pcoord (chart ν) y).transpose *
        metric ν (chart ν y) * Coordinate.jacobian e pcoord (chart ν) y := (chart_pullback hν hν1 hy).symm
  have hsub : slit ν⊆ringRegular := fun _ hy => hy.1
  have hRic := Coordinate.ricci_pullback e pcoord coordinate_frame
    (slit_open ν) (belt_open ν) (chart_smooth ν) (chart_mapsTo hν hν1)
    (metric_smooth ν) (fun y _ => metric_symmetric ν y)
    (fun a b => (contDiffOn_reference hν hν1 a b).mono hsub)
    hpb (fun y hy => (reference_det_neg hν hν1 hy.1).ne)
    (fun y hy => metric_det_ne hν hν1 hy) hx i j
  refine hRic.trans ?_
  refine Finset.sum_eq_zero fun q _ => Finset.sum_eq_zero fun l _ => ?_
  have hz : Coordinate.ricci (Coordinate.riemann (Coordinate.partialAlong e)
      (Coordinate.christoffel (Coordinate.partialAlong e) (metric ν))) (chart ν x) q l = 0 :=
    canonical_ricci_zero hν hν1 (chart_mapsTo hν hν1 hx) q l
  rw [hz, zero_mul, zero_mul]

theorem reference_ricci {ν : ℝ} (hν : 0<ν) (hν1 : ν<1) {x : E}
    (hx : x∈ringRegular) (i j : I) :
    Coordinate.ricci (Coordinate.riemann D (Coordinate.christoffel D (reference ν))) x i j=0 :=
  extend_slit_eq hν
    ((Coordinate.smooth_ricci e ringRegular_open (contDiffOn_reference hν hν1)
      (fun x hx => (reference_det_neg hν hν1 hx).ne) i j).continuousOn)
    continuousOn_const (fun y hy => reference_ricci_slit hν hν1 hy i j) hx

/-- The exact specified Cartesian metric satisfies the full native
stationary-vacuum input, including the null horizon, for every spin. -/
theorem reference_stationaryVacuum {ν : ℝ} (hν : 0<ν) (hν1 : ν<1) :
    StationaryVacuum ν (reference ν) ringRegular where
  domain := ringRegular_open
  covers x hx := (rho_pos_iff hν x).mp (zero_lt_one.trans_le hx)
  invariant t y hy := by
    change 0<sigma0 y at hy
    change 0<sigma0 (shift t y)
    simpa using hy
  stationary t x _ := reference_stationary ν t x
  smooth := contDiffOn_reference hν hν1
  symmetric x _ := reference_symmetric ν x
  determinant _ hx := reference_det_neg hν hν1 hx
  spatial _ hx u h0 hu := reference_spatial hν hν1 hx u h0 hu
  vacuum _ hx i j := reference_ricci hν hν1 hx i j
  null _ hx := reference_null hν hν1 hx

theorem reference_close {ν ε : ℝ} (hε : 0<ε) : Close ν (reference ν) (reference ν) ε := by
  intro _x _ i j
  change |reference ν _x i j - reference ν _x i j| < ε ∧
    (_ → ∀ k, |D k (fun y => reference ν y i j - reference ν y i j) _x| < ε) ∧
    (_ → ∀ k l, |D k (D l (fun y => reference ν y i j - reference ν y i j)) _x| < ε)
  have he : (fun y : E => reference ν y i j - reference ν y i j) = (fun _ => 0) :=
    funext fun _ => sub_self _
  have hd (l : I) : D l (fun _ : E => (0 : ℝ)) = (fun _ => 0) :=
    funext fun z => Coordinate.partialAlong_const e l 0 z
  rw [he]
  refine ⟨by simpa using hε, fun _ k => by rw [hd k]; simpa using hε,
    fun _ k l => by rw [hd l, hd k]; simpa using hε⟩

end TruthMines.Results.BlackRingRigidity.RingModel
