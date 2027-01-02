/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.BlackRingRigidity.RingOpticalMinimum
public import TruthMines.Results.BlackRingRigidity.RingFixedToroidalLevel
import TruthMines.Core.Geometry.Lorentzian.CoordinateCurvaturePullback
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! The genuine stationary horizontal density current. Its divergence
on the null cylinder is the metric density times the expansion. -/

@[expose] public noncomputable section
open Set Filter Topology Matrix
open scoped ContDiff
open TruthMines.Results.FiveDimDegenerateHawkingRigidity
open TruthMines.Results.FiveDimDegenerateHawkingRigidity.IKFive
open TruthMines.Results.MyersPerryRigidity (scalarBox coords translate)
open TruthMines.Results.MyersPerryRigidity.Multiplier
open TruthMines.Results.MyersPerryRigidity.Optics (cov)
namespace TruthMines.Results.BlackRingRigidity.RingOptics
open TruthMines.Results.BlackRingRigidity.RingModel
open TruthMines.Results.BlackRingRigidity.RingComparison

variable {ν : ℝ} {g : MetricField} {U : Set E} {x : Vec5}

def flux (ν : ℝ) (m : Sym2Field5) : Current := nativeScalarFlux5 m (level ν)

theorem cd_current (hν : 0<ν) (h : StationaryVacuum ν g U) (i : I) :
    ContDiffOn ℝ ∞ (fun y=>flux ν (g ∘ coords) y i) (region ν U) :=
  cd_flux (region_patch h) (region_level hν _) i

theorem radial_component (ν : ℝ) (m : Sym2Field5) (x : Vec5) :
    cov (level ν) x ⬝ᵥ flux ν m x=nativeMetricDensity5 m x*normSq ν m x := by
  unfold normSq pair
  rw [Finset.mul_sum]
  unfold flux nativeScalarFlux5 grad dotProduct cov
  exact Finset.sum_congr rfl fun i _=>by ring

def horizontal (ν : ℝ) (m : Sym2Field5) (x : Vec5) : E :=
  flux ν m x-(nativeMetricDensity5 m x*normSq ν m x) • coords (ray ν x)

theorem horizontal_tangent (hν : 0<ν) {m : Sym2Field5} (hx : x∈domain ν) :
    cov (level ν) x ⬝ᵥ horizontal ν m x=0 := by
  rw [horizontal,dotProduct_sub,dotProduct_smul,radial_component,ray_cov hν hx,
    smul_eq_mul,mul_one,sub_self]

theorem cd_horizontal (hν : 0<ν) (h : StationaryVacuum ν g U) (i : I) :
    ContDiffOn ℝ ∞ (fun y=>horizontal ν (g ∘ coords) y i) (region ν U) := by
  have hr : ContDiffOn ℝ ∞ (fun y => coords (ray ν y)) (region ν U) :=
    (coords.contDiff.comp_contDiffOn (ray_cd hν)).mono (inter_subset_right (s := coords ⁻¹' U))
  exact (cd_current hν h i).sub
    (((nativeMetricDensity_smooth5 (region_patch h).hg (region_patch h).hd).mul
      (cd_norm hν h)).mul ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : I => ℝ) i).contDiff.comp_contDiffOn hr))

theorem horizontal_div (hν : 0<ν) (hν1 : ν<1) (h : StationaryVacuum ν g U)
    (hx : level ν x=1) :
    div (horizontal ν (g ∘ coords)) x =
      nativeMetricDensity5 (g ∘ coords) x*expansion ν (g ∘ coords) x := by
  let m := g ∘ coords
  let den := nativeMetricDensity5 m
  let N := normSq ν m
  let R := fun y=>coords (ray ν y)
  have hp := region_patch h
  have hu := covers hν hν1 h hx
  have hden := diff hp hu (nativeMetricDensity_smooth5 hp.hg hp.hd)
  have hN := diff hp hu (cd_norm hν h)
  have hNx : N x=0 := null h hx
  have hR (i : I) : DifferentiableAt ℝ (fun y=>R y i) x :=
    diff hp hu ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : I => ℝ) i).contDiff.comp_contDiffOn
      ((coords.contDiff.comp_contDiffOn (ray_cd hν)).mono (inter_subset_right (s := coords ⁻¹' U))))
  have he (i : I) : pderiv5 i (fun y=>horizontal ν m y i) x=
      pderiv5 i (fun y=>flux ν m y i) x-den x*(pderiv5 i N x)*R x i := by
    have hsub : pderiv5 i (fun y=>flux ν m y i-(den y*N y)*R y i) x =
        pderiv5 i (fun y=>flux ν m y i) x - pderiv5 i (fun y=>(den y*N y)*R y i) x :=
      TruthMines.Core.Geometry.Lorentzian.Coordinate.partialAlong_sub basisVec5
        (diff hp hu (cd_current hν h i)) ((hden.fun_mul hN).fun_mul (hR i)) i
    change pderiv5 i (fun y=>flux ν m y i-(den y*N y)*R y i) x=_
    rw [hsub,pd_prod (hden.fun_mul hN) (hR i),pd_prod hden hN]
    change pderiv5 i (fun y => flux ν m y i) x -
        ((pderiv5 i den x * N x + den x * pderiv5 i N x) * R x i +
          (den x * N x) * pderiv5 i (fun y => R y i) x) = _
    rw [hNx]
    ring
  dsimp only [m] at he
  unfold div
  simp only [he,Finset.sum_sub_distrib]
  rw [show (∑ i, pderiv5 i (fun y => flux ν (g ∘ coords) y i) x) =
      div (nativeScalarFlux5 (g ∘ coords) (level ν)) x from rfl,
    wave_div hp hu (region_level hν U),expansion]
  change nativeMetricDensity5 m x*scalarBox m (level ν) x-
      (∑ i,den x*pderiv5 i N x*R x i)=den x*(scalarBox m (level ν) x-rate ν N x)
  rw [mul_sub,rate,evaluate,Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _=>?_
  change den x*pderiv5 i N x*ray ν x i=den x*(ray ν x i*pderiv5 i N x)
  ring

end TruthMines.Results.BlackRingRigidity.RingOptics
