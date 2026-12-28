/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.NativeBoostMetricSmooth5
public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.StationaryWaveGauge5

@[expose] public noncomputable section

open Finset Function Matrix Set
open scoped ContDiff BigOperators InnerProductSpace Real
open TruthMines.Core.Geometry.Lorentzian

namespace TruthMines.Results.FiveDimDegenerateHawkingRigidity
open UnadaptedReslicing

lemma stationaryChart_time_zero5 (Ω₁ Ω₂ : ℝ) {x : Vec5} (ht : x 0=0) :
    stationaryChart5 Ω₁ Ω₂ x=x := by
  unfold stationaryChart5
  rw [ht,zero_mul,zero_mul,rotT2_4_zero,←ht,embed4_5_proj4]

lemma stationaryChart_deriv_spatial_zero5 (Ω₁ Ω₂ : ℝ) {x : Vec5} (ht : x 0=0) (i : Fin 4) :
    fderiv ℝ (stationaryChart5 Ω₁ Ω₂) x (basisVec5 i.succ)=basisVec5 i.succ := by
  let v:=basisVec5 i.succ
  have hv : v 0=0 := by
    unfold v basisVec5
    simp [EuclideanSpace.single,Fin.succ_ne_zero]
  have hd : DifferentiableAt ℝ (stationaryChart5 Ω₁ Ω₂) x :=
    (stationaryChart5_smooth Ω₁ Ω₂).contDiffAt.differentiableAt (by simp)
  have h : HasFDerivAt (stationaryChart5 Ω₁ Ω₂) (fderiv ℝ (stationaryChart5 Ω₁ Ω₂) x) (x+(0:ℝ) • v) := by
    simpa only [zero_smul,add_zero] using hd.hasFDerivAt
  have hpath : HasDerivAt (fun t : ℝ=>x+t • v) v 0 := by
    simpa using (((hasDerivAt_id (0:ℝ)).smul_const v).const_add x)
  have he : (fun t : ℝ=>stationaryChart5 Ω₁ Ω₂ (x+t • v))=(fun t : ℝ=>x+t • v) := by
    funext t
    apply stationaryChart_time_zero5
    simp [PiLp.add_apply,PiLp.smul_apply,ht,hv]
  have hh := h.comp_hasDerivAt 0 hpath
  change HasDerivAt (fun t=>stationaryChart5 Ω₁ Ω₂ (x+t • v)) _ 0 at hh
  rw [he] at hh
  have hv' := hh.unique hpath
  exact hv'

end TruthMines.Results.FiveDimDegenerateHawkingRigidity
