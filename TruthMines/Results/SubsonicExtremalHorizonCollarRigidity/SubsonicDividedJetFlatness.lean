/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.SubsonicExtremalHorizonCollarRigidity.NormalChartRadialDivision

/-!
# Generator flatness under true smooth radial division

The generator derivative commutes with multiplication by the
signed radial coordinate. The actual radial Leibniz recurrence
therefore transfers arbitrary-order zero generator jets to a
smooth divided coefficient. No estimate is made by differentiating
a singular off-horizon quotient.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open Filter Set
open scoped ContDiff Topology

namespace TruthMines.Results.SubsonicExtremalHorizonCollarRigidity

open TruthMines.Core.Geometry.Lorentzian

lemma D0_radial_coordinate (z:E) : D 0 (fun y:E=>y 1) z=0 := by
  unfold D Coordinate.partialAlong
  change fderiv ℝ (ContinuousLinearMap.proj (1:I):E→L[ℝ]ℝ) z (e 0)=0
  rw [ContinuousLinearMap.fderiv]
  simp [e]

lemma D0_radialDivision_eq {U:Set E} {R:ℝ} (hU:IsOpen U) {f:E→ℝ}
    (hf:ContDiffOn ℝ ∞ f (radialCylinder U R))
    (h0:∀ z∈radialCylinder U R,z 1=0→ f z=0)
    {z:E} (hz:z∈radialCylinder U R) :
    D 0 f z=z 1*D 0 (radialDivision f) z := by
  have ho:=radialCylinder_open hU R
  have hq:=radialDivision_smooth hU hf
  have he:f=ᶠ[𝓝 z] fun y=>y 1*radialDivision f y := by
    filter_upwards [ho.mem_nhds hz] with y hy
    have h:=radialDivision_eq hU hf hy
    rw [h0 _ (radialCylinder_scale_unit hy ⟨le_rfl,zero_le_one⟩) (by simp),sub_zero] at h
    exact h
  rw [D_congr_nhds he]
  change Coordinate.partialAlong e 0 (fun y=>y 1*radialDivision f y) z=_
  have hcoord : DifferentiableAt ℝ (fun y:E=>y 1) z :=
    (ContinuousLinearMap.proj (1:I):E→L[ℝ]ℝ).differentiableAt
  rw [Coordinate.partialAlong_mul e
    hcoord
    ((hq.contDiffAt (ho.mem_nhds hz)).differentiableAt (by simp))]
  change D 0 (fun y:E=>y 1) z*radialDivision f z+z 1*D 0 (radialDivision f) z=_
  rw [D0_radial_coordinate,zero_mul,zero_add]

theorem radialDivision_preserves_generator_flatness {U:Set E} {R:ℝ} (hU:IsOpen U)
    {f:E→ℝ} (hf:ContDiffOn ℝ ∞ f (radialCylinder U R))
    (h0:∀ z∈radialCylinder U R,z 1=0→ f z=0)
    (hflat:∀ n:ℕ,∀ z∈radialCylinder U R,z 1=0→ (D 1)^[n] (D 0 f) z=0) :
    ∀ n:ℕ,∀ z∈radialCylinder U R,z 1=0→ (D 1)^[n] (D 0 (radialDivision f)) z=0 := by
  have ho:=radialCylinder_open hU R
  have hq:=D_smooth ho (radialDivision_smooth hU hf) 0
  have he:∀ n:ℕ,∀ z∈radialCylinder U R,
      (D 1)^[n] (D 0 f) z=(D 1)^[n] (fun y=>y 1*D 0 (radialDivision f) y) z := by
    intro n
    induction n with
    | zero=>exact fun z hz=>D0_radialDivision_eq hU hf h0 hz
    | succ n ih=>
      intro z hz
      simp only [Function.iterate_succ_apply']
      apply D_congr_nhds _ 1
      filter_upwards [ho.mem_nhds hz] with y hy
      exact ih y hy
  intro n z hz hr
  have h:=hflat (n+1) z hz hr
  rw [he _ z hz,D_iter_radial_mul ho hq n hz,hr,zero_mul,add_zero] at h
  exact (mul_eq_zero.mp h).resolve_left (by positivity)

end TruthMines.Results.SubsonicExtremalHorizonCollarRigidity

