/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeInteriorLogAxial3
public import TruthMines.Results.KerrDeSitterUniqueness.NativeOpenHorizonDensity3Harnack
import Mathlib.Tactic

/-! The actual open-horizon density in the three-dimensional
weighted equation is normalized by the true value at the center.
The original point is exactly a radial line point in the genuine
lift, including at the horizon. -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Metric
open scoped Topology ContDiff
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Core.Analysis.EllipticRegularity
open TruthMines.Core.Analysis.EllipticRegularity.Frequency

namespace TruthMines.Results.KerrDeSitterUniqueness.RadialLift

def horizonNormalizedDensity3 (S:Space)(right:Bool)(c:ℝ)(z:E₃):ℝ:=
  horizonDensityLift3 S right z/horizonDensityLift3 S right (nativeOpenHorizonCenter3 c)

theorem horizonNormalizedDensity3_smooth (S:Space)(right:Bool)(c:ℝ):
    ContDiff ℝ ∞ (horizonNormalizedDensity3 S right c):=
  (horizonDensityLift3_smooth S right).div_const _

theorem horizonNormalizedAxial3_superharmonic (S:Space)(T:GlobalTwist S)(right:Bool){c:ℝ}
    (hc:nativeOpenHorizonCenter3 c∈horizonCylinder3 S){z:E₃}
    (hz:z∈horizonCylinder3 S):
    conductivityDiv (horizonNormalizedDensity3 S right c) (horizonLogAxial3 S right) z≤0:=by
  have h0:0<horizonDensityLift3 S right (nativeOpenHorizonCenter3 c):=
    horizonDensityLift3_pos S right hc
  have ho:IsOpen (horizonCylinder3 S):=horizonCylinder3_open S
  unfold horizonNormalizedDensity3
  rw [conductivityDiv_div_const (horizonDensityLift3_smooth S right).contDiffAt
      ((horizonLogAxial3_smoothOn S right).contDiffAt (ho.mem_nhds hz))]
  exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr h0.le)
    (horizonLogAxial3_superharmonic S T right hz)

def nativeOpenHorizonInwardDistance (S:Space)(right:Bool)(x:ℝ):ℝ:=
  S.μ*(if right then Real.pi-x else x)

def nativeOpenHorizonRadialPoint3 (r c:ℝ):E₃:=WithLp.toLp 2 ![r,0,c]

theorem nativeOpenHorizonRadialPoint3_radial {r:ℝ}(hr:0≤r)(c:ℝ):
    radialPoint (nativeOpenHorizonRadialPoint3 r c)=(r,c):=by
  have H:‖radialProj (nativeOpenHorizonRadialPoint3 r c)‖^2=r^2:=by
    rw [radialNorm_sq]
    change r^2+0^2=r^2
    ring
  have h:‖radialProj (nativeOpenHorizonRadialPoint3 r c)‖=r:=by
    nlinarith [norm_nonneg (radialProj (nativeOpenHorizonRadialPoint3 r c))]
  exact Prod.ext h rfl

theorem nativeOpenHorizonRadialPoint3_dist {r:ℝ}(hr:0≤r)(c:ℝ):
    dist (nativeOpenHorizonRadialPoint3 r c) (nativeOpenHorizonCenter3 c)=r:=by
  rw [dist_eq_norm]
  have H:‖nativeOpenHorizonRadialPoint3 r c-nativeOpenHorizonCenter3 c‖^2=r^2:=by
    rw [EuclideanSpace.norm_sq_eq,Fin.sum_univ_three]
    simp only [Real.norm_eq_abs,sq_abs]
    change (r-0)^2+((0:ℝ)-0)^2+(c-c)^2=r^2
    ring
  nlinarith [norm_nonneg (nativeOpenHorizonRadialPoint3 r c-nativeOpenHorizonCenter3 c)]

theorem nativeOpenHorizonInwardDistance_nonneg (S:Space)(right:Bool){x:ℝ}
    (hx:x∈Icc 0 Real.pi):0≤nativeOpenHorizonInwardDistance S right x:=by
  cases right
  · exact mul_nonneg S.μ_pos.le hx.1
  · exact mul_nonneg S.μ_pos.le (sub_nonneg.mpr hx.2)

theorem nativeOpenHorizonInwardDistance_eq (S:Space)(right:Bool)(x y:ℝ):
    horizonOrbit S right (nativeOpenHorizonInwardDistance S right x,y)=(x,y):=by
  apply Prod.ext
  · cases right <;> simp [horizonOrbit,nativeOpenHorizonInwardDistance] <;> field_simp [S.μ_pos.ne']
    ring
  · rfl

theorem nativeOpenHorizonLogAxial3_at (S:Space)(right:Bool){x:ℝ}
    (hx:x∈Icc 0 Real.pi)(y:ℝ):
    horizonLogAxial3 S right (nativeOpenHorizonRadialPoint3
      (nativeOpenHorizonInwardDistance S right x) y)=Real.log (S.V (x,y)):=by
  unfold horizonLogAxial3 horizonAxialLift3 lift3 horizonAxialProfile
  rw [nativeOpenHorizonRadialPoint3_radial (nativeOpenHorizonInwardDistance_nonneg S right hx)]
  change Real.log (S.V (horizonOrbit S right (nativeOpenHorizonInwardDistance S right x,y)))=_
  rw [nativeOpenHorizonInwardDistance_eq]

end TruthMines.Results.KerrDeSitterUniqueness.RadialLift
end
