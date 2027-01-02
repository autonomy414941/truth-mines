/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeActualInteriorAxialHolder
public import TruthMines.Results.KerrDeSitterUniqueness.NativeCornerPhysicalDensity6
import Mathlib.Tactic

/-! The finite four-chart geometry of the physical closed orbit
rectangle. All radii here are the *usable final* local radii, not
the radii before any analytic induction. The cap choices are
sequential: the corner radius fixes the axis and horizon margins,
the axis radius fixes the interior angular margin, and the
horizon/corner radii fix the interior longitudinal margin. This
module establishes only the actual evaluation geometry. -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Metric
open scoped Topology
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.BulkVariation

namespace TruthMines.Results.KerrDeSitterUniqueness.RadialLift

/-- The prescribed positive angular margin for the final interior
chart, chosen after the actual corner and ordinary-axis radii. -/
def physicalWindowInteriorAngularMargin (rc ra:ℝ):ℝ:=
  min (ra/4) (min (rc/8) (Real.pi/8))

theorem physicalWindowInteriorAngularMargin_bounds {rc ra:ℝ}(hc:0<rc)(ha:0<ra):
    let δ:=physicalWindowInteriorAngularMargin rc ra
    0<δ∧δ≤ra/4∧δ≤rc/8∧δ≤Real.pi/8∧δ<Real.pi/2:=by
  let δ:=physicalWindowInteriorAngularMargin rc ra
  have h0:0<δ:=lt_min (by positivity) (lt_min (by positivity) (by positivity))
  have ha':δ≤ra/4:=min_le_left _ _
  have hc':δ≤rc/8:=(min_le_right _ _).trans (min_le_left _ _)
  have hπ:δ≤Real.pi/8:=(min_le_right _ _).trans (min_le_right _ _)
  exact ⟨h0,ha',hc',hπ,by linarith [Real.pi_pos]⟩

/-- Four-way rectangle cover with literal center margins and
strict reserve in every noncentral local evaluation. -/
theorem physicalWindow_rectangle_cover {L rc ra rh ma mh mi x y:ℝ}
    (hrc:0<rc)(hra:0<ra)(_hrh:0<rh)
    (hma:0<ma)(_hmh:0<mh)(hmi:0<mi)
    (ha:4*ma≤rc/8)(hh:4*mh≤rc/8)(hi:mi≤min rh rc/32)
    (hx:x∈Icc 0 L)(hy:y∈Icc 0 Real.pi):
    let δ:=physicalWindowInteriorAngularMargin rc ra
    let dx:=min x (L-x)
    let dy:=min y (Real.pi-y)
    0≤dx∧0≤dy∧
      (dx+dy≤rc/4 ∨
      (4*ma≤x∧x+4*ma≤L∧dy≤ra/4) ∨
      (4*mh≤y∧y+4*mh≤Real.pi∧dx≤rh/4) ∨
      (y∈Icc δ (Real.pi-δ)∧2*mi≤x∧x+2*mi≤L)):=by
  let δ:=physicalWindowInteriorAngularMargin rc ra
  let dx:=min x (L-x)
  let dy:=min y (Real.pi-y)
  have hdx:0≤dx:=le_min hx.1 (sub_nonneg.mpr hx.2)
  have hdy:0≤dy:=le_min hy.1 (sub_nonneg.mpr hy.2)
  obtain ⟨hδ,hδa,hδc,hδπ,_⟩:=physicalWindowInteriorAngularMargin_bounds hrc hra
  have himh:mi≤rh/32:=hi.trans (div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num))
  have himc:mi≤rc/32:=hi.trans (div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num))
  have hdx1:dx≤x:=min_le_left _ _
  have hdx2:dx≤L-x:=min_le_right _ _
  have hdy1:dy≤y:=min_le_left _ _
  have hdy2:dy≤Real.pi-y:=min_le_right _ _
  refine ⟨hdx,hdy,?_⟩
  by_cases h:dy≤δ
  · by_cases h':4*ma≤dx
    · exact Or.inr (Or.inl ⟨h'.trans hdx1,by linarith,h.trans hδa⟩)
    · exact Or.inl (by linarith [lt_of_not_ge h',ha,hδc])
  · by_cases h':2*mi≤dx
    · exact Or.inr (Or.inr (Or.inr ⟨⟨(lt_of_not_ge h).le.trans hdy1,by linarith [lt_of_not_ge h]⟩,
        h'.trans hdx1,by linarith⟩))
    · by_cases h'':4*mh≤dy
      · exact Or.inr (Or.inr (Or.inl ⟨h''.trans hdy1,by linarith,by linarith [lt_of_not_ge h',himh]⟩))
      · exact Or.inl (by linarith [lt_of_not_ge h',lt_of_not_ge h'',himc,hh])

private theorem microscopicEuclidean_norm_le_add {a b:ℝ}(ha:0≤a)(hb:0≤b):
    ‖microscopicEuclidean (a,b)‖≤a+b:=by
  have E:‖microscopicEuclidean (a,b)‖^2=a^2+b^2:=by
    rw [EuclideanSpace.norm_sq_eq,Fin.sum_univ_two]
    simp [microscopicEuclidean,Real.norm_eq_abs,sq_abs]
  nlinarith [norm_nonneg (microscopicEuclidean (a,b)),mul_nonneg ha hb]

/-- Literal native corner, ordinary-axis, horizon and interior
evaluation maps cover the actual closed physical orbit rectangle.
The ordinary-axis and horizon coordinates are normal-first, the
corner has physical horizon coordinate first, and the interior
center is the normal-first physical pair (y,mu*x). In every case
the evaluation is in the inner quarter of the usable local ball. -/
theorem nativePhysicalWindow_finite_cover (S:Space)
    {rc ra rh ri ma mh mi:ℝ}
    (hrc:0<rc)(hra:0<ra)(hrh:0<rh)(hri:0<ri)
    (hma:0<ma)(hmh:0<mh)(hmi:0<mi)
    (ha:4*ma≤rc/8)(hh:4*mh≤rc/8)(hi:mi≤min rh rc/32)
    {p:OrbitPlane}(hp:p∈closedOrbitRect2):
    let L:=S.μ*Real.pi
    let δ:=physicalWindowInteriorAngularMargin rc ra
    (∃(right north:Bool)(z:E₂),z∈closedBall 0 (rc/4)∧0≤z 0∧0≤z 1∧
      cornerPhysicalOrbit S right north (euclideanPlane z)=p)∨
    (∃(north:Bool)(c:ℝ)(z:E₂),4*ma≤c∧c+4*ma≤L∧
      z∈closedBall 0 (ra/4)∧0≤z 0∧z 1=0∧
      axisPhysicalOrbit S north c (euclideanPlane z)=p)∨
    (∃(right:Bool)(d:ℝ)(z:E₂),4*mh≤d∧d+4*mh≤Real.pi∧
      z∈closedBall 0 (rh/4)∧0≤z 0∧z 1=0∧
      horizonTranslatedOrbit S right d (euclideanPlane z)=p)∨
    (∃c z:E₂,c 0∈Icc δ (Real.pi-δ)∧2*mi≤c 1∧c 1+2*mi≤L∧
      z∈closedBall 0 (ri/4)∧z=0∧interiorAxialChart S c z=p):=by
  let L:=S.μ*Real.pi
  let x:=S.μ*p.1
  let y:=p.2
  let δ:=physicalWindowInteriorAngularMargin rc ra
  let dx:=min x (L-x)
  let dy:=min y (Real.pi-y)
  have hx:x∈Icc 0 L:=⟨mul_nonneg S.μ_pos.le hp.1.1,
    mul_le_mul_of_nonneg_left hp.1.2 S.μ_pos.le⟩
  have hy:y∈Icc 0 Real.pi:=hp.2
  obtain ⟨hdx,hdy,H⟩:=physicalWindow_rectangle_cover hrc hra hrh hma hmh hmi ha hh hi hx hy
  obtain ⟨right,hright⟩:∃right:Bool,(if right then L-x else x)=dx:=by
    rcases le_total x (L-x) with h|h
    · exact ⟨false,(min_eq_left h).symm⟩
    · exact ⟨true,(min_eq_right h).symm⟩
  obtain ⟨north,hnorth⟩:∃north:Bool,(if north then y else Real.pi-y)=dy:=by
    rcases le_total y (Real.pi-y) with h|h
    · exact ⟨true,(min_eq_left h).symm⟩
    · exact ⟨false,(min_eq_right h).symm⟩
  have hxDiv:x/S.μ=p.1:=by dsimp[x];field_simp [S.μ_pos.ne']
  have hX:(if right then Real.pi-dx/S.μ else dx/S.μ)=p.1:=by
    rw [←hright]
    cases right
    · exact hxDiv
    · change Real.pi-(L-x)/S.μ=p.1
      dsimp[L,x]
      field_simp [S.μ_pos.ne']
      ring
  have hY:(if north then dy else Real.pi-dy)=p.2:=by
    rw [←hnorth]
    cases north
    · change Real.pi-(Real.pi-y)=p.2
      dsimp[y]
      ring
    · rfl
  change (∃(right north:Bool)(z:E₂),z∈closedBall 0 (rc/4)∧0≤z 0∧0≤z 1∧
      cornerPhysicalOrbit S right north (euclideanPlane z)=p)∨
    (∃(north:Bool)(c:ℝ)(z:E₂),4*ma≤c∧c+4*ma≤L∧
      z∈closedBall 0 (ra/4)∧0≤z 0∧z 1=0∧
      axisPhysicalOrbit S north c (euclideanPlane z)=p)∨
    (∃(right:Bool)(d:ℝ)(z:E₂),4*mh≤d∧d+4*mh≤Real.pi∧
      z∈closedBall 0 (rh/4)∧0≤z 0∧z 1=0∧
      horizonTranslatedOrbit S right d (euclideanPlane z)=p)∨
    (∃c z:E₂,c 0∈Icc δ (Real.pi-δ)∧2*mi≤c 1∧c 1+2*mi≤L∧
      z∈closedBall 0 (ri/4)∧z=0∧interiorAxialChart S c z=p)
  rcases H with hC|hA|hH|hI
  · let z:=microscopicEuclidean (dx,dy)
    have hz:z∈closedBall (0:E₂) (rc/4):=
      mem_closedBall_zero_iff.mpr ((microscopicEuclidean_norm_le_add hdx hdy).trans hC)
    refine Or.inl ⟨right,north,z,hz,hdx,hdy,?_⟩
    rw [show euclideanPlane z=(dx,dy) from microscopicEuclidean_plane _,cornerPhysicalOrbit_coords]
    exact Prod.ext hX hY
  · let z:=microscopicEuclidean (dy,0)
    have hz:z∈closedBall (0:E₂) (ra/4):=
      mem_closedBall_zero_iff.mpr ((microscopicEuclidean_norm_le_add hdy (show 0≤(0:ℝ) by norm_num)).trans
        (by simpa only [add_zero] using hA.2.2))
    refine Or.inr (Or.inl ⟨north,x,z,hA.1,hA.2.1,hz,hdy,rfl,?_⟩)
    rw [show euclideanPlane z=(dy,0) from microscopicEuclidean_plane _,axisPhysicalOrbit_coords]
    exact Prod.ext (by simpa only [add_zero] using hxDiv) hY
  · let z:=microscopicEuclidean (dx,0)
    have hz:z∈closedBall (0:E₂) (rh/4):=
      mem_closedBall_zero_iff.mpr ((microscopicEuclidean_norm_le_add hdx (show 0≤(0:ℝ) by norm_num)).trans
        (by simpa only [add_zero] using hH.2.2))
    refine Or.inr (Or.inr (Or.inl ⟨right,y,z,hH.1,hH.2.1,hz,hdx,rfl,?_⟩))
    rw [show euclideanPlane z=(dx,0) from microscopicEuclidean_plane _]
    change (if right then Real.pi-dx/S.μ else dx/S.μ,y+0)=p
    exact Prod.ext hX (add_zero y)
  · let c:=microscopicEuclidean (y,x)
    refine Or.inr (Or.inr (Or.inr ⟨c,0,hI.1,hI.2.1,hI.2.2,mem_closedBall_self (by positivity),rfl,?_⟩))
    rw [interiorAxialChart,zero_add,nativeOpenAxisNormalChart_coords]
    change ((0+x)/S.μ,y)=p
    exact Prod.ext (by simpa only [zero_add] using hxDiv) rfl

end TruthMines.Results.KerrDeSitterUniqueness.RadialLift
end
