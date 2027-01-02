module

public import TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.AxisGraphMomentum
import Mathlib.Tactic

/-! # Smooth signed graph continuation through a collapsed axis

The reflected graph is constructed from the actual one-sided
longitude and normalized momentum, with the longitude even and
the momentum odd. The quotient of the integrated momentum gives
the true smooth continuation across zero. -/
@[expose] public noncomputable section
open Set Filter Metric
open scoped Topology ContDiff
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
namespace TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.Comparison
local notation "Plane" => (ℝ × ℝ)

def axisEvenGraph (x:ℝ→ℝ)(y:ℝ):ℝ:=x |y|
def axisOddMomentum (u:ℝ→ℝ)(y:ℝ):ℝ:=if 0≤y then u |y| else -u |y|

theorem axis_normal_source_even {H:Plane→ℝ}(hH:ContDiff ℝ ∞ H)
    (even:∀x y,H (x,-y)=H (x,y))(x y:ℝ):
    orbitD 0 H (x,-y)=orbitD 0 H (x,y):=by
  have d(z:ℝ):HasDerivAt (fun t:ℝ=>H (t,z)) (orbitD 0 H (x,z)) x:=by
    have D:HasDerivAt (fun t:ℝ=>(t,z)) (planarBasis 0) x:=
      (hasDerivAt_id x).prodMk (hasDerivAt_const x z)
    exact (hH.differentiable (by simp) (x,z)).hasFDerivAt.comp_hasDerivAt x D
  have eq: (fun t:ℝ=>H (t,-y))=(fun t:ℝ=>H (t,y)):=funext (fun t=>even t y)
  have D:=d (-y)
  rw [eq] at D
  exact D.unique (d y)

theorem axis_odd_continuous {r:ℝ}(r0:0<r){u:ℝ→ℝ}
    (cu:ContinuousOn u (Ico 0 r))(u0:u 0=0):
    ContinuousOn (axisOddMomentum u) (Ioo (-r) r):=by
  have C:ContinuousOn (axisEvenGraph u) (Ioo (-r) r):=
    cu.comp continuous_abs.continuousOn (fun y hy=>⟨abs_nonneg _,abs_lt.2 hy⟩)
  intro y hy
  have o:Ioo (-r) r∈𝓝 y:=isOpen_Ioo.mem_nhds hy
  have E:ContinuousAt (axisEvenGraph u) y:=(C y hy).continuousAt o
  by_cases z:y=0
  · subst y
    have H:ContinuousAt (axisOddMomentum u) 0:=by
      have Z:axisOddMomentum u 0=0:=by simp [axisOddMomentum,u0]
      rw [Metric.continuousAt_iff]
      intro e e0
      obtain ⟨δ,d0,D⟩:=Metric.continuousAt_iff.1 E e e0
      refine ⟨δ,d0,fun t ht=>?_⟩
      have A:=D ht
      have B:axisEvenGraph u 0=0:=by simp [axisEvenGraph,u0]
      rw [Z,Real.dist_eq,sub_zero]
      rw [B,Real.dist_eq,sub_zero] at A
      by_cases h:0≤t <;> simpa [axisOddMomentum,h,axisEvenGraph] using A
    exact H.continuousWithinAt
  · by_cases h:0<y
    · have Eq:axisOddMomentum u=ᶠ[𝓝 y] axisEvenGraph u:=by
        filter_upwards [eventually_gt_nhds h] with t ht
        simp [axisOddMomentum,axisEvenGraph,ht.le]
      exact (E.congr_of_eventuallyEq Eq).continuousWithinAt
    · have n:y<0:=lt_of_le_of_ne (not_lt.mp h) z
      have Eq:axisOddMomentum u=ᶠ[𝓝 y] fun t=>-axisEvenGraph u t:=by
        filter_upwards [eventually_lt_nhds n] with t ht
        simp [axisOddMomentum,axisEvenGraph,not_le.mpr ht]
      exact (E.neg.congr_of_eventuallyEq Eq).continuousWithinAt

/-- The actual reflected graph satisfies the regularized momentum
equations on both sides, hence is smooth across the singularity. -/
theorem reflected_axis_graph_smooth {μ r:ℝ}(hm:μ≠0)(r0:0<r)
    {H:Plane→ℝ}(hH:ContDiff ℝ ∞ H)(even:∀x y,H (x,-y)=H (x,y))
    {x u:ℝ→ℝ}(cx:ContinuousOn x (Ico 0 r))(cu:ContinuousOn u (Ico 0 r))(zero:u 0=0)
    (pos:∀y∈Ico 0 r,0<H (x y,y))(small:∀y∈Ico 0 r,|u y|<1)
    (dx:∀y∈Ioo 0 r,HasDerivAt x (graphSlope μ (axisGraphJet x u y)) y)
    (du:∀y∈Ioo 0 r,DifferentiableAt ℝ u y)
    (mom:∀y∈Ioo 0 r,HasDerivAt (graphMomentum H x u)
      (y*graphSource μ H (axisGraphJet x u y)) y):
    ContDiffOn ℝ ∞ (axisEvenGraph x) (Ioo (-r) r) ∧
    ContDiffOn ℝ ∞ (axisOddMomentum u) (Ioo (-r) r) := by
  let X:=axisEvenGraph x
  let U:=axisOddMomentum u
  have CX:ContinuousOn X (Ioo (-r) r):=
    cx.comp continuous_abs.continuousOn (fun y hy=>⟨abs_nonneg _,abs_lt.2 hy⟩)
  have CU:=axis_odd_continuous r0 cu zero
  have P(y:ℝ)(hy:y∈Ioo (-r) r):0<H (X y,y):=by
    have yy:|y|∈Ico 0 r:=⟨abs_nonneg _,abs_lt.2 hy⟩
    have pp:=pos _ yy
    by_cases z:0≤y
    · simpa [X,axisEvenGraph,abs_of_nonneg z] using pp
    · have neg:y<0:=not_le.mp z
      dsimp [X,axisEvenGraph]
      rw [←even (x |y|) y]
      simpa [abs_of_neg neg] using pp
  have V(y:ℝ)(hy:y∈Ioo (-r) r):|U y|<1:=by
    have hh:=small |y| ⟨abs_nonneg _,abs_lt.2 hy⟩
    by_cases z:0≤y <;> simpa [U,axisOddMomentum,z] using hh
  apply axis_graph_smooth_from_momentum hm r0 hH CX CU P V
  · intro y hy yn
    by_cases p:0<y
    · have eq:X=ᶠ[𝓝 y] x:=by
        filter_upwards [eventually_gt_nhds p] with t ht
        simp [X,axisEvenGraph,abs_of_pos ht]
      convert (dx y ⟨p,hy.2⟩).congr_of_eventuallyEq eq using 1
      simp [X,U,axisGraphJet,axisEvenGraph,axisOddMomentum,abs_of_pos p,p.le]
    · have n:y<0:=lt_of_le_of_ne (not_lt.mp p) yn
      have eq:X=ᶠ[𝓝 y] fun t=>x (-t):=by
        filter_upwards [eventually_lt_nhds n] with t ht
        simp [X,axisEvenGraph,abs_of_neg ht]
      have hn:-y∈Ioo 0 r:=⟨neg_pos.mpr n,by linarith only [hy.1]⟩
      have D:HasDerivAt (fun t:ℝ=>-t) (-1) y:=by
        change HasDerivAt (-id) (-1) y
        exact (hasDerivAt_id y).neg
      have A:HasDerivAt (fun t=>x (-t)) ((graphSlope μ (axisGraphJet x u (-y)))*(-1)) y:=
        (dx (-y) hn).comp y D
      convert A.congr_of_eventuallyEq eq using 1
      simp [graphSlope,axisGraphJet,X,axisEvenGraph,axisOddMomentum,abs_of_neg n,not_le.mpr n,neg_div]
  · intro y hy yn
    by_cases p:0<y
    · have eq:U=ᶠ[𝓝 y] u:=by
        filter_upwards [eventually_gt_nhds p] with t ht
        simp [U,axisOddMomentum,abs_of_pos ht,ht.le]
      exact (du y ⟨p,hy.2⟩).congr_of_eventuallyEq eq
    · have n:y<0:=lt_of_le_of_ne (not_lt.mp p) yn
      have eq:U=ᶠ[𝓝 y] fun t=>-u (-t):=by
        filter_upwards [eventually_lt_nhds n] with t ht
        simp [U,axisOddMomentum,abs_of_neg ht,not_le.mpr ht]
      have H: DifferentiableAt ℝ (fun t=>-u (-t)) y:=
        ((du (-y) ⟨neg_pos.mpr n,by linarith only [hy.1]⟩).comp y differentiableAt_id.neg).neg
      exact H.congr_of_eventuallyEq eq
  · intro y hy yn
    by_cases p:0<y
    · have eq:graphMomentum H X U=ᶠ[𝓝 y] graphMomentum H x u:=by
        filter_upwards [eventually_gt_nhds p] with t ht
        simp [graphMomentum,X,U,axisEvenGraph,axisOddMomentum,abs_of_pos ht,ht.le]
      convert (mom y ⟨p,hy.2⟩).congr_of_eventuallyEq eq using 1
      simp [graphSource,axisGraphJet,X,U,axisEvenGraph,axisOddMomentum,abs_of_pos p,p.le]
    · have n:y<0:=lt_of_le_of_ne (not_lt.mp p) yn
      have eq:graphMomentum H X U=ᶠ[𝓝 y] fun t=>graphMomentum H x u (-t):=by
        filter_upwards [eventually_lt_nhds n] with t ht
        simp only [graphMomentum,X,U,axisEvenGraph,axisOddMomentum,abs_of_neg ht,not_le.mpr ht,if_false]
        rw [even]
        ring
      have hn:-y∈Ioo 0 r:=⟨neg_pos.mpr n,by linarith only [hy.1]⟩
      have D:HasDerivAt (fun t:ℝ=>-t) (-1) y:=by
        change HasDerivAt (-id) (-1) y
        exact (hasDerivAt_id y).neg
      have A:HasDerivAt (fun t=>graphMomentum H x u (-t))
          ((-y*graphSource μ H (axisGraphJet x u (-y)))*(-1)) y:=(mom (-y) hn).comp y D
      convert A.congr_of_eventuallyEq eq using 1
      simp only [graphSource,axisGraphJet,X,U,axisEvenGraph,axisOddMomentum,abs_of_neg n,not_le.mpr n,if_false,neg_sq]
      rw [axis_normal_source_even hH even (x (-y)) y]
      ring

end TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.Comparison
