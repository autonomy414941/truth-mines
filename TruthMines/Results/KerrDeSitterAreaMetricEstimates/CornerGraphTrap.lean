module

public import TruthMines.Results.KerrDeSitterAreaMetricEstimates.AxisGraphInversion
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic

/-! # No departure from a reflected horizon corner

A smooth minimizing meridian graph based at a corner must remain in
the horizon if the normal density derivative vanishes there. The
singular momentum equation has already been integrated from the axis;
a compact maximum argument for the longitude closes the uniqueness
estimate without imposing an initial derivative at the singular point. -/
@[expose] public noncomputable section
open Filter Set MeasureTheory
open scoped Topology ContDiff Interval
namespace TruthMines.Results.KerrDeSitterAreaMetricEstimates.Comparison

theorem corner_graph_trap {r edge A B:ℝ}(hr:0<r)(A0:0≤A)(B0:0≤B)(tiny:A*B*r^2<1)
    {x u:ℝ→ℝ}(xc:ContinuousOn x (Icc 0 r))(xd:DifferentiableOn ℝ x (Ioo 0 r))
    (start:x 0=edge)
    (slope:∀y∈Ioo 0 r,|deriv x y|≤A*|u y|)
    (momentum:∀y∈Ioo 0 r,|u y|≤B*y*(∫t in (0:ℝ)..1,|x (t*y)-edge|)):
    ∀y∈Icc 0 r,x y=edge := by
  let X:=fun y=>|x y-edge|
  have cx:ContinuousOn X (Icc 0 r):=(xc.sub continuousOn_const).abs
  obtain ⟨z,hz,maxz⟩:=isCompact_Icc.exists_isMaxOn
    (show (Icc (0:ℝ) r).Nonempty from ⟨0,le_rfl,hr.le⟩) cx
  let M:=X z
  have M0:0≤M:=abs_nonneg _
  have ub(y:ℝ)(hy:y∈Ioo 0 r):|u y|≤B*y*M:=by
    have path:MapsTo (fun t:ℝ=>t*y) (Icc (0:ℝ) 1) (Icc 0 r):=by
      intro t ht
      exact ⟨mul_nonneg ht.1 hy.1.le,(mul_le_mul_of_nonneg_right ht.2 hy.1.le).trans (by simpa using hy.2.le)⟩
    have cont:ContinuousOn (fun t:ℝ=>X (t*y)) (Icc 0 1):=
      cx.comp (continuous_id.mul continuous_const).continuousOn path
    have I:(∫t in (0:ℝ)..1,X (t*y))≤M:=by
      calc _ ≤ (∫t in (0:ℝ)..1,M) := by
            exact intervalIntegral.integral_mono_on zero_le_one (cont.intervalIntegrable_of_Icc zero_le_one)
              intervalIntegrable_const (fun t ht=>maxz (path ht))
          _ = M := by simp
    exact (momentum y hy).trans (mul_le_mul_of_nonneg_left I (mul_nonneg B0 hy.1.le))
  have db(y:ℝ)(hy:y∈Ioo 0 r):|deriv x y|≤A*B*r*M:=by
    calc |deriv x y|≤A*|u y|:=slope y hy
      _≤A*(B*y*M):=mul_le_mul_of_nonneg_left (ub y hy) A0
      _≤A*B*r*M:=by
        rw [show A*(B*y*M)=A*B*y*M by ring]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hy.2.le (mul_nonneg A0 B0)) M0
  have Xbound(y:ℝ)(hy:y∈Icc 0 r):X y≤(A*B*r^2)*M:=by
    by_cases zero:y=0
    · subst y; simp [X,start];positivity
    have y0:0<y:=lt_of_le_of_ne hy.1 (Ne.symm zero)
    obtain ⟨v,hv,E⟩:=exists_deriv_eq_slope x y0
      (xc.mono (Icc_subset_Icc_right hy.2))
      (xd.mono (Ioo_subset_Ioo_right hy.2))
    have vR:v∈Ioo 0 r:=⟨hv.1,hv.2.trans_le hy.2⟩
    have Q:|deriv x v|=X y/y:=by rw [E,start,sub_zero,abs_div,abs_of_pos y0]
    have H: X y≤(A*B*r*M)*y:=(div_le_iff₀ y0).1 (Q ▸ db v vR)
    calc X y ≤ _ := H
      _ ≤ (A*B*r*M)*r:=mul_le_mul_of_nonneg_left hy.2 (by positivity)
      _ = _:=by ring
  have h:=Xbound z hz
  change M≤(A*B*r^2)*M at h
  have eq:M=0:=by
    by_contra! nz
    exact (not_lt.mpr h) (mul_lt_of_lt_one_left (lt_of_le_of_ne M0 (Ne.symm nz)) tiny)
  intro y hy
  have h:X y≤M:=maxz hy
  rw [eq] at h
  exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm h (abs_nonneg _)))

end TruthMines.Results.KerrDeSitterAreaMetricEstimates.Comparison
