module

public import TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.AxisInitialRegularity
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic

/-! # Endpoint graph of a genuine collapsed-distance geodesic

The real distance is quadratic in the transverse coordinate, while
the longitudinal momentum has bounded derivative and vanishes on the
axis. Combining these facts proves the graph condition for the
geodesic itself without assuming that a minimizing representative
meets the axis in a regular graph. -/
@[expose] public noncomputable section
open Filter Set Metric
open scoped Topology ContDiff
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
namespace TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.Comparison
local notation "Plane" => (ℝ × ℝ)

theorem endpoint_transverse_positive {δ:ℝ} (δ0:0<δ)
    {y v:ℝ→ℝ} (d:∀s∈Ioo 0 δ,HasDerivAt y (v s) s)
    (vc:ContinuousOn v (Ioo 0 δ)) (nz:∀s∈Ioo 0 δ,v s≠0)
    (pos:∀s∈Ioo 0 δ,0<y s)
    (lim:Tendsto y (𝓝[>] (0:ℝ)) (𝓝 0)) :
    ∀s∈Ioo 0 δ,0<v s := by
  intro t ht
  by_contra! N
  have neg:v t<0:=lt_of_le_of_ne N (nz t ht)
  have all:∀s∈Ioo 0 δ,v s<0 := by
    intro s hs
    by_contra! H
    rcases le_total s t with st|ts
    · have SS:Icc s t⊆Ioo 0 δ:=fun z hz=>⟨hs.1.trans_le hz.1,hz.2.trans_lt ht.2⟩
      obtain ⟨z,hz,zv⟩:=intermediate_value_Icc' st (vc.mono SS)
        (show (0:ℝ)∈Icc (v t) (v s) from ⟨neg.le,H⟩)
      exact nz z (SS hz) zv
    · have SS:Icc t s⊆Ioo 0 δ:=fun z hz=>⟨ht.1.trans_le hz.1,hz.2.trans_lt hs.2⟩
      obtain ⟨z,hz,zv⟩:=intermediate_value_Icc ts (vc.mono SS)
        (show (0:ℝ)∈Icc (v t) (v s) from ⟨neg.le,H⟩)
      exact nz z (SS hz) zv
  have anti:StrictAntiOn y (Ioo 0 δ):=by
    apply strictAntiOn_of_deriv_neg (convex_Ioo 0 δ)
      (fun s hs=>(d s hs).continuousAt.continuousWithinAt)
    intro s hs
    rw [(d s (interior_subset hs)).deriv]
    exact all s (interior_subset hs)
  have ne:∀ᶠ s in 𝓝[>] (0:ℝ), y t≤y s := by
    have H:∀ᶠ s in 𝓝[>] (0:ℝ),s∈Ioo 0 t :=
      inter_mem self_mem_nhdsWithin ((eventually_lt_nhds ht.1).filter_mono nhdsWithin_le_nhds)
    exact H.mono fun s hs=>(anti (show s∈Ioo 0 δ from ⟨hs.1,hs.2.trans ht.2⟩) ht hs.2).le
  have A:=ge_of_tendsto lim ne
  linarith only [A,pos t ht]

/-- All hypotheses are directly the scalar distance and momentum
bounds established on the regular part of the actual geodesic. The
conclusion is the existence of an axis representative and a short
oriented graph segment with zero limiting longitudinal slope. -/
theorem collapsed_endpoint_graph_control {μ c C B δ:ℝ}
    (hm:0<μ) (c0:0<c) (C0:0<C) (B0:0≤B) (δ0:0<δ)
    {x y dx dy W P dP:ℝ→ℝ}
    (X:∀s∈Ioo 0 δ,HasDerivAt x (dx s) s)
    (Y:∀s∈Ioo 0 δ,HasDerivAt y (dy s) s)
    (Yc:ContinuousOn dy (Ioo 0 δ))
    (py:∀s∈Ioo 0 δ,0<y s)
    (limY:Tendsto y (𝓝[>] (0:ℝ)) (𝓝 0))
    (distUpper:∀s∈Ioo 0 δ,s≤C*(y s)^2/2)
    (densityLower:∀s∈Ioo 0 δ,c*y s≤W s)
    (densityUpper:∀s∈Ioo 0 δ,W s≤C*y s)
    (energy:∀s∈Ioo 0 δ,(W s)^2*(μ^2*(dx s)^2+(dy s)^2)=1)
    (momentum:∀s∈Ioo 0 δ,P s=(W s)^2*μ^2*dx s)
    (momentumSmall:∀s∈Ioo 0 δ,|P s|≤μ*W s)
    (md:∀s∈Ioo 0 δ,HasDerivAt P (dP s) s)
    (mdb:∀s∈Ioo 0 δ,|dP s|≤B) :
    ∃(x0 ε:ℝ),0<ε ∧ ε≤δ ∧
      Tendsto x (𝓝[>] (0:ℝ)) (𝓝 x0) ∧
      (∀s∈Ioo 0 ε,0<dy s ∧
        |dx s / dy s|≤(B*C/(2*c^2*μ^2))*2*C*y s) := by
  let M:=B*C/(2*c^2*μ^2)
  have M0:0≤M:=by dsimp [M];positivity
  have win:∀ᶠ s in 𝓝[>] (0:ℝ),s∈Ioo 0 δ :=
    inter_mem self_mem_nhdsWithin ((eventually_lt_nhds δ0).filter_mono nhdsWithin_le_nhds)
  have posW(s:ℝ)(hs:s∈Ioo 0 δ):0<W s:=(mul_pos c0 (py s hs)).trans_le (densityLower s hs)
  have limW:Tendsto W (𝓝[>] (0:ℝ)) (𝓝 0) := by
    apply Metric.tendsto_nhds.2
    intro e e0
    have E:=limY.eventually (eventually_lt_nhds (show 0<e/C from div_pos e0 C0))
    filter_upwards [win,E] with s hs he
    rw [Real.dist_eq,sub_zero,abs_of_pos (posW s hs)]
    exact (densityUpper s hs).trans_lt (by nlinarith only [(lt_div_iff₀ C0).1 he])
  have limP:Tendsto P (𝓝[>] (0:ℝ)) (𝓝 0) := by
    apply Metric.tendsto_nhds.2
    intro e e0
    have E:=limW.eventually (eventually_lt_nhds (show 0<e/μ from div_pos e0 hm))
    filter_upwards [win,E] with s hs he
    rw [Real.dist_eq,sub_zero]
    exact (momentumSmall s hs).trans_lt (by nlinarith only [(lt_div_iff₀ hm).1 he])
  have Pbound:=slope_bound_from_collapsed_endpoint δ0 B0 md mdb limP
  have xb(s:ℝ)(hs:s∈Ioo 0 δ):|dx s|≤M :=
    axis_longitudinal_bound hm c0 C0 B0 (py s hs) hs.1 (distUpper s hs)
      (densityLower s hs) (energy s hs) (momentum s hs) (Pbound s hs)
  obtain ⟨x0,hx0⟩:=axis_longitudinal_has_limit δ0 M0 X xb
  have H:Tendsto (fun s=>W s*|μ| *M) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa only [zero_mul] using (limW.mul_const |μ|).mul_const M
  have near:∀ᶠ s in 𝓝[>] (0:ℝ),W s*|μ| *M<1/2 :=
    H.eventually (eventually_lt_nhds (by norm_num:(0:ℝ)<1/2))
  obtain ⟨U,U0,HU⟩:=mem_nhdsWithin_iff_exists_mem_nhds_inter.mp near
  obtain ⟨r,r0,br⟩:=Metric.mem_nhds_iff.mp U0
  let ε:=min δ r
  have ε0:0<ε:=lt_min δ0 r0
  have εδ:ε≤δ:=min_le_left _ _
  have sub:Ioo 0 ε⊆Ioo 0 δ:=fun _ hs=>⟨hs.1,hs.2.trans_le εδ⟩
  have sp(s:ℝ)(hs:s∈Ioo 0 ε):1/2≤W s*|dy s| := by
    have tiny:W s*|μ| *M<1/2 := by
      apply HU
      refine ⟨br ?_,hs.1⟩
      rw [mem_ball,Real.dist_eq,sub_zero,abs_of_pos hs.1]
      exact hs.2.trans_le (min_le_right _ _)
    exact axis_transverse_speed (posW s (sub hs)) M0 (xb s (sub hs)) (energy s (sub hs)) tiny.le
  have nz(s:ℝ)(hs:s∈Ioo 0 ε):dy s≠0:=by
    intro h
    have S:=sp s hs
    rw [h,abs_zero,mul_zero] at S
    norm_num at S
  have py':∀s∈Ioo 0 ε,0<dy s :=
    endpoint_transverse_positive ε0 (fun s hs=>Y s (sub hs)) (Yc.mono sub) nz
      (fun s hs=>py s (sub hs)) limY
  refine ⟨x0,ε,ε0,εδ,hx0,fun s hs=>⟨py' s hs,?_⟩⟩
  have S:=sp s hs
  rw [abs_of_pos (py' s hs)] at S
  rw [abs_div,abs_of_pos (py' s hs)]
  apply (div_le_iff₀ (py' s hs)).2
  have R:=mul_le_mul_of_nonneg_right (densityUpper s (sub hs)) (py' s hs).le
  have Q:=mul_le_mul_of_nonneg_left (show (1:ℝ)≤2*C*y s*dy s by linarith only [S,R]) M0
  linarith only [Q,xb s (sub hs)]

end TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.Comparison
