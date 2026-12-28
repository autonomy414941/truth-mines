module

public import TruthMines.Results.KerrDeSitterAreaMetricEstimates.AxisMomentum
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic

/-! # Initial regularity at a collapsed metric endpoint

Integrating the genuine tangential momentum, together with the two-sided
quadratic distance estimate, gives a bounded longitudinal derivative.
The transverse derivative has no zero close to the collapsed endpoint.
In particular the actual distance-realizing path converges to a point
of the axis (not just to the equivalence class of the whole axis). -/
@[expose] public noncomputable section
open Set Filter Metric
open scoped ContDiff Topology NNReal
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
namespace TruthMines.Results.KerrDeSitterAreaMetricEstimates.Comparison

theorem slope_bound_from_collapsed_endpoint {f g:ℝ→ℝ} {δ B:ℝ}
    (_δ0:0<δ) (_B0:0≤B) (dg:∀s∈Ioo 0 δ,HasDerivAt f (g s) s)
    (bound:∀s∈Ioo 0 δ,|g s|≤B)
    (lim:Tendsto f (𝓝[>] (0:ℝ)) (𝓝 0)) :
    ∀s∈Ioo 0 δ,|f s|≤B*s := by
  intro s hs
  have win:∀ᶠ t in 𝓝[>] (0:ℝ),t∈Ioo 0 s :=
    inter_mem self_mem_nhdsWithin ((eventually_lt_nhds hs.1).filter_mono nhdsWithin_le_nhds)
  have T:Tendsto (fun t=>|f s-f t|) (𝓝[>] (0:ℝ)) (𝓝 |f s-0|) :=
    (tendsto_const_nhds.sub lim).abs
  have U:Tendsto (fun t:ℝ=>B*(s-t)) (𝓝[>] (0:ℝ)) (𝓝 (B*(s-0))) :=
    (continuous_const.mul (continuous_const.sub continuous_id)).continuousAt.tendsto.mono_left
      nhdsWithin_le_nhds
  have Q:∀ᶠ t in 𝓝[>] (0:ℝ),|f s-f t|≤B*(s-t) := by
    filter_upwards [win] with t ht
    have tI:t∈Ioo 0 δ:=⟨ht.1,ht.2.trans hs.2⟩
    have H:=Convex.norm_image_sub_le_of_norm_deriv_le (s:=Ioo 0 δ) (f:=f) (C:=B)
      (fun z hz=>(dg z hz).differentiableAt)
      (fun z hz=>by rw [(dg z hz).deriv,Real.norm_eq_abs];exact bound z hz)
      (convex_Ioo 0 δ) tI hs
    simpa only [Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr ht.2.le)] using H
  simpa only [sub_zero] using le_of_tendsto_of_tendsto T U Q

/-- The size and momentum estimates come from the actual weighted
Euler–Lagrange equation and the axis distance calibration. No
longitudinal endpoint value is assumed. -/
theorem axis_longitudinal_bound {μ c C B s y W x' y' P:ℝ}
    (hm:0<μ) (c0:0<c) (_C0:0<C) (B0:0≤B) (y0:0<y)
    (_s0:0<s) (dhi:s≤C*y^2/2) (wlo:c*y≤W)
    (_unit:W^2*(μ^2*x'^2+y'^2)=1)
    (mom:P=W^2*μ^2*x') (Plim:|P|≤B*s) :
    |x'|≤B*C/(2*c^2*μ^2) := by
  have W0:0<W:=(mul_pos c0 y0).trans_le wlo
  have Q:c^2*y^2≤W^2:=by
    have H:=(sq_le_sq₀ (mul_nonneg c0.le y0.le) W0.le).2 wlo
    simpa [mul_pow] using H
  have M:0<2*c^2*μ^2:=by positivity
  rw [mom,abs_mul,abs_of_nonneg (mul_nonneg (sq_nonneg W) (sq_nonneg μ))] at Plim
  apply (le_div_iff₀ M).2
  have A:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right Q (sq_nonneg μ)) (abs_nonneg x')
  have D:=mul_le_mul_of_nonneg_left dhi B0
  have H:0≤(B*s-(c^2*y^2*μ^2)* |x'|):=sub_nonneg.mpr (A.trans Plim)
  have H':0≤B*C-2*c^2*μ^2* |x'| := by
    by_contra! neg
    have N:=mul_neg_of_neg_of_pos (show B*C-2*c^2*μ^2* |x'|<0 by linarith) (sq_pos_of_pos y0)
    nlinarith only [H,D,N]
  linarith only [H']

theorem axis_longitudinal_has_limit {x dx:ℝ→ℝ} {δ B:ℝ}
    (δ0:0<δ) (B0:0≤B)
    (reg:∀s∈Ioo 0 δ,HasDerivAt x (dx s) s)
    (bound:∀s∈Ioo 0 δ,|dx s|≤B) :
    ∃x0:ℝ,Tendsto x (𝓝[>] (0:ℝ)) (𝓝 x0) := by
  let K : ℝ≥0 := ⟨B,B0⟩
  have L:LipschitzOnWith K x (Ioo 0 δ) := LipschitzOnWith.of_dist_le_mul fun s hs t ht=>by
    have H:=Convex.norm_image_sub_le_of_norm_deriv_le (s:=Ioo 0 δ) (f:=x) (C:=B)
      (fun z hz=>(reg z hz).differentiableAt)
      (fun z hz=>by rw [(reg z hz).deriv,Real.norm_eq_abs];exact bound z hz)
      (convex_Ioo 0 δ) ht hs
    change dist (x s) (x t)≤B*dist s t
    simpa only [Real.dist_eq,Real.norm_eq_abs] using H
  obtain ⟨X,XL,eq⟩:=L.extend_real
  refine ⟨X 0,?_⟩
  have T:(fun s:ℝ=>X s)=ᶠ[𝓝[>] (0:ℝ)] x := by
    have win:∀ᶠ s in 𝓝[>] (0:ℝ),s∈Ioo 0 δ :=
      inter_mem self_mem_nhdsWithin ((eventually_lt_nhds δ0).filter_mono nhdsWithin_le_nhds)
    exact win.mono (fun s hs=>(eq hs).symm)
  exact (XL.continuous.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' T

/-- The unit-speed identity, density vanishing and bounded tangential
velocity imply a fixed nonzero transverse speed near the endpoint. -/
theorem axis_transverse_speed {μ W x' y' B:ℝ}
    (w0:0<W) (_B0:0≤B) (xb:|x'|≤B)
    (unit:W^2*(μ^2*x'^2+y'^2)=1)
    (tiny:W* |μ| *B≤1/2) :
    1/2≤W* |y'| := by
  have A:0≤W* |μ| * |x'|:=by positivity
  have H:W* |μ| * |x'|≤1/2:=(mul_le_mul_of_nonneg_left xb (by positivity)).trans tiny
  have H2: (W* |μ| * |x'|)^2≤(1/2:ℝ)^2 := (sq_le_sq₀ A (by norm_num)).2 H
  rw [mul_pow,mul_pow,sq_abs,sq_abs] at H2
  apply (sq_le_sq₀ (by norm_num) (by positivity)).1
  rw [mul_pow,sq_abs]
  nlinarith only [unit,H2]

end TruthMines.Results.KerrDeSitterAreaMetricEstimates.Comparison
