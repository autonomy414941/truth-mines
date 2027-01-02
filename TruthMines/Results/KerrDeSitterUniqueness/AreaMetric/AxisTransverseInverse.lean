module

public import TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.AxisGraphInversion
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic

/-! # True transverse inverse at a collapsed axis

Positive transverse speed and the zero endpoint limit imply that
the transverse coordinate actually covers a full punctured
interval, with its genuine smooth inverse tending to the axis.
The graph is therefore not a specified rather than derived
coordinate. -/
@[expose] public noncomputable section
open Set Filter Metric Function
open scoped Topology ContDiff
namespace TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.Comparison

theorem true_axis_transverse_inverse {r t₀:ℝ}(r0:0<r)(t0:t₀∈Ioo 0 r)
    {y:ℝ→ℝ}(ys:ContDiffOn ℝ ∞ y (Ioo 0 r))
    (pos:∀t∈Ioo 0 r,0<y t)(speed:∀t∈Ioo 0 r,0<deriv y t)
    (lim:Tendsto y (𝓝[>] (0:ℝ)) (𝓝 0)):
    let I:=Ioo 0 t₀
    let J:=Ioo 0 (y t₀)
    let η:=invFunOn y I
    MapsTo η J I ∧ RightInvOn η y J ∧
      ContDiffOn ℝ ∞ η J ∧
      (∀s∈J,HasDerivAt η (deriv y (η s))⁻¹ s) ∧
      Tendsto η (𝓝[>] (0:ℝ)) (𝓝 0) := by
  dsimp only
  let I:=Ioo 0 t₀
  let J:=Ioo 0 (y t₀)
  let η:=invFunOn y I
  have mono:StrictMonoOn y (Ioo 0 r):=by
    apply strictMonoOn_of_deriv_pos (convex_Ioo 0 r) ys.continuousOn
    intro t ht
    exact speed t (interior_subset ht)
  have sub:I⊆Ioo 0 r:=fun t ht=>⟨ht.1,ht.2.trans t0.2⟩
  have inj:InjOn y I:=mono.injOn.mono sub
  have covers:∀s∈J,∃t∈I,y t=s:=by
    intro s hs
    have ev:∀ᶠ t in 𝓝[>] (0:ℝ),t∈I∧y t<s:=by
      have A:∀ᶠ t in 𝓝[>] (0:ℝ),t∈I:=
        inter_mem self_mem_nhdsWithin ((eventually_lt_nhds t0.1).filter_mono nhdsWithin_le_nhds)
      exact A.and (lim.eventually (eventually_lt_nhds hs.1))
    obtain ⟨a,ha,as⟩:=ev.exists
    have ab:a<t₀:=ha.2
    have seg:Icc a t₀⊆Ioo 0 r:=fun t ht=>⟨ha.1.trans_le ht.1,ht.2.trans_lt t0.2⟩
    obtain ⟨b,hb,hby⟩:=intermediate_value_Icc ab.le (ys.continuousOn.mono seg)
      (show s∈Icc (y a) (y t₀) from ⟨as.le,hs.2.le⟩)
    have ba:a<b:=lt_of_le_of_ne hb.1 (fun e=>by rw [←e] at hby;linarith)
    have bt:b<t₀:=lt_of_le_of_ne hb.2 (fun e=>by rw [e] at hby;linarith only [hby,hs.2])
    exact ⟨b,⟨ha.1.trans ba,bt⟩,hby⟩
  have maps:MapsTo η J I:=fun s hs=>invFunOn_mem (covers s hs)
  have rinv:RightInvOn η y J:=fun s hs=>invFunOn_eq (covers s hs)
  have inv(s:ℝ)(hs:s∈J):ContDiffAt ℝ ∞ η s ∧ HasDerivAt η (deriv y (η s))⁻¹ s:=by
    have ht:=maps hs
    have H:=inverse_graph_on_image isOpen_Ioo ht inj
      (ys.contDiffAt (isOpen_Ioo.mem_nhds (sub ht))) (speed _ (sub ht)).ne'
    rw [rinv hs] at H
    exact H
  refine ⟨maps,rinv,fun s hs=>(inv s hs).1.contDiffWithinAt,fun s hs=>(inv s hs).2,?_⟩
  apply Metric.tendsto_nhds.2
  intro ε ε0
  let b:=min ε t₀/2
  have b0:0<b:=half_pos (lt_min ε0 t0.1)
  have bt:b<t₀:=(half_lt_self (lt_min ε0 t0.1)).trans_le (min_le_right _ _)
  have bε:b<ε:=(half_lt_self (lt_min ε0 t0.1)).trans_le (min_le_left _ _)
  have hb:b∈I:=⟨b0,bt⟩
  have yb:0<y b:=pos b (sub hb)
  have yt:0<y t₀:=pos t₀ t0
  have win:∀ᶠ s in 𝓝[>] (0:ℝ),s∈J:=
    inter_mem self_mem_nhdsWithin ((eventually_lt_nhds yt).filter_mono nhdsWithin_le_nhds)
  have ev:∀ᶠ s in 𝓝[>] (0:ℝ),s∈J∧s<y b:=
    win.and ((eventually_lt_nhds yb).filter_mono nhdsWithin_le_nhds)
  filter_upwards [ev] with s ⟨hs,hb'⟩
  have en:=maps hs
  have L:η s<b:=by
    by_contra! c
    have p:=mono.monotoneOn (sub hb) (sub en) c
    rw [rinv hs] at p
    exact hb'.not_ge p
  rw [Real.dist_eq,sub_zero,abs_of_pos en.1]
  exact L.trans bε

end TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.Comparison
