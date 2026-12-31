module

public import TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.SmallGeodesicHalfPlane
import Mathlib.Topology.Connected.Clopen
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Tactic

/-! # A tangent touch of a reflected regular edge is trapped

After smooth continuation through the regular reflected chart,
the actual normal coordinate obeys a locally bounded homogeneous
second-order equation. A one-sided curve has zero derivative at
a touched edge. The zero set is then open and closed within the
connected regular arc. -/
@[expose] public noncomputable section
open Set Filter Metric
open scoped Topology
namespace TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.Comparison

theorem reflected_tangent_trap {I:Set ℝ}(hI:IsOpen I)(connected:IsPreconnected I)
    {f u v:ℝ→ℝ}
    (df:∀t∈I,HasDerivAt f (u t) t)
    (du:∀t∈I,HasDerivAt u (v t) t)
    (side:∀t∈I,0≤f t)
    (bound:∀t∈I,f t=0→∃C:ℝ,0≤C∧(∀ᶠ s in 𝓝 t,|v s|≤C*(|u s|+|f s|)))
    {t₀:ℝ}(h₀:t₀∈I)(z₀:f t₀=0):
    ∀t∈I,f t=0 := by
  let _ : PreconnectedSpace I:=isPreconnected_iff_preconnectedSpace.mp connected
  let Z:Set I:={t|f t.val=0}
  have cf:ContinuousOn f I:=fun t ht=>(df t ht).continuousAt.continuousWithinAt
  have C:Continuous (fun t:I=>f t.val):=cf.comp_continuous continuous_subtype_val (fun t=>t.property)
  have zc:IsClosed Z:=isClosed_eq C continuous_const
  have localZero(t:ℝ)(ht:t∈I)(ft:f t=0):∀ᶠ s in 𝓝 t,f s=0:=by
    have m:IsLocalMin f t:=by
      filter_upwards [hI.mem_nhds ht] with s hs
      rw [ft];exact side s hs
    have ut:u t=0:=(df t ht).deriv.symm.trans m.deriv_eq_zero
    obtain ⟨L,L0,loc⟩:=bound t ht ft
    obtain ⟨r,r0,rB⟩:=Metric.mem_nhds_iff.mp (inter_mem (hI.mem_nhds ht) loc)
    let δ:=min (r/2) (1/(4*(L+1)))
    have δ0:0<δ:=lt_min (half_pos r0) (by positivity)
    have δr:δ<r:=(min_le_left _ _).trans_lt (half_lt_self r0)
    have den:0<4*(L+1):=by positivity
    have δL:δ*(4*(L+1))≤1:=(le_div_iff₀ den).mp (min_le_right _ _)
    have len:t+δ-(t-δ)≤1:=by
      have h:=mul_nonneg δ0.le L0
      nlinarith only [δL,h,δ0]
    have tiny:(t+δ-(t-δ))*(2*L)<1:=by
      nlinarith only [δL,mul_pos δ0 (show 0<(4:ℝ) by norm_num)]
    have inc(s:ℝ)(hs:s∈Icc (t-δ) (t+δ)):s∈I ∧ |v s|≤L*(|u s|+|f s|):=by
      apply rB
      rw [mem_ball,Real.dist_eq]
      have d:|s-t|≤δ:=abs_le.mpr ⟨by linarith only [hs.1],by linarith only [hs.2]⟩
      exact d.trans_lt δr
    have mid:t∈Icc (t-δ) (t+δ):=⟨by linarith only [δ0],by linarith only [δ0]⟩
    have h:=short_zero_pair_rigidity (show t-δ<t+δ by linarith only [δ0]) len L0 tiny
      (fun s hs=>df s (inc s hs).1) (fun s hs=>du s (inc s hs).1)
      (fun s hs=>(inc s hs).2) mid mid ft ut
    filter_upwards [Ioo_mem_nhds (show t-δ<t by linarith only [δ0]) (show t<t+δ by linarith only [δ0])] with s hs
    exact h s (Ioo_subset_Icc_self hs)
  have zo:IsOpen Z:=by
    rw [isOpen_iff_mem_nhds]
    intro t ht
    have h:=localZero t.val t.property ht
    exact continuous_subtype_val.continuousAt.tendsto.eventually h
  have ne:Z.Nonempty:=⟨⟨t₀,h₀⟩,z₀⟩
  have uni:Z=univ:=(isClopen_iff.mp ⟨zc,zo⟩).resolve_left ne.ne_empty
  intro t ht
  exact (show (⟨t,ht⟩:I)∈Z by rw [uni];trivial)

end TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.Comparison
