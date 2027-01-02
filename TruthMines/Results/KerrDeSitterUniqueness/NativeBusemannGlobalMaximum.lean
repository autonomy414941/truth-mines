/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeBusemannInteriorMax
public import TruthMines.Results.KerrDeSitterUniqueness.NativeBusemannHorizonCritical

/-! # The actual global two-pole Busemann bound

The continuous extension attains a maximum on the true compact
closed rectangle. Both polar rods have value four. Positive maxima
above four are excluded either by the interior critical identity
or by the strict one-sided weighted horizon limit. -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Topology ContDiff
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.AreaMetric

namespace TruthMines.Results.KerrDeSitterUniqueness.BusemannTarget

/-- At a positive maximum on a true open horizon, the finite
weighted Laplacian limit contradicts the actual critical lower bound. -/
theorem nativeBusemann_horizon_max_impossible (S:Space)(T:GlobalTwist S)
    (hJ:T.J≠0){x y:ℝ}(hx:x=0∨x=Real.pi)(hy:y∈Ioo 0 Real.pi)
    (hpos:0<nativeBusemannF S T (x,y))
    (hm:IsMaxOn (nativeBusemannF S T) closedOrbitRect2 (x,y)):False:=by
  have hs:=nativeBusemannF_smoothAt_band S T (z:=(x,y)) hy
  have hm':IsLocalMax (nativeBusemannF S T) (x,y):=
    localMaximum_horizon_of_band_reflections hx hy hm (nativeBusemannF_horizon_reflections S T)
  have hlog:IsLocalMax (Real.log∘nativeBusemannF S T) (x,y):=by
    filter_upwards [hm',hs.continuousAt.tendsto.eventually (lt_mem_nhds hpos)] with z hz hzp
    exact Real.log_le_log hzp hz
  have hcrit(i:Fin 2):orbitD i (Real.log∘nativeBusemannF S T) (x,y)=0:=by
    unfold orbitD
    rw [hlog.fderiv_eq_zero]
    rfl
  obtain ⟨l,hl,hL⟩:=nativeBusemannLogLap_horizon_critical_positive S T hJ hx hy hpos hcrit
  obtain ⟨m,hm0,hM⟩:=nativeBusemannLogLap_horizon_max S T hx hy hpos hm
  have hxc:x∈closure (Ioo 0 Real.pi):=by
    rw [closure_Ioo Real.pi_pos.ne]
    rcases hx with rfl|rfl <;> simp [Real.pi_nonneg]
  let :NeBot (𝓝[Ioo 0 Real.pi] x):=mem_closure_iff_nhdsWithin_neBot.mp hxc
  have e:l=m:=tendsto_nhds_unique hL hM
  exact (not_lt_of_ge hm0) (e ▸ hl)

/-- The literal Busemann energy bound on the full closed orbit
rectangle at nonzero signed spin. -/
theorem nativeBusemannF_le_four (S:Space)(T:GlobalTwist S)(hJ:T.J≠0):
    ∀p∈closedOrbitRect2,nativeBusemannF S T p≤4:=by
  intro p hp
  by_contra h
  have hgt:4<nativeBusemannF S T p:=lt_of_not_ge h
  obtain ⟨q,hq,hmax⟩:= (isCompact_Icc.prod isCompact_Icc :
    IsCompact closedOrbitRect2).exists_isMaxOn ⟨p,hp⟩ (nativeBusemannF_continuousOn S T hJ)
  have hqgt:4<nativeBusemannF S T q:=hgt.trans_le (hmax hp)
  have hqpos:0<nativeBusemannF S T q:=lt_trans (by norm_num) hqgt
  have hy:q.2∈Ioo 0 Real.pi:=by
    refine ⟨lt_of_le_of_ne hq.2.1 ?_,lt_of_le_of_ne hq.2.2 ?_⟩
    · intro h0
      have E:q=(q.1,0):=Prod.ext rfl h0.symm
      rw [E,(nativeBusemannF_axis S T q.1).1] at hqgt
      exact (lt_irrefl _) hqgt
    · intro hπ
      have E:q=(q.1,Real.pi):=Prod.ext rfl hπ
      rw [E,(nativeBusemannF_axis S T q.1).2] at hqgt
      exact (lt_irrefl _) hqgt
  by_cases hx:q.1∈Ioo 0 Real.pi
  · exact nativeBusemann_interior_max_impossible S T hJ ⟨hx,hy⟩ hqpos hmax
  · have he:q.1=0∨q.1=Real.pi:=by
      by_contra hn
      push Not at hn
      exact hx ⟨lt_of_le_of_ne hq.1.1 hn.1.symm,lt_of_le_of_ne hq.1.2 hn.2⟩
    exact nativeBusemann_horizon_max_impossible S T hJ he hy hqpos hmax

end TruthMines.Results.KerrDeSitterUniqueness.BusemannTarget
end
