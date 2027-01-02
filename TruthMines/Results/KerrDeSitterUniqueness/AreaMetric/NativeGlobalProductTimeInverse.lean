/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.AxisGraphInversion

/-! # The inverse of a surjective positive product-time coordinate

The actual open interval, strict monotonicity, positive derivative
and surjectivity onto the real line are explicit hypotheses. The
chosen inverse is the unique actual preimage on that interval; its
smoothness and derivative are the genuine local inverse theorem.
No global product or surjectivity is deduced from local geometry. -/

@[expose] public noncomputable section
open Set Function
open scoped Topology ContDiff

namespace TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.Comparison

/-- A genuinely surjective increasing smooth time coordinate gives
an entire smooth positive separated lapse in the new time. -/
theorem inverse_product_time_global {I:Set ℝ}(Io:IsOpen I)
    {χ f:ℝ→ℝ}(hχ:ContDiffOn ℝ ∞ χ I)(hf:ContDiffOn ℝ ∞ f I)
    (hD:∀t∈I,HasDerivAt χ (f t) t)(hpos:∀t∈I,0<f t)
    (hmono:StrictMonoOn χ I)(honto:χ '' I=univ):
    let τ:=invFunOn χ I
    MapsTo τ univ I∧
      (∀s:ℝ,χ (τ s)=s)∧
      (∀t∈I,τ (χ t)=t)∧
      ContDiff ℝ ∞ τ∧
      (∀s:ℝ,HasDerivAt τ (f (τ s))⁻¹ s)∧
      ContDiff ℝ ∞ (f∘τ)∧
      ∀s:ℝ,0<(f∘τ) s := by
  dsimp only
  let τ:=invFunOn χ I
  have onto:SurjOn χ I univ:=by
    intro y hy
    rw [honto]
    exact hy
  have im:MapsTo τ univ I:=onto.mapsTo_invFunOn
  have right(s:ℝ):χ (τ s)=s:=onto.rightInvOn_invFunOn (mem_univ s)
  have left(t:ℝ)(ht:t∈I):τ (χ t)=t:=hmono.injOn.leftInvOn_invFunOn ht
  have point(s:ℝ):ContDiffAt ℝ ∞ τ s∧HasDerivAt τ (f (τ s))⁻¹ s:=by
    let t:=τ s
    have ht:t∈I:=im (mem_univ s)
    have cs:χ t=s:=right s
    have d:deriv χ t=f t:=(hD t ht).deriv
    have nz:deriv χ t≠0:=d.symm ▸ (hpos t ht).ne'
    have H:=inverse_graph_on_image Io ht hmono.injOn (hχ.contDiffAt (Io.mem_nhds ht)) nz
    rw [cs,d] at H
    exact H
  have smooth:ContDiff ℝ ∞ τ:=contDiff_iff_contDiffAt.mpr fun s=>(point s).1
  have lapse:ContDiff ℝ ∞ (f∘τ):=contDiff_iff_contDiffAt.mpr fun s=>
    (hf.contDiffAt (Io.mem_nhds (im (mem_univ s)))).comp s (point s).1
  exact ⟨im,right,left,smooth,fun s=>(point s).2,lapse,fun s=>hpos _ (im (mem_univ s))⟩

end TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.Comparison
