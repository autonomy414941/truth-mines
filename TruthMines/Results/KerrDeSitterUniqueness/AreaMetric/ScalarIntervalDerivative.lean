module

public import TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.CompactIntervalDerivative
public import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic

/-! # Scalar first and second derivatives of compact energy integrals -/
@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Topology Interval ContDiff
namespace TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.Comparison

theorem compactInterval_deriv {U:Set ℝ} (hU:IsOpen U) {x:ℝ} (hx:x∈U)
    {a b:ℝ} (hab:a≤b) {F G:ℝ→ℝ→ℝ}
    (cf:ContinuousOn (fun q:ℝ×ℝ=>F q.1 q.2) (U×ˢIcc a b))
    (cg:ContinuousOn (fun q:ℝ×ℝ=>G q.1 q.2) (U×ˢIcc a b))
    (dg:∀y∈U,∀t∈Icc a b,HasDerivAt (fun z=>F z t) (G y t) y) :
    HasDerivAt (fun z=>∫t in a..b,F z t) (∫t in a..b,G x t) x := by
  let D:=fun y t=>ContinuousLinearMap.toSpanSingleton ℝ (G y t)
  have cD:ContinuousOn (fun q:ℝ×ℝ=>D q.1 q.2) (U×ˢIcc a b):=
    (ContinuousLinearMap.toSpanSingletonCLE (𝕜:=ℝ) (E:=ℝ)).continuous.comp_continuousOn cg
  have d:=compactInterval_fderiv hU hx hab cf cD (fun y hy t ht=>(dg y hy t ht).hasFDerivAt)
  have I:IntervalIntegrable (D x) volume a b :=
    (cD.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun t ht=>⟨hx,ht⟩)).intervalIntegrable_of_Icc hab
  have H:=d.hasDerivAt
  rw [ContinuousLinearMap.intervalIntegral_apply I] at H
  simpa [D] using H

theorem compactInterval_second_deriv {U:Set ℝ} (hU:IsOpen U) {x:ℝ} (hx:x∈U)
    {a b:ℝ} (hab:a≤b) {F G H:ℝ→ℝ→ℝ}
    (cf:ContinuousOn (fun q:ℝ×ℝ=>F q.1 q.2) (U×ˢIcc a b))
    (cg:ContinuousOn (fun q:ℝ×ℝ=>G q.1 q.2) (U×ˢIcc a b))
    (ch:ContinuousOn (fun q:ℝ×ℝ=>H q.1 q.2) (U×ˢIcc a b))
    (dg:∀y∈U,∀t∈Icc a b,HasDerivAt (fun z=>F z t) (G y t) y)
    (dh:∀y∈U,∀t∈Icc a b,HasDerivAt (fun z=>G z t) (H y t) y) :
    HasDerivAt (deriv (fun z=>∫t in a..b,F z t)) (∫t in a..b,H x t) x := by
  have E:deriv (fun z=>∫t in a..b,F z t)=ᶠ[𝓝 x] fun z=>∫t in a..b,G z t := by
    filter_upwards [hU.mem_nhds hx] with y hy
    exact (compactInterval_deriv hU hy hab cf cg dg).deriv
  exact (compactInterval_deriv hU hx hab cg ch dh).congr_of_eventuallyEq E

/-- Ordinary derivatives of a true jointly smooth integrand commute
with the compact time integral, up to the full second jet used by
the squared-distance upper support. -/
theorem compactInterval_two_jet_has {U:Set ℝ} (hU:IsOpen U) {x:ℝ} (hx:x∈U)
    {a b:ℝ} (hab:a≤b) {W:Set (ℝ×ℝ)} (hW:IsOpen W)
    (strip:U×ˢIcc a b⊆W) {F:ℝ×ℝ→ℝ}
    (hF:ContDiffOn ℝ 2 F W) :
    HasDerivAt (fun z=>∫t in a..b,F (z,t))
      (∫t in a..b,deriv (fun z=>F (z,t)) x) x ∧
    HasDerivAt (deriv (fun z=>∫t in a..b,F (z,t)))
      (∫t in a..b,deriv (deriv (fun z=>F (z,t))) x) x := by
  let e:ℝ×ℝ:=(1,0)
  let G:=fun q:ℝ×ℝ=>fderiv ℝ F q e
  let H:=fun q:ℝ×ℝ=>fderiv ℝ G q e
  have Gs:ContDiffOn ℝ 1 G W:=
    (hF.fderiv_of_isOpen hW (by norm_num)).clm_apply contDiffOn_const
  have Hs:ContinuousOn H W:=
    (Gs.continuousOn_fderiv_of_isOpen hW le_rfl).clm_apply continuousOn_const
  have dF(y:ℝ)(hy:y∈U)(t:ℝ)(ht:t∈Icc a b):
      HasDerivAt (fun z=>F (z,t)) (G (y,t)) y := by
    have dy:HasDerivAt (fun z:ℝ=>(z,t)) e y :=
      (hasDerivAt_id y).prodMk (hasDerivAt_const y t)
    exact (((hF.contDiffAt (hW.mem_nhds (strip ⟨hy,ht⟩))).differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt y dy)
  have dG(y:ℝ)(hy:y∈U)(t:ℝ)(ht:t∈Icc a b):
      HasDerivAt (fun z=>G (z,t)) (H (y,t)) y := by
    have dy:HasDerivAt (fun z:ℝ=>(z,t)) e y :=
      (hasDerivAt_id y).prodMk (hasDerivAt_const y t)
    exact (((Gs.contDiffAt (hW.mem_nhds (strip ⟨hy,ht⟩))).differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt y dy)
  have D1:=compactInterval_deriv hU hx hab (hF.continuousOn.mono strip) (Gs.continuousOn.mono strip) dF
  have D2:=compactInterval_second_deriv hU hx hab (hF.continuousOn.mono strip)
    (Gs.continuousOn.mono strip) (Hs.mono strip) dF dG
  constructor
  · convert D1 using 1
    apply intervalIntegral.integral_congr
    intro t ht
    exact (dF x hx t (uIcc_of_le hab ▸ ht)).deriv
  · convert D2 using 1
    apply intervalIntegral.integral_congr
    intro t ht
    have prop:t∈Icc a b:=uIcc_of_le hab ▸ ht
    have eq:deriv (fun z=>F (z,t))=ᶠ[𝓝 x] fun z=>G (z,t) := by
      filter_upwards [hU.mem_nhds hx] with y hy
      exact (dF y hy t prop).deriv
    change deriv (deriv (fun z=>F (z,t))) x=H (x,t)
    rw [eq.deriv_eq,(dG x hx t prop).deriv]

theorem compactInterval_two_jet {U:Set ℝ} (hU:IsOpen U) {x:ℝ} (hx:x∈U)
    {a b:ℝ} (hab:a≤b) {W:Set (ℝ×ℝ)} (hW:IsOpen W)
    (strip:U×ˢIcc a b⊆W) {F:ℝ×ℝ→ℝ}
    (hF:ContDiffOn ℝ 2 F W) :
    deriv (fun z=>∫t in a..b,F (z,t)) x=
      (∫t in a..b,deriv (fun z=>F (z,t)) x) ∧
    deriv (deriv (fun z=>∫t in a..b,F (z,t))) x=
      ∫t in a..b,deriv (deriv (fun z=>F (z,t))) x := by
  have H:=compactInterval_two_jet_has hU hx hab hW strip hF
  exact ⟨H.1.deriv,H.2.deriv⟩

end TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.Comparison
