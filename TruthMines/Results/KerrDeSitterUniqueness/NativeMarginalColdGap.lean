/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeMarginalHorizonInteriorLeaf
public import TruthMines.Results.KerrDeSitterUniqueness.NativeTubeLongitudinalReduction
public import TruthMines.Results.KerrDeSitterUniqueness.NativeHorizonTrial
public import TruthMines.Results.KerrDeSitterUniqueness.ColdAreaBranches
import Mathlib.Tactic

/-! # Marginal stability forces longitudinal independence

The positive-time compact meridian of the true marginal collar
satisfies every hypothesis of the native analytic tube reduction.
Hence in the non-longitudinal case the exact optimized graph index
is strictly positive, and the already verified area-spin inequality
places the smaller horizon strictly above the cold area branch. -/

@[expose] public noncomputable section
open Set Filter
open scoped ContDiff Topology
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular

namespace TruthMines.Results.KerrDeSitterUniqueness

theorem nativeMarginal_longitudinal (S:Space)(T:GlobalTwist S){x:ℝ}(hx:minimumHorizon S x)
    {c:ℝ}(hc:0≤c)(hn:horizonGraphIndex S x (nativeAreaTrial S x c)≤0)
    (hJ:T.J≠0)(hy:AnalyticOnNhd ℝ T.Y Exterior)
    (hv:AnalyticOnNhd ℝ S.V Exterior)(ha:AnalyticOnNhd ℝ S.a Exterior):
    ∀p∈Exterior,orbD 0 S.V p=0∧orbD 0 S.a p=0∧orbD 0 T.Y p=0:=by
  obtain ⟨⟨F⟩,hres⟩:=exists_nativeMarginalHorizonGraph S hx hc hn
  let t₀:=F.δ/2
  have ht:t₀∈Ioo 0 F.δ:=⟨half_pos F.δ_pos,half_lt_self F.δ_pos⟩
  obtain ⟨hβ,hcrit,hmin,hbx,e0,e1⟩:=F.leafFlow_initial_conditions T hx hres ht
  exact (F.leafFlow_family ht hx.1).analytic_tube_longitudinal
    T hJ hβ hcrit hmin hbx e0 e1 hy hv ha

theorem nativeNonlongitudinal_index_strict (S:Space)(T:GlobalTwist S){x:ℝ}(hx:minimumHorizon S x)
    (hJ:T.J≠0)
    (hnot:¬∀p∈Exterior,orbD 0 S.V p=0∧orbD 0 S.a p=0∧orbD 0 T.Y p=0)
    (hy:AnalyticOnNhd ℝ T.Y Exterior)(hv:AnalyticOnNhd ℝ S.V Exterior)
    (ha:AnalyticOnNhd ℝ S.a Exterior):
    ∀c≥0,0<horizonGraphIndex S x (nativeAreaTrial S x c):=by
  intro c hc
  by_contra! h
  exact hnot (nativeMarginal_longitudinal S T hx hc h hJ hy hv ha)

theorem nativeNonlongitudinal_minimumHorizon_area_spin (S:Space)(T:GlobalTwist S)
    {x:ℝ}(hx:minimumHorizon S x)(hJ:T.J≠0)
    (hnot:¬∀p∈Exterior,orbD 0 S.V p=0∧orbD 0 S.a p=0∧orbD 0 T.Y p=0)
    (hy:AnalyticOnNhd ℝ T.Y Exterior)(hv:AnalyticOnNhd ℝ S.V Exterior)
    (ha:AnalyticOnNhd ℝ S.a Exterior):
    let R:=horizonAreaScale S x
    let L:=S.Λ*R
    L<1∧|T.J|<R/2*Real.sqrt ((1-L)*(1-L/3)):=
  nativeStrictHorizon_area_spin S T hx.1 (nativeNonlongitudinal_index_strict S T hx hJ hnot hy hv ha)

/-- The actual minimum horizon is strictly between the unique cold
and Nariai area roots at its actual nonzero angular momentum. -/
theorem nativeNonlongitudinal_minimumHorizon_cold_gap (S:Space)(T:GlobalTwist S)
    {x:ℝ}(hx:minimumHorizon S x)(hJ:T.J≠0)
    (hnot:¬∀p∈Exterior,orbD 0 S.V p=0∧orbD 0 S.a p=0∧orbD 0 T.Y p=0)
    (hy:AnalyticOnNhd ℝ T.Y Exterior)(hv:AnalyticOnNhd ℝ S.V Exterior)
    (ha:AnalyticOnNhd ℝ S.a Exterior):
    let L:=S.Λ*horizonAreaScale S x
    let j:=4*(S.Λ*T.J)^2
    ∃ l u:ℝ,l∈Ioo 0 ColdArea.criticalArea∧u∈Ioo ColdArea.criticalArea 1∧
      ColdArea.spinPolynomial l=j∧ColdArea.spinPolynomial u=j∧l<L∧L<u∧
      (∀ v∈Icc 0 ColdArea.criticalArea,ColdArea.spinPolynomial v=j→v=l)∧
      (∀ v∈Icc ColdArea.criticalArea 1,ColdArea.spinPolynomial v=j→v=u):=by
  let L:=S.Λ*horizonAreaScale S x
  let j:=4*(S.Λ*T.J)^2
  have A:=nativeNonlongitudinal_minimumHorizon_area_spin S T hx hJ hnot hy hv ha
  have hL:L∈Ioo 0 1:=⟨mul_pos S.Λ_pos (horizonAreaScale_pos S x),A.1⟩
  have hj:0<j:=mul_pos (by norm_num) (sq_pos_of_ne_zero (mul_ne_zero S.Λ_pos.ne' hJ))
  have hp:j<ColdArea.spinPolynomial L:=
    ColdArea.strict_spin_polynomial S.Λ_pos (horizonAreaScale_pos S x) A.1 A.2
  have hmax:ColdArea.spinPolynomial L≤ColdArea.peakSpinSquared:=by
    rw [←ColdArea.spinPolynomial_at_critical]
    by_cases hc:L≤ColdArea.criticalArea
    · exact ColdArea.spinPolynomial_mono.monotoneOn ⟨hL.1.le,hc⟩
        ⟨ColdArea.criticalArea_mem.1.le,le_rfl⟩ hc
    · exact ColdArea.spinPolynomial_anti.antitoneOn
        ⟨le_rfl,ColdArea.criticalArea_mem.2.le⟩ ⟨le_of_not_ge hc,hL.2.le⟩ (le_of_not_ge hc)
  obtain ⟨l,u,hl,hu,el,eu,H,ul,uu⟩:=ColdArea.cold_nariai_roots hj (hp.trans_le hmax)
  exact ⟨l,u,hl,hu,el,eu,(H L (Ioo_subset_Icc_self hL)).mp hp |>.1,
    (H L (Ioo_subset_Icc_self hL)).mp hp |>.2,ul,uu⟩

end TruthMines.Results.KerrDeSitterUniqueness
