/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeCornerDiskCoverIntegral
import all TruthMines.Results.KerrDeSitterUniqueness.NativeCornerDiskCoverIntegral
import Mathlib.Tactic

/-! # Countable disk families inside actual bounded charts

Unlike the infinite strip, a bounded-time or fixed-size chart
also has transverse time edges. Every center has a positive
radius whose fourfold closed disk lies in the chart. The same
finite subcover integral proof used for the strip transfers
local errors to arbitrary compact subsets of this chart.
-/
@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Metric MeasureTheory Filter Finset
open scoped Topology BigOperators
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RadialLift

namespace TruthMines.Results.KerrDeSitterUniqueness.BulkVariation

structure NativeOpenCornerDiskCover (U:Set E₂) where
  center:ℕ→E₂
  radius:ℕ→ℝ
  positive:∀j,0<radius j
  enlarged:∀j,closedBall (center j) (4*radius j)⊆U
  cover:U⊆⋃j,ball (center j) (radius j)

theorem exists_nativeOpenCornerDiskCover {U:Set E₂}(hU:IsOpen U)(hn:U.Nonempty):
    Nonempty (NativeOpenCornerDiskCover U):=by
  let : Nonempty U:=⟨⟨hn.choose,hn.choose_spec⟩⟩
  have hex(z:U):∃r>0,closedBall (z:E₂) (4*r)⊆U:=by
    obtain ⟨ε,he,hS⟩:=Metric.isOpen_iff.mp hU z z.2
    refine ⟨ε/8,by positivity,?_⟩
    intro x hx
    apply hS
    exact mem_ball.mpr ((mem_closedBall.mp hx).trans_lt (by linarith))
  choose r hr hsub using hex
  let B:U→Set E₂:=fun z=>ball (z:E₂) (r z)
  have hB:U⊆⋃z:U,B z:=by
    intro z hz
    exact mem_iUnion.mpr ⟨⟨z,hz⟩,mem_ball_self (hr ⟨z,hz⟩)⟩
  obtain ⟨seq,hseq⟩:=(HereditarilyLindelofSpace.isLindelof U).indexed_countable_subcover
    B (fun _=>isOpen_ball) hB
  exact ⟨⟨fun j=>(seq j:E₂),fun j=>r (seq j),fun j=>hr (seq j),fun j=>hsub (seq j),hseq⟩⟩

theorem NativeOpenCornerDiskCover.finite_subcover {U:Set E₂}
    (D:NativeOpenCornerDiskCover U){K:Set E₂}(hK:IsCompact K)(hKU:K⊆U):
    ∃s:Finset ℕ,K⊆⋃j∈s,ball (D.center j) (D.radius j):=
  hK.elim_finite_subcover (fun j=>ball (D.center j) (D.radius j))
    (fun _=>isOpen_ball) (hKU.trans D.cover)

theorem NativeOpenCornerDiskCover.eventually_integrable_tendsto_zero {U:Set E₂}
    (D:NativeOpenCornerDiskCover U){K:Set E₂}(hK:IsCompact K)(hKU:K⊆U)
    (f:ℕ→E₂→ℝ)(hf:∀n z,0≤f n z)
    (hI:∀j,∀ᶠ n in atTop,IntegrableOn (f n) (ball (D.center j) (D.radius j)))
    (hT:∀j,Tendsto (fun n=>∫z in ball (D.center j) (D.radius j),f n z) atTop (𝓝 0)):
    (∀ᶠ n in atTop,IntegrableOn (f n) K)∧
      Tendsto (fun n=>∫z in K,f n z) atTop (𝓝 0):=by
  obtain ⟨s,hs⟩:=D.finite_subcover hK hKU
  have hev:∀ᶠ n in atTop,IntegrableOn (f n) K∧
      (∫z in K,f n z)≤∑j∈s,∫z in ball (D.center j) (D.radius j),f n z:=by
    filter_upwards [(eventually_all_finset s).mpr (fun j _=>hI j)] with n hn
    have hU:IntegrableOn (f n) (⋃j∈s,ball (D.center j) (D.radius j)):=
      integrableOn_finset_iUnion.mpr hn
    exact ⟨hU.mono_set hs,(setIntegral_mono_set hU (Eventually.of_forall (hf n)) hs.eventuallySubset).trans
      (finite_disk_union_integral_le (fun j=>ball (D.center j) (D.radius j))
        (fun _=>measurableSet_ball) (f n) (hf n) s hn)⟩
  have hsum:Tendsto (fun n=>∑j∈s,∫z in ball (D.center j) (D.radius j),f n z) atTop (𝓝 0):=by
    simpa only [sum_const_zero] using tendsto_finsetSum s (fun j _=>hT j)
  exact ⟨hev.mono (fun _ h=>h.1),squeeze_zero' (Eventually.of_forall fun n=>integral_nonneg (hf n))
    (hev.mono fun _ h=>h.2) hsum⟩

theorem ae_euclidean_off_axis:∀ᵐ z:E₂ ∂volume,z 1≠0:=by
  have hK:MeasurableSet {z:E₂|z 1=0}:=
    measurableSet_eq_fun (PiLp.continuous_apply 2 (fun _ : Fin 2=>ℝ) 1).measurable measurable_const
  rw [ae_iff]
  simp only [not_not]
  rw [←microscopicMeasureEquiv_preserving.measure_preimage hK.nullMeasurableSet]
  have E:microscopicMeasureEquiv ⁻¹' {z:E₂|z 1=0}=(univ:Set ℝ)×ˢ ({0}:Set ℝ):=by
    ext p
    simp [microscopicMeasureEquiv_apply,microscopicEuclidean]
  rw [E,Measure.volume_eq_prod,Measure.prod_prod,measure_singleton,mul_zero]

end TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
end
