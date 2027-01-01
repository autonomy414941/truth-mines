/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeMicroscopicStripLocalBounds
import Mathlib.Tactic

/-! # Selection along a vanishing-modulus sequence

A single choice of centres serves every fixed compact transverse
interval. This gives the true local bounded logarithmic L¹,
vanishing Dirichlet integral and vanishing nonnegative q-source
of (6.11)--(6.12), without claiming the subsequent analytic
compactness or a modulus-floor contradiction. -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped Topology BigOperators
open TruthMines.Core.Analysis.EllipticRegularity
open TruthMines.Core.Analysis.EllipticRegularity.Frequency
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.RadialLift
namespace TruthMines.Results.KerrDeSitterUniqueness

def microscopicLocalLog (S : Space) (T : GlobalTwist S) (c r : ℝ) : ℝ :=
  ∫ z in Icc (0:ℝ) 2 ×ˢ Icc (-r) r,
    |microscopicP S T c (microscopicEuclidean z)|+|microscopicQ S T c (microscopicEuclidean z)|

def microscopicLocalSource (S : Space) (T : GlobalTwist S) (c r : ℝ) : ℝ :=
  ∫ z in Icc (0:ℝ) 2 ×ˢ Icc (-r) r,microscopicSource S T c (microscopicEuclidean z)

def microscopicLocalDirichlet (S : Space) (T : GlobalTwist S) (c r : ℝ) : ℝ :=
  ∫ z in Icc (0:ℝ) 2 ×ˢ Icc (-r) r,
    ∑i:Fin 2,(partialDeriv i (microscopicP S T c) (microscopicEuclidean z))^2

theorem microscopic_sequence_centres {Λ J a b u v : ℝ}
    (hΛ : 0<Λ) (hJ : J≠0) (ha : 0<a) (hab : a≤b) (hb : b<Real.pi)
    (hu : a<u) (huv : u<v) (hv : v<b)
    (S : ℕ→Space) (T : ∀ n,GlobalTwist (S n))
    (hS : ∀ n,(S n).Λ=Λ) (hT : ∀ n,(T n).J=J)
    (hlim : Tendsto (fun n=>(S n).μ*Real.pi) atTop (𝓝 0)) :
    ∃ C>0, ∃ c : ℕ→ℝ, (∀ n,c n∈Icc u v) ∧
      (∀ n,(∫ z in microscopicRect (S n) (c n) a b 2,microscopicWeight z.2*
        (|microscopicP (S n) (T n) (c n) (microscopicEuclidean z)|+
          |microscopicQ (S n) (T n) (c n) (microscopicEuclidean z)|))≤C) ∧
      (∀ n,(∫ z in microscopicRect (S n) (c n) a b 2,microscopicWeight z.2*
        microscopicSource (S n) (T n) (c n) (microscopicEuclidean z))≤C*((S n).μ*Real.pi)^2) ∧
      ∀ r≥0,
        (∀ᶠ n in atTop,microscopicLocalLog (S n) (T n) (c n) r≤(1+r^2)*C) ∧
        Tendsto (fun n=>microscopicLocalSource (S n) (T n) (c n) r) atTop (𝓝 0) ∧
        Tendsto (fun n=>microscopicLocalDirichlet (S n) (T n) (c n) r) atTop (𝓝 0) := by
  obtain ⟨C,hC,H⟩ := microscopic_same_centre_local_bounds hΛ hJ ha hab hb hu huv hv
  choose c hc hL hG hLocal using fun n=>H (S n) (T n) (hS n) (hT n)
  refine ⟨C,hC,c,hc,hL,hG,?_⟩
  intro r hr
  have hsmall : Tendsto (fun n=>(S n).μ*Real.pi*r) atTop (𝓝 0) := by
    simpa using hlim.mul_const r
  have h1 : ∀ᶠ n in atTop,(S n).μ*Real.pi*r<u-a :=
    hsmall.eventually (gt_mem_nhds (sub_pos.mpr hu))
  have h2 : ∀ᶠ n in atTop,(S n).μ*Real.pi*r<b-v :=
    hsmall.eventually (gt_mem_nhds (sub_pos.mpr hv))
  have eventual : ∀ᶠ n in atTop,
    microscopicLocalLog (S n) (T n) (c n) r≤(1+r^2)*C ∧
    microscopicLocalSource (S n) (T n) (c n) r≤(1+r^2)*C*((S n).μ*Real.pi)^2 ∧
    microscopicLocalDirichlet (S n) (T n) (c n) r≤(1+r^2)*C*((S n).μ*Real.pi)^2 := by
    filter_upwards [h1,h2] with n hn hm
    exact hLocal n r hr hn.le hm.le
  refine ⟨eventual.mono (fun _ h=>h.1),?_ ,?_⟩
  all_goals
    have upper : Tendsto (fun n=>(1+r^2)*C*((S n).μ*Real.pi)^2) atTop (𝓝 0) := by
      simpa using (hlim.pow 2).const_mul ((1+r^2)*C)
  · apply squeeze_zero' _ (eventual.mono (fun _ h=>h.2.1)) upper
    filter_upwards with n
    unfold microscopicLocalSource
    apply setIntegral_nonneg (isClosed_Icc.prod isClosed_Icc).measurableSet
    intro z _
    exact microscopicSource_nonneg (S n) (T n) (c n) (microscopicEuclidean z)
  · apply squeeze_zero' _ (eventual.mono (fun _ h=>h.2.2)) upper
    filter_upwards with n
    unfold microscopicLocalDirichlet
    apply setIntegral_nonneg (isClosed_Icc.prod isClosed_Icc).measurableSet
    intro z _
    positivity

end TruthMines.Results.KerrDeSitterUniqueness
