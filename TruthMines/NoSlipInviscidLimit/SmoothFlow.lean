module

public import TruthMines.NoSlipInviscidLimit.Unsteady
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-!
# Flows that are smooth in space and time

The time-integrated form of the tested momentum equation needs joint smoothness in space and time on
the open time interval. This file states that hypothesis and derives the facts used later: integrals
over parts of the domain depend continuously on time, and the kinetic energy in a fixed weight has the
expected derivative.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal RealInnerProductSpace

namespace TruthMines.NoSlipInviscidLimit

/-- A no-slip flow with a stream function and a pressure that are smooth in space and time, up to the
boundary, for `0 < t < T`. Nothing is assumed about the behaviour as `t → 0`. In two dimensions the
solutions in a smooth domain have this form by the classical regularity theory; that fact is a
hypothesis here. -/
structure IsSmoothNoSlipFlow (Ω : SmoothDomain) (T ν : ℝ) (u : ℝ → Plane → Plane)
    (φ q : ℝ → Plane → ℝ) : Prop where
  smooth_stream : ContDiffOn ℝ ∞ (fun z : ℝ × Plane => φ z.1 z.2) (Ioo 0 T ×ˢ univ)
  smooth_pressure : ContDiffOn ℝ ∞ (fun z : ℝ × Plane => q z.1 z.2) (Ioo 0 T ×ˢ univ)
  boundary : ∀ t ∈ Ioo 0 T, ∀ z, Ω.ρ z = 0 → φ t z = 0 ∧ fderiv ℝ (φ t) z = 0
  velocity : ∀ t ∈ Ioo 0 T, ∀ x ∈ Ω.carrier, u t x = rotGrad (φ t) x
  momentum : ∀ t ∈ Ioo 0 T, ∀ x ∈ Ω.carrier,
    deriv (fun s => rotGrad (φ s) x) t = acceleration ν (φ t) (q t) x

/-- A function that is smooth on an open time interval agrees near each time with a globally smooth
one. -/
theorem exists_smooth_extension {f : ℝ → Plane → ℝ} {T : ℝ}
    (hf : ContDiffOn ℝ ∞ (fun z : ℝ × Plane => f z.1 z.2) (Ioo 0 T ×ˢ univ)) {t₀ : ℝ}
    (ht₀ : t₀ ∈ Ioo 0 T) : ∃ g : ℝ → Plane → ℝ,
      ContDiff ℝ ∞ (fun z : ℝ × Plane => g z.1 z.2) ∧ ∀ᶠ t in 𝓝 t₀, g t = f t := by
  obtain ⟨r, hr, hrT⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (Ioo_mem_nhds ht₀.1 ht₀.2)
  let b : ContDiffBump t₀ := ⟨r / 2, r, by positivity, by linarith⟩
  refine ⟨fun t x => b t * f t x, contDiff_iff_contDiffAt.mpr fun z => ?_, ?_⟩
  · by_cases hz : z.1 ∈ Ioo 0 T
    · have h1 : ContDiffAt ℝ ∞ (fun z : ℝ × Plane => f z.1 z.2) z :=
        hf.contDiffAt ((isOpen_Ioo.prod isOpen_univ).mem_nhds ⟨hz, mem_univ _⟩)
      have h2 : ContDiffAt ℝ ∞ (fun z : ℝ × Plane => b z.1) z :=
        (b.contDiff.comp contDiff_fst).contDiffAt
      exact h2.mul h1
    · have h1 : z.1 ∉ tsupport b := by
        rw [b.tsupport_eq]
        exact fun hc => hz (hrT hc)
      have h2 : ∀ᶠ t in 𝓝 z.1, b t = 0 := notMem_tsupport_iff_eventuallyEq.mp h1
      have h3 : (fun z : ℝ × Plane => b z.1 * f z.1 z.2) =ᶠ[𝓝 z] fun _ => 0 := by
        filter_upwards [continuous_fst.continuousAt.eventually h2] with y hy
        rw [hy, zero_mul]
      exact contDiffAt_const.congr_of_eventuallyEq h3
  · filter_upwards [b.eventuallyEq_one] with t ht
    funext x
    rw [ht]
    simp

variable {Ω : SmoothDomain} {T ν : ℝ} {u : ℝ → Plane → Plane} {φ q : ℝ → Plane → ℝ}

variable (Ω) in
/-- Integrals over a part of the domain of a jointly continuous function are continuous in time. -/
theorem continuous_integral_param {F : ℝ × Plane → ℝ} (hF : Continuous F) {S : Set Plane}
    (hS : S ⊆ Ω.carrier) : Continuous fun t => ∫ x in S, F (t, x) := by
  refine continuous_iff_continuousAt.mpr fun t₀ => ?_
  obtain ⟨D, hD⟩ := ((isCompact_Icc (a := t₀ - 1) (b := t₀ + 1)).prod
    Ω.isCompact_closure).exists_bound_of_continuousOn hF.continuousOn
  have hSt : volume S ≠ ⊤ := (Ω.isBounded_carrier.subset hS).measure_lt_top.ne
  refine continuousAt_of_dominated (bound := fun _ => D)
    (Eventually.of_forall fun t =>
      (hF.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable) ?_
    (integrableOn_const hSt)
    (Eventually.of_forall fun x => (hF.comp (continuous_id.prodMk continuous_const)).continuousAt)
  filter_upwards [Icc_mem_nhds (by linarith : t₀ - 1 < t₀) (by linarith : t₀ < t₀ + 1)] with t ht
  filter_upwards [ae_restrict_of_ae_restrict_of_subset hS (ae_mem_carrier Ω)] with x hx
  exact hD (t, x) ⟨ht, hx⟩

namespace IsSmoothNoSlipFlow

variable (hC : IsSmoothNoSlipFlow Ω T ν u φ q)

include hC

/-- Integrals of expressions in the stream function and the pressure are continuous in time. -/
theorem continuousOn_integral {S : Set Plane} (hS : S ⊆ Ω.carrier)
    (H : (Plane → ℝ) → (Plane → ℝ) → ℝ → Plane → ℝ)
    (hH : ∀ φ' q' : ℝ → Plane → ℝ, ContDiff ℝ ∞ (fun z : ℝ × Plane => φ' z.1 z.2) →
      ContDiff ℝ ∞ (fun z : ℝ × Plane => q' z.1 z.2) →
        Continuous fun z : ℝ × Plane => H (φ' z.1) (q' z.1) z.1 z.2) :
    ContinuousOn (fun t => ∫ x in S, H (φ t) (q t) t x) (Ioo 0 T) := by
  intro t₀ ht₀
  obtain ⟨φ', hφ', eφ⟩ := exists_smooth_extension hC.smooth_stream ht₀
  obtain ⟨q', hq', eq⟩ := exists_smooth_extension hC.smooth_pressure ht₀
  have h1 := (continuous_integral_param Ω (hH φ' q' hφ' hq') hS).continuousAt (x := t₀)
  refine (h1.congr ?_).continuousWithinAt
  filter_upwards [eφ, eq] with t h2 h3
  simp only [h2, h3]

theorem hasDerivAt_velocity {t : ℝ} (ht : t ∈ Ioo 0 T) {x : Plane} (hx : x ∈ Ω.carrier) :
    HasDerivAt (fun s => rotGrad (φ s) x) (acceleration ν (φ t) (q t) x) t := by
  obtain ⟨φ', hφ', eφ⟩ := exists_smooth_extension hC.smooth_stream ht
  have h1 := hasDerivAt_rotGrad_param hφ' t x
  have h2 : HasDerivAt (fun s => rotGrad (φ s) x)
      (rotGrad (fun y => deriv (fun s => φ' s y) t) x) t := by
    refine h1.congr_of_eventuallyEq ?_
    filter_upwards [eφ] with s hs
    rw [hs]
  rw [← hC.momentum t ht x hx, h2.deriv]
  exact h2

/-- Joint smoothness implies the classical form used for the criterion in the frame of the wall. -/
theorem classical : IsClassicalNoSlipFlow Ω T ν u φ q where
  stream t ht := by
    obtain ⟨φ', hφ', eφ⟩ := exists_smooth_extension hC.smooth_stream ht
    exact ⟨by rw [← eφ.self_of_nhds]; exact contDiff_slice hφ' t,
      fun z hz => (hC.boundary t ht z hz).1, fun z hz => (hC.boundary t ht z hz).2⟩
  pressure t ht := by
    obtain ⟨q', hq', eq⟩ := exists_smooth_extension hC.smooth_pressure ht
    rw [← eq.self_of_nhds]
    exact contDiff_slice hq' t
  velocity := hC.velocity
  momentum t ht x hx := by
    refine (hC.hasDerivAt_velocity ht hx).congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs using hC.velocity s hs x hx

/-- The derivative of the kinetic energy in a fixed smooth weight. -/
theorem hasDerivAt_energy {κ : Plane → ℝ} (hκ : ContDiff ℝ ∞ κ) {t : ℝ} (ht : t ∈ Ioo 0 T) :
    HasDerivAt (fun s => ∫ x in Ω.carrier, κ x * ((1 / 2 : ℝ) * ‖rotGrad (φ s) x‖ ^ 2))
      (∫ x in Ω.carrier, κ x * ⟪acceleration ν (φ t) (q t) x, rotGrad (φ t) x⟫) t := by
  obtain ⟨φ', hφ', eφ⟩ := exists_smooth_extension hC.smooth_stream ht
  have hg : ContDiff ℝ ∞ fun z : ℝ × Plane =>
      κ z.2 * ((1 / 2 : ℝ) * ‖rotGrad (φ' z.1) z.2‖ ^ 2) :=
    (hκ.comp contDiff_snd).mul (contDiff_const.mul ((contDiff_rotGrad_param hφ').norm_sq ℝ))
  have h1 := hasDerivAt_integral_carrier Ω
    (g := fun s x => κ x * ((1 / 2 : ℝ) * ‖rotGrad (φ' s) x‖ ^ 2)) hg t
  have h2 : ∫ x in Ω.carrier, deriv (fun s => κ x * ((1 / 2 : ℝ) * ‖rotGrad (φ' s) x‖ ^ 2)) t =
      ∫ x in Ω.carrier, κ x * ⟪acceleration ν (φ t) (q t) x, rotGrad (φ t) x⟫ := by
    refine setIntegral_congr_fun Ω.measurableSet_carrier fun x hx => ?_
    have h3 : HasDerivAt (fun s => rotGrad (φ' s) x) (acceleration ν (φ t) (q t) x) t := by
      refine (hC.hasDerivAt_velocity ht hx).congr_of_eventuallyEq ?_
      filter_upwards [eφ] with s hs
      rw [hs]
    have h4 := ((h3.norm_sq.const_mul (1 / 2 : ℝ)).const_mul (κ x)).deriv
    rw [h4, eφ.self_of_nhds, real_inner_comm]
    ring
  rw [h2] at h1
  refine h1.congr_of_eventuallyEq ?_
  filter_upwards [eφ] with s hs
  rw [hs]

end IsSmoothNoSlipFlow

end TruthMines.NoSlipInviscidLimit
