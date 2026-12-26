module

public import TruthMines.Results.StationaryPrehorizonClosure.CylinderBounds
import Mathlib.Tactic.Linarith

@[expose] public section

noncomputable section
open Filter Set
open scoped ContDiff Topology
open TruthMines.Results.SmoothExtremalKerrUniqueness

namespace TruthMines.Results.StationaryPrehorizonClosure

/-! # Propagation on disks with parameters -/

namespace Disk
open Real HorizontalDisk

variable {D : Disk} {K M δ : ℝ} {x : Base}

/-- A germ is enough for the zero tail. The start of this tail need
not be uniform in x. -/
theorem tail (hg : D.Germ x) : (D.cylinder x).ZeroTail (2*π) := by
  have he : ∀ᶠ r in 𝓝 (0 : ℝ), ∀ θ ∈ Icc 0 (2 * π), D.Zero (D.polar x r θ) := by
    apply isCompact_Icc.eventually_forall_of_forall_eventually
    intro θ _
    have hc : Continuous (fun v : Plane => v.1 • D.direction x v.2) := by
      unfold direction sn cyc
      fun_prop
    have hv : Tendsto (fun v : Plane => v.1 • D.direction x v.2)
        (𝓝 (0,θ)) (𝓝 (0 : Plane)) := by simpa using hc.tendsto (0,θ)
    exact hv.eventually hg
  exact Real.tendsto_exp_atBot.eventually he

theorem terminal (hδ : 0 < δ) (B : ℝ) :
    ∃ T : ℝ, exp T ≤ δ ∧ B * exp T ≤ 1/2 ∧ exp T ≤ 1 := by
  have ht : Tendsto (fun y => B * exp y) atBot (𝓝 0) := by
    simpa using (Real.tendsto_exp_atBot.const_mul B)
  exact ((Real.tendsto_exp_atBot.eventually (ge_mem_nhds hδ)).and
    ((ht.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1/2))).and
      (Real.tendsto_exp_atBot.eventually (ge_mem_nhds zero_lt_one)))).exists

namespace Smooth
variable (h : D.Smooth)
include h

theorem on_log_circle (hm : 0 < M) (hδ : 0 < δ)
    (hg : ∀ᶠ b in 𝓝 x, ∀ r ∈ Icc 0 δ, ∀ θ ∈ Icc 0 (2*π), D.Good K M b r θ) :
    ∃ T : ℝ, ∀ᶠ b in 𝓝 x, D.Germ b →
      ∀ t ≤ T, ∀ θ ∈ Icc 0 (2*π), D.Zero (D.polar b (exp t) θ) := by
  let C := budget K M
  let B := 2 * (C + 1)
  obtain ⟨T,hT,hB,hR⟩ := terminal hδ B
  have hC := (budget_ge hm.le K).1
  refine ⟨T, ?_⟩
  filter_upwards [hg] with b hb
  intro h0
  have hsmall (t : ℝ) (ht : t ≤ T) : exp t ≤ δ :=
    (exp_le_exp.mpr ht).trans hT
  have hgood (t : ℝ) (ht : t ≤ T) (θ : ℝ) (hθ : θ ∈ Icc 0 (2*π)) :=
    hb (exp t) ⟨(exp_pos _).le, hsmall _ ht⟩ θ hθ
  have hctl : (D.cylinder b).Controls rot (2*π) T C B := by
    refine ⟨?_, ?_, ?_, (by norm_num : (0 : ℝ) ≤ 2).trans hC, le_rfl, hB, hR⟩
    · intro t ht θ hθ
      have hv := hgood t ht θ hθ
      exact ⟨hv.lower, hv.upper.trans hC⟩
    · intro t ht θ hθ
      exact h.drift hm (fun s hs => hb s ⟨hs.1, hs.2.trans (hsmall t ht)⟩ θ hθ)
    · exact fun t ht θ hθ => h.residual hm (hgood t ht θ hθ)
  exact Cylinder.germ_zero (h.regular b) rot_skew hctl (by positivity) (tail h0)

theorem propagate (ht : ∀ᶠ y in 𝓝 (x,(0 : Plane)), D.Tests K y) :
    ∀ᶠ y in 𝓝 (x,(0 : Plane)), D.Germ y.1 → D.Zero y := by
  obtain ⟨M,hM,δ,hδ,hg⟩ := h.uniform_good ht
  obtain ⟨T,hT⟩ := h.on_log_circle hM hδ hg
  have hv : ‖D.inverse (x,0)‖ < exp T := by rw [inverse_zero, norm_zero]; exact exp_pos _
  filter_upwards [h.continuous_inverse.norm.continuousAt.eventually (gt_mem_nhds hv),
    continuousAt_fst.eventually hT] with y hy hx
  intro h0
  by_cases he : y.2 = 0
  · have hs : D.Zero (y.1,0) := h0.self_of_nhds
    rwa [← he, Prod.mk.eta] at hs
  obtain ⟨θ,hθ,heq⟩ := h.polar_surj he
  have hr : 0 < ‖D.inverse y‖ := norm_pos_iff.mpr fun h' => he (h.inverse_eq_zero h')
  have hl : Real.log ‖D.inverse y‖ ≤ T := ((Real.log_lt_iff_lt_exp hr).mpr hy).le
  have hz := hx h0 _ hl θ hθ
  rwa [Real.exp_log hr, heq] at hz

end Smooth

/-- Every zero germ in the family fills a common neighborhood of the
limiting center. The inequalities are required only in a neighborhood. -/
theorem uniform_propagation (hs : ∀ᶠ y in 𝓝 (x,(0 : Plane)), D.SmoothAt y)
    (ht : ∀ᶠ y in 𝓝 (x,(0 : Plane)), D.Tests K y) :
    ∀ᶠ y in 𝓝 (x,(0 : Plane)), D.Germ y.1 → D.Zero y := by
  obtain ⟨G,hg,hk,he⟩ := D.globalize hs ht
  have hiff : ∀ᶠ b in 𝓝 x, D.Germ b → G.Germ b := by
    have hv : Tendsto (fun b => (b,(0 : Plane))) (𝓝 x) (𝓝 (x,(0 : Plane))) :=
      continuousAt_id.prodMk continuousAt_const
    filter_upwards [hv.eventually he.eventually_nhds] with b hb
    intro h0
    filter_upwards [near_slice hb, h0] with v hv' hv'' using hv'.mpr hv''
  filter_upwards [continuousAt_fst.eventually hiff, (smooth_iff.mpr hg).propagate hk, he]
    with y hy hh hi using fun h0 => hi.mp (hh (hy h0))

end Disk
end TruthMines.Results.StationaryPrehorizonClosure
