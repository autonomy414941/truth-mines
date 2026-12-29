module

public import TruthMines.Results.ErnstFiberRigidity.Continuation
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section
open Filter Set Real
open scoped ContDiff Topology
open TruthMines.Results.SmoothExtremalKerrUniqueness
open TruthMines.Results.StationaryPrehorizonClosure

namespace TruthMines.Results.ErnstFiberRigidity

/-! # Every local conormal to the residual set kills both horizontals -/

variable {g : Sym2Field4} {U S : Set Vec4} {p : Vec4} {t a : ℝ} {ψ v : Scalar}

lemma Vanishes.near (h : Vanishes S p v) : ∀ᶠ q in 𝓝 p, Vanishes S q v :=
  (h.sm.eventually_nhds.and h.zero.eventually_nhds).mono fun _ hq => ⟨hq.1,hq.2⟩

lemma act_continuous {L : Rows} (hl : ∀ i, ContDiffAt ℝ ∞ (L i) p)
    (hf : ContDiffAt ℝ ∞ v p) : ContinuousAt (act L v) p :=
  (act_diff hf hl).continuousAt

theorem act_pair (g : Sym2Field4) (p : Vec4) (f : Scalar) :
    act (reL g) f p = horizontal g 0 f p + shift g p * horizontal g 1 f p ∧
    act (imL g) f p = scale g p * horizontal g 1 f p :=
  ⟨Stationary.dot_reL _ _ _, Stationary.dot_imL _ _ _⟩

namespace Chart

variable (h : Chart g U ψ)
include h

theorem conormal (hp : p ∈ residual (level g U ψ t a))
    (hv : Vanishes (level g U ψ t a) p v) :
    act (reL g) v p = 0 ∧ act (imL g) v p = 0 := by
  let S := level g U ψ t a
  let f := fun q => act (reL g) v q ^ 2 + act (imL g) v q ^ 2
  suffices hf : f p = 0 by
    unfold f at hf
    rw [add_eq_zero_iff_of_nonneg (sq_nonneg (act (reL g) v p)) (sq_nonneg (act (imL g) v p)),
      sq_eq_zero_iff, sq_eq_zero_iff] at hf
    exact hf
  by_contra hn
  have hr := h.reg hp.1
  have hc := hv.sm.self_of_nhds
  have cont : ContinuousAt f p := ((act_continuous (h.smoothReL hr) hc).pow 2).add
    ((act_continuous (h.smoothImL hr) hc).pow 2)
  obtain ⟨V, hh, ho, hm⟩ := mem_nhds_iff.mp ((cont.eventually_ne hn).and hv.near)
  let R := residual S ∩ V
  have reg (q) (hq : q ∈ R) := h.regular_nhds (h.reg hq.1.1)
  have H : Transverse R S t (reL g) (imL g) v :=
    ⟨level_slice, inter_subset_left, fun q hq =>
      (ho.eventually_mem hq.2).mono fun _ hq' e => ⟨e,hq'⟩,
      fun _ hq => (hh hq.2).2, fun _ hq => (hh hq.2).1,
      fun i q hq => (reg q hq).mono fun _ e => h.smoothReL e i,
      fun i q hq => (reg q hq).mono fun _ e => h.smoothImL e i⟩
  obtain ⟨Z,hz⟩ := h.regular_lift hr
  exact hp.1.2.2.2.2.2 (prehorizon_of_flat h.toStationary hr hz
    (h.transverse_flat H ⟨hp, hm⟩ hz))

lemma characteristic (hp : p ∈ residual (level g U ψ t a))
    (hv : Vanishes (level g U ψ t a) p v) :
    horizontal g 0 v p = 0 ∧ horizontal g 1 v p = 0 := by
  obtain ⟨ha,hb⟩ := h.conormal hp hv
  obtain ⟨hx,hy⟩ := act_pair g p v
  rw [hy] at hb
  have he := (mul_eq_zero.mp hb).resolve_left (h.reg hp.1).scale_pos.ne'
  rw [hx,he,mul_zero,add_zero] at ha
  exact ⟨ha,he⟩

theorem invariant (hp : p ∈ residual (level g U ψ t a)) :
    Invariant g p (Vanishes (level g U ψ t a) p) := by
  have hr := h.regular_nhds (h.reg hp.1)
  refine ⟨fun _ hv => hv.sm, fun _ hv => hv.zero.self_of_nhds hp, ?_, ?_⟩
  · exact fun f hf => ⟨(hr.and hf.sm).mono fun _ hx =>
      horizontal_smooth h.toStationary hx.1 hx.2 0,
      hf.near.mono fun _ hv hq => (h.characteristic hq hv).1⟩
  · exact fun f hf => ⟨(hr.and hf.sm).mono fun _ hx =>
      horizontal_smooth h.toStationary hx.1 hx.2 1,
      hf.near.mono fun _ hv hq => (h.characteristic hq hv).2⟩

end Chart

end TruthMines.Results.ErnstFiberRigidity
end
