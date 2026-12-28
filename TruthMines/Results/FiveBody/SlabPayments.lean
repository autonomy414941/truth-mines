module

public import TruthMines.Results.FiveBody.SlabCost

/-!
# Both instantaneous slab payments at the same effective speed
-/

@[expose] public section

noncomputable section

namespace TruthMines.FiveBody

open Set MeasureTheory Filter
open scoped RealInnerProductSpace Topology

namespace PhaseChange
open Real

structure Envelope (X : System) (m : Masses) (t F k V : ℝ) : Prop where
  large : Large F k
  one : 1 ≤ V
  upper : V ≤ k^2001
  length : 1/(k^2000)^2 ≤ ‖(X.y m).q t‖
  size : ‖(X.y m).q t‖ ≤ F
  speed : messengerSpeed X m t ≤ F*V
  edge : ∀ i, X.edgeRate m i t ≤ F*V
  outer : ∀ e, OuterBound (outside X m e t) (F*V) (F*V) (F*V)
  binary : Core X m t (F/V^2) (F/V)
  rate : 1 ≤ X.size m t → -X.rate m t ≤ F*messengerSpeed X m t

variable {X : System} {m : Masses} {t F k r K V : ℝ} {g : ENNReal}
namespace Envelope

lemma edge_paid (h : Envelope X m t F k V) (hc : ChartCost X m t F k g)
    (hl : ‖X.rotation m t‖ ≤ F/k^1500) (hq : X.clearance₃ m t ≤ 2*k^800) (i : Fin 3) :
    ENNReal.ofReal (X.edgeRate m i t / k^800) ≤ g := by
  obtain ⟨e,he⟩ := near_edge X m t
  have hh := h.outer e
  have hk := h.large.kpos
  have hf := h.large.pos
  have hv := h.one
  have hs : ‖(outside X m e t).2.1.1‖ ≤ F*k^800 :=
    he.le.trans (hq.trans (mul_le_mul_of_nonneg_right h.large.fixed (by positivity)))
  have hb : OuterBound (outside X m e t) (F*k^800) (F*V) (F*V) :=
    ⟨hh.last,hs,hh.fstMom,hh.sndMom⟩
  have hm : ‖X.momentum m t‖ ≤ F*V := (le_add_of_nonneg_left zero_le_one).trans h.speed
  refine (ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right (h.edge i) (by positivity))).trans ?_
  refine hc e .incoming _ _ rfl (edge_range h.large hv h.upper h.length h.size) hb h.binary
    ?_ rfl (by positivity) (edge_budget h.large hv h.upper h.length h.size)
  exact ⟨(norm_spin_le _ _).trans (mul_le_mul hs hh.fstMom (norm_nonneg _)
    ((norm_nonneg _).trans hs)),half_le_self (norm_nonneg _),le_rfl,hm,hl⟩

lemma slab (h : Envelope X m t F k (r^20)) (hr : k^39 ≤ r) (hu : r ≤ k^101)
    (hs : 1 ≤ X.size m t) (hl : ‖X.rotation m t‖ ≤ k^7)
    (hn : k^1500/4 ≤ ‖X.momentum m t‖ ∨ ‖X.rotation m t‖ ≤ F/k^1500) :
    UnitSlab X m t F k r :=
  ⟨⟨h.large,hr,hu,h.length,h.size,le_add_of_nonneg_right (norm_nonneg _),h.speed,
    norm_nonneg _,hl,hn.imp_left fun hh => hh.trans (le_add_of_nonneg_left zero_le_one)⟩,
    h.outer,h.binary,h.rate hs⟩

theorem pays (h : Envelope X m t F k (r^20)) (hr : k^39 ≤ r) (hu : r ≤ k^101)
    (hc : ChartCost X m t F k g) (hf : 2*K ≤ F)
    (history : 1 ≤ X.size m t → UnitSlab X m t F k r → X.rate m t < 0 → k^2 < messengerSpeed X m t →
      Angular X m t F r ∨ Target X m t F r) :
    Slabs X m (k^800) K (k^1500) (k^7) t g := by
  intro hi _
  have hn := div_le_div_of_nonneg_right hf (pow_nonneg h.large.kpos.le 1500)
  constructor
  · intro hl hs hd hh
    have hu' := h.slab hr hu hs hl (hh.imp_right fun h' => h'.trans hn)
    rcases le_or_gt (messengerSpeed X m t) (k^2) with hw|hw
    · exact hu'.angular_paid hc (Or.inr hw)
    rcases history hs hu' hd hw with ha|ha
    · exact hu'.angular_paid hc (Or.inl ha)
    have h₂ : 2 ≤ k^2 := h.large.two.trans (by simpa using h.large.power (by decide : 1 ≤ 2))
    exact hu'.tube_paid hc ha (h₂.trans hw.le) ((one_le_pow₀ h.large.base).trans hi.gap)
  · exact fun hl hq i _ => h.edge_paid hc (hl.trans hn) hq i

end Envelope

end PhaseChange
end TruthMines.FiveBody
