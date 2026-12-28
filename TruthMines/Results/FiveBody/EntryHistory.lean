module

public import TruthMines.Results.FiveBody.EntryTarget

/-!
# Backward alternatives on the charged unit slab
-/

@[expose] public section

noncomputable section

namespace TruthMines.FiveBody

open Set MeasureTheory Filter
open scoped RealInnerProductSpace Topology

open PhaseChange Real TruthMines.FiveBody.System

variable {m : Masses} {X : System} {d r R : ℝ}
variable {ι : Type*} [Fintype ι] {M : ι → ℝ} {hm : ∀ i, 0 < M i}
    {p : Fin 5 ≃ ι} {q u : ℝ → Config ι} {t T A B U E C F K v k : ℝ}

set_option maxHeartbeats 600000 in
theorem EntryConstants.history (h : EntryConstants m E R d C F) (hs : UnitSlab X m t F k r)
    (ht : t ∈ Icc 0 E) (hv : X.Speeds m (r^20) t)
    (hi : X.Isolated m (k^800) t) (hx : ∀ a ∈ Icc 0 t, X.x.q a ≠ 0)
    (hn : ∀ a ∈ Icc 0 t, X.Newton m a)
    (hy : 4*d ≤ ‖(X.y m).q t‖) (hu : 1 ≤ X.size m t) (hc : X.rate m t < 0)
    (hw : k^2 < messengerSpeed X m t) (hb : X.energy m t ≤ -(2*C))
    (hr : ‖X.out.q t‖ ≤ R*r^20) (hend : ‖X.out.orbitSpin 0‖ ≤ (2*E)^2) :
    Angular X m t F r ∨ Target X m t F r := by
  obtain ⟨e,he,h₁,h₂⟩ := h.directional hs hw ht.2 hy hu hc
  have hp := hs.dims.pos
  have hh : ∀ a ∈ Icc 0 t, (X.reverse t).x.q a ≠ 0 := by
    intro a ha
    exact hx (t-a) ⟨sub_nonneg.mpr ha.2,sub_le_self _ ha.1⟩
  have hh' : (X.reverse t).energy m 0 ≤ -(2*C) := by
    rwa [reverse_energy,sub_zero]
  have hq := hi.positive.trans_le hi.gap
  have hlim : t*energyRate m d < C :=
    (mul_le_mul_of_nonneg_right ht.2 (energyRate_nonneg m h.positive)).trans_lt h.growth
  have hR : ‖(X.reverse t).out.q 0‖ ≤ R*r^20 := by rwa [(X.reverse_out_data t).1]
  have hU : ‖(X.reverse t).out.u 0‖ ≤ 2*r^20 := by
    rw [(X.reverse_out_data t).2,two_mul]
    exact norm_sub_le_of_le hv.right hv.left
  have hY : ‖((X.reverse t).y m).q 0‖ ≤ m.extent := by
    rw [(X.reverse_y m t).1]
    exact (extent_bound hi.size).2
  have hH : ‖(X.reverse t).out.orbitSpin t‖ ≤ (2*E)^2 := by rwa [reverse_outer,sub_self]
  have hu' := incoming_history ht.1 (reverse_newton hn) hh (reversed_apart hs hi)
    h.positive (h.short.trans hs.dims.one) (by positivity) h.binding h.bound
    (h.bound.trans (by linarith [h.short])) hlim he h₁ h₂ hh' hR hU (by positivity) hY hq
    (h.trace_short hs ht hi.gap) (entry_singles hv) hH
  rcases hu' with ha|⟨Z,hz,ha⟩
  · rw [reverse_outer,sub_zero] at ha
    exact Or.inl (h.angular_limit hs ht ha)
  · exact Or.inr (h.target hs ht hq hz ha)

lemma initial_outer (p : Fin 5 ≃ ι) (hz : Box M E (q 0,u 0)) :
    ‖(labeled q u p).out.orbitSpin 0‖ ≤ (2*E)^2 := by
  obtain ⟨hq,hu⟩ := norm_prod_le_iff.mp hz.size
  rw [sq]
  have hh := positions_separation hq (p 3) (p 4)
  exact (norm_spin_le _ _).trans (mul_le_mul hh (positions_separation hu (p 3) (p 4))
    (norm_nonneg _) ((norm_nonneg _).trans hh))

end TruthMines.FiveBody
