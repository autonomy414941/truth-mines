module

public import TruthMines.Results.FiveBody.EntryHistory

/-!
# Coverage of both incoming slabs for every stopped trajectory

All the auxiliary constants can be fixed before the grid depth is
chosen. There is no assumption on particle positions at intermediate
times of the backward trace.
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

def SlabCap (hm : ∀ i, 0 < M i) (p : Fin 5 ≃ ι) (E U K F : ℝ) :=
  CenterCap hm p E F ∧ 2*K ≤ F ∧
  (∃ N, EnvelopeCap hm p E U N F) ∧
  ∃ N R d C, CoreCap hm p E N ∧ RadiusCap hm p E N R ∧
    EntryConstants (labelMasses M hm p) E R d C F

lemma slab_cap_eventually (hm : ∀ i, 0 < M i) (p : Fin 5 ≃ ι) (E U K : ℝ) :
    ∀ᶠ F in atTop, SlabCap hm p E U K F := by
  obtain ⟨N,hN⟩ := (core_cap_eventually hm p E).exists
  obtain ⟨R,hR⟩ := (radius_cap_eventually hm p E N).exists
  have hr : 0 ≤ R := by linarith [hR.1]
  filter_upwards [center_cap_eventually hm p E,eventually_ge_atTop (2*K),
    envelope_cap_eventually hm p E U,entry_constants_eventually (labelMasses M hm p) E hr]
    with F hc hk he ⟨d,C,hd⟩
  exact ⟨hc,hk,he,N,R,d,C,hN,hR,hd⟩

variable [DecidableEq ι] {n : ℕ}

set_option maxHeartbeats 600000 in
theorem Sample.slabs (s : Sample hm A B U E ((scale n)^2000) q u t)
    (h : Large F (scale n)) (hb : SlabCap hm p E U K F) :
    Slabs (labeled q u p) (labelMasses M hm p) ((scale n)^800) K
      ((scale n)^1500) ((scale n)^7) t (cost hm F ((scale n)^2000) n (q t,u t)) := by
  intro hi hc
  let X := labeled q u p
  let m := labelMasses M hm p
  let k := scale n
  let V := X.effective m t
  obtain ⟨hz,hK,⟨N',henv⟩,N,R,d,C,hN,hR,hent⟩ := hb
  obtain ⟨hv,_,hl⟩ := s.envelope h henv hi hc
  obtain ⟨r,hr,hu,he⟩ := root_twenty h hv.one hv.upper hl
  have hh : Envelope X m t F k (r^20) := he.symm ▸ hv
  have he' : X.Speeds m (r^20) t := by rw [he]; exact X.effective_speeds _ _
  refine hh.pays hr hu (chart_cost h (s.invariant hz)) hK ?_ hi hc
  intro hsize hs hd hw
  have hy := unit_length hent.positive hent.separation hc hsize
  have h₀ : d ≤ k^800/2 := by
    have := h.at_least (by decide : 1 ≤ 800)
    linarith only [this,h.fixed,hent.short]
  have hw' := EntryConstants.fast hs hw
  have hkin := hent.kinetic.trans (h.le.trans (by simpa using h.power (by decide : 1 ≤ 2)))
  have hb' := entry_binding hent.positive h₀ hi hc hy s.energy hkin h.kpos.le hw'
  have ha := effective_core hN hi hc (s.binary_ne p) s.energy
  have hz' := ha.product.trans (div_le_self (m.extent_pos.trans_le hN.1).le hv.one)
  have hq := effective_radius hR s.initial s.segment.regular s.terminal s.limit hv.one
    (X.effective_speeds m t) hz'
  have hsep : ‖X.out.q t‖ ≤ R*r^20 := by
    rw [he]
    exact (positions_separation (le_refl ‖q t‖) (p 3) (p 4)).trans hq
  exact hent.history hs ⟨s.nonneg,s.limit⟩ he' hi (fun _ ha => s.segment.regular.binary_ne p ha)
    (fun _ ha => s.segment.regular.newton hm p ha) hy hsize hd hw hb' hsep (initial_outer p s.initial)

end TruthMines.FiveBody
