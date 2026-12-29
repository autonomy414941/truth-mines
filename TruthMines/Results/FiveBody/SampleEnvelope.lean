module

public import TruthMines.Results.FiveBody.EnvelopeCap

/-!
# Realizing the slab geometry on a stopped trajectory
-/

@[expose] public section

noncomputable section

namespace TruthMines.FiveBody

open Set MeasureTheory Filter
open scoped RealInnerProductSpace Topology

open PhaseChange Real

variable {ι : Type*} [Fintype ι] {M : ι → ℝ} {hm : ∀ i, 0 < M i}
    {p : Fin 5 ≃ ι} {q u : ℝ → Config ι} {t T A B U E C F K v k : ℝ}

variable [DecidableEq ι] {N : ℝ}

lemma Sample.envelope (s : Sample hm A B U E (k^2000) q u t)
    (h : Large F k) (hb : EnvelopeCap hm p E U N F)
    (hi : (labeled q u p).Isolated (labelMasses M hm p) (k^800) t)
    (hc : (labeled q u p).Closest (labelMasses M hm p) t) :
    let m := labelMasses M hm p
    let X := labeled q u p
    let V := X.effective m t
    Envelope X m t F k V ∧ 2*‖q t‖ ≤ F*V ∧ k^800 ≤ F*V := by
  let X := labeled q u p
  let m := labelMasses M hm p
  let V := X.effective m t
  obtain ⟨hb,hr,ho,hN,hu,hμ,hF⟩ := hb
  have hn := m.extent_pos.trans_le hb.1
  have hv : 1 ≤ V := X.effective_one _ _
  have hv' : 0 < V := zero_lt_one.trans_le hv
  have hs : X.Speeds m V t := X.effective_speeds _ _
  have hx : Core X m t (N/V^2) (N/V) :=
    effective_core hb hi hc (s.binary_ne p) s.energy
  have hz := hx.product.trans (div_le_self hn.le hv)
  have he : 2*‖q t‖ ≤ F*V :=
    effective_radius hr s.initial s.segment.regular s.terminal s.limit hv hs hz
  have hd : 2*(1/(k^2000)^2) ≤ k^800 :=
    (mul_le_of_le_one_right (by norm_num) ((div_le_one
      (pow_pos s.positive 2)).mpr (one_le_pow₀ s.unit))).trans
      (hF.trans (h.at_least (by decide)))
  have ht := s.guard.visit_speeds p s.velocity hi hd hc
  have hu' : V ≤ k^2001 := by
    have hu'' := ht.mono (mul_le_mul_of_nonneg_right hu s.positive.le)
    exact (hu''.effective_le (one_le_mul_of_one_le_of_one_le h.one s.unit)).trans h.scaled
  have hu₀ (e : Arrangement) : OuterBound (outside X m e t) (F*V) (F*V) (F*V) := by
    refine wide_bound ho hv'.le (triple_position hm p le_rfl) ?_ he
    rw [one_mul]
    exact center_speed hs.outer
  have hd' := (System.extent_bound hi.size).2.trans (hb.1.trans hN)
  refine ⟨⟨h,hv,hu',s.minimum hc,hd',?_,?_,hu₀,hx.mono
    (by exact div_le_div_of_nonneg_right hN (sq_nonneg _))
    (div_le_div_of_nonneg_right hN hv'.le),fun hl => System.rate_le hl (hz.trans hN) hd'⟩,he,?_⟩
  · have hh := hs.messenger
    unfold messengerSpeed
    change 1 + ‖X.momentum m t‖ ≤ F*V
    linarith only [hh,hv,mul_le_mul_of_nonneg_right hμ hv'.le]
  · intro i
    exact (hs.outer.rate_bound (hi.positive.trans_le hi.gap) i).trans
      (mul_le_mul_of_nonneg_right hF hv'.le)
  · obtain ⟨e,he'⟩ := near_edge X m t
    exact hi.gap.trans (he'.symm.le.trans (hu₀ e).first)

end TruthMines.FiveBody
