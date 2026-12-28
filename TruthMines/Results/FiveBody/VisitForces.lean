module

public import TruthMines.Results.FiveBody.Closest

/-!
# Messenger acceleration when the inner pair is closest
-/

@[expose] public section

noncomputable section

namespace TruthMines.FiveBody

open Set MeasureTheory Filter
open scoped RealInnerProductSpace Topology

namespace System

variable {X : System} {m : Masses} {t : ℝ}

variable {q : ℝ}

lemma Newton.momentum_cont (h : X.Newton m t) : ContinuousAt (X.momentum m) t :=
  (h.u₃.sub h.binary_accel).continuous.const_smul m.triple.μ

lemma Newton.messenger_deriv (h : X.Newton m t) :
    HasDerivAt (X.y m).q (m.triple.μ⁻¹ • X.momentum m t) t := by
  rw [momentum,inv_smul_smul₀ m.triple.μ_pos.ne']
  exact h.relative

namespace Isolated

lemma messenger_gap (h : X.Isolated m q t) :
    ‖(X.y m).q t‖ ≤ q/2 := by
  linarith only [(extent_bound h.size).2,h.large,m.extent_pos]

lemma binary_fields (h : X.Isolated m q t) (hc : X.Closest m t)
    (hx : X.x.q t ≠ 0) :
    ‖m.pair.center (field m.external (X.external t) (X.first.q t))
      (field m.external (X.external t) (X.second.q t))‖ ≤
      4*m.total/‖(X.y m).q t‖^2 := by
  rw [show 4*m.total/‖(X.y m).q t‖^2 = m.total/(‖(X.y m).q t‖/2)^2 by ring]
  have hd := half_pos (hc.positive hx)
  have he := (half_le_self (hc.positive hx).le).trans h.messenger_gap
  apply m.pair.center_norm <;> apply field_bound m.external_pos m.external_sum hd
  · intro i
    fin_cases i
    · exact hc.sides.1
    · exact he.trans (h.between 0 0)
    · exact he.trans (h.between 0 1)
  · intro i
    fin_cases i
    · exact hc.sides.2
    · exact he.trans (h.between 1 0)
    · exact he.trans (h.between 1 1)

lemma messenger_field (h : X.Isolated m q t) (hc : X.Closest m t) (hx : X.x.q t ≠ 0) :
    ‖X.thirdForce m t‖ ≤ 4*m.total/‖(X.y m).q t‖^2 := by
  have hd := half_pos (hc.positive hx)
  have he := (half_le_self (hc.positive hx).le).trans h.messenger_gap
  obtain ⟨hl,hr⟩ := hc.sides
  rw [norm_sub_rev] at hl hr
  have h₁ := source_bound m.pair.ha.le hd hl
  have h₂ := source_bound m.pair.hb.le hd hr
  have h₃ := source_bound m.outer.ha.le hd (he.trans (h.between 2 0))
  have h₄ := source_bound m.outer.hb.le hd (he.trans (h.between 2 1))
  refine (norm_add_le_of_le (norm_add_le_of_le (norm_add_le_of_le h₁ h₂) h₃) h₄).trans ?_
  rw [← add_div,← add_div,← add_div,
    show 4*m.total/‖(X.y m).q t‖^2 = m.total/(‖(X.y m).q t‖/2)^2 by ring]
  exact div_le_div_of_nonneg_right (by
    unfold Masses.total PairMass.total; linarith [m.positive]) (by positivity)

theorem momentum_deriv (h : X.Isolated m q t) (hn : X.Newton m t)
    (hc : X.Closest m t) (hx : X.x.q t ≠ 0) :
    ∃ a, HasDerivAt (X.momentum m) a t ∧
      ‖a‖ ≤ (8*m.triple.μ*m.total)/‖(X.y m).q t‖^2 := by
  refine ⟨_,(HasDerivAt.const_smul m.triple.μ (hn.u₃.sub hn.binary_accel)),?_⟩
  rw [norm_smul,Real.norm_of_nonneg m.triple.μ_pos.le]
  exact (mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans
    (add_le_add (h.messenger_field hc hx) (h.binary_fields hc hx))) m.triple.μ_pos.le).trans_eq
      (by ring)

end Isolated
end System
end TruthMines.FiveBody
