module

public import TruthMines.Results.FiveBody.EntryConstants

/-!
# Verifying the longitudinal velocity and transverse spin inequalities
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

namespace EntryConstants
variable (h : EntryConstants m E R d C F) (hs : UnitSlab X m t F k r)
    (hw : k^2 < messengerSpeed X m t)

include hs hw in
lemma fast : k ≤ ‖X.momentum m t‖ := by
  have he := hs.dims.large.two
  unfold messengerSpeed at hw
  nlinarith only [he,hw]

include h hs hw in
lemma small_spin :
    ‖X.x.q t‖ * ‖X.innerMomentum m t‖ ≤ d*‖X.momentum m t‖ ∧
    ‖X.rotation m t‖ ≤ d*‖X.momentum m t‖ := by
  have ha := hs.dims
  have hk := ha.large
  have hp := hk.kpos
  have h₀ := h.positive
  have hu : 1 ≤ d*k := (div_le_iff₀' h₀).mp (h.inverse.trans hk.le)
  have he := hu.trans (mul_le_mul_of_nonneg_left (fast hs hw) h₀.le)
  have hl : F ≤ r^20 := (hk.at_least (by decide)).trans (ha.powered_low 20)
  refine ⟨hs.binary.product.trans (((div_le_one (pow_pos ha.pos _)).mpr hl).trans he),?_⟩
  rcases ha.narrow with hh|hh
  · have hb : 8*k^8 ≤ k^1500 := by
      have hh' : 8 ≤ k^3 := by
        exact (show (8:ℝ) ≤ 2^3 by norm_num).trans (pow_le_pow_left₀ (by norm_num) hk.two 3)
      exact (mul_le_mul_of_nonneg_right hh' (by positivity)).trans
        ((pow_add k 3 8).symm.le.trans (hk.power (by decide)))
    have hh' : k^8 ≤ ‖X.momentum m t‖ := by
      unfold messengerSpeed at hh
      linarith only [hb,hh,one_le_pow₀ (n := 8) hk.base]
    apply ha.wide.trans
    calc
      _ ≤ d*k * k^7 := le_mul_of_one_le_left (by positivity) hu
      _ = d*k^8 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hh' h₀.le
  · exact hh.trans (((div_le_one (pow_pos hp _)).mpr (hk.at_least (by decide))).trans he)

include h hs hw in
lemma directional (ht : t ≤ E) (hd : 4*d ≤ ‖(X.y m).q t‖)
    (hu : 1 ≤ X.size m t) (hc : X.rate m t < 0) :
    ∃ e : Space, ‖e‖ = 1 ∧ d < ⟪e,((X.reverse t).y m).q 0⟫ ∧
      t * (8*m.total/d^2) ≤ ⟪e,((X.reverse t).y m).u 0⟫ := by
  have hp := fast hs hw
  have hk := hs.dims.large
  obtain ⟨hx,hl⟩ := h.small_spin hs hw
  apply reverse_direction h.positive (hk.kpos.trans_le hp) hd hx hl hu hc
  apply le_trans _ (h.velocity.trans (hk.le.trans hp))
  have := m.total_pos
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ht (by positivity)) m.triple.μ_pos.le

end EntryConstants
end TruthMines.FiveBody
