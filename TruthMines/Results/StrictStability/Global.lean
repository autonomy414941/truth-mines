module

public import TruthMines.Results.StrictStability.ScaleBounds
public import TruthMines.Results.StrictStability.Unfold

/-!
Length induction with simultaneous control across all smaller scales.
Each defective interval is split once. On a clean interval the parent
has no adjacent conflict, so only the degree-six and higher terms of
the parent enter the estimate.
-/

@[expose] public noncomputable section

namespace TruthMines.Results.StrictStability.Fine

variable {C B δ s : ℝ} (h : Fine C B δ s)
include h

theorem short_rem (w : Word) (hw : w.length ≤ 12) : rem8 s w ≤ 800000*C*s^9 := by
  have he : (w.length : ℝ) ≤ 12 := by exact_mod_cast hw
  have hc := h.scales.cpos
  have hs := h.pos
  exact (abs_le.mp (h.control.rem_bound w)).2.trans (by
    linarith only [mul_le_mul_of_nonneg_right he (show 0 ≤ C*s^9 by positivity),
      show 0 ≤ C*s^9 by positivity])

theorem unfolded_bound (p v t : Word) (hp : p.length ≤ 3) (hv : Even v.length)
    (ht : t.length ≤ 12) (hh : closePairs v = 0)
    (ih : rem8 (s^2) v ≤ budget C B*(s^2)^9*(2*hits v+1)) :
    rem8 s (p ++ pad false v ++ t) ≤ budget C B*s^9 := by
  have hc := h.scales.cpos
  have hb := h.scales.bpos
  have hs := h.pos
  have hf := (abs_le.mp (h.scales.transfer h.pos h.le v hv)).2
  have hy := h.square.child_high v hh ih
  rw [←pow_mul,←pow_mul] at hy
  have h₁ := (abs_le.mp (h.control.rem_quasi (p++pad false v) t)).2
  have h₂ := (abs_le.mp (h.control.rem_quasi p (pad false v))).2
  have h₃ : s^(2*9) ≤ s^9/2 := by
    have hh' : s ≤ 1/2 := by linarith [h.small]
    refine (h.powers (by decide : 10 ≤ 2*9)).trans ?_
    rw [show (10:ℕ) = 9+1 by decide,pow_succ,div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_left hh' (pow_pos hs 9).le
  have h₄ := mul_le_mul_of_nonneg_left h₃ h.budget_pos.le
  have h₅ := mul_le_mul_of_nonneg_left (h.powers (by decide : 9 ≤ 2*6)) hb.le
  unfold budget at h₄ hy ⊢
  unfold charge at hf
  have h₆ : rem4 (s^2) v ≤ (1000000000*C + 10000*B)*(s^9/2) + 4*(B*s^9) := by
    refine hy.trans (add_le_add h₄ ?_)
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left h₅ (by norm_num)
  linarith only [h₁,h₂,h.short_rem p (by omega),h.short_rem t ht,hf,h₆,
    show 0 ≤ C*s^9 by positivity, show 0 ≤ B*s^9 by positivity]

theorem rem_global (w : Word) : rem8 s w ≤ budget C B*s^9*(2*hits w+1) := by
  induction w using WellFounded.induction (measure (fun w : Word => w.length)).wf
      generalizing s with
  | h w ih =>
    by_cases hw : Clean w
    · rw [show hits w = 0 from hw,mul_zero,zero_add,mul_one]
      by_cases he : w = []
      · have hb := h.budget_pos
        have hs := h.pos
        rw [he,rem8,scan]
        positivity
      obtain ⟨p,v,t,rfl,hp,hv,ht,hh⟩ := hw.decompose w
      apply h.unfolded_bound p v t hp hv ht hh
      apply ih v _ h.square
      change v.length < (p ++ pad false v ++ t).length
      have hl := List.length_pos_iff.mpr he
      simp only [List.length_append,length_pad] at hl ⊢
      omega
    obtain ⟨v,t,rfl,hv,ht,he⟩ := first_cut w hw
    have h₁ := ih t ht h
    have h₂ : rem8 s v ≤ budget C B*s^9 := by
      by_cases h0 : v = []
      · have hb := h.budget_pos
        have hs := h.pos
        rw [h0,rem8,scan]
        positivity
      obtain ⟨a,u,b,rfl,ha,hu,hb,hm⟩ := hv.decompose v
      apply h.unfolded_bound _ _ _ ha hu hb hm
      apply ih u _ h.square
      change u.length < (a ++ pad false u ++ b ++ t).length
      have hl := List.length_pos_iff.mpr h0
      simp only [List.length_append,length_pad] at hl ⊢
      omega
    have h₃ := (abs_le.mp (h.control.rem_quasi v t)).2
    rw [he]
    linarith only [h₁,h₂,h₃,h.qcost]

theorem loss (w : Word) :
    energy s w ≤ budget C B*s - s^8/2 * hits w := by
  have hn : 0 ≤ closePairs w := tally_nonneg _ _
  have hx : 0 ≤ hits w := tally_nonneg _ _
  have hc := h.scales.cpos
  have hb := h.scales.bpos
  have hs := h.pos
  have hi : s^9 ≤ s/2 := by
    have h₂ : s ≤ 1/2 := by linarith [h.small]
    linarith only [h.powers (by decide : 2 ≤ 9),mul_le_mul_of_nonneg_right h₂ hs.le]
  have he : 250001*s^6 ≤ 4*s^4 := by
    have he' : 250001*s^2 ≤ 4 := by nlinarith [h.small]
    linarith only [mul_le_mul_of_nonneg_right he' (pow_pos hs 4).le]
  have hl : s^6 ≤ s := by simpa using h.powers (by decide : 1 ≤ 6)
  have last : budget C B*s^9 + 4*B*s + 4*B*s^6 + 16*C*s ≤ budget C B*s := by
    have hy := mul_le_mul_of_nonneg_left hi h.budget_pos.le
    unfold budget at hy ⊢
    linarith only [hy,mul_le_mul_of_nonneg_left hl hb.le,
      show 0 ≤ B*s by positivity,show 0 ≤ C*s by positivity]
  rw [score_eq]
  linarith only [h.rem_global w,h.low_bound w,h.high_penalty w,
    (abs_le.mp (h.control.ending_bound w)).2,last,
    mul_le_mul_of_nonneg_right h.absorb hx,mul_le_mul_of_nonneg_right he hn]

theorem upper (w : Word) : energy s w ≤ budget C B*s :=
  (h.loss w).trans (sub_le_self _ (mul_nonneg (by have := h.pos; positivity) (tally_nonneg _ _)))

theorem quasi : Quasi (energy s) (budget C B*s) := by
  intro v w
  have hc := h.scales.cpos
  have hb := h.scales.bpos
  have hs := h.pos
  exact (h.control.energy_quasi v w).trans (by
    unfold budget
    linarith only [show 0 ≤ C*s by positivity,show 0 ≤ B*s by positivity])

theorem sub_bound (p v t : Word) :
    energy s (p ++ v ++ t) ≤ energy s v + 4 * (budget C B*s) := by
  linarith only [(abs_le.mp (h.quasi p v)).2,(abs_le.mp (h.quasi (p++v) t)).2,h.upper p,h.upper t]

theorem scale_cost (w : Word) (hw : Even w.length) :
    |energy s (pad false w) - energy (s^2) w| ≤ budget C B*s := by
  refine (h.control.fold h.square.control w hw).trans ?_
  have hc := h.scales.cpos
  have hb := h.scales.bpos
  have hs := h.pos
  unfold budget
  linarith only [show 0 ≤ C*s by positivity,show 0 ≤ B*s by positivity]

end TruthMines.Results.StrictStability.Fine
