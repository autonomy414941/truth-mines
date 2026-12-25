module

public import TruthMines.Results.StrictStability.Potentials

/-!
Select a single rational starting scale. All admissibility and numerical
bounds persist upon squaring the scale. -/

@[expose] public noncomputable section

namespace TruthMines.Results.StrictStability

def budget (C B : ℝ) := 1000000000*C + 10000*B

structure Fine (C B δ s : ℝ) : Prop where
  scales : Scales C B δ
  pos : 0 < s
  le : s ≤ δ
  small : s ≤ 1/1000
  tiny : 4 * budget C B * s ≤ 1

theorem fine_rational : ∃ (C B δ : ℝ) (s : ℚ), Fine C B δ (s:ℝ) := by
  obtain ⟨C,B,δ,H⟩ := scales_exist
  have hc := H.cpos
  have hb := H.bpos
  have hd := H.pos
  have hm : 0 < 4*budget C B := by unfold budget; positivity
  obtain ⟨s,hs,hle⟩ := exists_rat_btwn
    (show (0:ℝ) < min δ (min (1/1000) (1/(4*budget C B))) by positivity)
  obtain ⟨h₁,h₂⟩ := le_min_iff.mp hle.le
  obtain ⟨h₃,h₄⟩ := le_min_iff.mp h₂
  exact ⟨C,B,δ,s,H,hs,h₁,h₃,by rw [mul_comm]; exact (le_div_iff₀ hm).mp h₄⟩

namespace Fine

variable {C B δ s : ℝ} (h : Fine C B δ s)
include h

theorem control : Control C s := h.scales.control s h.pos h.le

theorem budget_pos : 0 < budget C B := by
  have := h.scales.cpos
  have := h.scales.bpos
  unfold budget
  positivity

theorem le_one : s ≤ 1 := h.control.le_one

theorem powers {m n : ℕ} (hm : m ≤ n) : s^n ≤ s^m :=
  pow_le_pow_of_le_one h.pos.le h.le_one hm

theorem square : Fine C B δ (s^2) := by
  have he : s^2 ≤ s := pow_le_of_le_one h.pos.le h.le_one (by decide)
  refine ⟨h.scales,pow_pos h.pos _,he.trans h.le,he.trans h.small,?_⟩
  exact (mul_le_mul_of_nonneg_left he (by have := h.budget_pos; positivity)).trans h.tiny

theorem low_bound (w : Word) :
    low s w ≤ 4*B*s - 4*closePairs w*s^4 := by
  have hs := h.pos
  have hb := h.scales.bpos
  have h₃ := (abs_le.mp (h.scales.bound.telescope pot3 (by simp) w)).2
  have h₄ := (abs_le.mp (h.scales.bound.telescope pot4 (by simp) w)).2
  have p := account_all w
  rw [low,p.three,p.four]
  have aa : s^3 ≤ s := by simpa using h.powers (by decide : 1 ≤ 3)
  have ab : s^4 ≤ s := by simpa using h.powers (by decide : 1 ≤ 4)
  linarith only [mul_le_mul h₃ aa (by positivity) (by positivity),
    mul_le_mul h₄ ab (by positivity) (by positivity)]

theorem high_penalty (w : Word) :
    high s w ≤ 4*B*s^6 + 250001*closePairs w*s^6 - hits w*s^8 := by
  have hs := h.pos
  have hb := h.scales.bpos
  have h₆ := (abs_le.mp (h.scales.bound.telescope pot6 (by simp) w)).2
  have h₈ := (abs_le.mp (h.scales.bound.telescope pot8 (by simp) w)).2
  have p := account_all w
  have hn : 0 ≤ closePairs w := tally_nonneg _ _
  have hm := tally_nonneg third w
  have hpow : s^8 ≤ s^6 := h.powers (by decide)
  have he : 125001*s^2 ≤ 4 := by nlinarith [h.small]
  have hg : 125001*s^8 ≤ 4*s^6 := by
    linarith only [mul_le_mul_of_nonneg_right he (pow_pos hs 6).le]
  unfold high
  linarith only [mul_le_mul_of_nonneg_right p.six (pow_pos hs 6).le,
    mul_le_mul_of_nonneg_right p.eight (pow_pos hs 8).le,
    mul_le_mul_of_nonneg_right p.cover (pow_pos hs 8).le,
    mul_le_mul_of_nonneg_right h₆ (pow_pos hs 6).le,
    mul_le_mul h₈ hpow (pow_pos hs 8).le (by positivity),
    mul_le_mul_of_nonneg_left hpow hn, mul_le_mul_of_nonneg_left hg hm]

theorem qcost : 2 * (40000000*C*s^9) ≤ budget C B*s^9 := by
  have hc := h.scales.cpos
  have hb := h.scales.bpos
  have hs := h.pos
  unfold budget
  linarith only [show 0 ≤ C*s^9 by positivity, show 0 ≤ B*s^9 by positivity]

theorem absorb : 2*budget C B*s^9 ≤ s^8/2 := by
  linarith only [mul_le_mul_of_nonneg_right h.tiny (pow_pos h.pos 8).le]

theorem child_high (v : Word) (hv : closePairs v = 0)
    (ih : rem8 s v ≤ budget C B*s^9*(2*hits v+1)) :
    rem4 s v ≤ budget C B*s^9 + 4*B*s^6 := by
  have he := h.high_penalty v
  rw [hv] at he
  have hh : 0 ≤ hits v := tally_nonneg _ _
  have hs := h.pos
  unfold rem4
  linarith only [ih,he,mul_le_mul_of_nonneg_right h.absorb hh,show 0 ≤ hits v*s^8 by positivity]

end Fine

end TruthMines.Results.StrictStability
