module

public import TruthMines.Results.StrictStability.TwoByTwo

/-! Uniform comparison of the additive score with the logarithm of the
ordinary trace on nonempty words. -/

@[expose] public noncomputable section

namespace TruthMines.Results.StrictStability

open Matrix

def scan (f : Bool → Word → ℝ) : Word → ℝ
  | [] => 0
  | a::w => f a w + scan f w

def weight (K : ℤ) (u : ℂ) (a : Bool) (w : Word) := (localLog K u a w).re

namespace Small

variable {K : ℤ} {u : ℂ} (h : Small K u)
include h

theorem top_ge (w : Word) : (1/2:ℝ)^w.length ≤ ‖topM K u w‖ := by
  induction w with
  | nil => simp [topM]
  | cons a w ih =>
    rw [h.top_cons,norm_mul,norm_div,List.length_cons,pow_succ']
    refine mul_le_mul ?_ ih (by positivity) (by positivity)
    rw [le_div_iff₀ (norm_pos_iff.mpr h.pnz)]
    have hp : ‖diagP K u‖^2 ≤ 2 := by rw [←norm_pow,p_sq]; exact h.hi
    nlinarith [h.den_lo a (h.slope_le w)]

theorem top_ne (w : Word) : topM K u w ≠ 0 :=
  norm_pos_iff.mp (lt_of_lt_of_le (by positivity) (h.top_ge w))

theorem log_top (w : Word) :
    scan (weight K u) w = 2 * Real.log ‖topM K u w‖ := by
  induction w with
  | nil => simp [scan,topM]
  | cons a w ih =>
    rw [scan,ih,h.top_cons,norm_mul,norm_div,
      Real.log_mul (div_ne_zero (norm_ne_zero_iff.mpr (h.neD a (h.slope_le w)))
        (norm_ne_zero_iff.mpr h.pnz)) (norm_ne_zero_iff.mpr (h.top_ne w)),
      Real.log_div (norm_ne_zero_iff.mpr (h.neD a (h.slope_le w))) (norm_ne_zero_iff.mpr h.pnz)]
    have hp : Real.log ‖squareP K u‖ = 2 * Real.log ‖diagP K u‖ := by
      rw [←p_sq,norm_pow,Real.log_pow]
      norm_num
    simp [weight,localLog,Complex.log_re,hp]
    ring

theorem trace_ratio (w : Word) :
    (runM K u w).trace / topM K u w - 1 =
      (2*u)^w.length / topM K u w ^ 2 -
      K * u / squareP K u * slopeR K u w * slopeR K u w.reverse := by
  have he := h.run_det w
  rw [det_fin_two,h.col,h.row] at he
  rw [trace_fin_two,←show topM K u w = runM K u w 0 0 from rfl,←he,
    ←show topM K u w = runM K u w 0 0 from rfl,←p_sq,←a_sq]
  field_simp [h.top_ne w,h.pnz]
  ring

theorem trace_close (w : Word) (hw : w ≠ []) :
    ‖(runM K u w).trace / topM K u w - 1‖ ≤ 32 * ‖u‖ := by
  rw [h.trace_ratio]
  refine (norm_sub_le _ _).trans ?_
  have h₁ : ‖(2*u)^w.length / topM K u w ^ 2‖ ≤ 8 * ‖u‖ := by
    rw [norm_div,norm_pow,norm_pow,norm_mul]
    norm_num
    calc
      _ ≤ (2 * ‖u‖)^w.length / ((1/2:ℝ)^w.length)^2 := by
        gcongr; exact h.top_ge w
      _ = (8 * ‖u‖)^w.length := by
        rw [pow_right_comm,←div_pow]
        congr 1
        ring
      _ ≤ _ := pow_le_of_le_one (by positivity) (by linarith [h.small])
        (List.length_pos_iff.mpr hw).ne'
  have h₂ : ‖(K:ℂ) * u / squareP K u * slopeR K u w * slopeR K u w.reverse‖ ≤
      24 * ‖u‖ := by
    simp only [norm_mul,norm_div]
    calc
      _ ≤ 3 * ‖u‖ / (1/2) * 2 * 2 := by
        gcongr
        · exact h.typeK.norm
        · exact h.lo
        · exact h.slope_le _
        · exact h.slope_le _
      _ = _ := by ring
  linarith

theorem trace_ne (w : Word) : (runM K u w).trace ≠ 0 := by
  by_cases hw : w = []
  · simp [hw]
  intro h₀
  have ht := h.trace_close w hw
  rw [h₀,zero_div,zero_sub,norm_neg,norm_one] at ht
  linarith [h.small]

theorem log_trace (w : Word) (hw : w ≠ []) :
    |2 * Real.log ‖(runM K u w).trace‖ - scan (weight K u) w| ≤ 128 * ‖u‖ := by
  have he := h.trace_close w hw
  have hl := log_near_one (x := (runM K u w).trace / topM K u w)
    (by linarith [h.small])
  rw [norm_div,Real.log_div (norm_ne_zero_iff.mpr (h.trace_ne w))
    (norm_ne_zero_iff.mpr (h.top_ne w))] at hl
  rw [h.log_top,←mul_sub,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  linarith

end Small

end TruthMines.Results.StrictStability
