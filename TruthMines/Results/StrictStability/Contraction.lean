module

public import TruthMines.Results.StrictStability.LocalSeries

/-!
Projective contraction and loss of memory. All bounds hold uniformly
over the length of the continuation.
-/

@[expose] public noncomputable section

namespace TruthMines.Results.StrictStability

open Filter Asymptotics Topology

@[simp] theorem spin_norm (a : Bool) : ‖(spin a:ℂ)‖ = 1 := by cases a <;> simp [spin]
@[simp] theorem spin_sq (a : Bool) : (spin a:ℂ)^2 = 1 := by cases a <;> norm_num [spin]
@[simp] theorem spin_flip (a : Bool) : spin (!a) = -spin a := by cases a <;> simp [spin]

theorem admissible.norm {K : ℤ} (h : admissible K) : ‖(K:ℂ)‖ ≤ 3 := by
  rcases h with rfl|rfl|rfl <;> norm_num

theorem log_lip {x y : ℂ} (hx : 1/2 ≤ ‖x‖) (hy : 1/2 ≤ ‖y‖) :
    |Real.log ‖x‖ - Real.log ‖y‖| ≤ 2 * ‖x-y‖ := by
  have aux (a b : ℝ) (ha : 1/2 ≤ a) (hb : 1/2 ≤ b) (h : a-b ≤ ‖x-y‖) :
      Real.log a - Real.log b ≤ 2 * ‖x-y‖ := by
    have ap : 0 < a := by linarith
    have bp : 0 < b := by linarith
    rw [←Real.log_div ap.ne' bp.ne']
    refine (Real.log_le_sub_one_of_pos (by positivity)).trans ?_
    rw [sub_le_iff_le_add,div_le_iff₀ bp]
    nlinarith [norm_nonneg (x-y)]
  refine abs_le.mpr ⟨?_,aux _ _ hx hy (norm_sub_norm_le _ _)⟩
  have hh := aux _ _ hy hx (by rw [norm_sub_rev]; exact norm_sub_norm_le _ _)
  linarith

theorem log_near_one {x : ℂ} (h : ‖x-1‖ ≤ 1/2) : |Real.log ‖x‖| ≤ 2 * ‖x-1‖ := by
  have hl := norm_sub_norm_le (1:ℂ) x
  rw [norm_one,norm_sub_rev] at hl
  simpa using log_lip (x := x) (y := 1) (by linarith) (by norm_num)

structure Small (K : ℤ) (u : ℂ) : Prop where
  typeK : admissible K
  small : ‖u‖ ≤ 1/1000
  close : ‖squareP K u - 1‖ ≤ 1/8

theorem eventually_small {K : ℤ} (h : admissible K) : ∀ᶠ u in 𝓝 (0:ℂ), Small K u := by
  have ht := ((squareP_lim K).sub_const 1).norm
  filter_upwards [ht.eventually (gt_mem_nhds (show ‖(1:ℂ) - 1‖ < 1 / 8 by norm_num)),
    (tendsto_id (x := 𝓝 (0:ℂ))).norm.eventually
      (gt_mem_nhds (show ‖(0:ℂ)‖ < 1 / 1000 by norm_num))] with u hu hv
  exact ⟨h,le_of_lt hv,le_of_lt hu⟩

namespace Small

variable {K : ℤ} {u x y : ℂ} (h : Small K u)

include h

theorem lo : 1/2 ≤ ‖squareP K u‖ := by
  have hh := norm_sub_norm_le (1:ℂ) (squareP K u)
  rw [norm_one,norm_sub_rev] at hh
  linarith [h.close]

theorem hi : ‖squareP K u‖ ≤ 2 := by
  have hh := norm_sub_norm_le (squareP K u) (1:ℂ)
  rw [norm_one] at hh
  linarith [h.close]

theorem neP : squareP K u ≠ 0 := norm_pos_iff.mp (by linarith [h.lo])

theorem den_change (a : Bool) (x y : ℂ) :
    ‖denom K u a x - denom K u a y‖ ≤ 3 * ‖u‖ * ‖x-y‖ := by
  rw [show denom K u a x - denom K u a y = -(K:ℂ) * spin a * u * (x-y) by
    unfold denom; ring]
  simp only [norm_mul,spin_norm,norm_neg,mul_one]
  gcongr
  exact h.typeK.norm

theorem closeD (a : Bool) (hx : ‖x‖ ≤ 2) :
    ‖denom K u a x - 1‖ ≤ 6 * ‖u‖ + ‖squareP K u - 1‖ := by
  have hh := h.den_change a x 0
  simp only [sub_zero,show denom K u a 0 = squareP K u by simp [denom]] at hh
  refine (norm_sub_le_norm_sub_add_norm_sub _ (squareP K u) _).trans (add_le_add_left ?_ _)
  nlinarith [norm_nonneg u]

theorem den_lo (a : Bool) (hx : ‖x‖ ≤ 2) :
    3/4 ≤ ‖denom K u a x‖ := by
  have hh := norm_sub_norm_le (1:ℂ) (denom K u a x)
  rw [norm_one,norm_sub_rev] at hh
  linarith [h.closeD a hx,h.close,h.small]

theorem neD (a : Bool) (hx : ‖x‖ ≤ 2) : denom K u a x ≠ 0 :=
  norm_pos_iff.mp (by linarith [h.den_lo a hx])

theorem turn_le (a : Bool) (hx : ‖x‖ ≤ 2) : ‖turn K u a x‖ ≤ 2 := by
  unfold turn
  refine (norm_add_le _ _).trans ?_
  rw [spin_norm,norm_div,norm_mul,norm_mul]
  have hl := h.den_lo a hx
  norm_num
  rw [←le_sub_iff_add_le',div_le_iff₀ (by linarith)]
  nlinarith [h.small,norm_nonneg u]

theorem slope_le (w : Word) : ‖slopeR K u w‖ ≤ 2 := by
  induction w with
  | nil => simp [slopeR]
  | cons a w ih => exact h.turn_le a ih

theorem lip (a : Bool) (hx : ‖x‖ ≤ 2) (hy : ‖y‖ ≤ 2) :
    ‖turn K u a x - turn K u a y‖ ≤ 8 * ‖u‖ * ‖x-y‖ := by
  have hl := h.den_lo a hx
  have hr := h.den_lo a hy
  rw [show turn K u a x - turn K u a y =
      (2 * u * squareP K u * (x-y)) / (denom K u a x * denom K u a y) by
    unfold turn
    field_simp [h.neD a hx,h.neD a hy]
    unfold denom
    ring]
  rw [norm_div,norm_mul,norm_mul,norm_mul,norm_mul,
    div_le_iff₀ (mul_pos (by linarith) (by linarith))]
  norm_num
  have he : 2 * ‖squareP K u‖ ≤ 8 * (‖denom K u a x‖ * ‖denom K u a y‖) := by
    nlinarith [h.hi]
  nlinarith [mul_le_mul_of_nonneg_right he (show 0 ≤ ‖u‖ * ‖x-y‖ by positivity)]

theorem forget (w t : Word) :
    ‖slopeR K u (w ++ t) - slopeR K u w‖ ≤ 2 * (8 * ‖u‖)^w.length := by
  induction w with
  | nil => simpa [slopeR] using h.slope_le t
  | cons a w ih =>
    refine (h.lip a (h.slope_le (w++t)) (h.slope_le w)).trans ?_
    rw [List.length_cons,pow_succ]
    nlinarith [mul_le_mul_of_nonneg_left ih (show 0 ≤ 8 * ‖u‖ by positivity)]

theorem log_forget (a : Bool) (w t : Word) :
    |(localLog K u a (w++t)).re - (localLog K u a w).re| ≤
      24 * ‖u‖ * (8 * ‖u‖)^w.length := by
  have hl := h.den_lo a (h.slope_le (w++t))
  have hr := h.den_lo a (h.slope_le w)
  have he := log_lip (x := denom K u a (slopeR K u (w++t)))
    (y := denom K u a (slopeR K u w)) (by linarith) (by linarith)
  simp [localLog,Complex.log_re,←mul_sub,abs_mul]
  have he' := (h.den_change a _ _).trans
    (mul_le_mul_of_nonneg_left (h.forget w t) (by positivity))
  linarith

theorem log_bound (a : Bool) (w : Word) :
    |(localLog K u a w).re| ≤ 24 * ‖u‖ + 6 * ‖squareP K u - 1‖ := by
  have hd := h.closeD a (h.slope_le w)
  have he := log_near_one (x := denom K u a (slopeR K u w))
    (by linarith [h.close,h.small])
  have hp := log_near_one (x := squareP K u) (by linarith [h.close])
  simp [localLog,Complex.log_re]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  linarith

end Small

end TruthMines.Results.StrictStability
