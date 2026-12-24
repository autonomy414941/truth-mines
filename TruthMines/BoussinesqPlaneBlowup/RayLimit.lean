import TruthMines.BoussinesqPlaneBlowup.TiltBarrier

/-!
# The limit functions of the ray equation

Elementary facts on `accShear`, `shearRate` and `horizontal` for `κ ∈ [19/100, 23/100]` and
`γ ∈ [0, 23/5]`: sizes, the slope of `horizontal` near its second zero, and a common lower barrier for
the Riccati equation.
-/

set_option autoImplicit false

open Set

namespace TruthMines.BoussinesqPlaneBlowup.Ray

/-- Derivative of `horizontal`. -/
noncomputable def slope (κ γ : ℝ) : ℝ := κ * accShear κ γ - (1 - κ * γ) * shearRate κ γ

/-- Lower barrier for `R / K`, for all admissible `κ`. -/
noncomputable def low (γ : ℝ) : ℝ := 23 / 25 - γ / 2 + 57 / 1000 * γ ^ 2

/-- Derivative of `low`. -/
noncomputable def lowRate (γ : ℝ) : ℝ := -(1 / 2) + 57 / 500 * γ

theorem hasDerivAt_low (γ : ℝ) : HasDerivAt low (lowRate γ) γ := by
  have h := ((hasDerivAt_const γ (23 / 25 : ℝ)).sub ((hasDerivAt_id γ).div_const 2)).add
    (((hasDerivAt_id γ).pow 2).const_mul (57 / 1000))
  refine (h.congr_deriv ?_).congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => ?_)
  · simp only [lowRate, id]; ring
  · simp [low]

/-- The admissible range of the parameter and of the rescaled time. -/
structure InRange (κ γ : ℝ) : Prop where
  κl : 19 / 100 ≤ κ
  κu : κ ≤ 23 / 100
  l : 0 ≤ γ
  u : γ ≤ 23 / 5

namespace InRange

variable {κ γ : ℝ}

theorem x_nonneg (h : InRange κ γ) : 0 ≤ κ * γ := mul_nonneg (by linarith [h.κl]) h.l

theorem x_le (h : InRange κ γ) : κ * γ ≤ 529 / 500 := by
  have := mul_le_mul h.κu h.u h.l (by norm_num)
  linarith

theorem le_accShear (h : InRange κ γ) : 8 / 25 * γ ^ 2 ≤ accShear κ γ := by
  have h1 := mul_nonneg (sq_nonneg γ) (sub_nonneg.mpr h.x_le)
  simp only [accShear]
  nlinarith [sq_nonneg γ]

theorem accShear_le (h : InRange κ γ) : accShear κ γ ≤ γ ^ 2 / 2 := by
  have h1 := mul_nonneg (sq_nonneg γ) h.x_nonneg
  simp only [accShear]
  nlinarith

theorem accShear_nonneg (h : InRange κ γ) : 0 ≤ accShear κ γ :=
  le_trans (by positivity) h.le_accShear

theorem accShear_anti (h : InRange κ γ) : accShear κ γ ≤ accShear (19 / 100) γ := by
  have h1 := mul_nonneg (pow_nonneg h.l 3) (sub_nonneg.mpr h.κl)
  simp only [accShear]
  nlinarith

theorem accShear_mono (h : InRange κ γ) : accShear (23 / 100) γ ≤ accShear κ γ := by
  have h1 := mul_nonneg (pow_nonneg h.l 3) (sub_nonneg.mpr h.κu)
  simp only [accShear]
  nlinarith

theorem accShear_le' (h : InRange κ γ) : accShear κ γ ≤ 15 / 2 := by
  refine h.accShear_anti.trans ?_
  have h2 : 0 ≤ 23 / 5 - γ := by linarith [h.u]
  have h0 := h.l
  have b0 : 0 ≤ (23 / 5 - γ) ^ 3 := by positivity
  have b1 : 0 ≤ γ * (23 / 5 - γ) ^ 2 := by positivity
  have b2 : 0 ≤ γ ^ 2 * (23 / 5 - γ) := by positivity
  have b3 : 0 ≤ γ ^ 3 := by positivity
  simp only [accShear]
  nlinarith

theorem le_accShear' (h : InRange κ γ) (h3 : 3 ≤ γ) : 17 / 5 ≤ accShear κ γ := by
  refine le_trans ?_ h.accShear_mono
  have h2 : 0 ≤ 23 / 5 - γ := by linarith [h.u]
  have h0 : 0 ≤ γ - 3 := by linarith
  have b0 : 0 ≤ (23 / 5 - γ) ^ 3 := by positivity
  have b1 : 0 ≤ (γ - 3) * (23 / 5 - γ) ^ 2 := by positivity
  have b2 : 0 ≤ (γ - 3) ^ 2 * (23 / 5 - γ) := by positivity
  have b3 : 0 ≤ (γ - 3) ^ 3 := by positivity
  simp only [accShear]
  nlinarith

theorem shearRate_nonneg (h : InRange κ γ) : 0 ≤ shearRate κ γ := by
  have h1 := mul_nonneg h.l (sub_nonneg.mpr h.x_le)
  simp only [shearRate]
  nlinarith [h.l]

theorem le_shearRate (h : InRange κ γ) : 47 / 100 * γ ≤ shearRate κ γ := by
  have h1 := mul_nonneg h.l (sub_nonneg.mpr h.x_le)
  simp only [shearRate]
  nlinarith [h.l]

theorem shearRate_le (h : InRange κ γ) : shearRate κ γ ≤ γ := by
  have h1 := mul_nonneg h.l h.x_nonneg
  simp only [shearRate]
  nlinarith

theorem horizontal_mono (h : InRange κ γ) : horizontal (19 / 100) γ ≤ horizontal κ γ := by
  have h1 : 0 ≤ (κ - 19 / 100) * γ ^ 3 := mul_nonneg (by linarith [h.κl]) (pow_nonneg h.l 3)
  have h2 : 0 ≤ (κ - 19 / 100) * γ ^ 3 * (529 / 500 - κ * γ) :=
    mul_nonneg h1 (sub_nonneg.mpr h.x_le)
  have h3 : 0 ≤ (κ - 19 / 100) * γ ^ 3 * (23 / 5 - γ) := mul_nonneg h1 (by linarith [h.u])
  simp only [horizontal, accShear]
  nlinarith

theorem horizontal_anti (h : InRange κ γ) : horizontal κ γ ≤ horizontal (23 / 100) γ := by
  have h1 : 0 ≤ (23 / 100 - κ) * γ ^ 3 := mul_nonneg (by linarith [h.κu]) (pow_nonneg h.l 3)
  have h2 : 0 ≤ (23 / 100 - κ) * γ ^ 3 * (529 / 500 - κ * γ) :=
    mul_nonneg h1 (sub_nonneg.mpr h.x_le)
  have h3 : 0 ≤ (23 / 100 - κ) * γ ^ 3 * (23 / 5 - γ) := mul_nonneg h1 (by linarith [h.u])
  simp only [horizontal, accShear]
  nlinarith

theorem horizontal_le (h : InRange κ γ) : horizontal κ γ ≤ 3 / 2 := by
  refine h.horizontal_anti.trans ?_
  have h2 : 0 ≤ 23 / 5 - γ := by linarith [h.u]
  have h0 := h.l
  have b0 : 0 ≤ (23 / 5 - γ) ^ 4 := by positivity
  have b1 : 0 ≤ γ * (23 / 5 - γ) ^ 3 := by positivity
  have b2 : 0 ≤ γ ^ 2 * (23 / 5 - γ) ^ 2 := by positivity
  have b3 : 0 ≤ γ ^ 3 * (23 / 5 - γ) := by positivity
  have b4 : 0 ≤ γ ^ 4 := by positivity
  simp only [horizontal, accShear]
  nlinarith [b0, b1, b2, b3, b4]

theorem le_horizontal (h : InRange κ γ) : -(3 / 2) ≤ horizontal κ γ := by
  refine le_trans ?_ h.horizontal_mono
  have h2 : 0 ≤ 23 / 5 - γ := by linarith [h.u]
  have h0 := h.l
  have b0 : 0 ≤ (23 / 5 - γ) ^ 4 := by positivity
  have b1 : 0 ≤ γ * (23 / 5 - γ) ^ 3 := by positivity
  have b2 : 0 ≤ γ ^ 2 * (23 / 5 - γ) ^ 2 := by positivity
  have b3 : 0 ≤ γ ^ 3 * (23 / 5 - γ) := by positivity
  have b4 : 0 ≤ γ ^ 4 := by positivity
  simp only [horizontal, accShear]
  nlinarith [b0, b1, b2, b3, b4]

/-- `horizontal` stays away from zero up to time one. -/
theorem le_horizontal_one (h : InRange κ γ) (h1 : γ ≤ 1) : 3 / 5 ≤ horizontal κ γ := by
  refine le_trans ?_ h.horizontal_mono
  have h2 : 0 ≤ 1 - γ := by linarith
  have h0 := h.l
  have b0 : 0 ≤ (1 - γ) ^ 4 := by positivity
  have b1 : 0 ≤ γ * (1 - γ) ^ 3 := by positivity
  have b2 : 0 ≤ γ ^ 2 * (1 - γ) ^ 2 := by positivity
  have b3 : 0 ≤ γ ^ 3 * (1 - γ) := by positivity
  have b4 : 0 ≤ γ ^ 4 := by positivity
  simp only [horizontal, accShear]
  nlinarith [b0, b1, b2, b3, b4]

theorem one_sub_le_horizontal (h : InRange κ γ) : 1 - γ ^ 2 / 2 ≤ horizontal κ γ := by
  have h1 := h.accShear_nonneg
  have h2 := mul_nonneg h.x_nonneg h1
  have h3 := h.accShear_le
  simp only [horizontal]
  nlinarith

theorem horizontal_neg (h : InRange κ γ) (h1 : 5 / 2 ≤ γ) (h2 : γ ≤ 3) :
    horizontal κ γ ≤ -(7 / 100) := by
  refine h.horizontal_anti.trans ?_
  have h2 : 0 ≤ 3 - γ := by linarith
  have h0 : 0 ≤ γ - 5 / 2 := by linarith
  have b0 : 0 ≤ (3 - γ) ^ 4 := by positivity
  have b1 : 0 ≤ (γ - 5 / 2) * (3 - γ) ^ 3 := by positivity
  have b2 : 0 ≤ (γ - 5 / 2) ^ 2 * (3 - γ) ^ 2 := by positivity
  have b3 : 0 ≤ (γ - 5 / 2) ^ 3 * (3 - γ) := by positivity
  have b4 : 0 ≤ (γ - 5 / 2) ^ 4 := by positivity
  simp only [horizontal, accShear]
  nlinarith [b0, b1, b2, b3, b4]

theorem horizontal_pos (h : InRange κ γ) (h1 : 91 / 20 ≤ γ) : 3 / 2000 ≤ horizontal κ γ := by
  refine le_trans ?_ h.horizontal_mono
  have h2 : 0 ≤ 23 / 5 - γ := by linarith [h.u]
  have h0 : 0 ≤ γ - 91 / 20 := by linarith
  have b0 : 0 ≤ (23 / 5 - γ) ^ 4 := by positivity
  have b1 : 0 ≤ (γ - 91 / 20) * (23 / 5 - γ) ^ 3 := by positivity
  have b2 : 0 ≤ (γ - 91 / 20) ^ 2 * (23 / 5 - γ) ^ 2 := by positivity
  have b3 : 0 ≤ (γ - 91 / 20) ^ 3 * (23 / 5 - γ) := by positivity
  have b4 : 0 ≤ (γ - 91 / 20) ^ 4 := by positivity
  simp only [horizontal, accShear]
  nlinarith [b0, b1, b2, b3, b4]

theorem slope_mono (h : InRange κ γ) : slope (19 / 100) γ ≤ slope κ γ := by
  have h1 : 0 ≤ (κ - 19 / 100) * γ ^ 2 := mul_nonneg (by linarith [h.κl]) (sq_nonneg γ)
  have h2 : 0 ≤ (κ - 19 / 100) * γ ^ 2 * (529 / 500 - κ * γ) :=
    mul_nonneg h1 (sub_nonneg.mpr h.x_le)
  have h3 : 0 ≤ (κ - 19 / 100) * γ ^ 2 * (23 / 5 - γ) := mul_nonneg h1 (by linarith [h.u])
  simp only [slope, shearRate, accShear]
  nlinarith

theorem slope_anti (h : InRange κ γ) : slope κ γ ≤ slope (23 / 100) γ := by
  have h1 : 0 ≤ (23 / 100 - κ) * γ ^ 2 := mul_nonneg (by linarith [h.κu]) (sq_nonneg γ)
  have h2 : 0 ≤ (23 / 100 - κ) * γ ^ 2 * (529 / 500 - κ * γ) :=
    mul_nonneg h1 (sub_nonneg.mpr h.x_le)
  have h3 : 0 ≤ (23 / 100 - κ) * γ ^ 2 * (23 / 5 - γ) := mul_nonneg h1 (by linarith [h.u])
  simp only [slope, shearRate, accShear]
  nlinarith

theorem abs_slope_le (h : InRange κ γ) : |slope κ γ| ≤ 2 := by
  have h2 : 0 ≤ 23 / 5 - γ := by linarith [h.u]
  have h0 := h.l
  have b0 : 0 ≤ (23 / 5 - γ) ^ 3 := by positivity
  have b1 : 0 ≤ γ * (23 / 5 - γ) ^ 2 := by positivity
  have b2 : 0 ≤ γ ^ 2 * (23 / 5 - γ) := by positivity
  have b3 : 0 ≤ γ ^ 3 := by positivity
  rw [abs_le]
  constructor
  · refine le_trans ?_ h.slope_mono
    simp only [slope, shearRate, accShear]
    nlinarith [b0, b1, b2, b3]
  · refine h.slope_anti.trans ?_
    simp only [slope, shearRate, accShear]
    nlinarith [b0, b1, b2, b3]

theorem mul_accShear_sq_le (h : InRange κ γ) : κ * accShear κ γ ^ 2 ≤ γ ^ 3 / 9 := by
  have h1 : 0 ≤ (1 - κ * γ) ^ 2 * (4 - κ * γ) :=
    mul_nonneg (sq_nonneg _) (by linarith [h.x_le])
  have h2 := mul_nonneg (pow_nonneg h.l 3) h1
  simp only [accShear]
  nlinarith

/-- The angular velocity of the covector, in rescaled units. -/
theorem abs_angular_le (h : InRange κ γ) : |shearRate κ γ - κ * accShear κ γ ^ 2| ≤ 9 := by
  have h1 := h.mul_accShear_sq_le
  have h2 := h.le_shearRate
  have h3 := h.shearRate_le
  have h4 : 0 ≤ κ * accShear κ γ ^ 2 := mul_nonneg (by linarith [h.κl]) (sq_nonneg _)
  have h5 : 0 ≤ (23 / 5 - γ) * γ := mul_nonneg (by linarith [h.u]) h.l
  have h6 : 0 ≤ (23 / 5 - γ) * γ * γ := mul_nonneg h5 h.l
  rw [abs_le]
  constructor
  · nlinarith [h.l, h.u]
  · linarith [h.u]

theorem le_angular (h : InRange κ γ) (h1 : γ ≤ 1) :
    3 / 4 * γ ≤ shearRate κ γ - κ * accShear κ γ ^ 2 := by
  have h2 := h.mul_accShear_sq_le
  have h3 : 0 ≤ γ ^ 2 * (23 / 100 - κ) := mul_nonneg (sq_nonneg _) (by linarith [h.κu])
  have h4 : 0 ≤ γ * (1 - γ) := mul_nonneg h.l (by linarith)
  have h5 : 0 ≤ γ * (1 - γ) * γ := mul_nonneg h4 h.l
  simp only [shearRate] at *
  nlinarith

/-! ### Near the second zero of `horizontal` -/

/-- `1 - horizontal`, in terms of `κγ`. -/
theorem quartic_eq (κ γ : ℝ) :
    (κ * γ) ^ 2 * (1 - κ * γ) * (3 - κ * γ) = 6 * κ ^ 2 * (1 - horizontal κ γ) := by
  simp only [horizontal, accShear]; ring

theorem le_x_of_near (h : InRange κ γ) (h3 : 3 ≤ γ) (hh : |horizontal κ γ| ≤ 1 / 100) :
    147 / 200 ≤ κ * γ := by
  by_contra! hx
  have h1 : 57 / 100 ≤ κ * γ := by nlinarith [h.κl]
  have h2 := quartic_eq κ γ
  have h4 : κ ^ 2 ≤ (23 / 100) ^ 2 := pow_le_pow_left₀ (by linarith [h.κl]) h.κu 2
  have h5 : 6 * κ ^ 2 * (1 - horizontal κ γ) ≤ 6 * (23 / 100) ^ 2 * (101 / 100) :=
    mul_le_mul (by linarith) (by linarith [(abs_le.mp hh).1]) (by linarith [(abs_le.mp hh).2])
      (by norm_num)
  set x := κ * γ
  have b0 : 0 ≤ 147 / 200 - x := by linarith
  have b1 : 0 ≤ x - 57 / 100 := by linarith
  have c0 : 0 ≤ (147 / 200 - x) ^ 4 := by positivity
  have c1 : 0 ≤ (x - 57 / 100) * (147 / 200 - x) ^ 3 := by positivity
  have c2 : 0 ≤ (x - 57 / 100) ^ 2 * (147 / 200 - x) ^ 2 := by positivity
  have c3 : 0 ≤ (x - 57 / 100) ^ 3 * (147 / 200 - x) := by positivity
  have c4 : 0 ≤ (x - 57 / 100) ^ 4 := by positivity
  nlinarith [c0, c1, c2, c3, c4]

theorem x_le_of_near (h : InRange κ γ) (hh : |horizontal κ γ| ≤ 1 / 100) :
    κ * γ ≤ 22 / 25 := by
  by_contra! hx
  have h2 := quartic_eq κ γ
  have h4 : (19 / 100) ^ 2 ≤ κ ^ 2 := pow_le_pow_left₀ (by norm_num) h.κl 2
  have h5 : 6 * (19 / 100 : ℝ) ^ 2 * (99 / 100) ≤ 6 * κ ^ 2 * (1 - horizontal κ γ) :=
    mul_le_mul (by linarith) (by linarith [(abs_le.mp hh).2]) (by norm_num) (by positivity)
  have hx' := h.x_le
  set x := κ * γ
  have b0 : 0 ≤ 529 / 500 - x := by linarith
  have b1 : 0 ≤ x - 22 / 25 := by linarith
  have c0 : 0 ≤ (529 / 500 - x) ^ 4 := by positivity
  have c1 : 0 ≤ (x - 22 / 25) * (529 / 500 - x) ^ 3 := by positivity
  have c2 : 0 ≤ (x - 22 / 25) ^ 2 * (529 / 500 - x) ^ 2 := by positivity
  have c3 : 0 ≤ (x - 22 / 25) ^ 3 * (529 / 500 - x) := by positivity
  have c4 : 0 ≤ (x - 22 / 25) ^ 4 := by positivity
  nlinarith [c0, c1, c2, c3, c4]

theorem le_slope_of_near (h : InRange κ γ) (h3 : 3 ≤ γ) (hh : |horizontal κ γ| ≤ 1 / 100) :
    1 / 3 ≤ slope κ γ := by
  have h1 := h.le_x_of_near h3 hh
  have h2 := h.x_le_of_near hh
  have e : slope κ γ = γ * (-1 + 2 * (κ * γ) - 2 / 3 * (κ * γ) ^ 2) := by
    simp only [slope, accShear, shearRate]; ring
  have h4 : 147 / 46 ≤ γ := by nlinarith [h.κu, h.l]
  have h5 : 549 / 5000 ≤ -1 + 2 * (κ * γ) - 2 / 3 * (κ * γ) ^ 2 := by nlinarith
  rw [e]
  calc (1 / 3 : ℝ) ≤ 147 / 46 * (549 / 5000) := by norm_num
    _ ≤ _ := mul_le_mul h4 h5 (by norm_num) h.l

/-- The factor which governs the rotation of the next stage. -/
theorem rate_of_near (h : InRange κ γ) (h3 : 3 ≤ γ) (hh : |horizontal κ γ| ≤ 1 / 100) :
    κ / 5 ≤ shearRate κ γ * (1 - κ * γ) ^ 2 ∧ shearRate κ γ * (1 - κ * γ) ^ 2 ≤ 7 / 10 * κ := by
  have h1 := h.le_x_of_near h3 hh
  have h2 := h.x_le_of_near hh
  have hκ : 0 < κ := by linarith [h.κl]
  have e : shearRate κ γ * (1 - κ * γ) ^ 2 * ((κ * γ) * (3 - κ * γ)) =
      κ * (6 * (1 - horizontal κ γ) * ((1 - κ * γ / 2) * (1 - κ * γ))) := by
    simp only [horizontal, accShear, shearRate]; ring
  have hp : 0 < (κ * γ) * (3 - κ * γ) := mul_pos (by linarith) (by linarith)
  have hq : 0 ≤ (1 - κ * γ / 2) * (1 - κ * γ) := mul_nonneg (by linarith) (by linarith)
  have u1 : 6 * (1 - horizontal κ γ) * ((1 - κ * γ / 2) * (1 - κ * γ)) ≤
      6 * (101 / 100) * ((1 - κ * γ / 2) * (1 - κ * γ)) :=
    mul_le_mul_of_nonneg_right (by linarith [(abs_le.mp hh).1]) hq
  have l1 : 6 * (99 / 100) * ((1 - κ * γ / 2) * (1 - κ * γ)) ≤
      6 * (1 - horizontal κ γ) * ((1 - κ * γ / 2) * (1 - κ * γ)) :=
    mul_le_mul_of_nonneg_right (by linarith [(abs_le.mp hh).2]) hq
  constructor
  · refine le_of_mul_le_mul_right ?_ hp
    rw [e]
    have : 1 / 5 * ((κ * γ) * (3 - κ * γ)) ≤ 6 * (99 / 100) * ((1 - κ * γ / 2) * (1 - κ * γ)) := by
      nlinarith
    nlinarith
  · refine le_of_mul_le_mul_right ?_ hp
    rw [e]
    have : 6 * (101 / 100) * ((1 - κ * γ / 2) * (1 - κ * γ)) ≤ 7 / 10 * ((κ * γ) * (3 - κ * γ)) := by
      nlinarith
    nlinarith

/-! ### The common lower barrier -/

theorem residual_19 (h0 : 0 ≤ γ) (hu : γ ≤ 23 / 5) :
    lowRate γ * accShear (19 / 100) γ + low γ * shearRate (19 / 100) γ + 101 / 100 * low γ ^ 2 +
      1 / 100 ≤ horizontal (19 / 100) γ := by
  have h2 : 0 ≤ 23 / 5 - γ := by linarith
  have b0 : 0 ≤ (23 / 5 - γ) ^ 4 := by positivity
  have b1 : 0 ≤ γ * (23 / 5 - γ) ^ 3 := by positivity
  have b2 : 0 ≤ γ ^ 2 * (23 / 5 - γ) ^ 2 := by positivity
  have b3 : 0 ≤ γ ^ 3 * (23 / 5 - γ) := by positivity
  have b4 : 0 ≤ γ ^ 4 := by positivity
  simp only [horizontal, accShear, shearRate, low, lowRate]
  nlinarith [b0, b1, b2, b3, b4]

theorem residual_23 (h0 : 0 ≤ γ) (hu : γ ≤ 23 / 5) :
    lowRate γ * accShear (23 / 100) γ + low γ * shearRate (23 / 100) γ + 101 / 100 * low γ ^ 2 +
      1 / 100 ≤ horizontal (23 / 100) γ := by
  have h2 : 0 ≤ 23 / 5 - γ := by linarith
  have b0 : 0 ≤ (23 / 5 - γ) ^ 4 := by positivity
  have b1 : 0 ≤ γ * (23 / 5 - γ) ^ 3 := by positivity
  have b2 : 0 ≤ γ ^ 2 * (23 / 5 - γ) ^ 2 := by positivity
  have b3 : 0 ≤ γ ^ 3 * (23 / 5 - γ) := by positivity
  have b4 : 0 ≤ γ ^ 4 := by positivity
  simp only [horizontal, accShear, shearRate, low, lowRate]
  nlinarith [b0, b1, b2, b3, b4]

/-- `low * accShear` is a strict subsolution of the Riccati equation for every admissible `κ`. -/
theorem residual (h : InRange κ γ) :
    lowRate γ * accShear κ γ + low γ * shearRate κ γ + 101 / 100 * low γ ^ 2 + 1 / 100 ≤
      horizontal κ γ := by
  have h1 := residual_19 h.l h.u
  have h2 := residual_23 h.l h.u
  have w1 : 0 ≤ (23 / 100 - κ) * 25 := by linarith [h.κu]
  have w2 : 0 ≤ (κ - 19 / 100) * 25 := by linarith [h.κl]
  have m1 := mul_le_mul_of_nonneg_left h1 w1
  have m2 := mul_le_mul_of_nonneg_left h2 w2
  have c : 0 ≤ (κ - 19 / 100) * (23 / 100 - κ) * γ ^ 4 :=
    mul_nonneg (mul_nonneg (by linarith [h.κl]) (by linarith [h.κu])) (pow_nonneg h.l 4)
  have e : horizontal κ γ - (lowRate γ * accShear κ γ + low γ * shearRate κ γ +
      101 / 100 * low γ ^ 2 + 1 / 100) =
      (23 / 100 - κ) * 25 * (horizontal (19 / 100) γ - (lowRate γ * accShear (19 / 100) γ +
        low γ * shearRate (19 / 100) γ + 101 / 100 * low γ ^ 2 + 1 / 100)) +
      (κ - 19 / 100) * 25 * (horizontal (23 / 100) γ - (lowRate γ * accShear (23 / 100) γ +
        low γ * shearRate (23 / 100) γ + 101 / 100 * low γ ^ 2 + 1 / 100)) +
      1 / 6 * ((κ - 19 / 100) * (23 / 100 - κ) * γ ^ 4) := by
    simp only [horizontal, accShear, shearRate, low, lowRate]; ring
  linarith

end InRange

theorem le_low {γ : ℝ} (h1 : γ ≤ 5 / 2) : 1 / 50 ≤ low γ := by
  simp only [low]; nlinarith

theorem neg_le_low (γ : ℝ) : -(9 / 50) ≤ low γ := by
  simp only [low]; nlinarith [sq_nonneg (γ - 4386 / 1000)]

theorem low_le {γ : ℝ} (h0 : 0 ≤ γ) (h1 : γ ≤ 23 / 5) : low γ ≤ 23 / 25 := by
  simp only [low]; nlinarith

theorem hasDerivAt_low_mul (κ γ : ℝ) : HasDerivAt (fun γ => low γ * accShear κ γ)
    (lowRate γ * accShear κ γ + low γ * shearRate κ γ) γ :=
  (hasDerivAt_low γ).mul (hasDerivAt_accShear κ γ)

end TruthMines.BoussinesqPlaneBlowup.Ray
