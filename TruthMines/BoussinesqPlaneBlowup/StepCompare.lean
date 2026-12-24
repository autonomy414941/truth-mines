import TruthMines.BoussinesqPlaneBlowup.StepPressure
import TruthMines.BoussinesqPlaneBlowup.StepReal

/-!
# Comparison with the centre

The amplitude of a wave is prescribed at the centre, and the force that switches it off is multiplied by the
envelope. At every label the amplitude is then close to the envelope times the amplitude at the centre.
-/

set_option autoImplicit false

open MeasureTheory Set
open scoped ENNReal NNReal ContDiff

namespace TruthMines.BoussinesqPlaneBlowup

open Improve (line line_deriv line_deriv' continuous_line line_initial line_final)

variable {τ : ℝ}

section Envelope

/-- The envelope at a label. -/
noncomputable def envAt (ℓ : ℝ) (x : Lab) : ℝ := (Real.cosh (x.1 / ℓ))⁻¹ * (Real.cosh (x.2.1 / ℓ))⁻¹

theorem envAt_nonneg (ℓ : ℝ) (x : Lab) : 0 ≤ envAt ℓ x :=
  mul_nonneg (inv_nonneg.2 (Real.cosh_pos _).le) (inv_nonneg.2 (Real.cosh_pos _).le)

theorem envAt_le_one (ℓ : ℝ) (x : Lab) : envAt ℓ x ≤ 1 := by
  have h1 := mul_le_mul (inv_le_one_of_one_le₀ (Real.one_le_cosh (x.1 / ℓ)))
    (inv_le_one_of_one_le₀ (Real.one_le_cosh (x.2.1 / ℓ))) (inv_nonneg.2 (Real.cosh_pos _).le) zero_le_one
  rwa [one_mul] at h1

theorem envAt_zero (ℓ : ℝ) : envAt ℓ 0 = 1 := by simp [envAt]

theorem abs_mul_inv_cosh_le {ℓ : ℝ} (hℓ : 0 < ℓ) (a : ℝ) : |a| * (Real.cosh (a / ℓ))⁻¹ ≤ ℓ := by
  have h1 := Real.cosh_pos (a / ℓ)
  have h2 : |a / ℓ| ≤ Real.cosh (a / ℓ) := by
    rw [← Real.cosh_abs]
    have h3 := Real.self_le_sinh_iff.2 (abs_nonneg (a / ℓ))
    exact h3.trans (Real.sinh_lt_cosh _).le
  rw [abs_div, abs_of_pos hℓ, div_le_iff₀ hℓ] at h2
  rw [mul_inv_le_iff₀ h1, mul_comm]
  exact h2

theorem envAt_mul_offset_le {ℓ : ℝ} (hℓ : 0 < ℓ) (x : Lab) : envAt ℓ x * offset x ≤ 2 * ℓ := by
  have h1 := abs_mul_inv_cosh_le hℓ x.1
  have h2 := abs_mul_inv_cosh_le hℓ x.2.1
  have p1 : 0 ≤ (Real.cosh (x.1 / ℓ))⁻¹ := inv_nonneg.2 (Real.cosh_pos _).le
  have p2 : 0 ≤ (Real.cosh (x.2.1 / ℓ))⁻¹ := inv_nonneg.2 (Real.cosh_pos _).le
  have q1 : (Real.cosh (x.1 / ℓ))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (Real.one_le_cosh _)
  have q2 : (Real.cosh (x.2.1 / ℓ))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (Real.one_le_cosh _)
  have m1 := mul_le_mul h1 q2 p2 hℓ.le
  have m2 := mul_le_mul h2 q1 p1 hℓ.le
  unfold envAt offset
  linarith

end Envelope

section Force

/-- The size of the artificial force at the centre: the residual of the prescribed amplitude in the free
amplitude equation, divided by `|T|²`. -/
noncomputable def cutS (g n : Fin 2 → ℝ) (b : ℝ) (F F' : Ray.MatPath) (c c' c'' : ℝ → ℝ) (t : ℝ) : ℝ :=
  ((stretch n (F t) 0 ^ 2 + stretch n (F t) 1 ^ 2) * c'' t +
    2 * (stretch n (F t) 0 * stretch n (F' t) 0 + stretch n (F t) 1 * stretch n (F' t) 1) * c' t -
    stretch n (F t) 1 * (buoyAt g n * c t + b)) / (stretch n (F t) 0 ^ 2 + stretch n (F t) 1 ^ 2)

/-- The force at the centre: the buoyancy of the temperature `b` of the wave, and the artificial force in the
direction of `T`. -/
noncomputable def cutF (g n : Fin 2 → ℝ) (b : ℝ) (F F' : Ray.MatPath) (c c' c'' : ℝ → ℝ) (k : Fin 2)
    (t : ℝ) : ℝ := (if k = 1 then b else 0) + cutS g n b F F' c c' c'' t * stretch n (F t) k

open Classical in
/-- The force at the centre as a continuous function on the time interval. -/
noncomputable def cutForce (τ : ℝ) (g n : Fin 2 → ℝ) (b : ℝ) (F F' : Ray.MatPath) (c c' c'' : ℝ → ℝ)
    (k : Fin 2) : C(Time τ, ℝ) :=
  if h : Continuous fun t : Time τ => cutF g n b F F' c c' c'' k t then ⟨_, h⟩ else 0

end Force

/-- One exact flow with a unit covector and a prescribed amplitude at the centre. All data are bounded
by `M`. -/
structure StepBase (hτ : 0 < τ) (ϑ : WaveField) (ξ : Fin 2 → Jet τ) (n : Fin 2 → ℝ) (M τ₂ ν b : ℝ)
    (c c' c'' : ℝ → ℝ) : Prop where
  flow : ExactFlow hτ ϑ ξ
  time_le : τ ≤ 1
  unit : n 0 ^ 2 + n 1 ^ 2 = 1
  form : FormLe lab (buoy τ ϑ) ξ (1 / 8)
  two_le : 2 ≤ M
  grad_le : ∀ i j, ‖grad lab ξ i j‖ ≤ M
  grad2_le : ∀ i j k, ‖dir (lab k) (grad lab ξ i j)‖ ≤ M
  slope_le : ∀ j, ‖dir (lab j) ϑ‖ ≤ M
  slope2_le : ∀ j k, ‖dir (lab k) (dir (lab j) ϑ)‖ ≤ M
  b_le : |b| ≤ M
  ν_nonneg : 0 ≤ ν
  amp : CentreAmp τ τ₂ M ν b (slope ϑ 0) n (gradAt hτ ξ 0) (gradAt' hτ ξ 0) c c' c''

namespace StepBase

variable {hτ : 0 < τ} {ϑ : WaveField} {ξ : Fin 2 → Jet τ} {n : Fin 2 → ℝ} {M τ₂ ν b : ℝ}
  {c c' c'' : ℝ → ℝ} (h : StepBase hτ ϑ ξ n M τ₂ ν b c c' c'')
include h

theorem abs_n_le (j : Fin 2) : |n j| ≤ 1 := by
  have h1 := h.unit
  refine abs_le_one_iff_mul_self_le_one.2 ?_
  fin_cases j
  · simp only [Fin.zero_eta]; nlinarith [sq_nonneg (n 1)]
  · simp only [Fin.mk_one]; nlinarith [sq_nonneg (n 0)]

theorem stretch_le {m : Fin 2 → Fin 2 → ℝ} {X : ℝ} (hm : ∀ i j, |m i j| ≤ X) (i : Fin 2) :
    |stretch n m i| ≤ 2 * X := by
  have h1 := abs_add_le' (abs_mul_le' (hm i 0) ((abs_neg _).trans_le (h.abs_n_le 1)))
    (abs_mul_le' (hm i 1) (h.abs_n_le 0))
  unfold stretch
  linarith

omit h in
theorem stretch_sub (m m' : Fin 2 → Fin 2 → ℝ) (i : Fin 2) :
    stretch n m i - stretch n m' i = stretch n (fun i j => m i j - m' i j) i := by
  unfold stretch; ring

/-- The bound for all quantities at one label. -/
theorem size_bounds : 2 ≤ M ^ 8 ∧ 4 * M ≤ M ^ 8 ∧ 32 * M ^ 2 ≤ M ^ 8 := by
  have hM := h.two_le
  have k1 := two_pow_mul_le hM 2 1 (k := 4) (by norm_num)
  have k2 := two_pow_mul_le hM 5 2 (k := 32) (by norm_num)
  have k3 : M ^ (2 + 1) ≤ M ^ 8 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have k4 : M ^ (5 + 2) ≤ M ^ 8 := pow_le_pow_right₀ (by linarith) (by norm_num)
  rw [pow_one] at k1
  exact ⟨by linarith, k1.trans k3, k2.trans k4⟩

theorem entry_le (x : Lab) (t : Time τ) (i j : Fin 2) : |gradAt hτ ξ x t i j| ≤ 1 + M ∧
    |gradAt' hτ ξ x t i j| ≤ M ∧ |gradAt'' hτ ξ x t i j| ≤ M := by
  rw [gradAt_time, gradAt'_time, gradAt''_time]
  have hg := h.grad_le i j
  refine ⟨abs_add_le' ?_ ((abs_ev_le _ t x).trans ((norm_d0_le _).trans hg)),
    (abs_ev_le _ t x).trans ((norm_d1_le _).trans hg), (abs_ev_le _ t x).trans ((norm_d2_le _).trans hg)⟩
  split_ifs <;> simp

theorem entry_sub_le (x : Lab) (t : Time τ) (i j : Fin 2) :
    |gradAt hτ ξ x t i j - gradAt hτ ξ 0 t i j| ≤ M * offset x ∧
      |gradAt' hτ ξ x t i j - gradAt' hτ ξ 0 t i j| ≤ M * offset x := by
  have sg : IsSmooth (grad lab ξ i j) := (h.flow.smooth i).dir _
  have fg : Flat (grad lab ξ i j) := (h.flow.flat i).dir (h.flow.smooth i) _
  rw [gradAt_time, gradAt_time, gradAt'_time, gradAt'_time, add_sub_add_left_eq_sub]
  refine ⟨abs_ev_sub_le sg.d0 (fg.map d0 d0_shift) (fun k => ?_) t x,
    abs_ev_sub_le sg.d1 (fg.map d1 d1_shift) (fun k => ?_) t x⟩
  · rw [dir_d0 sg]; exact (norm_d0_le _).trans (h.grad2_le i j k)
  · rw [dir_d1 sg]; exact (norm_d1_le _).trans (h.grad2_le i j k)

theorem det (x : Lab) (t : Time τ) : gradAt hτ ξ x t 0 0 * gradAt hτ ξ x t 1 1 -
    gradAt hτ ξ x t 0 1 * gradAt hτ ξ x t 1 0 = 1 := by
  have h1 := congrArg (fun a => ev a t x) h.flow.jac
  simp only [jacE, ev_add, ev_sub, ev_mul, ev_zero] at h1
  simp only [gradAt_time, ite_true, zero_ne_one, one_ne_zero, ite_false]
  linear_combination h1

/-- The stretching vector does not vanish. -/
theorem low (x : Lab) (t : Time τ) : 1 ≤ M ^ 8 * (stretch n (gradAt hτ ξ x t) 0 ^ 2 +
    stretch n (gradAt hτ ξ x t) 1 ^ 2) := by
  have hd := h.det x t
  have hu := h.unit
  have hM := h.two_le
  have hb := fun i j => (h.entry_le x t i j).1
  set F := gradAt hτ ξ x t
  set T := stretch n F with hT
  have e : (F 0 0 * n 0 + F 0 1 * n 1) * T 1 - (F 1 0 * n 0 + F 1 1 * n 1) * T 0 = 1 := by
    simp only [hT, stretch]
    linear_combination hu + (n 0 ^ 2 + n 1 ^ 2) * hd
  have s : ∀ i, |F i 0 * n 0 + F i 1 * n 1| ≤ 4 * M := fun i => by
    have h1 := abs_add_le' (abs_mul_le' (hb i 0) (h.abs_n_le 0)) (abs_mul_le' (hb i 1) (h.abs_n_le 1))
    linarith
  set S0 := F 0 0 * n 0 + F 0 1 * n 1
  set S1 := F 1 0 * n 0 + F 1 1 * n 1
  have q0 : S0 ^ 2 ≤ (4 * M) ^ 2 := sq_le_sq' (by linarith [(abs_le.1 (s 0)).1]) (abs_le.1 (s 0)).2
  have q1 : S1 ^ 2 ≤ (4 * M) ^ 2 := sq_le_sq' (by linarith [(abs_le.1 (s 1)).1]) (abs_le.1 (s 1)).2
  have cs : (S0 * T 1 - S1 * T 0) ^ 2 ≤ (S0 ^ 2 + S1 ^ 2) * (T 0 ^ 2 + T 1 ^ 2) := by
    nlinarith [sq_nonneg (S0 * T 0 + S1 * T 1)]
  rw [e, one_pow] at cs
  have hTs : 0 ≤ T 0 ^ 2 + T 1 ^ 2 := by positivity
  calc (1 : ℝ) ≤ (S0 ^ 2 + S1 ^ 2) * (T 0 ^ 2 + T 1 ^ 2) := cs
    _ ≤ (32 * M ^ 2) * (T 0 ^ 2 + T 1 ^ 2) := mul_le_mul_of_nonneg_right (by linarith) hTs
    _ ≤ _ := mul_le_mul_of_nonneg_right h.size_bounds.2.2 hTs

theorem buoy_le (x : Lab) : |buoyAt (slope ϑ x) n| ≤ 2 * M := by
  have h1 : ∀ j, |slope ϑ x j| ≤ M := fun j => (WaveField.abs_apply_le _ _).trans (h.slope_le j)
  have h2 := abs_add_le' (abs_mul_le' (h1 0) ((abs_neg _).trans_le (h.abs_n_le 1)))
    (abs_mul_le' (h1 1) (h.abs_n_le 0))
  unfold buoyAt
  rw [abs_neg]
  linarith

theorem buoy_sub_le (x : Lab) :
    |buoyAt (slope ϑ x) n - buoyAt (slope ϑ 0) n| ≤ 2 * (M * offset x) := by
  have h1 : ∀ j, |slope ϑ x j - slope ϑ 0 j| ≤ M * offset x := fun j =>
    abs_bc_sub_le (h.flow.smooth_ϑ.dir _) (h.flow.flat_ϑ.dir h.flow.smooth_ϑ _) (h.slope2_le j) x
  have h2 := abs_add_le' (abs_mul_le' (h1 0) ((abs_neg _).trans_le (h.abs_n_le 1)))
    (abs_mul_le' (h1 1) (h.abs_n_le 0))
  have e : buoyAt (slope ϑ x) n - buoyAt (slope ϑ 0) n =
      -((slope ϑ x 0 - slope ϑ 0 0) * -n 1 + (slope ϑ x 1 - slope ϑ 0 1) * n 0) := by
    unfold buoyAt; ring
  rw [e, abs_neg]
  linarith

/-- The identity that defines the artificial force. -/
theorem cutS_mul (t : Time τ) : cutS (slope ϑ 0) n b (gradAt hτ ξ 0) (gradAt' hτ ξ 0) c c' c'' t *
    (stretch n (gradAt hτ ξ 0 t) 0 ^ 2 + stretch n (gradAt hτ ξ 0 t) 1 ^ 2) =
      (stretch n (gradAt hτ ξ 0 t) 0 ^ 2 + stretch n (gradAt hτ ξ 0 t) 1 ^ 2) * c'' t +
    2 * (stretch n (gradAt hτ ξ 0 t) 0 * stretch n (gradAt' hτ ξ 0 t) 0 +
      stretch n (gradAt hτ ξ 0 t) 1 * stretch n (gradAt' hτ ξ 0 t) 1) * c' t -
    stretch n (gradAt hτ ξ 0 t) 1 * (buoyAt (slope ϑ 0) n * c t + b) := by
  have h1 := h.low 0 t
  have h2 : stretch n (gradAt hτ ξ 0 t) 0 ^ 2 + stretch n (gradAt hτ ξ 0 t) 1 ^ 2 ≠ 0 := by
    intro h3; rw [h3, mul_zero] at h1; linarith
  exact div_mul_cancel₀ _ h2

/-- All bounds at one time and label. -/
theorem stepBounds (x : Lab) (t : Time τ) : StepBounds (M ^ 8) (M ^ 8 * offset x)
    (stretch n (gradAt hτ ξ x t) 0) (stretch n (gradAt hτ ξ x t) 1) (stretch n (gradAt' hτ ξ x t) 0)
    (stretch n (gradAt' hτ ξ x t) 1) (stretch n (gradAt hτ ξ 0 t) 0) (stretch n (gradAt hτ ξ 0 t) 1)
    (stretch n (gradAt' hτ ξ 0 t) 0) (stretch n (gradAt' hτ ξ 0 t) 1) (buoyAt (slope ϑ x) n)
    (buoyAt (slope ϑ 0) n) (c t) (c' t) (c'' t) b
    (cutS (slope ϑ 0) n b (gradAt hτ ξ 0) (gradAt' hτ ξ 0) c c' c'' t) := by
  obtain ⟨k1, k2, k3⟩ := h.size_bounds
  have hM := h.two_le
  have hx := offset_nonneg x
  have T : ∀ x i, |stretch n (gradAt hτ ξ x t) i| ≤ M ^ 8 := fun x i =>
    (h.stretch_le (fun i j => (h.entry_le x t i j).1) i).trans (by linarith)
  have S : ∀ x i, |stretch n (gradAt' hτ ξ x t) i| ≤ M ^ 8 := fun x i =>
    (h.stretch_le (fun i j => (h.entry_le x t i j).2.1) i).trans (by linarith)
  have hd : 2 * (M * offset x) ≤ M ^ 8 * offset x := by nlinarith
  have dT : ∀ i, |stretch n (gradAt hτ ξ x t) i - stretch n (gradAt hτ ξ 0 t) i| ≤ M ^ 8 * offset x :=
    fun i => by
      rw [stretch_sub]
      exact (h.stretch_le (fun i j => (h.entry_sub_le x t i j).1) i).trans hd
  have dS : ∀ i, |stretch n (gradAt' hτ ξ x t) i - stretch n (gradAt' hτ ξ 0 t) i| ≤ M ^ 8 * offset x :=
    fun i => by
      rw [stretch_sub]
      exact (h.stretch_le (fun i j => (h.entry_sub_le x t i j).2) i).trans hd
  have ht : (t : ℝ) ∈ Icc 0 τ := t.2
  have hc := (h.amp.b0 t ht).trans (show M ≤ M ^ 8 by linarith)
  have hc' := (h.amp.b1 t ht).trans (show M ≤ M ^ 8 by linarith)
  have hc'' := (h.amp.b2 t ht).trans (show M ≤ M ^ 8 by linarith)
  have hb := h.b_le.trans (show M ≤ M ^ 8 by linarith)
  have hβ := (h.buoy_le x).trans (show 2 * M ≤ M ^ 8 by linarith)
  have hβ0 := (h.buoy_le 0).trans (show 2 * M ≤ M ^ 8 by linarith)
  refine ⟨by linarith, by positivity, T x 0, T x 1, S x 0, S x 1, T 0 0, T 0 1, S 0 0, S 0 1, hβ, hβ0, hc, hc',
    hc'', hb, ?_, dT 0, dT 1, dS 0, dS 1, (h.buoy_sub_le x).trans hd⟩
  -- the size of the artificial force
  have e := h.cutS_mul t
  have hl := h.low 0 t
  set A := M ^ 8
  set a0 := stretch n (gradAt hτ ξ 0 t) 0
  set a1 := stretch n (gradAt hτ ξ 0 t) 1
  set b0 := stretch n (gradAt' hτ ξ 0 t) 0
  set b1 := stretch n (gradAt' hτ ξ 0 t) 1
  set s := cutS (slope ϑ 0) n b (gradAt hτ ξ 0) (gradAt' hτ ξ 0) c c' c'' t
  have hA : 1 ≤ A := by linarith
  have n1 : |(a0 ^ 2 + a1 ^ 2) * c'' t + 2 * (a0 * b0 + a1 * b1) * c' t -
      a1 * (buoyAt (slope ϑ 0) n * c t + b)| ≤ 8 * A ^ 3 := by
    have h1 := abs_sub_le' (abs_add_le' (abs_mul_le' (abs_add_le' (abs_mul_le' (T 0 0) (T 0 0))
      (abs_mul_le' (T 0 1) (T 0 1))) hc'') (abs_mul_le' (abs_mul_le' (le_of_eq (abs_of_pos two_pos))
        (abs_add_le' (abs_mul_le' (T 0 0) (S 0 0)) (abs_mul_le' (T 0 1) (S 0 1)))) hc'))
      (abs_mul_le' (T 0 1) (abs_add_le' (abs_mul_le' hβ0 hc) hb))
    rw [sq, sq]
    refine h1.trans ?_
    have h2 : A * A ≤ A ^ 3 := by nlinarith [mul_nonneg (show 0 ≤ A by linarith) (show 0 ≤ A by linarith)]
    nlinarith
  have hr : 0 ≤ a0 ^ 2 + a1 ^ 2 := by positivity
  rw [← e, abs_mul, abs_of_nonneg hr] at n1
  calc |s| = 1 * |s| := (one_mul _).symm
    _ ≤ (A * (a0 ^ 2 + a1 ^ 2)) * |s| := mul_le_mul_of_nonneg_right hl (abs_nonneg _)
    _ = A * (|s| * (a0 ^ 2 + a1 ^ 2)) := by ring
    _ ≤ A * (8 * A ^ 3) := mul_le_mul_of_nonneg_left n1 (by linarith)
    _ = _ := by ring

end StepBase

end TruthMines.BoussinesqPlaneBlowup
