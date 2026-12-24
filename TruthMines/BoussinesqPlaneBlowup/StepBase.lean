import TruthMines.BoussinesqPlaneBlowup.Amplitude
import TruthMines.BoussinesqPlaneBlowup.CentreData
import TruthMines.BoussinesqPlaneBlowup.Envelope
import TruthMines.BoussinesqPlaneBlowup.ImproveContext
import TruthMines.BoussinesqPlaneBlowup.StageData
import TruthMines.BoussinesqPlaneBlowup.StepScalar

/-!
# The flow along one label

The gradient of a flow along a label is a path of matrices. We bound its change between two labels, and
compute the pressure coefficient of a wave from the amplitude equation.
-/

set_option autoImplicit false

open MeasureTheory Set
open scoped ENNReal NNReal ContDiff

namespace TruthMines.BoussinesqPlaneBlowup

open Improve (line line_deriv line_deriv' continuous_line)

variable {τ : ℝ}

section Lipschitz

variable {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B] [Shift B]

/-- A translation changes a smooth vector at most by the derivative in the same direction. -/
theorem norm_shift_sub_le {x : B} (hx : IsSmooth x) (e : Shifts) : ‖shift e x - x‖ ≤ ‖dir e x‖ := by
  have h := norm_image_sub_le_of_norm_deriv_le_segment_01' (f := fun r : ℝ => shift (r • e) x)
    (f' := fun r => shift (r • e) (dir e x)) (C := ‖dir e x‖)
    (fun r _ => (hasDerivAt_shift hx e r).hasDerivWithinAt) fun r _ => ((shift (r • e)).norm_map _).le
  simpa only [one_smul, zero_smul, shift_zero] using h

/-- The distance of a label from the centre. -/
noncomputable def offset (x : Lab) : ℝ := |x.1| + |x.2.1|

theorem offset_nonneg (x : Lab) : 0 ≤ offset x := by unfold offset; positivity

theorem offset_zero : offset 0 = 0 := by simp [offset]

/-- A field without phase changes between a label and the centre at most by its label derivatives. -/
theorem abs_bc_sub_le {f : WaveField} (hf : IsSmooth f) (ff : Flat f) {M : ℝ}
    (h : ∀ j, ‖dir (lab j) f‖ ≤ M) (x : Lab) :
    |WaveField.bc f x - WaveField.bc f 0| ≤ M * offset x := by
  obtain ⟨s, hs⟩ := exists_phase x
  have h1 : WaveField.bc f x = WaveField.bc (shift ((x.1, x.2.1, 0) : Shifts) f) 0 := by
    have h2 : shift ((x.1, x.2.1, s) : Shifts) f = shift ((x.1, x.2.1, 0) : Shifts) f := by
      rw [show ((x.1, x.2.1, s) : Shifts) = (x.1, x.2.1, 0) + (0, 0, s) by simp, shift_add, ff s]
    rw [← h2]
    change _ = WaveField.bc f (0 + toLab (x.1, x.2.1, s))
    rw [zero_add]
    exact congrArg _ (Prod.ext rfl (Prod.ext rfl hs))
  have h3 : dir ((x.1, x.2.1, 0) : Shifts) f = x.1 • dir (lab 0) f + x.2.1 • dir (lab 1) f := by
    unfold dir
    rw [← map_smul, ← map_smul, ← map_add]
    congr 1
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp [lab, ax]
  have h4 : WaveField.bc (shift ((x.1, x.2.1, 0) : Shifts) f) 0 - WaveField.bc f 0 =
      WaveField.bc (shift ((x.1, x.2.1, 0) : Shifts) f - f) 0 := by rw [map_sub]; rfl
  rw [h1, h4]
  refine (WaveField.abs_apply_le _ _).trans ((norm_shift_sub_le hf _).trans ?_)
  rw [h3, offset, mul_add]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, mul_comm M, mul_comm M]
  gcongr
  exacts [h 0, h 1]

theorem abs_ev_sub_le {f : TF τ} (hf : IsSmooth f) (ff : Flat f) {M : ℝ}
    (h : ∀ j, ‖dir (lab j) f‖ ≤ M) (t : Time τ) (x : Lab) :
    |ev f t x - ev f t 0| ≤ M * offset x := by
  refine abs_bc_sub_le (hf.map (atTime t) (atTime_shift t)) (ff.map (atTime t) (atTime_shift t))
    (fun j => ?_) x
  rw [dir_map (atTime t) (atTime_shift t) hf]
  exact (norm_atTime_le t _).trans (h j)

end Lipschitz

section Gradient

/-- The gradient of a flow along a label, as a path of matrices. -/
noncomputable def gradAt (hτ : 0 < τ) (ξ : Fin 2 → Jet τ) (x : Lab) : Ray.MatPath := fun t i j =>
  (if i = j then 1 else 0) + line hτ x (d0 (grad lab ξ i j)) t

/-- The first time derivative of the gradient of a flow along a label. -/
noncomputable def gradAt' (hτ : 0 < τ) (ξ : Fin 2 → Jet τ) (x : Lab) : Ray.MatPath := fun t i j =>
  line hτ x (d1 (grad lab ξ i j)) t

/-- The second time derivative of the gradient of a flow along a label. -/
noncomputable def gradAt'' (hτ : 0 < τ) (ξ : Fin 2 → Jet τ) (x : Lab) : Ray.MatPath := fun t i j =>
  line hτ x (d2 (grad lab ξ i j)) t

/-- The label gradient of a field at a label. -/
noncomputable def slope (ϑ : WaveField) (x : Lab) (j : Fin 2) : ℝ := WaveField.bc (dir (lab j) ϑ) x

variable {hτ : 0 < τ}

theorem line_time (x : Lab) (f : TF τ) (t : Time τ) : line hτ x f t = ev f t x :=
  Improve.line_of_mem hτ x f t.2

theorem isPath_gradAt {ϑ : WaveField} {ξ : Fin 2 → Jet τ} (h : ExactFlow hτ ϑ ξ) (x : Lab) :
    Ray.IsPath τ (gradAt hτ ξ x) (gradAt' hτ ξ x) (gradAt'' hτ ξ x) where
  d1 t ht i j := (line_deriv x (dir_mem_realJets (h.smooth i) (h.real i) (lab j)) t ht).const_add _
  d2 t ht i j := line_deriv' x (dir_mem_realJets (h.smooth i) (h.real i) (lab j)) t ht
  zero i j := by
    have h1 : atTime (initialTime hτ) (d0 (grad lab ξ i j)) = 0 := by
      rw [grad, ← dir_d0 (h.smooth i), ← dir_map (atTime _) (atTime_shift _) (h.smooth i).d0, h.init,
        dir_zero]
    have h2 : line hτ x (d0 (grad lab ξ i j)) 0 = 0 := by
      rw [show (0 : ℝ) = ((initialTime hτ : Time τ) : ℝ) from rfl, line_time, ev, h1, map_zero]; rfl
    rw [gradAt, h2, add_zero]

theorem gradAt_time (ξ : Fin 2 → Jet τ) (x : Lab) (t : Time τ) (i j : Fin 2) :
    gradAt hτ ξ x t i j = (if i = j then 1 else 0) + ev (d0 (grad lab ξ i j)) t x := by
  rw [gradAt, line_time]

theorem gradAt'_time (ξ : Fin 2 → Jet τ) (x : Lab) (t : Time τ) (i j : Fin 2) :
    gradAt' hτ ξ x t i j = ev (d1 (grad lab ξ i j)) t x := line_time _ _ _

theorem gradAt''_time (ξ : Fin 2 → Jet τ) (x : Lab) (t : Time τ) (i j : Fin 2) :
    gradAt'' hτ ξ x t i j = ev (d2 (grad lab ξ i j)) t x := line_time _ _ _

variable (W : WaveData τ)

theorem stretch_gradAt (x : Lab) (t : Time τ) (i : Fin 2) :
    stretch W.n (gradAt hτ W.ξ x t) i = W.pn i + ev (d0 (W.t i)) t x := by
  have hp0 : W.pn 0 = -W.n 1 := rfl
  have hp1 : W.pn 1 = W.n 0 := rfl
  rw [stretch, gradAt_time, gradAt_time, WaveData.t, d0_add, d0_smul, d0_smul, ev_add, ev_smul, ev_smul,
    hp0, hp1]
  fin_cases i <;> simp [WaveData.pn] <;> ring

theorem stretch_gradAt' (x : Lab) (t : Time τ) (i : Fin 2) :
    stretch W.n (gradAt' hτ W.ξ x t) i = ev (d1 (W.t i)) t x := by
  have hp0 : W.pn 0 = -W.n 1 := rfl
  have hp1 : W.pn 1 = W.n 0 := rfl
  rw [stretch, gradAt'_time, gradAt'_time, WaveData.t, d1_add, d1_smul, d1_smul, ev_add, ev_smul, ev_smul,
    hp0, hp1]
  ring

theorem stretch_gradAt'' (x : Lab) (t : Time τ) (i : Fin 2) :
    stretch W.n (gradAt'' hτ W.ξ x t) i = ev (d2 (W.t i)) t x := by
  have hp0 : W.pn 0 = -W.n 1 := rfl
  have hp1 : W.pn 1 = W.n 0 := rfl
  rw [stretch, gradAt''_time, gradAt''_time, WaveData.t, d2_add, d2_smul, d2_smul, ev_add, ev_smul,
    ev_smul, hp0, hp1]
  ring

theorem Tsq_eq (x : Lab) (t : Time τ) : W.Tsq t x =
    stretch W.n (gradAt hτ W.ξ x t) 0 ^ 2 + stretch W.n (gradAt hτ W.ξ x t) 1 ^ 2 := by
  rw [stretch_gradAt, stretch_gradAt, WaveData.Tsq]

variable {W} {ϑ : WaveField} (hf : W.f = buoy τ ϑ) (sξ : ∀ i, IsSmooth (W.ξ i)) (sϑ : IsSmooth ϑ)
include hf sξ sϑ

/-- The derivative of the pressure force in the direction `n^⊥`, for a flow driven by buoyancy. -/
theorem ev_Gn (x : Lab) (t : Time τ) (k : Fin 2) : ev (W.Gn k) t x =
    -(if k = 1 then buoyAt (slope ϑ x) W.n else 0) - stretch W.n (gradAt'' hτ W.ξ x t) k := by
  have hp0 : W.pn 0 = -W.n 1 := rfl
  have hp1 : W.pn 1 = W.n 0 := rfl
  have h1 : ∀ j, ev (W.G k j) t x =
      (if k = 1 then slope ϑ x j else 0) - ev (d2 (grad lab W.ξ k j)) t x := fun j => by
    have h2 : IsSmooth (buoy τ ϑ k) := by
      unfold buoy; split_ifs
      exacts [sϑ.map (still τ) fun _ _ => rfl, isSmooth_zero]
    rw [WaveData.G, force, hf, dir_sub h2 (sξ k).d2, ev_sub, dir_d2 (sξ k)]
    congr 1
    unfold buoy; split_ifs
    · rw [dir_map (still τ) (fun _ _ => rfl) sϑ, ev_still]; rfl
    · rw [dir_zero, ev_zero]
  rw [stretch_gradAt'', WaveData.Gn, ev_add, ev_smul, ev_smul, h1, h1, WaveData.t, d2_add, d2_smul,
    d2_smul, ev_add, ev_smul, ev_smul, hp0, hp1, buoyAt]
  split_ifs <;> ring

/-- The potential of the amplitude equation is bounded from below by the bound of the pressure Hessian. -/
theorem pot_of_form {μ : ℝ} (hform : FormLe lab W.f W.ξ μ) (x : Lab) (t : Time τ) :
    -μ * (stretch W.n (gradAt hτ W.ξ x t) 0 ^ 2 + stretch W.n (gradAt hτ W.ξ x t) 1 ^ 2) ≤
      stretch W.n (gradAt hτ W.ξ x t) 0 * stretch W.n (gradAt'' hτ W.ξ x t) 0 +
        stretch W.n (gradAt hτ W.ξ x t) 1 * stretch W.n (gradAt'' hτ W.ξ x t) 1 +
        buoyAt (slope ϑ x) W.n * stretch W.n (gradAt hτ W.ξ x t) 1 := by
  have h1 := WaveData.Base.tGn_le hform t x
  have h2 : ev W.tGn t x = stretch W.n (gradAt hτ W.ξ x t) 0 * ev (W.Gn 0) t x +
      stretch W.n (gradAt hτ W.ξ x t) 1 * ev (W.Gn 1) t x := by
    rw [stretch_gradAt, stretch_gradAt, WaveData.tGn]
    simp only [ev_add, ev_smul, ev_mul]; ring
  rw [h2, ev_Gn (hτ := hτ) hf sξ sϑ, ev_Gn (hτ := hτ) hf sξ sϑ, Tsq_eq (hτ := hτ)] at h1
  simp only [zero_ne_one, ite_true, ite_false] at h1
  linarith

end Gradient

end TruthMines.BoussinesqPlaneBlowup
