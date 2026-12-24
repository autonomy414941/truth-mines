import TruthMines.BoussinesqPlaneBlowup.LimitFlow

/-!
# Increments near the centre

At the central label, let the derivative of the temperature in some direction be large compared to
the derivative of the particle map. Then nearby particles have large differences of temperature
compared to their distance, for all labels in a ball. The radius of the ball depends only on bounds
for the second derivatives.
-/

set_option autoImplicit false

open Set Filter
open scoped ENNReal NNReal ContDiff Topology

namespace TruthMines.BoussinesqPlaneBlowup

/-- First order expansion at the origin, with an error from the second derivatives. -/
theorem abs_onPlane_increment_le {f : WaveField} (hf : IsSmooth f) {M : ℝ}
    (hM : ∀ l k, ‖dir (lab l) (dir (lab k) f)‖ ≤ M) {a v : Plane} {r : ℝ} (ha : ‖a‖ ≤ r)
    (hv : ‖v‖ ≤ r) :
    |onPlane f (a + v) - onPlane f a -
        (v 0 * WaveField.bc (dir (lab 0) f) 0 + v 1 * WaveField.bc (dir (lab 1) f) 0)| ≤
      8 * M * r * ‖v‖ := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 0)
  have h1 : ∀ k x, |onPlane (dir (lab k) f) x - onPlane (dir (lab k) f) 0| ≤ 2 * M * ‖x‖ :=
    fun k x => by
      have hs := hf.dir (lab k)
      have h := Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
        (fun z _ => (contDiff_onPlane hs).differentiable (by simp) z)
        (fun z _ => norm_fderiv_onPlane_le hs (fun l => hM l k) z) convex_univ (mem_univ 0)
        (mem_univ x)
      rwa [sub_zero, Real.norm_eq_abs] at h
  have h2 : ∀ x ∈ Metric.closedBall (0 : Plane) (2 * r),
      ‖fderiv ℝ (onPlane f) x - fderiv ℝ (onPlane f) 0‖ ≤ 8 * M * r := fun x hx => by
    rw [mem_closedBall_zero_iff] at hx
    refine (labelFlow_opNorm_le _).trans ?_
    simp only [sub_apply, fderiv_onPlane_single hf, Real.norm_eq_abs]
    calc _ ≤ 2 * M * ‖x‖ + 2 * M * ‖x‖ := add_le_add (h1 0 x) (h1 1 x)
      _ = 4 * M * ‖x‖ := by ring
      _ ≤ 4 * M * (2 * r) := by gcongr
      _ = _ := by ring
  have hr : 0 ≤ r := (norm_nonneg _).trans ha
  have h3 := (convex_closedBall (0 : Plane) (2 * r)).norm_image_sub_le_of_norm_fderiv_le' (𝕜 := ℝ)
    (fun z _ => (contDiff_onPlane hf).differentiable (by simp) z) h2 (x := a) (y := a + v)
    (by rw [mem_closedBall_zero_iff]; linarith)
    (by rw [mem_closedBall_zero_iff]; linarith [norm_add_le a v])
  have h4 : fderiv ℝ (onPlane f) 0 v =
      v 0 * WaveField.bc (dir (lab 0) f) 0 + v 1 * WaveField.bc (dir (lab 1) f) 0 := by
    conv_lhs => rw [plane_eq v]
    rw [map_add, map_smul, map_smul, fderiv_onPlane_single hf, fderiv_onPlane_single hf,
      onPlane_origin, onPlane_origin]
    rfl
  rwa [add_sub_cancel_left, h4, Real.norm_eq_abs] at h3

namespace ExactFlow

variable {τ : ℝ} {hτ : 0 < τ} {ϑ : WaveField} {ξ : Fin 2 → Jet τ}

/-- The particle map of an exact flow on the plane. -/
noncomputable def pos (hτ : 0 < τ) (ξ : Fin 2 → Jet τ) (t : ℝ) (a : Plane) : Plane :=
  a + labelFlowVec (timeFun hτ (d0 (ξ 0)) t a) (timeFun hτ (d0 (ξ 1)) t a)

/-- Increments of the particle map in terms of the flow gradient at the centre. -/
theorem norm_pos_sub_le (h : ExactFlow hτ ϑ ξ) {R : ℝ}
    (hb : ∀ i w, w.length ≤ 2 → ‖dirs w (ξ i)‖ ≤ R) (t : Time τ) {w : Fin 2 → ℝ}
    (h0 : |w 0| ≤ 1) (h1 : |w 1| ≤ 1) {ρ : ℝ} (hρ : 0 ≤ ρ) {a : Plane} (ha : ‖a‖ ≤ ρ) :
    ‖pos hτ ξ t (a + labelFlowVec (ρ * w 0) (ρ * w 1)) - pos hτ ξ t a‖ ≤
      ρ * (|flowVec lab ξ t 0 w 0| + |flowVec lab ξ t 0 w 1|) + 64 * R * ρ ^ 2 := by
  set v := labelFlowVec (ρ * w 0) (ρ * w 1) with hv
  have hR : 0 ≤ R := (norm_nonneg _).trans (hb 0 [] (by simp))
  have hv2 : ‖v‖ ≤ 2 * ρ := by
    refine (norm_labelFlowVec_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg hρ]
    nlinarith
  have hk : ∀ k, |ρ * w k + (timeFun hτ (d0 (ξ k)) t (a + v) - timeFun hτ (d0 (ξ k)) t a)| ≤
      ρ * |flowVec lab ξ t 0 w k| + 32 * R * ρ ^ 2 := fun k => by
    have hs := (h.smooth k).d0
    have hd : ∀ j, dir (lab j) (atTime t (d0 (ξ k))) = atTime t (d0 (dir (lab j) (ξ k))) :=
      fun j => by rw [dir_map (atTime t) (atTime_shift t) hs, dir_d0 (h.smooth k)]
    have e1 := abs_onPlane_increment_le (isSmooth_atTime hs t) (M := R) (fun l j => by
      rw [hd, dir_map (atTime t) (atTime_shift t) ((h.smooth k).dir _).d0,
        dir_d0 ((h.smooth k).dir _)]
      exact ((norm_atTime_le _ _).trans (norm_d0_le _)).trans
        (hb k [l.castSucc, j.castSucc] (by simp))) (a := a) (v := v) (r := 2 * ρ)
      (by linarith) hv2
    have e2 : ρ * w k + (timeFun hτ (d0 (ξ k)) t (a + v) - timeFun hτ (d0 (ξ k)) t a) =
        ρ * flowVec lab ξ t 0 w k + (onPlane (atTime t (d0 (ξ k))) (a + v) -
          onPlane (atTime t (d0 (ξ k))) a -
          (v 0 * WaveField.bc (dir (lab 0) (atTime t (d0 (ξ k)))) 0 +
            v 1 * WaveField.bc (dir (lab 1) (atTime t (d0 (ξ k)))) 0)) := by
      rw [hd, hd, hv, labelFlowVec_zero, labelFlowVec_one, timeFun, timeFun, clampTime_coe,
        flowVec]
      simp only [grad, ev]
      ring
    rw [e2]
    refine (abs_add_le _ _).trans (add_le_add ?_ (e1.trans ?_))
    · rw [abs_mul, abs_of_nonneg hρ]
    · calc _ ≤ 8 * R * (2 * ρ) * (2 * ρ) := by gcongr
        _ = _ := by ring
  have e3 : pos hτ ξ t (a + v) - pos hτ ξ t a =
      labelFlowVec (ρ * w 0 + (timeFun hτ (d0 (ξ 0)) t (a + v) - timeFun hτ (d0 (ξ 0)) t a))
        (ρ * w 1 + (timeFun hτ (d0 (ξ 1)) t (a + v) - timeFun hτ (d0 (ξ 1)) t a)) := by
    simp only [pos, hv, labelFlowVec]
    module
  rw [e3]
  refine (norm_labelFlowVec_le _ _).trans ((add_le_add (hk 0) (hk 1)).trans (le_of_eq ?_))
  ring

/-- **Increments near the centre.** If the derivative of the temperature at the centre is large
compared to the derivative of the particle map in one direction, then the temperature increments are
large compared to the distances of particles, on a ball of radius `(160 R³)⁻¹`. -/
theorem increment (h : ExactFlow hτ ϑ ξ) {R G : ℝ} (hR : 2 ≤ R) (hG : 0 ≤ G) (hGR : G ≤ R)
    (hb : ∀ i w, w.length ≤ 2 → ‖dirs w (ξ i)‖ ≤ R)
    (hbϑ : ∀ w, w.length ≤ 2 → ‖dirs w ϑ‖ ≤ R) {t : Time τ} {w : Fin 2 → ℝ}
    (h0 : |w 0| ≤ 1) (h1 : |w 1| ≤ 1)
    (hgrad : G * (|flowVec lab ξ t 0 w 0| + |flowVec lab ξ t 0 w 1|) + R⁻¹ ≤
      |w 0 * WaveField.bc (dir (lab 0) ϑ) 0 + w 1 * WaveField.bc (dir (lab 1) ϑ) 0|)
    {a : Plane} (ha : a ∈ Metric.ball (0 : Plane) (160 * R ^ 3)⁻¹) :
    G * ‖pos hτ ξ t (a + labelFlowVec ((160 * R ^ 3)⁻¹ * w 0) ((160 * R ^ 3)⁻¹ * w 1)) -
        pos hτ ξ t a‖ + (320 * R ^ 4)⁻¹ ≤
      |onPlane ϑ (a + labelFlowVec ((160 * R ^ 3)⁻¹ * w 0) ((160 * R ^ 3)⁻¹ * w 1)) -
        onPlane ϑ a| := by
  have hR0 : 0 < R := by linarith
  set ρ := (160 * R ^ 3)⁻¹ with hρ
  have hρ0 : 0 < ρ := by positivity
  have ha' : ‖a‖ ≤ ρ := (mem_ball_zero_iff.mp ha).le
  have e1 := h.norm_pos_sub_le hb t h0 h1 hρ0.le ha'
  set v := labelFlowVec (ρ * w 0) (ρ * w 1) with hv
  have hv2 : ‖v‖ ≤ 2 * ρ := by
    refine (norm_labelFlowVec_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_pos hρ0]
    nlinarith
  have e2 := abs_onPlane_increment_le h.smooth_ϑ (M := R)
    (fun l k => hbϑ [l.castSucc, k.castSucc] (by simp)) (a := a) (v := v) (r := 2 * ρ)
    (by linarith) hv2
  rw [hv, labelFlowVec_zero, labelFlowVec_one, ← hv] at e2
  set g := w 0 * WaveField.bc (dir (lab 0) ϑ) 0 + w 1 * WaveField.bc (dir (lab 1) ϑ) 0 with hg
  set F := |flowVec lab ξ t 0 w 0| + |flowVec lab ξ t 0 w 1| with hF
  have e3 : ρ * |g| - 32 * R * ρ ^ 2 ≤ |onPlane ϑ (a + v) - onPlane ϑ a| := by
    have e4 : ρ * w 0 * WaveField.bc (dir (lab 0) ϑ) 0 +
        ρ * w 1 * WaveField.bc (dir (lab 1) ϑ) 0 = ρ * g := by rw [hg]; ring
    rw [e4] at e2
    have e5 : |ρ * g| = ρ * |g| := by rw [abs_mul, abs_of_pos hρ0]
    have e6 : 8 * R * (2 * ρ) * ‖v‖ ≤ 32 * R * ρ ^ 2 := by
      calc _ ≤ 8 * R * (2 * ρ) * (2 * ρ) := by gcongr
        _ = _ := by ring
    have e7 := abs_sub_abs_le_abs_sub (ρ * g) (onPlane ϑ (a + v) - onPlane ϑ a)
    rw [abs_sub_comm (ρ * g)] at e7
    linarith
  have e8 : G * ‖pos hτ ξ t (a + v) - pos hτ ξ t a‖ ≤ ρ * (G * F) + 64 * R ^ 2 * ρ ^ 2 := by
    calc _ ≤ G * (ρ * F + 64 * R * ρ ^ 2) := by gcongr
      _ = ρ * (G * F) + G * (64 * R * ρ ^ 2) := by ring
      _ ≤ ρ * (G * F) + R * (64 * R * ρ ^ 2) := by gcongr
      _ = _ := by ring
  have e9 : ρ * (G * F + R⁻¹) ≤ ρ * |g| := by gcongr
  have e10 : 32 * R * ρ ^ 2 ≤ 16 * R ^ 2 * ρ ^ 2 := by
    have : 32 * R ≤ 16 * R ^ 2 := by nlinarith
    gcongr
  have e11 : 80 * R ^ 2 * ρ ^ 2 + (320 * R ^ 4)⁻¹ = ρ * R⁻¹ := by
    rw [hρ]; field_simp; norm_num
  linarith

end ExactFlow

end TruthMines.BoussinesqPlaneBlowup
