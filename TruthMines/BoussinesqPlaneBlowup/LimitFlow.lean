import TruthMines.BoussinesqPlaneBlowup.LimitSlice

/-!
# Exact flows of fields are label flows

An exact flow whose fields do not depend on the phase gives a flow on the plane in label variables,
in the sense of `LabelFlow`. The initial velocity of such a flow is divergence free.
-/

set_option autoImplicit false

open MeasureTheory Set Filter
open scoped ENNReal NNReal ContDiff Topology

namespace TruthMines.BoussinesqPlaneBlowup

section TimeFun

variable {τ : ℝ} (hτ : 0 < τ)

/-- The time in `[0, τ]` closest to a real number. -/
noncomputable def clampTime (t : ℝ) : Time τ := projIcc 0 τ hτ.le t

theorem clampTime_coe (t : Time τ) : clampTime hτ t = t := projIcc_val hτ.le t

theorem clampTime_zero : clampTime hτ 0 = initialTime hτ := projIcc_left hτ.le

/-- A time-dependent field as a function of a real time and a point of the plane. -/
noncomputable def timeFun (f : TF τ) (t : ℝ) (a : Plane) : ℝ :=
  onPlane (atTime (clampTime hτ t) f) a

theorem timeFun_eq (f : TF τ) (t : ℝ) (a : Plane) :
    timeFun hτ f t a = ev f (clampTime hτ t) (toLab (planeShift a)) := rfl

theorem abs_timeFun_le (f : TF τ) (t : ℝ) (a : Plane) : |timeFun hτ f t a| ≤ ‖f‖ :=
  abs_ev_le f _ _

theorem continuous_timeFun (f : TF τ) : Continuous (Function.uncurry (timeFun hτ f)) :=
  continuous_onPlane.comp (((continuous_lift hτ f.toC).comp continuous_fst).prodMk continuous_snd)

variable {hτ}

theorem isSmooth_atTime {f : TF τ} (hf : IsSmooth f) (t : Time τ) : IsSmooth (atTime t f) :=
  hf.map (atTime t) (atTime_shift t)

theorem contDiff_timeFun {f : TF τ} (hf : IsSmooth f) (t : ℝ) : ContDiff ℝ ∞ (timeFun hτ f t) :=
  contDiff_onPlane (isSmooth_atTime hf _)

theorem fderiv_timeFun {f : TF τ} (hf : IsSmooth f) (t : ℝ) (a : Plane) (k : Fin 2) :
    fderiv ℝ (timeFun hτ f t) a (EuclideanSpace.single k 1) = timeFun hτ (dir (lab k) f) t a := by
  rw [timeFun, ← dir_map (atTime (clampTime hτ t)) (atTime_shift _) hf]
  exact fderiv_onPlane_single (isSmooth_atTime hf _) a k

theorem hasDerivWithinAt_timeFun {f g : TF τ} (h : IsTimeDeriv hτ f.toC g.toC) {t : ℝ}
    (ht : t ∈ Icc 0 τ) (a : Plane) :
    HasDerivWithinAt (fun s => timeFun hτ f s a) (timeFun hτ g t a) (Icc 0 τ) t :=
  ((BoundedContinuousFunction.evalCLM ℝ (toLab (planeShift a))).comp
    WaveField.bc).hasFDerivAt.comp_hasDerivWithinAt t (h t ht)

theorem integral_timeFun_sq_le {f : TF τ} (hf : IsSmooth f) (hflat : Flat f) {M : ℝ}
    (hM : ‖f‖ ≤ M) (t : ℝ) :
    Integrable (fun a => timeFun hτ f t a ^ 2) ∧ ∫ a, timeFun hτ f t a ^ 2 ≤ M ^ 2 := by
  have hc := (contDiff_timeFun (hτ := hτ) hf t).continuous
  have hf' : Flat (atTime (clampTime hτ t) f) := hflat.map _ (atTime_shift _)
  refine ⟨(memLp_onPlane hf' hc).integrable_sq, (integral_onPlane_sq_le hf' hc).trans ?_⟩
  exact pow_le_pow_left₀ (norm_nonneg _) ((norm_atTime_le _ f).trans hM) 2

end TimeFun

/-- The initial velocity of a label flow is divergence free. -/
theorem LabelFlowComponents.div_init {S : ℝ} {ξ ξ' ξ'' : Fin 2 → ℝ → Plane → ℝ} {ϑ : Plane → ℝ}
    (h : LabelFlowComponents S ξ ξ' ξ'' ϑ) (hS : 0 < S) (a : Plane) :
    fderiv ℝ (ξ' 0 0) a (EuclideanSpace.single 0 1) +
      fderiv ℝ (ξ' 1 0) a (EuclideanSpace.single 1 1) = 0 := by
  have h0 : (0 : ℝ) ∈ Icc 0 S := ⟨le_rfl, hS.le⟩
  have hz : ∀ i k, fderiv ℝ (ξ i 0) a (EuclideanSpace.single k 1) = 0 := fun i k => by
    rw [show ξ i 0 = fun _ => 0 from funext (h.init i), fderiv_const_apply]; rfl
  have h1 := (((h.deriv_fderiv 0 0 0 h0 a).const_add 1).mul
    ((h.deriv_fderiv 1 1 0 h0 a).const_add 1)).sub
      ((h.deriv_fderiv 0 1 0 h0 a).mul (h.deriv_fderiv 1 0 0 h0 a))
  have h2 : HasDerivWithinAt (fun _ : ℝ => (1 : ℝ)) 0 (Icc 0 S) 0 := hasDerivWithinAt_const _ _ _
  have h3 := (uniqueDiffOn_Icc hS 0 h0).eq_deriv _ (h1.congr (f₁ := fun _ => (1 : ℝ))
    (fun s hs => (h.area s hs a).symm) (h.area 0 h0 a).symm) h2
  simp only [hz, add_zero, mul_one, one_mul, mul_zero, zero_mul, sub_zero] at h3
  exact h3

namespace ExactFlow

variable {τ : ℝ} {hτ : 0 < τ} {ϑ : WaveField} {ξ : Fin 2 → Jet τ}

theorem isSmooth_buoy (h : ExactFlow hτ ϑ ξ) (i : Fin 2) : IsSmooth (buoy τ ϑ i) := by
  unfold buoy
  split_ifs
  · exact h.smooth_ϑ.map (still τ) fun v x => still_shift v x
  · exact isSmooth_zero

theorem isSmooth_presE (h : ExactFlow hτ ϑ ξ) (i : Fin 2) :
    IsSmooth (presE lab (buoy τ ϑ) ξ 0 i) :=
  BoussinesqPlaneBlowup.isSmooth_presE h.isSmooth_buoy h.smooth (fun _ => isSmooth_zero) i

/-- The label form of the pressure gradient at a time, as a function on the plane. -/
theorem timeFun_presE (h : ExactFlow hτ ϑ ξ) (t : ℝ) (a : Plane) (i : Fin 2) :
    timeFun hτ (presE lab (buoy τ ϑ) ξ 0 i) t a =
      (if i = 1 then onPlane ϑ a else 0) - timeFun hτ (d2 (ξ i)) t a +
        (fderiv ℝ (timeFun hτ (d0 (ξ 0)) t) a (EuclideanSpace.single i 1) *
            (0 - timeFun hτ (d2 (ξ 0)) t a) +
          fderiv ℝ (timeFun hτ (d0 (ξ 1)) t) a (EuclideanSpace.single i 1) *
            (onPlane ϑ a - timeFun hτ (d2 (ξ 1)) t a)) := by
  have hb : ∀ i : Fin 2, ev (buoy τ ϑ i) (clampTime hτ t) (toLab (planeShift a)) =
      if i = 1 then onPlane ϑ a else 0 := fun i => by
    unfold buoy
    split_ifs
    exacts [rfl, ev_zero _ _]
  rw [fderiv_timeFun (h.smooth 0).d0, fderiv_timeFun (h.smooth 1).d0, dir_d0 (h.smooth 0),
    dir_d0 (h.smooth 1)]
  simp only [timeFun_eq, presE, force, Fin.sum_univ_two, ev_add, ev_sub, ev_mul, hb,
    Pi.zero_apply, add_zero, zero_ne_one, ite_false, ite_true, grad]

/-- An exact flow gives a flow on the plane in label variables. -/
theorem components (h : ExactFlow hτ ϑ ξ) :
    LabelFlowComponents τ (fun i => timeFun hτ (d0 (ξ i))) (fun i => timeFun hτ (d1 (ξ i)))
      (fun i => timeFun hτ (d2 (ξ i))) (onPlane ϑ) := by
  have s0 := fun i => (h.smooth i).d0
  have s1 := fun i => (h.smooth i).d1
  have s2 := fun i => (h.smooth i).d2
  have f0 := fun i => (h.flat i).map d0 d0_shift
  have f1 := fun i => (h.flat i).map d1 d1_shift
  have f2 := fun i => (h.flat i).map d2 d2_shift
  have hle : ∀ i, ‖ξ i‖ ≤ ∑ i, ‖ξ i‖ := fun i =>
    Finset.single_le_sum (f := fun i => ‖ξ i‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ i)
  have hD : ∀ i k, dir (lab k) (ξ i) ∈ realJets hτ := fun i k =>
    dir_mem_realJets (h.smooth i) (h.real i) _
  refine
    { init := fun i a => ?_
      contDiff₀ := fun i t _ => contDiff_infty.mp (contDiff_timeFun (s0 i) t) 2
      contDiff₁ := fun i t _ => contDiff_infty.mp (contDiff_timeFun (s1 i) t) 1
      contDiff₂ := fun i t _ => contDiff_infty.mp (contDiff_timeFun (s2 i) t) 1
      contDiff_ϑ := contDiff_infty.mp (contDiff_onPlane h.smooth_ϑ) 1
      deriv₀ := fun i t ht a => hasDerivWithinAt_timeFun (h.real i).1 ht a
      deriv₁ := fun i t ht a => hasDerivWithinAt_timeFun (h.real i).2 ht a
      deriv_fderiv := fun i k t ht a => ?_
      continuousOn₂ := fun i => (continuous_timeFun hτ _).continuousOn
      continuousOn_fderiv := fun i k => ?_
      bound := ?_
      energy := ⟨(∑ i, ‖ξ i‖) ^ 2, fun i t _ => ?_⟩
      integrable_ϑ :=
        (memLp_onPlane h.flat_ϑ (contDiff_onPlane h.smooth_ϑ).continuous).integrable_sq
      area := fun t _ a => ?_
      closed := fun t _ a => ?_ }
  · rw [timeFun, clampTime_zero, h.init i, onPlane_zero]
  · simp only [fderiv_timeFun (s0 i), fderiv_timeFun (s1 i), dir_d0 (h.smooth i),
      dir_d1 (h.smooth i)]
    exact hasDerivWithinAt_timeFun (hD i k).1 ht a
  · simp only [fderiv_timeFun (s1 i)]
    exact (continuous_timeFun hτ _).continuousOn
  · refine ⟨∑ i, (‖d1 (ξ i)‖ + ∑ k, (‖dir (lab k) (d0 (ξ i))‖ +
      ∑ l, ‖dir (lab l) (dir (lab k) (d0 (ξ i)))‖)), fun i t _ a => ?_⟩
    have p1 : ∀ i k, 0 ≤ ‖dir (lab k) (d0 (ξ i))‖ +
        ∑ l, ‖dir (lab l) (dir (lab k) (d0 (ξ i)))‖ := fun i k => by positivity
    have p2 : ‖d1 (ξ i)‖ + ∑ k, (‖dir (lab k) (d0 (ξ i))‖ +
        ∑ l, ‖dir (lab l) (dir (lab k) (d0 (ξ i)))‖) ≤ _ :=
      Finset.single_le_sum (f := fun i => ‖d1 (ξ i)‖ + ∑ k, (‖dir (lab k) (d0 (ξ i))‖ +
        ∑ l, ‖dir (lab l) (dir (lab k) (d0 (ξ i)))‖)) (fun _ _ => by positivity)
        (Finset.mem_univ i)
    refine ⟨(abs_timeFun_le hτ _ t a).trans (le_trans ?_ p2), fun k => ?_⟩
    · exact le_add_of_nonneg_right (Finset.sum_nonneg fun k _ => p1 i k)
    · have p3 : ‖dir (lab k) (d0 (ξ i))‖ + ∑ l, ‖dir (lab l) (dir (lab k) (d0 (ξ i)))‖ ≤ _ :=
        Finset.single_le_sum (f := fun k => ‖dir (lab k) (d0 (ξ i))‖ +
          ∑ l, ‖dir (lab l) (dir (lab k) (d0 (ξ i)))‖) (fun k _ => p1 i k) (Finset.mem_univ k)
      have p4 := p3.trans ((le_add_of_nonneg_left (norm_nonneg (d1 (ξ i)))).trans p2)
      simp only [fderiv_timeFun (s0 i)]
      refine ⟨(abs_timeFun_le hτ _ t a).trans (le_trans ?_ p4), fun l => ?_⟩
      · exact le_add_of_nonneg_right (by positivity)
      · rw [show (fun y => timeFun hτ (dir (lab k) (d0 (ξ i))) t y) =
          timeFun hτ (dir (lab k) (d0 (ξ i))) t from rfl, fderiv_timeFun ((s0 i).dir _)]
        refine (abs_timeFun_le hτ _ t a).trans (le_trans ?_ p4)
        exact (Finset.single_le_sum (f := fun l => ‖dir (lab l) (dir (lab k) (d0 (ξ i)))‖)
          (fun _ _ => norm_nonneg _) (Finset.mem_univ l)).trans
            (le_add_of_nonneg_left (norm_nonneg _))
  · have e0 := integral_timeFun_sq_le (hτ := hτ) (s0 i) (f0 i) ((norm_d0_le _).trans (hle i)) t
    have e1 := integral_timeFun_sq_le (hτ := hτ) (s1 i) (f1 i) ((norm_d1_le _).trans (hle i)) t
    have e2 := integral_timeFun_sq_le (hτ := hτ) (s2 i) (f2 i) ((norm_d2_le _).trans (hle i)) t
    exact ⟨e0.1, e1.1, e2.1, e0.2, e1.2, e2.2⟩
  · have hj := congrArg (fun f => ev f (clampTime hτ t) (toLab (planeShift a))) h.jac
    simp only [jacE, grad, ev_sub, ev_add, ev_mul, ev_zero] at hj
    simp only [fderiv_timeFun (s0 _), dir_d0 (h.smooth _), timeFun_eq]
    linarith
  · have hW := fun i => h.isSmooth_presE i
    have e1 : (fun a => (onPlane ϑ a - timeFun hτ (d2 (ξ 1)) t a) *
        (1 + fderiv ℝ (timeFun hτ (d0 (ξ 1)) t) a (EuclideanSpace.single 1 1)) -
        timeFun hτ (d2 (ξ 0)) t a *
          fderiv ℝ (timeFun hτ (d0 (ξ 0)) t) a (EuclideanSpace.single 1 1)) =
        timeFun hτ (presE lab (buoy τ ϑ) ξ 0 1) t := funext fun a => by
      rw [h.timeFun_presE, ite_eq_left rfl]; ring
    have e0 : (fun a => (onPlane ϑ a - timeFun hτ (d2 (ξ 1)) t a) *
        fderiv ℝ (timeFun hτ (d0 (ξ 1)) t) a (EuclideanSpace.single 0 1) -
        timeFun hτ (d2 (ξ 0)) t a *
          (1 + fderiv ℝ (timeFun hτ (d0 (ξ 0)) t) a (EuclideanSpace.single 0 1))) =
        timeFun hτ (presE lab (buoy τ ϑ) ξ 0 0) t := funext fun a => by
      rw [h.timeFun_presE, ite_eq_right zero_ne_one]; ring
    have hc := congrArg (fun f => ev f (clampTime hτ t) (toLab (planeShift a))) h.curl
    simp only [curlT, ev_sub, ev_zero] at hc
    rw [e1, e0, fderiv_timeFun (hW 1), fderiv_timeFun (hW 0), timeFun_eq, timeFun_eq]
    linarith

end ExactFlow

end TruthMines.BoussinesqPlaneBlowup
