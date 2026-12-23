import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.ContinuousMap.Compact

/-!
# The Dirichlet problem `w'' = y` on `[0, τ]` with values in a Banach space

`green y` is the solution of `w'' = y`, `w(0) = w(τ) = 0`, and `greenDeriv y` is its derivative.
Both are bounded operators on `C([0, τ]; E)`.
-/

set_option autoImplicit false

open MeasureTheory Set intervalIntegral

namespace TruthMines.BoussinesqPlaneBlowup

section Lift

variable {E : Type*} [NormedAddCommGroup E] {τ : ℝ}

/-- The time interval. -/
abbrev Time (τ : ℝ) := Icc (0 : ℝ) τ

/-- Continuous extension of a function on `[0, τ]` to the real line. -/
noncomputable def lift (hτ : 0 < τ) (y : C(Time τ, E)) : ℝ → E := IccExtend hτ.le y

theorem continuous_lift (hτ : 0 < τ) (y : C(Time τ, E)) : Continuous (lift hτ y) :=
  y.continuous.Icc_extend'

theorem lift_of_mem (hτ : 0 < τ) (y : C(Time τ, E)) {t : ℝ} (ht : t ∈ Icc 0 τ) :
    lift hτ y t = y ⟨t, ht⟩ := IccExtend_of_mem hτ.le y ht

theorem lift_coe (hτ : 0 < τ) (y : C(Time τ, E)) (t : Time τ) : lift hτ y t = y t :=
  lift_of_mem hτ y t.2

theorem norm_lift_le (hτ : 0 < τ) (y : C(Time τ, E)) (t : ℝ) : ‖lift hτ y t‖ ≤ ‖y‖ :=
  y.norm_coe_le_norm _

end Lift

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {τ : ℝ}

/-- The primitive vanishing at time zero, as a bounded operator. -/
noncomputable def primitive (hτ : 0 < τ) : C(Time τ, E) →L[ℝ] C(Time τ, E) :=
  LinearMap.mkContinuous
    { toFun := fun y => ⟨fun t => ∫ s in (0 : ℝ)..t, lift hτ y s,
        (continuous_primitive (fun a b => (continuous_lift hτ y).intervalIntegrable a b) 0).comp
          continuous_subtype_val⟩
      map_add' := fun y z => by
        ext t
        exact integral_add ((continuous_lift hτ y).intervalIntegrable _ _)
          ((continuous_lift hτ z).intervalIntegrable _ _)
      map_smul' := fun c y => by
        ext t
        exact intervalIntegral.integral_smul c (lift hτ y) }
    τ (fun y => by
      rw [ContinuousMap.norm_le _ (by positivity)]
      intro t
      have h := norm_integral_le_of_norm_le_const (a := 0) (b := (t : ℝ)) (C := ‖y‖)
        (f := lift hτ y) fun s _ => norm_lift_le hτ y s
      calc _ ≤ ‖y‖ * |(t : ℝ) - 0| := h
        _ ≤ ‖y‖ * τ := by
          gcongr; rw [sub_zero, abs_of_nonneg t.2.1]; exact t.2.2
        _ = _ := mul_comm _ _)

theorem primitive_apply (hτ : 0 < τ) (y : C(Time τ, E)) (t : Time τ) :
    primitive hτ y t = ∫ s in (0 : ℝ)..t, lift hτ y s := rfl

theorem norm_primitive_apply_le (hτ : 0 < τ) (y : C(Time τ, E)) :
    ‖primitive hτ y‖ ≤ τ * ‖y‖ :=
  (primitive (E := E) hτ).le_of_opNorm_le (LinearMap.mkContinuous_norm_le _ hτ.le _) y

/-- The function `t ↦ (t / τ) • c`. -/
noncomputable def ramp (hτ : 0 < τ) : E →L[ℝ] C(Time τ, E) :=
  LinearMap.mkContinuous
    { toFun := fun c => ⟨fun t => ((t : ℝ) / τ) • c, by fun_prop⟩
      map_add' := fun c d => by ext t; exact smul_add _ _ _
      map_smul' := fun a c => by ext t; exact smul_comm _ _ _ }
    1 (fun c => by
      rw [ContinuousMap.norm_le _ (by positivity)]
      intro t
      have h1 : |(t : ℝ) / τ| ≤ 1 := by
        rw [abs_of_nonneg (div_nonneg t.2.1 hτ.le)]; exact (div_le_one hτ).mpr t.2.2
      calc ‖((t : ℝ) / τ) • c‖ = |(t : ℝ) / τ| * ‖c‖ := norm_smul _ _
        _ ≤ 1 * ‖c‖ := by gcongr)

theorem norm_ramp_apply_le (hτ : 0 < τ) (c : E) : ‖ramp hτ c‖ ≤ 1 * ‖c‖ :=
  (ramp (E := E) hτ).le_of_opNorm_le (LinearMap.mkContinuous_norm_le _ zero_le_one _) c

/-- Constant functions of time. -/
noncomputable def constTime (τ : ℝ) : E →L[ℝ] C(Time τ, E) :=
  LinearMap.mkContinuous
    { toFun := fun c => ContinuousMap.const _ c
      map_add' := fun c d => by ext t; rfl
      map_smul' := fun a c => by ext t; rfl }
    1 (fun c => by
      rw [ContinuousMap.norm_le _ (by positivity)]
      intro t; rw [one_mul]; exact le_rfl)

theorem norm_constTime_apply_le (τ : ℝ) (c : E) : ‖constTime τ c‖ ≤ 1 * ‖c‖ :=
  (constTime (E := E) τ).le_of_opNorm_le (LinearMap.mkContinuous_norm_le _ zero_le_one _) c

/-- The final time. -/
def finalTime (hτ : 0 < τ) : Time τ := ⟨τ, hτ.le, le_rfl⟩

/-- The initial time. -/
def initialTime (hτ : 0 < τ) : Time τ := ⟨0, le_rfl, hτ.le⟩

/-- Twice the primitive, evaluated at the final time. -/
noncomputable def endValue (hτ : 0 < τ) : C(Time τ, E) →L[ℝ] E :=
  (ContinuousMap.evalCLM ℝ (finalTime hτ)).comp ((primitive hτ).comp (primitive hτ))

/-- The solution of `w'' = y`, `w(0) = w(τ) = 0`. -/
noncomputable def green (hτ : 0 < τ) : C(Time τ, E) →L[ℝ] C(Time τ, E) :=
  (primitive hτ).comp (primitive hτ) - (ramp hτ).comp (endValue hτ)

/-- The derivative of `green y`. -/
noncomputable def greenDeriv (hτ : 0 < τ) : C(Time τ, E) →L[ℝ] C(Time τ, E) :=
  primitive hτ - (constTime τ).comp (τ⁻¹ • endValue hτ)

theorem norm_endValue_apply_le (hτ : 0 < τ) (y : C(Time τ, E)) :
    ‖endValue hτ y‖ ≤ τ ^ 2 * ‖y‖ := by
  have h1 := norm_primitive_apply_le hτ y
  have h2 := norm_primitive_apply_le hτ (primitive hτ y)
  calc _ ≤ ‖primitive hτ (primitive hτ y)‖ := ContinuousMap.norm_coe_le_norm _ _
    _ ≤ τ * (τ * ‖y‖) := h2.trans (by gcongr)
    _ = _ := by ring

theorem norm_green_apply_le (hτ : 0 < τ) (y : C(Time τ, E)) : ‖green hτ y‖ ≤ 2 * τ ^ 2 * ‖y‖ := by
  have h1 := norm_primitive_apply_le hτ y
  have h2 := norm_primitive_apply_le hτ (primitive hτ y)
  have h3 := norm_endValue_apply_le hτ y
  have h4 := norm_ramp_apply_le hτ (endValue hτ y)
  calc ‖green hτ y‖ ≤ ‖primitive hτ (primitive hτ y)‖ + ‖ramp hτ (endValue hτ y)‖ := norm_sub_le _ _
    _ ≤ τ * (τ * ‖y‖) + τ ^ 2 * ‖y‖ := by
        refine add_le_add (h2.trans (by gcongr)) (h4.trans ?_)
        rw [one_mul]; exact h3
    _ = _ := by ring

theorem norm_greenDeriv_apply_le (hτ : 0 < τ) (y : C(Time τ, E)) :
    ‖greenDeriv hτ y‖ ≤ 2 * τ * ‖y‖ := by
  have h1 := norm_primitive_apply_le hτ y
  have h3 := norm_endValue_apply_le hτ y
  have h4 := norm_constTime_apply_le τ (τ⁻¹ • endValue hτ y)
  calc ‖greenDeriv hτ y‖ ≤ ‖primitive hτ y‖ + ‖constTime τ (τ⁻¹ • endValue hτ y)‖ := norm_sub_le _ _
    _ ≤ τ * ‖y‖ + τ⁻¹ * (τ ^ 2 * ‖y‖) := by
        refine add_le_add h1 (h4.trans ?_)
        rw [one_mul, norm_smul, Real.norm_of_nonneg (by positivity)]
        gcongr
    _ = _ := by field_simp; ring

variable [CompleteSpace E] [CompleteSpace F]

/-- Genuine derivative of a function given on `[0, τ]`. -/
def IsTimeDeriv (hτ : 0 < τ) (u v : C(Time τ, E)) : Prop :=
  ∀ t ∈ Icc (0 : ℝ) τ, HasDerivWithinAt (lift hτ u) (lift hτ v t) (Icc 0 τ) t

omit [CompleteSpace E] in
theorem lift_primitive (hτ : 0 < τ) (y : C(Time τ, E)) {t : ℝ} (ht : t ∈ Icc 0 τ) :
    lift hτ (primitive hτ y) t = ∫ s in (0 : ℝ)..t, lift hτ y s := lift_of_mem hτ _ ht

theorem isTimeDeriv_primitive (hτ : 0 < τ) (y : C(Time τ, E)) :
    IsTimeDeriv hτ (primitive hτ y) y := fun t ht =>
  (((continuous_lift hτ y).integral_hasStrictDerivAt 0 t).hasDerivAt.hasDerivWithinAt).congr
    (fun s hs => lift_primitive hτ y hs) (lift_primitive hτ y ht)

omit [CompleteSpace E] in
theorem IsTimeDeriv.sub {hτ : 0 < τ} {u u' v v' : C(Time τ, E)} (hu : IsTimeDeriv hτ u u')
    (hv : IsTimeDeriv hτ v v') : IsTimeDeriv hτ (u - v) (u' - v') := fun t ht =>
  (hu t ht).sub (hv t ht)

omit [CompleteSpace E] in
theorem IsTimeDeriv.add {hτ : 0 < τ} {u u' v v' : C(Time τ, E)} (hu : IsTimeDeriv hτ u u')
    (hv : IsTimeDeriv hτ v v') : IsTimeDeriv hτ (u + v) (u' + v') := fun t ht =>
  (hu t ht).add (hv t ht)

omit [CompleteSpace E] in
theorem isTimeDeriv_ramp (hτ : 0 < τ) (c : E) :
    IsTimeDeriv hτ (ramp hτ c) (constTime τ (τ⁻¹ • c)) := by
  intro t ht
  have h1 : HasDerivWithinAt (fun s : ℝ => (s / τ) • c) (τ⁻¹ • c) (Icc 0 τ) t := by
    have h2 : HasDerivAt (fun s : ℝ => s / τ) τ⁻¹ t := by
      simpa [div_eq_mul_inv] using (hasDerivAt_id t).mul_const τ⁻¹
    exact (h2.smul_const c).hasDerivWithinAt
  rw [lift_of_mem hτ _ ht]
  exact h1.congr (fun s hs => lift_of_mem hτ _ hs) (lift_of_mem hτ _ ht)

theorem isTimeDeriv_green (hτ : 0 < τ) (y : C(Time τ, E)) :
    IsTimeDeriv hτ (green hτ y) (greenDeriv hτ y) :=
  (isTimeDeriv_primitive hτ (primitive hτ y)).sub (isTimeDeriv_ramp hτ (endValue hτ y))

omit [CompleteSpace E] in
theorem isTimeDeriv_constTime (hτ : 0 < τ) (c : E) : IsTimeDeriv hτ (constTime τ c) 0 := by
  intro t ht
  have h : lift hτ (0 : C(Time τ, E)) t = 0 := lift_of_mem hτ _ ht
  rw [h]
  exact (hasDerivWithinAt_const t (Icc 0 τ) c).congr (fun s hs => lift_of_mem hτ _ hs)
    (lift_of_mem hτ _ ht)

theorem isTimeDeriv_greenDeriv (hτ : 0 < τ) (y : C(Time τ, E)) :
    IsTimeDeriv hτ (greenDeriv hτ y) y := by
  have h := (isTimeDeriv_primitive hτ y).sub (isTimeDeriv_constTime hτ (τ⁻¹ • endValue hτ y))
  rwa [sub_zero] at h

omit [CompleteSpace E] in
theorem green_initial (hτ : 0 < τ) (y : C(Time τ, E)) : green hτ y (initialTime hτ) = 0 := by
  change (∫ s in (0 : ℝ)..0, lift hτ (primitive hτ y) s) - ((0 : ℝ) / τ) • endValue hτ y = 0
  simp

omit [CompleteSpace E] in
theorem green_final (hτ : 0 < τ) (y : C(Time τ, E)) : green hτ y (finalTime hτ) = 0 := by
  change endValue hτ y - (τ / τ) • endValue hτ y = 0
  rw [div_self hτ.ne', one_smul, sub_self]

/-- Apply a bounded linear map at every time. -/
noncomputable abbrev mapTime (τ : ℝ) (A : E →L[ℝ] F) : C(Time τ, E) →L[ℝ] C(Time τ, F) :=
  A.compLeftContinuous ℝ (Time τ)

theorem mapTime_primitive (hτ : 0 < τ) (A : E →L[ℝ] F) (y : C(Time τ, E)) :
    mapTime τ A (primitive hτ y) = primitive hτ (mapTime τ A y) := by
  ext t
  exact (A.intervalIntegral_comp_comm ((continuous_lift hτ y).intervalIntegrable 0 (t : ℝ))).symm

theorem mapTime_endValue (hτ : 0 < τ) (A : E →L[ℝ] F) (y : C(Time τ, E)) :
    A (endValue hτ y) = endValue hτ (mapTime τ A y) := by
  have h : mapTime τ A (primitive hτ (primitive hτ y)) =
      primitive hτ (primitive hτ (mapTime τ A y)) := by
    rw [mapTime_primitive, mapTime_primitive]
  exact congrArg (fun u : C(Time τ, F) => u (finalTime hτ)) h

theorem mapTime_green (hτ : 0 < τ) (A : E →L[ℝ] F) (y : C(Time τ, E)) :
    mapTime τ A (green hτ y) = green hτ (mapTime τ A y) := by
  have h1 : mapTime τ A (ramp hτ (endValue hτ y)) = ramp hτ (endValue hτ (mapTime τ A y)) := by
    ext t
    rw [← mapTime_endValue]
    exact A.map_smul ((t : ℝ) / τ) (endValue hτ y)
  change mapTime τ A (primitive hτ (primitive hτ y) - ramp hτ (endValue hτ y)) = _
  rw [map_sub, h1, mapTime_primitive, mapTime_primitive]
  rfl

theorem mapTime_greenDeriv (hτ : 0 < τ) (A : E →L[ℝ] F) (y : C(Time τ, E)) :
    mapTime τ A (greenDeriv hτ y) = greenDeriv hτ (mapTime τ A y) := by
  have h1 : mapTime τ A (constTime τ (τ⁻¹ • endValue hτ y)) =
      constTime τ (τ⁻¹ • endValue hτ (mapTime τ A y)) := by
    ext t
    rw [← mapTime_endValue]
    exact A.map_smul τ⁻¹ (endValue hτ y)
  change mapTime τ A (primitive hτ y - constTime τ (τ⁻¹ • endValue hτ y)) = _
  rw [map_sub, h1, mapTime_primitive]
  rfl

end TruthMines.BoussinesqPlaneBlowup
