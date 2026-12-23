module

public import TruthMines.NoSlipInviscidLimit.Domain
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Integrability of the quadratic terms

Products of square-integrable fields and quadratic forms with continuous coefficients are
integrable, on the domain and on space-time.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter Topology
open scoped ContDiff RealInnerProductSpace

namespace TruthMines.NoSlipInviscidLimit

section General

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

theorem integrable_norm_sq {F : Type*} [NormedAddCommGroup F] {f : X → F} (hf : MemLp f 2 μ) :
    Integrable (fun x => ‖f x‖ ^ 2) μ := hf.norm.integrable_sq

theorem integrable_inner {f g : X → Plane} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    Integrable (fun x => ⟪f x, g x⟫) μ := by
  refine Integrable.mono' ((integrable_norm_sq hf).add (integrable_norm_sq hg))
    (hf.aestronglyMeasurable.inner hg.aestronglyMeasurable) (Eventually.of_forall fun x => ?_)
  have h1 := norm_inner_le_norm (𝕜 := ℝ) (f x) (g x)
  simp only [Pi.add_apply]
  nlinarith [sq_nonneg (‖f x‖ - ‖g x‖), sq_nonneg ‖f x‖, sq_nonneg ‖g x‖]

theorem memLp_apply_unit {G : X → Plane →L[ℝ] Plane} (hG : MemLp G 2 μ) (i : Fin 2) :
    MemLp (fun x => G x (unit i)) 2 μ :=
  (ContinuousLinearMap.apply ℝ Plane (unit i)).comp_memLp' hG

theorem integrable_frob {G W : X → Plane →L[ℝ] Plane} (hG : MemLp G 2 μ) (hW : MemLp W 2 μ) :
    Integrable (fun x => frob (G x) (W x)) μ := by
  unfold frob
  exact integrable_finsetSum _ fun i _ =>
    integrable_inner (memLp_apply_unit hG i) (memLp_apply_unit hW i)

/-- A weighted Cauchy-Schwarz inequality for integrals. -/
theorem abs_integral_inner_le {f g : X → Plane} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) {c : ℝ}
    (hc : 0 < c) :
    2 * |∫ x, ⟪f x, g x⟫ ∂μ| ≤ c * (∫ x, ‖f x‖ ^ 2 ∂μ) + c⁻¹ * ∫ x, ‖g x‖ ^ 2 ∂μ := by
  have h1 : ∀ x, 2 * |⟪f x, g x⟫| ≤ c * ‖f x‖ ^ 2 + c⁻¹ * ‖g x‖ ^ 2 := by
    intro x
    have h2 := abs_real_inner_le_norm (f x) (g x)
    have h3 : 2 * (‖f x‖ * ‖g x‖) ≤ c * ‖f x‖ ^ 2 + c⁻¹ * ‖g x‖ ^ 2 := by
      have h4 : c * ‖f x‖ ^ 2 + c⁻¹ * ‖g x‖ ^ 2 - 2 * (‖f x‖ * ‖g x‖) =
          c⁻¹ * (c * ‖f x‖ - ‖g x‖) ^ 2 := by
        field_simp
        ring
      have h5 : 0 ≤ c⁻¹ * (c * ‖f x‖ - ‖g x‖) ^ 2 := by positivity
      linarith
    linarith
  calc 2 * |∫ x, ⟪f x, g x⟫ ∂μ| ≤ 2 * ∫ x, |⟪f x, g x⟫| ∂μ := by
        gcongr
        exact abs_integral_le_integral_abs
    _ = ∫ x, 2 * |⟪f x, g x⟫| ∂μ := (integral_const_mul _ _).symm
    _ ≤ ∫ x, (c * ‖f x‖ ^ 2 + c⁻¹ * ‖g x‖ ^ 2) ∂μ :=
        integral_mono ((integrable_inner hf hg).abs.const_mul 2)
          (((integrable_norm_sq hf).const_mul c).add ((integrable_norm_sq hg).const_mul c⁻¹)) h1
    _ = _ := by
        rw [integral_add ((integrable_norm_sq hf).const_mul c)
          ((integrable_norm_sq hg).const_mul c⁻¹), integral_const_mul, integral_const_mul]

/-- The weighted inequality for the Frobenius product. -/
theorem two_mul_abs_frob_le (A B : Plane →L[ℝ] Plane) {c : ℝ} (hc : 0 < c) :
    2 * |frob A B| ≤ c * frob A A + c⁻¹ * frob B B := by
  have h1 : ∀ a b : Plane, 2 * |⟪a, b⟫| ≤ c * ⟪a, a⟫ + c⁻¹ * ⟪b, b⟫ := by
    intro a b
    have h2 := abs_real_inner_le_norm a b
    have h4 : c * ‖a‖ ^ 2 + c⁻¹ * ‖b‖ ^ 2 - 2 * (‖a‖ * ‖b‖) = c⁻¹ * (c * ‖a‖ - ‖b‖) ^ 2 := by
      field_simp
      ring
    have h5 : 0 ≤ c⁻¹ * (c * ‖a‖ - ‖b‖) ^ 2 := by positivity
    rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
    linarith
  simp only [frob, Fin.sum_univ_two]
  have h0 := h1 (A (unit 0)) (B (unit 0))
  have h2 := h1 (A (unit 1)) (B (unit 1))
  have h3 := abs_add_le ⟪A (unit 0), B (unit 0)⟫ ⟪A (unit 1), B (unit 1)⟫
  linarith

end General

section Continuous

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
  {μ : Measure X} [IsFiniteMeasure μ] {K : Set X}

theorem memLp_two_of_continuous {F : Type*} [NormedAddCommGroup F]
    [SecondCountableTopologyEither X F] (hK : IsCompact K) (hμ : ∀ᵐ x ∂μ, x ∈ K) {g : X → F}
    (hg : Continuous g) : MemLp g 2 μ := by
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hg.continuousOn
  exact MemLp.of_bound hg.aestronglyMeasurable C (hμ.mono fun x hx => hC x hx)

omit [IsFiniteMeasure μ] in
theorem memLp_two_of_continuous_apply [SecondCountableTopologyEither X (Plane →L[ℝ] Plane)]
    (hK : IsCompact K) (hμ : ∀ᵐ x ∂μ, x ∈ K) {A : X → Plane →L[ℝ] Plane} (hA : Continuous A)
    {f : X → Plane} (hf : MemLp f 2 μ) : MemLp (fun x => A x (f x)) 2 μ := by
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hA.continuousOn
  refine MemLp.of_le_mul (c := C) hf ?_ (hμ.mono fun x hx => ?_)
  · exact (ContinuousLinearMap.id ℝ (Plane →L[ℝ] Plane)).aestronglyMeasurable_comp₂
      hA.aestronglyMeasurable hf.aestronglyMeasurable
  · exact ((A x).le_opNorm _).trans (by gcongr; exact hC x hx)

end Continuous

section SpaceTime

variable (Ω : SmoothDomain) (T : ℝ)

theorem spaceTime_eq : spaceTime Ω T =
    ((volume : Measure ℝ).prod (volume : Measure Plane)).restrict (Icc 0 T ×ˢ Ω.carrier) :=
  Measure.prod_restrict _ _

instance isFiniteMeasure_spaceTime : IsFiniteMeasure (spaceTime Ω T) := by
  unfold spaceTime
  infer_instance

theorem ae_mem_spaceTime : ∀ᵐ z ∂(spaceTime Ω T), z ∈ Icc 0 T ×ˢ closure Ω.carrier := by
  rw [spaceTime_eq]
  exact ae_restrict_of_forall_mem (measurableSet_Icc.prod Ω.measurableSet_carrier)
    fun z hz => ⟨hz.1, subset_closure hz.2⟩

theorem ae_mem_carrier : ∀ᵐ x ∂(volume.restrict Ω.carrier), x ∈ closure Ω.carrier :=
  ae_restrict_of_forall_mem Ω.measurableSet_carrier fun _ hx => subset_closure hx

theorem memLp_spaceTime_of_continuous {F : Type*} [NormedAddCommGroup F]
    [SecondCountableTopologyEither (ℝ × Plane) F] {g : ℝ × Plane → F} (hg : Continuous g) :
    MemLp g 2 (spaceTime Ω T) :=
  memLp_two_of_continuous (isCompact_Icc.prod Ω.isCompact_closure) (ae_mem_spaceTime Ω T) hg

theorem memLp_carrier_of_continuous {F : Type*} [NormedAddCommGroup F]
    [SecondCountableTopologyEither Plane F] {g : Plane → F} (hg : Continuous g) :
    MemLp g 2 (volume.restrict Ω.carrier) :=
  memLp_two_of_continuous Ω.isCompact_closure (ae_mem_carrier Ω) hg

variable {Ω T}

/-- Integrals over the domain of integrable functions on space-time are integrable in time. -/
theorem intervalIntegrable_of_spaceTime {g : ℝ → Plane → ℝ}
    (hg : Integrable (fun z : ℝ × Plane => g z.1 z.2) (spaceTime Ω T)) {t : ℝ}
    (ht : t ∈ Icc 0 T) :
    IntervalIntegrable (fun s => ∫ x in Ω.carrier, g s x) volume 0 t := by
  have h : IntegrableOn (fun s => ∫ x in Ω.carrier, g s x) (Icc 0 T) volume :=
    hg.integral_prod_left
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le ht.1]
  exact h.mono_set (Icc_subset_Icc_right ht.2)

end SpaceTime

end TruthMines.NoSlipInviscidLimit
