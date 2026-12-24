import TruthMines.BoussinesqPlaneBlowup.LabelFlowComponents
import TruthMines.BoussinesqPlaneBlowup.StageData

/-!
# Fields that do not depend on the phase, as functions on the plane

A smooth field that does not depend on the phase gives a smooth function on the plane. The partial
derivatives of the function are the derivatives of the field, and both have the same square
integral. So all iterated derivatives of the function are bounded and square integrable.
-/

set_option autoImplicit false

open MeasureTheory Set Filter
open scoped ENNReal NNReal ContDiff Topology

namespace TruthMines.BoussinesqPlaneBlowup

/-- Iterated derivatives of order `n + 1` are controlled by those of order `n` of the partial
derivatives. -/
theorem limit_iteratedFDeriv_succ_le {V F ι : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [Fintype ι] {u : V → F} {u' : ι → V → F}
    (L : ι → F →L[ℝ] V →L[ℝ] F) (hL : ∀ i, ‖L i‖ ≤ 1) (hu' : ∀ i, ContDiff ℝ (∞ : ℕ∞ω) (u' i))
    (h : ∀ v, fderiv ℝ u v = ∑ i, L i (u' i v)) (n : ℕ) (v : V) :
    ‖iteratedFDeriv ℝ (n + 1) u v‖ ≤ ∑ i, ‖iteratedFDeriv ℝ n (u' i) v‖ := by
  have h1 : fderiv ℝ u = fun v => ∑ i, (L i ∘ u' i) v := funext h
  have hn : ((n : ℕ∞) : ℕ∞ω) ≤ (∞ : ℕ∞ω) := by exact_mod_cast le_top
  rw [← norm_iteratedFDeriv_fderiv, h1, iteratedFDeriv_fun_sum_apply fun i _ =>
    ((L i).contDiff.comp ((hu' i).of_le hn)).contDiffAt]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  refine ((L i).norm_iteratedFDeriv_comp_left (hu' i).contDiffAt hn).trans ?_
  exact mul_le_of_le_one_left (norm_nonneg _) (hL i)

/-- The translation of the labels that belongs to a vector of the plane. -/
noncomputable def planeShift : Plane →L[ℝ] Shifts :=
  (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).prod
    ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).prod (0 : Plane →L[ℝ] ℝ))

theorem planeShift_apply (a : Plane) : planeShift a = (a 0, a 1, 0) := rfl

theorem planeShift_single (k : Fin 2) : planeShift (EuclideanSpace.single k 1) = lab k := by
  rw [planeShift_apply]; fin_cases k <;> simp [lab, ax]

/-- The value of a field at the origin of the labels. -/
noncomputable def atOrigin : WaveField →L[ℝ] ℝ :=
  (BoundedContinuousFunction.evalCLM ℝ (0 : Lab)).comp WaveField.bc

/-- The function on the plane given by a field at the phase zero. -/
noncomputable def onPlane (f : WaveField) (a : Plane) : ℝ := WaveField.bc f (toLab (planeShift a))

theorem onPlane_eq (f : WaveField) (a : Plane) :
    onPlane f a = atOrigin (orb f (planeShift a)) := by
  change _ = WaveField.bc f (0 + toLab (planeShift a))
  rw [zero_add]; rfl

theorem onPlane_origin (f : WaveField) : onPlane f 0 = WaveField.bc f 0 := by
  rw [onPlane, map_zero, map_zero]

theorem onPlane_add (f g : WaveField) (a : Plane) : onPlane (f + g) a = onPlane f a + onPlane g a :=
  bc_add_apply f g _

theorem onPlane_sub (f g : WaveField) (a : Plane) :
    onPlane (f - g) a = onPlane f a - onPlane g a := by
  rw [onPlane, map_sub, BoundedContinuousFunction.sub_apply]; rfl

theorem onPlane_zero (a : Plane) : onPlane 0 a = 0 := by rw [onPlane, map_zero]; rfl

theorem abs_onPlane_le (f : WaveField) (a : Plane) : |onPlane f a| ≤ ‖f‖ :=
  WaveField.abs_apply_le f _

theorem continuous_onPlane : Continuous fun p : WaveField × Plane => onPlane p.1 p.2 :=
  (WaveField.bc.continuous.comp continuous_fst).eval
    (continuous_toLab.comp (planeShift.continuous.comp continuous_snd))

section Smooth

variable {f : WaveField}

theorem contDiff_onPlane (hf : IsSmooth f) : ContDiff ℝ ∞ (onPlane f) := by
  rw [show onPlane f = fun a => atOrigin (orb f (planeShift a)) from funext (onPlane_eq f)]
  exact atOrigin.contDiff.comp (ContDiff.comp (g := orb f) hf planeShift.contDiff)

/-- Derivatives of the function are given by derivatives of the field. -/
theorem fderiv_onPlane (hf : IsSmooth f) (a b : Plane) :
    fderiv ℝ (onPlane f) a b = onPlane (dir (planeShift b) f) a := by
  have h : HasFDerivAt (onPlane f)
      (atOrigin.comp ((fderiv ℝ (orb f) (planeShift a)).comp planeShift)) a := by
    rw [show onPlane f = fun a => atOrigin (orb f (planeShift a)) from funext (onPlane_eq f)]
    exact atOrigin.hasFDerivAt.comp a
      ((hf.hasFDerivAt (planeShift a)).comp a planeShift.hasFDerivAt)
  rw [h.fderiv, onPlane_eq, hf.orb_dir]; rfl

theorem fderiv_onPlane_single (hf : IsSmooth f) (a : Plane) (k : Fin 2) :
    fderiv ℝ (onPlane f) a (EuclideanSpace.single k 1) = onPlane (dir (lab k) f) a := by
  rw [fderiv_onPlane hf, planeShift_single]

/-- A bound of the gradient by the partial derivatives. -/
theorem norm_fderiv_onPlane_le (hf : IsSmooth f) {M : ℝ} (hM : ∀ k, ‖dir (lab k) f‖ ≤ M)
    (a : Plane) : ‖fderiv ℝ (onPlane f) a‖ ≤ 2 * M := by
  refine (labelFlow_opNorm_le _).trans ?_
  rw [fderiv_onPlane_single hf, fderiv_onPlane_single hf, Real.norm_eq_abs, Real.norm_eq_abs]
  linarith [(abs_onPlane_le (dir (lab 0) f) a).trans (hM 0),
    (abs_onPlane_le (dir (lab 1) f) a).trans (hM 1)]

end Smooth

section Measure

/-- The projection of the labels to the plane. -/
noncomputable def planeOf (x : Lab) : Plane := WithLp.toLp 2 ![x.1, x.2.1]

/-- The projection to the plane preserves the measure, because the circle has measure one. -/
theorem measurePreserving_planeOf : MeasurePreserving planeOf volume volume := by
  have h1 : MeasurePreserving (Prod.fst : ℝ × UnitAddCircle → ℝ) volume volume :=
    measurePreserving_fst
  have h2 : MeasurePreserving (Prod.map id Prod.fst : ℝ × ℝ × UnitAddCircle → ℝ × ℝ)
      volume volume := (MeasurePreserving.id volume).prod h1
  exact (PiLp.volume_preserving_toLp (Fin 2)).comp
    ((volume_preserving_finTwoArrow ℝ).symm.comp h2)

variable {f : WaveField}

theorem onPlane_planeOf (hf : Flat f) (x : Lab) : onPlane f (planeOf x) = WaveField.bc f x := by
  obtain ⟨x₁, x₂, z⟩ := x
  obtain ⟨s, rfl⟩ := QuotientAddGroup.mk_surjective z
  have h1 : ((x₁, x₂, QuotientAddGroup.mk s) : Lab) =
      toLab (planeShift (planeOf (x₁, x₂, QuotientAddGroup.mk s))) + toLab (0, 0, s) := by
    rw [← map_add, planeShift_apply]
    simp only [planeOf, Matrix.cons_val_zero, Matrix.cons_val_one, Prod.mk_add_mk, add_zero,
      zero_add]
    rfl
  rw [onPlane]
  conv_rhs => rw [h1, ← WaveField.bc_shift_apply, hf s]

theorem memLp_onPlane (hf : Flat f) (hc : Continuous (onPlane f)) :
    MemLp (onPlane f) 2 volume := by
  rw [← measurePreserving_planeOf.map_eq, memLp_map_measure_iff hc.aestronglyMeasurable
    measurePreserving_planeOf.aemeasurable]
  exact (memLp_bc f).ae_eq (Eventually.of_forall fun x => (onPlane_planeOf hf x).symm)

theorem integral_onPlane_sq_le (hf : Flat f) (hc : Continuous (onPlane f)) :
    ∫ a, onPlane f a ^ 2 ≤ ‖f‖ ^ 2 := by
  have h1 : ∫ a, onPlane f a ^ 2 = ∫ x, WaveField.bc f x ^ 2 := by
    rw [← measurePreserving_planeOf.map_eq, integral_map (f := fun a => onPlane f a ^ 2)
      measurePreserving_planeOf.aemeasurable (hc.pow 2).aestronglyMeasurable]
    simp only [onPlane_planeOf hf]
  have h2 : ∫ x, WaveField.bc f x ^ 2 = ‖WaveField.l2 f‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [WaveField.l2_ae f] with x hx
    rw [hx]; simp [sq]
  rw [h1, h2]
  exact pow_le_pow_left₀ (norm_nonneg _) (WaveField.norm_l2_le f) 2

/-- All iterated derivatives are square integrable and bounded. -/
theorem iteratedFDeriv_onPlane (n : ℕ) (hf : IsSmooth f) (hflat : Flat f) :
    MemLp (iteratedFDeriv ℝ n (onPlane f)) 2 volume ∧
      ∃ C, ∀ a, ‖iteratedFDeriv ℝ n (onPlane f) a‖ ≤ C := by
  induction n generalizing f with
  | zero =>
    have hc := (contDiff_onPlane hf).continuous
    refine ⟨(memLp_onPlane hflat hc).of_le
      ((contDiff_onPlane hf).continuous_iteratedFDeriv (by simp)).aestronglyMeasurable
      (Eventually.of_forall fun a => (norm_iteratedFDeriv_zero).le), ‖f‖, fun a => ?_⟩
    rw [norm_iteratedFDeriv_zero]; exact abs_onPlane_le f a
  | succ n ih =>
    have hk := fun k : Fin 2 => ih (hf.dir (lab k)) (hflat.dir hf (lab k))
    choose C hC using fun k => (hk k).2
    have hle : ∀ a, ‖iteratedFDeriv ℝ (n + 1) (onPlane f) a‖ ≤
        ∑ k, ‖iteratedFDeriv ℝ n (onPlane (dir (lab k) f)) a‖ := by
      refine limit_iteratedFDeriv_succ_le
        (fun k => ContinuousLinearMap.smulRightL ℝ Plane ℝ (EuclideanSpace.proj k)) (fun k => ?_)
        (fun k => contDiff_onPlane (hf.dir _)) (fun a => ?_) n
      · refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun c => ?_
        refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w => ?_
        change ‖w k • c‖ ≤ _
        rw [norm_smul, one_mul, mul_comm]
        gcongr; exact PiLp.norm_apply_le w k
      · rw [Fin.sum_univ_two, ← fderiv_onPlane_single hf, ← fderiv_onPlane_single hf]
        exact labelFlow_clm_eq _
    refine ⟨MemLp.of_le (memLp_finsetSum Finset.univ fun k _ => (hk k).1.norm)
      ((contDiff_onPlane hf).continuous_iteratedFDeriv
        (by exact_mod_cast le_top)).aestronglyMeasurable
      (Eventually.of_forall fun a => (hle a).trans (le_abs_self _)), ∑ k, C k, fun a =>
        (hle a).trans (Finset.sum_le_sum fun k _ => hC k a)⟩

end Measure

end TruthMines.BoussinesqPlaneBlowup
