import TruthMines.BoussinesqPlaneBlowup.ImproveMean
import TruthMines.BoussinesqPlaneBlowup.TimeEnergy
import Mathlib.Data.Set.Finite.List
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Square integrable majorants

The integral over time and phase of the absolute value of a field is a bounded and square integrable
function of the labels. At each time the field and its derivative in the phase control the values at
all phases.
-/

set_option autoImplicit false

open MeasureTheory Set
open scoped ENNReal NNReal BoundedContinuousFunction

namespace TruthMines.BoussinesqPlaneBlowup

/-- A nonnegative function of the labels that is bounded and square integrable, with bounds of size
`M`. -/
structure ImproveMajorant (g : ℝ × ℝ → ℝ) (M : ℝ) : Prop where
  measurable : Measurable g
  nonneg : ∀ a, 0 ≤ g a
  le : ∀ a, g a ≤ M
  integrable : Integrable fun a => g a ^ 2
  integral_le : ∫ a, g a ^ 2 ≤ M

namespace ImproveMajorant

variable {g h : ℝ × ℝ → ℝ} {M M' : ℝ}

theorem mono (hg : ImproveMajorant g M) (h : M ≤ M') : ImproveMajorant g M' :=
  ⟨hg.measurable, hg.nonneg, fun a => (hg.le a).trans h, hg.integrable, hg.integral_le.trans h⟩

theorem zero : ImproveMajorant (fun _ => 0) 0 :=
  ⟨measurable_const, fun _ => le_rfl, fun _ => le_rfl, by simp, by simp⟩

theorem add (hg : ImproveMajorant g M) (hh : ImproveMajorant h M') :
    ImproveMajorant (fun a => g a + h a) (2 * M + 2 * M') := by
  have hM : 0 ≤ M := (hg.nonneg 0).trans (hg.le 0)
  have hM' : 0 ≤ M' := (hh.nonneg 0).trans (hh.le 0)
  have h1 : ∀ a, (g a + h a) ^ 2 ≤ 2 * g a ^ 2 + 2 * h a ^ 2 := fun a => by
    nlinarith [sq_nonneg (g a - h a)]
  have h2 : Integrable fun a => 2 * g a ^ 2 + 2 * h a ^ 2 :=
    (hg.integrable.const_mul 2).add (hh.integrable.const_mul 2)
  have h3 : Integrable fun a => (g a + h a) ^ 2 := by
    refine h2.mono' ((hg.measurable.add hh.measurable).pow_const 2).aestronglyMeasurable
      (Filter.Eventually.of_forall fun a => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]; exact h1 a
  refine ⟨hg.measurable.add hh.measurable, fun a => add_nonneg (hg.nonneg a) (hh.nonneg a),
    fun a => by linarith [hg.le a, hh.le a], h3, ?_⟩
  refine (integral_mono h3 h2 h1).trans ?_
  rw [integral_add (hg.integrable.const_mul 2) (hh.integrable.const_mul 2), integral_const_mul,
    integral_const_mul]
  linarith [hg.integral_le, hh.integral_le]

theorem sum {ι : Type*} (s : Finset ι) {f : ι → ℝ × ℝ → ℝ} (hM : 0 ≤ M)
    (h : ∀ i ∈ s, ImproveMajorant (f i) M) :
    ImproveMajorant (fun a => ∑ i ∈ s, f i a) (4 ^ s.card * M) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using zero.mono hM
  | insert i s hi ih =>
    have h1 := (h i (Finset.mem_insert_self i s)).add
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))
    have h2 : (fun a => ∑ j ∈ insert i s, f j a) = fun a => f i a + ∑ j ∈ s, f j a :=
      funext fun a => Finset.sum_insert hi
    rw [h2, Finset.card_insert_of_notMem hi]
    refine h1.mono ?_
    have h3 : (1 : ℝ) ≤ 4 ^ s.card := one_le_pow₀ (by norm_num)
    rw [pow_succ]
    nlinarith [mul_le_mul_of_nonneg_right h3 hM]

end ImproveMajorant

namespace Improve

variable {τ : ℝ} (hτ : 0 < τ)

theorem continuous_ev (y : TF τ) : Continuous fun p : Time τ × Lab => ev y p.1 p.2 := by
  have h1 : Continuous fun t : Time τ => WaveField.bc (atTime t y) :=
    WaveField.bc.continuous.comp y.toC.continuous
  exact continuous_eval.comp ((h1.comp continuous_fst).prodMk continuous_snd)

/-- The mean over the phase of the absolute value of a field. -/
noncomputable def prof (y : TF τ) (a : ℝ × ℝ) (t : ℝ) : ℝ :=
  ∫ s : UnitAddCircle, |ev y (projIcc 0 τ hτ.le t) (a.1, a.2, s)|

theorem continuous_prof (y : TF τ) : Continuous fun p : (ℝ × ℝ) × ℝ => prof hτ y p.1 p.2 := by
  have h := continuous_parametric_integral_of_continuous (μ := (volume : Measure UnitAddCircle))
    (f := fun (p : (ℝ × ℝ) × ℝ) (s : UnitAddCircle) =>
      |ev y (projIcc 0 τ hτ.le p.2) (p.1.1, p.1.2, s)|)
    (((continuous_ev y).comp
      (((continuous_projIcc (h := hτ.le)).comp (by fun_prop)).prodMk (by fun_prop))).abs)
    isCompact_univ
  simp only [Measure.restrict_univ] at h
  exact h

theorem prof_nonneg (y : TF τ) (a : ℝ × ℝ) (t : ℝ) : 0 ≤ prof hτ y a t :=
  integral_nonneg fun _ => abs_nonneg _

theorem prof_le (y : TF τ) (a : ℝ × ℝ) (t : ℝ) : prof hτ y a t ≤ ‖y‖ := by
  refine (le_abs_self _).trans ?_
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le_const (C := ‖y‖)
    (Filter.Eventually.of_forall fun s => ?_)).trans (by simp)
  rw [Real.norm_eq_abs, abs_abs]; exact abs_ev_le _ _ _

theorem prof_coe (y : TF τ) (a : ℝ × ℝ) (t : Time τ) :
    prof hτ y a t = ∫ s : UnitAddCircle, |ev y t (a.1, a.2, s)| := by
  rw [prof, projIcc_val]

/-- Values at two phases differ by at most the integral of the derivative in the phase. -/
theorem abs_ev_sub_ev_le_integral {y : TF τ} (hy : IsSmooth y) (t : Time τ) (a b : ℝ)
    (z z' : UnitAddCircle) : |ev y t (a, b, z) - ev y t (a, b, z')| ≤
      ∫ s : UnitAddCircle, |ev (dir (ax 2) y) t (a, b, s)| := by
  obtain ⟨r, hr, hr'⟩ : z - z' ∈ ((↑) : ℝ → UnitAddCircle) '' Ico (0 : ℝ) (0 + 1) := by
    rw [AddCircle.coe_image_Ico_eq]; exact mem_univ _
  have e : ∀ s : ℝ, ∀ g : TF τ, improveEval t (a, b, z') (shift (s • ax 2) g) =
      ev g t (a, b, z' + (s : UnitAddCircle)) := fun s g => by
    rw [improveEval_apply, ev_shift]; congr 1; simp [improve_toLab_apply, ax]
  have hd : ∀ s : ℝ, HasDerivAt (fun s : ℝ => ev y t (a, b, z' + (s : UnitAddCircle)))
      (ev (dir (ax 2) y) t (a, b, z' + (s : UnitAddCircle))) s := fun s => by
    have h := (improveEval t (a, b, z')).hasFDerivAt.comp_hasDerivAt s
      (hasDerivAt_shift hy (ax 2) s)
    rw [e] at h
    exact h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => (e s y).symm)
  set φ : UnitAddCircle → ℝ := fun s => |ev (dir (ax 2) y) t (a, b, s)| with hφ
  have cφ : Continuous φ :=
    (improve_continuous_phase (WaveField.bc (atTime t (dir (ax 2) y))) a b).abs
  have cc : Continuous fun s : ℝ => z' + (s : UnitAddCircle) :=
    continuous_const.add (AddCircle.continuous_mk' 1)
  have cd : Continuous fun s : ℝ => ev (dir (ax 2) y) t (a, b, z' + (s : UnitAddCircle)) :=
    (improve_continuous_phase (WaveField.bc (atTime t (dir (ax 2) y))) a b).comp cc
  have h1 : ∫ s in (0 : ℝ)..r, ev (dir (ax 2) y) t (a, b, z' + (s : UnitAddCircle)) =
      ev y t (a, b, z) - ev y t (a, b, z') := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hd s)
      (cd.intervalIntegrable _ _), hr', AddCircle.coe_zero, add_zero, add_sub_cancel]
  have h2 : ∫ s in (0 : ℝ)..1, φ (z' + (s : UnitAddCircle)) = ∫ s : UnitAddCircle, φ s := by
    have h3 := UnitAddCircle.intervalIntegral_preimage 0 fun s : UnitAddCircle => φ (z' + s)
    rw [zero_add] at h3
    rw [h3]
    exact integral_add_left_eq_self (μ := (volume : Measure UnitAddCircle)) φ z'
  rw [← h1, ← h2]
  calc _ ≤ ∫ s in (0 : ℝ)..r, φ (z' + (s : UnitAddCircle)) :=
        intervalIntegral.norm_integral_le_integral_norm (μ := volume)
          (f := fun s : ℝ => ev (dir (ax 2) y) t (a, b, z' + (s : UnitAddCircle))) hr.1
    _ ≤ _ := intervalIntegral.integral_mono_interval le_rfl hr.1 (by linarith [hr.2])
        (Filter.Eventually.of_forall fun s => abs_nonneg _) ((cφ.comp cc).intervalIntegrable _ _)

/-- **The values at all phases are controlled by means over the phase.** -/
theorem abs_ev_le_prof {y : TF τ} (hy : IsSmooth y) (a : ℝ × ℝ) (t : Time τ) (z : UnitAddCircle) :
    |ev y t (a.1, a.2, z)| ≤ prof hτ y a t + prof hτ (dir (ax 2) y) a t := by
  rw [prof_coe, prof_coe]
  set I := ∫ s : UnitAddCircle, |ev (dir (ax 2) y) t (a.1, a.2, s)| with hI
  have hc := (improve_continuous_phase (WaveField.bc (atTime t y)) a.1 a.2).abs
  have h1 : ∀ s : UnitAddCircle, |ev y t (a.1, a.2, z)| - I ≤ |ev y t (a.1, a.2, s)| := fun s => by
    have h2 := abs_ev_sub_ev_le_integral hy t a.1 a.2 z s
    have h3 := abs_sub_abs_le_abs_sub (ev y t (a.1, a.2, z)) (ev y t (a.1, a.2, s))
    linarith
  have h2 : ∫ _ : UnitAddCircle, (|ev y t (a.1, a.2, z)| - I) ≤
      ∫ s : UnitAddCircle, |ev y t (a.1, a.2, s)| :=
    integral_mono (integrable_const _) (improve_integrable_phase
      (WaveField.bc (atTime t y)) a.1 a.2).abs h1
  rw [integral_const, probReal_univ, one_smul] at h2
  linarith

/-- The integral over time and phase of the absolute value of a field. -/
noncomputable def tot (y : TF τ) (a : ℝ × ℝ) : ℝ := ∫ t in (0 : ℝ)..τ, prof hτ y a t

theorem continuous_prof_right (y : TF τ) (a : ℝ × ℝ) : Continuous fun t => prof hτ y a t := by
  have h := Continuous.comp (continuous_prof hτ y) (Continuous.prodMk_right a)
  exact h

theorem continuous_tot (y : TF τ) : Continuous (tot hτ y) :=
  intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (μ := volume)
    (f := fun a t => prof hτ y a t) (continuous_prof hτ y) 0 τ

theorem tot_nonneg (y : TF τ) (a : ℝ × ℝ) : 0 ≤ tot hτ y a :=
  intervalIntegral.integral_nonneg hτ.le fun t _ => prof_nonneg hτ y a t

theorem tot_le (hτ1 : τ ≤ 1) (y : TF τ) (a : ℝ × ℝ) : tot hτ y a ≤ ‖y‖ := by
  calc tot hτ y a ≤ ∫ _ in (0 : ℝ)..τ, ‖y‖ :=
        intervalIntegral.integral_mono_on hτ.le
          ((continuous_prof_right hτ y a).intervalIntegrable _ _)
          (continuous_const.intervalIntegrable _ _) fun t _ => prof_le hτ y a t
    _ = τ * ‖y‖ := by rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero]
    _ ≤ 1 * ‖y‖ := by gcongr
    _ = ‖y‖ := one_mul _

/-- The square integral of a field over the labels at one time. -/
theorem lintegral_prof_sq_le (y : TF τ) (t : ℝ) :
    ∫⁻ a : ℝ × ℝ, ENNReal.ofReal (prof hτ y a t ^ 2) ≤ ENNReal.ofReal (‖y‖ ^ 2) := by
  set g := WaveField.bc (atTime (projIcc 0 τ hτ.le t) y) with hg
  have h1 : ∀ a : ℝ × ℝ, ENNReal.ofReal (prof hτ y a t ^ 2) ≤
      ∫⁻ s : UnitAddCircle, ‖g (a.1, a.2, s)‖ₑ ^ 2 := fun a => by
    have h2 := improve_enorm_integral_sq_le (μ := (volume : Measure UnitAddCircle))
      fun s => |g (a.1, a.2, s)|
    have h3 : ENNReal.ofReal (prof hτ y a t ^ 2) =
        ‖∫ s : UnitAddCircle, |g (a.1, a.2, s)|‖ₑ ^ 2 := by
      rw [← Real.enorm_of_nonneg (sq_nonneg _), enorm_pow]; rfl
    rw [h3]
    refine h2.trans (le_of_eq ?_)
    simp only [Real.enorm_abs]
  have hm : Measurable fun x : Lab => ‖g x‖ₑ ^ 2 := g.continuous.measurable.enorm.pow_const 2
  calc _ ≤ ∫⁻ a : ℝ × ℝ, ∫⁻ s : UnitAddCircle, ‖g (a.1, a.2, s)‖ₑ ^ 2 := lintegral_mono h1
    _ = ∫⁻ a : ℝ, ∫⁻ b : ℝ, ∫⁻ s : UnitAddCircle, ‖g (a, b, s)‖ₑ ^ 2 := by
      refine lintegral_prod (fun a : ℝ × ℝ => ∫⁻ s : UnitAddCircle, ‖g (a.1, a.2, s)‖ₑ ^ 2) ?_
      have h4 : Measurable fun p : (ℝ × ℝ) × UnitAddCircle => ‖g (p.1.1, p.1.2, p.2)‖ₑ ^ 2 :=
        hm.comp (by fun_prop)
      exact h4.lintegral_prod_right'.aemeasurable
    _ = ∫⁻ x, ‖g x‖ₑ ^ 2 := (improve_lintegral_lab hm).symm
    _ = eLpNorm g 2 volume ^ 2 := (improve_eLpNorm_two_sq g.continuous.aestronglyMeasurable).symm
    _ ≤ _ := by
      have h5 : eLpNorm g 2 volume ≤ ENNReal.ofReal ‖y‖ := by
        rw [← eLpNorm_congr_ae (WaveField.l2_ae _)]
        refine (ENNReal.le_ofReal_iff_toReal_le (Lp.memLp _).ne (norm_nonneg _)).mpr ?_
        rw [← Lp.norm_def]
        exact (WaveField.norm_l2_le _).trans (norm_atTime_le _ y)
      rw [ENNReal.ofReal_pow (norm_nonneg _)]
      gcongr

theorem lintegral_tot_sq_le (hτ1 : τ ≤ 1) (y : TF τ) :
    ∫⁻ a : ℝ × ℝ, ENNReal.ofReal (tot hτ y a ^ 2) ≤ ENNReal.ofReal (‖y‖ ^ 2) := by
  have hc := continuous_prof hτ y
  have h1 : ∀ a : ℝ × ℝ, ENNReal.ofReal (tot hτ y a ^ 2) ≤
      ∫⁻ t in Ioc 0 τ, ENNReal.ofReal (prof hτ y a t ^ 2) := fun a => by
    have ca := (continuous_prof_right hτ y a).pow 2
    have hi : Integrable (fun t => prof hτ y a t ^ 2) (volume.restrict (Ioc 0 τ)) :=
      (ca.integrableOn_Icc (a := 0) (b := τ)).mono_set Ioc_subset_Icc_self
    rw [← ofReal_integral_eq_lintegral_ofReal hi (Filter.Eventually.of_forall fun t => sq_nonneg _),
      ← intervalIntegral.integral_of_le hτ.le]
    refine ENNReal.ofReal_le_ofReal ((sq_integral_le hτ (continuous_prof_right hτ y a)).trans ?_)
    exact mul_le_of_le_one_left (intervalIntegral.integral_nonneg hτ.le fun t _ => sq_nonneg _) hτ1
  calc _ ≤ ∫⁻ a : ℝ × ℝ, ∫⁻ t in Ioc 0 τ, ENNReal.ofReal (prof hτ y a t ^ 2) := lintegral_mono h1
    _ = ∫⁻ t in Ioc 0 τ, ∫⁻ a : ℝ × ℝ, ENNReal.ofReal (prof hτ y a t ^ 2) :=
      lintegral_lintegral_swap (hc.pow 2).measurable.ennreal_ofReal.aemeasurable
    _ ≤ ∫⁻ _ in Ioc 0 τ, ENNReal.ofReal (‖y‖ ^ 2) :=
      lintegral_mono fun t => lintegral_prof_sq_le hτ y t
    _ = ENNReal.ofReal (‖y‖ ^ 2) * ENNReal.ofReal τ := by
      rw [lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero]
    _ ≤ ENNReal.ofReal (‖y‖ ^ 2) * 1 := by
      gcongr
      exact ENNReal.ofReal_le_one.mpr hτ1
    _ = _ := mul_one _

/-- **The integral over time and phase is a square integrable majorant.** -/
theorem majorant_tot (hτ1 : τ ≤ 1) {y : TF τ} {M : ℝ} (h1 : ‖y‖ ≤ M) (h2 : ‖y‖ ^ 2 ≤ M) :
    ImproveMajorant (tot hτ y) M := by
  have hm : Measurable fun a => tot hτ y a ^ 2 := ((continuous_tot hτ y).pow 2).measurable
  have h3 := lintegral_tot_sq_le hτ hτ1 y
  have h4 : Integrable fun a => tot hτ y a ^ 2 := by
    refine ⟨hm.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall fun a => sq_nonneg _)]
    exact h3.trans_lt ENNReal.ofReal_lt_top
  refine ⟨(continuous_tot hτ y).measurable, tot_nonneg hτ y, fun a => (tot_le hτ hτ1 y a).trans h1,
    h4, ?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal h4 (Filter.Eventually.of_forall fun a => sq_nonneg _),
    ENNReal.ofReal_le_ofReal_iff (sq_nonneg _)] at h3
  exact h3.trans h2

/-- The words of length at most `K`. -/
noncomputable def words (K : ℕ) : Finset (List (Fin 3)) :=
  (List.finite_length_le (Fin 3) K).toFinset

theorem mem_words {K : ℕ} {w : List (Fin 3)} : w ∈ words K ↔ w.length ≤ K := by
  rw [words, Set.Finite.mem_toFinset]; rfl

end Improve

end TruthMines.BoussinesqPlaneBlowup
