module

public import Mathlib.MeasureTheory.Integral.Prod
public import TruthMines.Core.NumberTheory.Automorphic.Whittaker.Spherical.LocalCoefficient.RootShell

/-!
# Shifted root windows and the justified integral swap
-/

@[expose] public section

open Metric Set MeasureTheory MeasureTheory.Measure
open TruthMines.Core.NumberTheory.Arith
open scoped Classical

set_option autoImplicit false
noncomputable section
namespace TruthMines.Core.NumberTheory.Automorphic.Whittaker.Spherical

variable {K : Type*} [Field K] [NumberField K] (v : FinPlace K)
local notation "Fv" => Place.Completion (Place.fin v)
local notation "μ" => unitAdditiveHaar v
local notation "B" => (fun m : ℕ => (rootCutoff v m : Set Fv))

private theorem rootCutoff_set (m : ℕ) : B m = closedBall 0 (v.step^m) := by
  ext x
  simp only [mem_closedBall,dist_zero_right]
  rfl

private theorem rootCutoff_measurable (m : ℕ) : MeasurableSet (B m) :=
  (rootCutoff_set v m).symm ▸ measurableSet_closedBall

private theorem rootCutoff_compact (m : ℕ) : IsCompact (B m) :=
  (rootCutoff_set v m).symm ▸ isCompact_closedBall _ _

private theorem rootCutoff_zero_sub (m : ℕ) : rootCutoff v 0 ≤ rootCutoff v m := by
  intro x hx
  change ‖x‖ ≤ v.step^0 at hx
  exact hx.trans ((pow_right_strictMono₀ v.one_lt_step).monotone (Nat.zero_le m))

def window (y t : Fv) : ℂ := (B 0).indicator (fun _ => (1 : ℂ)) (t-y)

theorem character_integral_window (χ : Multiplicative Fv →* ℂˣ)
    (hO : ∀ x : Fv, ‖x‖≤1 → χ (Multiplicative.ofAdd x) = 1)
    (m : ℕ) (y : Fv) :
    (∫ t in B m, charVal v χ t * window v y t ∂μ) =
      (B m).indicator (charVal v χ) y := by
  by_cases hy : y ∈ B m
  · rw [Set.indicator_of_mem hy,← integral_indicator (rootCutoff_measurable v m)]
    let f : Fv → ℂ := (B m).indicator (fun t => charVal v χ t * window v y t)
    change (∫ t, f t ∂μ) = _
    calc
      _ = ∫ t, f (y+t) ∂μ := (MeasureTheory.integral_add_left_eq_self f y).symm
      _ = ∫ t, (B 0).indicator (fun _ => charVal v χ y) t ∂μ := by
        apply integral_congr_ae
        apply Filter.Eventually.of_forall
        intro t
        change f (y+t) = (B 0).indicator (fun _ => charVal v χ y) t
        have he : y+t-y = t := by abel
        by_cases ht : t ∈ B 0
        · have hyt : y+t ∈ B m := (rootCutoff v m).add_mem hy (rootCutoff_zero_sub v m ht)
          have ht1 : ‖t‖≤1 := by simpa [rootCutoff_set v 0,mem_closedBall,dist_zero_right] using ht
          rw [show f (y+t) = (B m).indicator
            (fun x => charVal v χ x * window v y x) (y+t) from rfl,
            Set.indicator_of_mem hyt,window,he,Set.indicator_of_mem ht,Set.indicator_of_mem ht,mul_one]
          unfold charVal
          change (χ (Multiplicative.ofAdd y * Multiplicative.ofAdd t) : ℂ) = _
          rw [map_mul,hO t ht1,mul_one]
        · simp [f,window,he,ht]
      _ = _ := by
        rw [integral_indicator (rootCutoff_measurable v 0),rootCutoff_set v 0,pow_zero]
        simp [integral_const,measureReal_def]
  · rw [Set.indicator_of_notMem hy]
    have hW (t : Fv) (ht : t ∈ B m) : window v y t = 0 := by
      apply Set.indicator_of_notMem
      intro hw
      have hsub : t-y ∈ rootCutoff v m := rootCutoff_zero_sub v m hw
      have hEq : t-(t-y)=y := by abel
      exact hy (hEq ▸ (rootCutoff v m).sub_mem ht hsub)
    calc
      _ = ∫ t in B m, (0 : ℂ) ∂μ := by
        apply setIntegral_congr_fun (rootCutoff_measurable v m)
        intro t ht
        change charVal v χ t * window v y t = 0
        rw [hW t ht,mul_zero]
      _ = _ := integral_zero _ _

theorem character_window_fubini (χ : Multiplicative Fv →* ℂˣ)
    (hc : Continuous (charVal v χ))
    (hO : ∀ x : Fv, ‖x‖≤1 → χ (Multiplicative.ofAdd x) = 1)
    (m : ℕ) (k : Fv → ℂ) (y : Fv → Fv)
    (hk : Measurable k) (hy : Measurable y)
    (hki : Integrable (fun x => if y x ∈ B m then k x else 0) μ) :
    (∫ t in B m, charVal v χ t * (∫ x, k x * window v (y x) t ∂μ) ∂μ) =
      ∫ x, k x * (B m).indicator (charVal v χ) (y x) ∂μ := by
  let f (t x : Fv) : ℂ := (B m).indicator (charVal v χ) t * (k x * window v (y x) t)
  let kt (x : Fv) : ℂ := if y x ∈ B m then k x else 0
  obtain ⟨C,hC⟩ := ((rootCutoff_compact v m).image hc.norm).bddAbove
  let C₀ := max C 0
  have hC₀ : 0 ≤ C₀ := le_max_right _ _
  have hBd (t : Fv) (ht : t∈B m) : ‖charVal v χ t‖ ≤ C₀ :=
    (hC (mem_image_of_mem _ ht)).trans (le_max_left _ _)
  have hCint : Integrable ((B m).indicator (fun _ => C₀)) μ := by
    apply IntegrableOn.integrable_indicator _ (rootCutoff_measurable v m)
    exact (continuous_const : Continuous (fun _x : Fv => C₀)).continuousOn.integrableOn_compact
      (rootCutoff_compact v m)
  have hW : Measurable (fun p : Fv × Fv => window v (y p.2) p.1) :=
    (measurable_const.indicator (rootCutoff_measurable v 0)).comp (measurable_fst.sub (hy.comp measurable_snd))
  have hF : Integrable (Function.uncurry f) (Measure.prod μ μ) := by
    apply (hCint.mul_prod hki.norm).mono'
    · exact (((hc.measurable.indicator (rootCutoff_measurable v m)).comp measurable_fst).mul
        ((hk.comp measurable_snd).mul hW)).aestronglyMeasurable
    · apply Filter.Eventually.of_forall
      rintro ⟨t,a⟩
      change ‖(B m).indicator (charVal v χ) t * (k a * window v (y a) t)‖ ≤
        (B m).indicator (fun _ => C₀) t * ‖kt a‖
      by_cases ht : t ∈ B m
      · rw [Set.indicator_of_mem ht,Set.indicator_of_mem ht]
        by_cases hw : t-y a ∈ B 0
        · have hs := (rootCutoff v m).sub_mem ht (rootCutoff_zero_sub v m hw)
          have hya : y a ∈ B m := (show t-(t-y a)=y a by abel) ▸ hs
          simp only [window,Set.indicator_of_mem hw,mul_one,kt,ite_eq_left hya,norm_mul]
          exact mul_le_mul_of_nonneg_right (hBd t ht) (norm_nonneg _)
        · simp [window,Set.indicator_of_notMem hw,mul_nonneg hC₀ (norm_nonneg (kt a))]
      · simp [ht]
  rw [← integral_indicator (rootCutoff_measurable v m)]
  calc
    _ = ∫ t, ∫ a, f t a ∂μ ∂μ := by
      apply integral_congr_ae
      apply Filter.Eventually.of_forall
      intro t
      by_cases ht : t∈B m
      · rw [Set.indicator_of_mem ht]
        simp only [f,Set.indicator_of_mem ht,integral_const_mul]
      · simp [f,ht]
    _ = ∫ a, ∫ t, f t a ∂μ ∂μ := integral_integral_swap hF
    _ = _ := by
      apply integral_congr_ae
      apply Filter.Eventually.of_forall
      intro a
      have hpoint (t : Fv) : f t a = k a *
          (B m).indicator (fun t => charVal v χ t * window v (y a) t) t := by
        by_cases ht : t∈B m
        · simp only [f,Set.indicator_of_mem ht]; ring
        · simp [f,ht]
      simp only [hpoint,integral_const_mul,integral_indicator (rootCutoff_measurable v m)]
      rw [character_integral_window v χ hO]

end TruthMines.Core.NumberTheory.Automorphic.Whittaker.Spherical
