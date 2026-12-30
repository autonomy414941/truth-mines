/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.ChiralCriticalQED4DGlobalScreening.BrillouinBoxCovariance
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-! # Translation of the fundamental Brillouin box

Use the genuine product of additive circles, equipped with its
coordinate Haar measures. The canonical quotient of the real
Brillouin box is measure preserving.
-/

@[expose] public section
noncomputable section
namespace TruthMines.Results.ChiralCriticalQED4DGlobalScreening

open Finset Set MeasureTheory
open scoped ComplexConjugate

local instance : Fact (0 < (2*Real.pi:ℝ)) := ⟨by positivity⟩

abbrev BrillouinTorus4 := Fin 4 → AddCircle (2*Real.pi)

def brillouinQuotient (q : Fin 4 → ℝ) : BrillouinTorus4 := fun i => (q i : AddCircle (2*Real.pi))

def brillouinRepresentative (q : BrillouinTorus4) : Fin 4 → ℝ :=
  fun i => (AddCircle.equivIoc (2*Real.pi) (-Real.pi) (q i)).val

theorem brillouinQuotient_rep (q : BrillouinTorus4) : brillouinQuotient (brillouinRepresentative q) = q := by
  funext i
  exact AddCircle.coe_equivIoc

theorem measurable_brillouinRepresentative : Measurable brillouinRepresentative := by
  apply Measurable.of_eval
  intro i
  exact measurable_subtype_coe.comp
    ((AddCircle.measurableEquivIoc (2*Real.pi) (-Real.pi)).measurable.comp (measurable_pi_apply i))

theorem measurePreserving_brillouinQuotient :
    MeasurePreserving brillouinQuotient (volume.restrict brillouinZone4D) volume := by
  rw [brillouinZone_measure_pi]
  apply MeasureTheory.measurePreserving_pi
  intro i
  rw [Measure.restrict_congr_set ((Ioc_ae_eq_Icc : Set.Ioc (-Real.pi) Real.pi =ᵐ[volume] Set.Icc (-Real.pi) Real.pi).symm)]
  simpa only [show -Real.pi + 2*Real.pi = Real.pi by ring] using
    AddCircle.measurePreserving_mk (2*Real.pi) (-Real.pi)

theorem brillouinQuotient_add (x y : Fin 4 → ℝ) :
    brillouinQuotient (x+y) = brillouinQuotient x + brillouinQuotient y := by
  funext i
  rfl

/-- Every measurable function descending to the actual momentum
torus has the same integral on any translate of the Brillouin box. -/
theorem brillouinIntegral_translate (f : (Fin 4 → ℝ) → ℝ) (hf : Measurable f)
    (hperiod : ∀ x y, brillouinQuotient x=brillouinQuotient y → f x=f y)
    (a : Fin 4 → ℝ) :
    ∫ q in brillouinZone4D, f (q+a) = ∫ q in brillouinZone4D,f q := by
  let F : BrillouinTorus4 → ℝ := f ∘ brillouinRepresentative
  have hF : Measurable F := hf.comp measurable_brillouinRepresentative
  have hrep (q : Fin 4 → ℝ) : F (brillouinQuotient q)=f q :=
    hperiod _ _ (brillouinQuotient_rep _)
  have hp := measurePreserving_brillouinQuotient
  have ht : MeasurePreserving (fun x : BrillouinTorus4 => x+brillouinQuotient a) volume volume := by
    have : ∀ i : Fin 4, SigmaFinite (volume : Measure (AddCircle (2*Real.pi))) := fun _ => inferInstance
    exact MeasureTheory.volume_preserving_pi (α' := fun _ : Fin 4 => AddCircle (2*Real.pi))
      (β' := fun _ : Fin 4 => AddCircle (2*Real.pi))
      (fun i => measurePreserving_add_right volume (brillouinQuotient a i))
  have hmap (G : BrillouinTorus4 → ℝ) (hG : Measurable G) :
      ∫ q in brillouinZone4D,G (brillouinQuotient q) = ∫ p,G p := by
    rw [← hp.map_eq,integral_map hp.measurable.aemeasurable hG.aestronglyMeasurable]
  calc
    _ = ∫ q in brillouinZone4D,F (brillouinQuotient q+brillouinQuotient a) := by
      simp_rw [← brillouinQuotient_add,hrep]
    _ = ∫ p,F (p+brillouinQuotient a) := hmap _ (hF.comp ht.measurable)
    _ = ∫ p,F p := by
      calc
        _ = ∫ p,F p ∂(Measure.map (fun x : BrillouinTorus4 => x+brillouinQuotient a) volume) :=
          (integral_map ht.measurable.aemeasurable hF.aestronglyMeasurable).symm
        _ = _ := by rw [ht.map_eq]
    _ = _ := by rw [← hmap F hF]; simp_rw [hrep]

/-- A one-dimensional integral-frequency exponential is genuinely
well-defined on the additive circle of period 2π. -/
theorem brillouinChar_periodic (k : ℤ) {x y : ℝ}
    (h : (x : AddCircle (2*Real.pi))=(y : AddCircle (2*Real.pi))) :
    Complex.exp ((k:ℂ)*(x:ℂ)*Complex.I) = Complex.exp ((k:ℂ)*(y:ℂ)*Complex.I) := by
  have hxy : ((x-y:ℝ):AddCircle (2*Real.pi))=0 := by
    rw [AddCircle.coe_sub,h,sub_self]
  obtain ⟨n,hn⟩ := (AddCircle.coe_eq_zero_iff (p := 2*Real.pi)).mp hxy
  rw [Complex.exp_eq_exp_iff_exists_int]
  refine ⟨k*n,?_⟩
  have hh : ((n:ℂ)*(2*(Real.pi:ℂ))) = (x:ℂ)-(y:ℂ) := by exact_mod_cast (show (n:ℝ)*(2*Real.pi)=x-y by simpa [zsmul_eq_mul] using hn)
  push_cast
  linear_combination -(k:ℂ)*Complex.I*hh

theorem brillouinWavehat_periodic {x y : Fin 4 → ℝ}
    (h : brillouinQuotient x=brillouinQuotient y) (μ : Fin 4) :
    brillouinWavehat x μ = brillouinWavehat y μ := by
  unfold brillouinWavehat
  congr 1
  simpa using brillouinChar_periodic 1 (congrFun h μ)

theorem brillouinMomentumSq_periodic {x y : Fin 4 → ℝ}
    (h : brillouinQuotient x=brillouinQuotient y) :
    brillouinMomentumSq x = brillouinMomentumSq y := by
  simp_rw [brillouinMomentumSq_eq_sum_normSq,brillouinWavehat_periodic h]

theorem freeMaxwellSymbolZ4_periodic (ω : Fin 4 → Fin 4 → ℝ) {x y : Fin 4 → ℝ}
    (h : brillouinQuotient x=brillouinQuotient y) :
    freeMaxwellSymbolZ4 x ω = freeMaxwellSymbolZ4 y ω := by
  unfold freeMaxwellSymbolZ4
  simp_rw [brillouinMomentumSq_periodic h,brillouinWavehat_periodic h]

theorem continuousAt_freeMaxwellSymbolZ4 (ω : Fin 4 → Fin 4 → ℝ) {q : Fin 4 → ℝ}
    (hq : 0 < brillouinMomentumSq q) : ContinuousAt (fun q => freeMaxwellSymbolZ4 q ω) q := by
  unfold freeMaxwellSymbolZ4
  have hD : Continuous brillouinMomentumSq := by unfold brillouinMomentumSq; fun_prop
  have hN : Continuous (fun q => ∑ ν : Fin 4, Complex.normSq
      (∑ μ : Fin 4,star (brillouinWavehat q μ)*((ω μ ν-ω ν μ:ℝ):ℂ))) := by
    unfold brillouinWavehat
    fun_prop
  exact (continuousAt_const.div hD.continuousAt hq.ne').mul hN.continuousAt

theorem measurable_freeMaxwellSymbolZ4 (ω : Fin 4 → Fin 4 → ℝ) :
    Measurable (fun q => freeMaxwellSymbolZ4 q ω) := by
  unfold freeMaxwellSymbolZ4 brillouinMomentumSq brillouinWavehat
  fun_prop

theorem freeMaxwellSymbolZ4_bounded (ω : Fin 4 → Fin 4 → ℝ) (q : Fin 4 → ℝ) :
    ‖freeMaxwellSymbolZ4 q ω‖ ≤ ∑ ν,∑ μ,(ω μ ν-ω ν μ)^2 := by
  change ‖brillouinProjectedQuadratic q (fun μ ν => ((ω μ ν-ω ν μ:ℝ):ℂ))‖ ≤ _
  rw [Real.norm_eq_abs,abs_of_nonneg (brillouinProjectedQuadratic_nonneg _ _)]
  simpa only [Complex.normSq_ofReal,pow_two] using brillouinProjectedQuadratic_le q (fun μ ν => ((ω μ ν-ω ν μ:ℝ):ℂ))

end TruthMines.Results.ChiralCriticalQED4DGlobalScreening
