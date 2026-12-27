/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.TripleProductBasic.CovariantWave

/-!
# The norm on the grade-zero slice

The characteristic function imposing the grade and the actual
upper quotient coordinates are kept inside the Hilbert norm.
-/

noncomputable section

namespace TruthMines.Results.TripleProductBasic

open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.LinearAlgebra.GeneralLinear
open TruthMines.Core.NumberTheory.Automorphic
open TruthMines.Core.NumberTheory.Automorphic.RankinSelberg
open MeasureTheory Finset

variable {K : Type} [Field K] [NumberField K] (v : FinPlace K)

open scoped Classical
open scoped ENNReal
open Geometry

namespace Fourier

open Filter Topology

@[expose] public def energy (w : ℂ) : ℝ≥0∞ := ENNReal.ofReal (‖w‖ ^ 2)

@[expose] public def fiberMass (f : Gamma v → ℂ) (g : Gamma v) : ℝ≥0∞ :=
  ∫⁻ z, energy (f (input v z * g)) ∂freeMeasure v

@[expose] public def layer (r : ℤ) (f : Gamma v → ℂ) (g : Gamma v) : ℝ≥0∞ :=
  if grade v g = r then fiberMass v f g else 0

@[expose] public def squareNorm (f : Gamma v → ℂ) : ℝ≥0∞ :=
  ∫⁻ c, energy (sample v f c) ∂density v

public lemma energy_zero : energy 0 = 0 := by simp [energy]

public lemma energy_scale (a : ℤ) (w : ℂ) :
    energy ((rootQ v : ℂ) ^ a * w) = Q v a * energy w := by
  have hp := zero_lt_one.trans (rootQ_pos v)
  rw [energy,energy,norm_mul,norm_zpow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp,
    mul_pow,ENNReal.ofReal_mul (sq_nonneg _),Q]
  have he : ((rootQ v) ^ a) ^ 2 = (v.asIdeal.absNorm : ℝ) ^ a := by
    rw [← zpow_natCast,← zpow_mul,show a * (↑(2 : ℕ) : ℤ) = ↑(2 : ℕ) * a by ring,zpow_mul,
      zpow_natCast,rootQ,Real.sq_sqrt (Nat.cast_nonneg _)]
  rw [he]

variable {v}

attribute [local instance] countableGL countableT free_sigma

public lemma energy_measurable {A : Type} [MeasurableSpace A] {f : A → ℂ} (hf : Measurable f) :
    Measurable (fun x => energy (f x)) :=
  (hf.norm.pow_const (2 : ℕ)).ennreal_ofReal

namespace Wave

variable {χ : Scale v} {f : Gamma v → ℂ} (hf : Wave χ f)
include hf

public lemma sample_measurable : Measurable (sample v f) := by
  have h : MeasurableSet {c : Coordinates v | grade v c.1 = 0} :=
    measurableSet_eq_fun ((uniform_grade (v := v)).cont.measurable.comp measurable_fst) measurable_const
  exact Measurable.ite h (hf.smooth.cont.comp
    (((continuous_input v).comp continuous_snd).mul continuous_fst)).measurable measurable_const

public lemma mass_measurable (g : Gamma v) :
    Measurable (fun z => energy (f (input v z * g))) :=
  energy_measurable (hf.smooth.cont.comp
    ((continuous_input v).mul continuous_const)).measurable

public lemma layer_cont (r : ℤ) : Continuous (layer v r f) := by
  apply uniform.cont
  refine (hf.smooth.and uniform_grade).mono ?_
  intro k hk g
  have he : fiberMass v f (g*k) = fiberMass v f g := by
    simp only [fiberMass,← mul_assoc,hk.1]
  rw [layer,layer,hk.2,he]

public lemma square_formula :
    squareNorm v f = ∫⁻ g, layer v 0 f g ∂flagMeasure v := by
  rw [squareNorm,density,lintegral_prod _ (energy_measurable hf.sample_measurable).aemeasurable]
  refine lintegral_congr fun g => ?_
  by_cases h : grade v g = 0
  · simp only [sample,h,ite_true,layer,fiberMass]
  · simp only [sample,h,ite_false,layer,energy_zero,lintegral_zero]

public lemma layer_upper (r : ℤ) (u : Uppers v) (h : ShortUppers v) (g : Gamma v) :
    layer v r f (upper v u h * g) = layer v r f g := by
  rw [layer,layer,grade_mul,grade_upper,zero_add]
  have he : fiberMass v f (upper v u h * g) = fiberMass v f g := by
    unfold fiberMass
    refine Eq.trans ?_ ((free_add v (free u h)).lintegral_comp (hf.mass_measurable g))
    apply lintegral_congr
    intro z
    simp only [hf.upper_rule,energy,norm_mul,phase_norm,one_mul]
  rw [he]

public lemma mass_dilation (l : ℤ) (g : Gamma v) :
    fiberMass v f (dilation v l * g) = Q v (9*l) * fiberMass v f g := by
  have hs := (uniform_change v l).lintegral_comp (hf.mass_measurable g)
  rw [lintegral_smul_measure,smul_eq_mul] at hs
  unfold fiberMass
  simp_rw [← mul_assoc,input_move,mul_assoc,hf.scale,energy_scale]
  rw [lintegral_const_mul _ (by
    exact (hf.mass_measurable g).comp (uniform_change v l).measurable),hs,
    ← mul_assoc,← Q_add,show 5*l + 4*l = 9*l by ring]

end Wave

end Fourier

end TruthMines.Results.TripleProductBasic
