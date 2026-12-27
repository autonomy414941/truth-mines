module

public import TruthMines.Core.MeasureTheory.GaugeTheory.DriftReweight
import Mathlib.Tactic

/-!
# The SU(2) probability law of one spin in a linear field

Use the actual Haar density, then admit an additional positive
continuous weight to cover the quadratic action.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.Core.MeasureTheory.GaugeTheory.DriftHaar

open _root_.MeasureTheory DirectionalPin DriftKernel
open scoped RealInnerProductSpace

theorem row_cont : Continuous row := by
  apply (PiLp.continuous_toLp 2 _).comp
  exact continuous_pi fun j => (continuous_apply j).comp
    ((continuous_apply (0 : Fin 2)).comp continuous_subtype_val)

theorem tilt_cont : Continuous (Function.uncurry tilt) := by
  have := row_cont
  unfold Function.uncurry tilt
  fun_prop

def test (H : Row) : C(SUN 2, ℝ) :=
  ⟨tilt H, tilt_cont.comp (continuous_const.prodMk continuous_id)⟩

def law (H : Row) : Measure (SUN 2) := changeLaw (sunHaar 2) (test H)

theorem lawProb (H : Row) : IsProbabilityMeasure (law H) :=
  changeProb (sunHaar 2) (test H) (fun _ => (Real.exp_pos _).le) (pos H)

theorem momentsLaw (H Y : Row) :
    (∫ g, test Y g ∂law H) = mass (H+Y) / mass H ∧
    (∫ g, (test Y g)^2 ∂law H) = mass (H+Y+Y) / mass H := by
  have h (K : Row) (g : SUN 2) : test K g * test Y g = test (K+Y) g := by
    change tilt _ _ * tilt _ _ = tilt _ _
    rw [tilt,tilt,tilt,inner_add_left,Real.exp_add]
  have h₀ : ∀ g, 0 ≤ test H g := fun _ => (Real.exp_pos _).le
  constructor
  · rw [law,changeIntegral _ _ h₀]
    simp_rw [h]
    rfl
  · rw [law,changeIntegral _ _ h₀]
    simp_rw [sq, ← mul_assoc, h]
    rfl

def plain (H Y : Row) : C(SUN 2, ℝ) :=
  ⟨fun g => test Y g / (∫ z, test Y z ∂law H), (test Y).continuous.div_const _⟩

theorem plain_mean (H Y : Row) :
    (∫ g, plain H Y g ∂law H) = 1 ∧
    (∫ g, (plain H Y g-1)^2 ∂law H) = second H Y - 1 := by
  let := lawProb H
  have e := momentsLaw H Y
  have a := normalizedColumn (law H) (test Y) (by rw [e.1]; exact div_pos (pos _) (pos _))
  refine ⟨a.1,?_⟩
  rw [show (∫ g, (plain H Y g-1)^2 ∂law H) = _ from a.2, e.1,e.2,second]
  have p := pos H
  have q := pos (H+Y)
  field_simp

theorem shifted {a c d : ℝ} {H Y : Row} {w : C(SUN 2, ℝ)}
    (ha : 0 < a) (hw : ∀ g, w g ∈ Set.Icc a 1)
    (hc : Real.exp (‖Y‖^2/4)-1 ≤ c) (hpos : 0 < a-(1-a)*c)
    (hd : 0 ≤ d) (he : c ≤ d*(a-(1-a)*c)) :
    (∫ x, plain H Y x / (∫ z, plain H Y z ∂changeLaw (law H) w) ∂changeLaw (law H) w) = 1 ∧
    (∫ x, (plain H Y x / (∫ z, plain H Y z ∂changeLaw (law H) w)-1)^2
      ∂changeLaw (law H) w) ≤ d := by
  let := lawProb H
  obtain ⟨h,g⟩ := plain_mean H Y
  obtain ⟨e,u⟩ := sharp H Y
  apply reweighted (law H) w (plain H Y) ha hw h _ hpos hd he
  linarith only [g,e,u,hc]

end TruthMines.Core.MeasureTheory.GaugeTheory.DriftHaar
