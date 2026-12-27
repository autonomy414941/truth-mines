module

public import TruthMines.Core.MeasureTheory.GaugeTheory.ObservedCubicOrder
import Mathlib.Tactic

/-!
# Conditional averages on a joint probability space

For a hidden and a visible coordinate, averaging a test onto the
visible coordinate fixes the sections of the visible kernel. Its
quadratic form is evaluated on averaged tests at both endpoints.
This transfers an upper bound on the centered cubic trace. The
original transfer may have signed spectrum.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.Core.MeasureTheory.GaugeTheory.Observed

open _root_.MeasureTheory

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
  (μ : Measure X) [IsFiniteMeasure μ] [CompactSpace X] [SecondCountableTopology X]
  [BorelSpace X]

theorem integrable_energy (A : Form X) (f : C(X, ℝ)) :
    Integrable (fun p => f p.1 * A p * f p.2) (μ.prod μ) := by
  apply Continuous.integrable_of_hasCompactSupport
  · fun_prop
  · exact HasCompactSupport.of_compactSpace _

theorem energy_sub (A B : Form X) (f : C(X, ℝ)) :
    energy μ (A-B) f = energy μ A f - energy μ B f := by
  unfold energy
  rw [← integral_sub (integrable_energy μ A f) (integrable_energy μ B f)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
  simp only [ContinuousMap.sub_apply, mul_sub, sub_mul]

theorem energy_add (A B : Form X) (f : C(X, ℝ)) :
    energy μ (A+B) f = energy μ A f + energy μ B f := by
  unfold energy
  rw [← integral_add (integrable_energy μ A f) (integrable_energy μ B f)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
  simp only [ContinuousMap.add_apply, mul_add, add_mul]

/-- Weak description of conditional projection on two independent
endpoints. Conditional expectation is needed only through the map
on continuous tests and its action on the indicated sections. -/
structure Projection (Q : C(X, ℝ) → C(X, ℝ)) (A B : Form X) : Prop where
  form : ∀ f, energy μ B f = energy μ A (Q f)
  fixed : ∀ x, Q (sectionAt B x) = sectionAt B x

variable {μ} {A B T S : Form X} {Q : C(X, ℝ) → C(X, ℝ)}

omit [IsFiniteMeasure μ] [CompactSpace X] [SecondCountableTopology X] [BorelSpace X] in
theorem Projection.positive (p : Projection μ Q A B) (h : Positive μ A) : Positive μ B := by
  intro f
  rw [p.form]
  exact h _

theorem Projection.calibration (p : Projection μ Q A B) (x : X) :
    energy μ (A-B) (sectionAt B x) = 0 := by
  rw [energy_sub, p.form, p.fixed, sub_self]

theorem Projection.domination (p : Projection μ Q A B) (q : Projection μ Q T S)
    (h : Positive μ (A-T)) : Positive μ (B-S) := by
  intro f
  rw [energy_sub, p.form, q.form, ← energy_sub]
  exact h _

omit [IsFiniteMeasure μ] [CompactSpace X] [SecondCountableTopology X] [BorelSpace X] in
theorem Projection.mean (p : Projection μ Q A B) (h : Q 1 = 1) :
    energy μ B 1 = energy μ A 1 := by rw [p.form, h]

theorem Projection.signed (p : Projection μ Q A B) (q : Projection μ Q T S)
    (h : Positive μ A) (hd : Positive μ (A-T))
    (ha : Sym A) (hb : Sym B) (hs : Sym S) : cube μ S ≤ cube μ A :=
  comparison ha hb hs h (p.positive h) p.calibration (p.domination q hd)

theorem Projection.absolute (p : Projection μ Q A B) (h : Positive μ A)
    (ha : Sym A) (hb : Sym B) : cube μ B ≤ cube μ A :=
  projected ha hb h (p.positive h) p.calibration

end TruthMines.Core.MeasureTheory.GaugeTheory.Observed
