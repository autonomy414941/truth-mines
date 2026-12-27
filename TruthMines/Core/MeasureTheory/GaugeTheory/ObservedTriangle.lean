module

public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
public import Mathlib.Topology.ContinuousMap.Algebra
import Mathlib.Tactic

/-!
# Cubic traces of continuous kernels

An integrated quadratic test for each section of a symmetric kernel
gives a trilinear comparison on a cyclic product of three copies.
All functions used in the pairing are continuous on a compact space.
The probability need not have full support.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.Core.MeasureTheory.GaugeTheory.Observed

open _root_.MeasureTheory

variable {X : Type*} [TopologicalSpace X]

abbrev Form (X : Type*) [TopologicalSpace X] := C(X × X, ℝ)

def Sym (B : Form X) : Prop := ∀ x y, B (x,y) = B (y,x)

def sectionAt (B : Form X) (x : X) : C(X, ℝ) :=
  ⟨fun y => B (x,y), by fun_prop⟩

def walk (A B C : Form X) (p : X × X × X) : ℝ :=
  A (p.1, p.2.1) * B (p.2.1, p.2.2) * C (p.2.2, p.1)

variable [MeasurableSpace X] (μ : Measure X)

def triple (A B C : Form X) : ℝ :=
  ∫ p, walk A B C p ∂μ.prod (μ.prod μ)

def cube (A : Form X) : ℝ := triple μ A A A

def energy (A : Form X) (f : C(X, ℝ)) : ℝ :=
  ∫ p, f p.1 * A p * f p.2 ∂μ.prod μ

def Positive (A : Form X) : Prop := ∀ f, 0 ≤ energy μ A f

variable [IsFiniteMeasure μ]

theorem turn (A B C : Form X) : triple μ A B C = triple μ C A B := by
  have ha := (measurePreserving_prodAssoc μ μ μ).integral_comp' (walk A B C)
  have hs := (Measure.measurePreserving_swap (μ := μ) (ν := μ.prod μ)).integral_comp
    MeasurableEquiv.prodComm.measurableEmbedding
    (fun p : (X × X) × X => walk A B C (MeasurableEquiv.prodAssoc p))
  unfold triple
  rw [← ha, ← hs]
  refine integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
  change A (p.2.1,p.2.2) * B (p.2.2,p.1) * C (p.1,p.2.1) = _
  unfold walk
  ring

variable [CompactSpace X] [SecondCountableTopology X] [BorelSpace X]

theorem integrable_walk (A B C : Form X) :
    Integrable (walk A B C) (μ.prod (μ.prod μ)) := by
  apply Continuous.integrable_of_hasCompactSupport
  · unfold walk
    fun_prop
  · exact HasCompactSupport.of_compactSpace _

theorem add (A D B C : Form X) :
    triple μ (A+D) B C = triple μ A B C + triple μ D B C := by
  unfold triple
  rw [← integral_add (integrable_walk μ A B C) (integrable_walk μ D B C)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
  simp only [walk, ContinuousMap.add_apply, add_mul]

theorem sub (A D B C : Form X) :
    triple μ (A-D) B C = triple μ A B C - triple μ D B C := by
  unfold triple
  rw [← integral_sub (integrable_walk μ A B C) (integrable_walk μ D B C)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
  simp only [walk, ContinuousMap.sub_apply, sub_mul]

theorem bySections {B : Form X} (A : Form X) (hs : Sym B) :
    triple μ A B B = ∫ x, energy μ A (sectionAt B x) ∂μ := by
  rw [turn μ A B B]
  unfold triple
  rw [integral_prod _ (integrable_walk μ B A B)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  unfold energy
  refine integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
  change B (x,p.1) * A (p.1,p.2) * B (p.2,x) = B (x,p.1) * A p * B (x,p.2)
  rw [hs p.2 x]

variable {μ} {A B : Form X}

theorem Positive.test (h : Positive μ A) (hs : Sym B) : 0 ≤ triple μ A B B := by
  rw [bySections μ _ hs]
  exact integral_nonneg fun _ => h _

theorem orthogonal (hs : Sym B) (h : ∀ x, energy μ (A-B) (sectionAt B x) = 0) :
    triple μ A B B = cube μ B := by
  have hh := bySections μ (A-B) hs
  rw [sub, show (fun x => energy μ (A-B) (sectionAt B x)) = fun _ => 0 from funext h,
    integral_zero] at hh
  exact sub_eq_zero.mp hh

end TruthMines.Core.MeasureTheory.GaugeTheory.Observed
