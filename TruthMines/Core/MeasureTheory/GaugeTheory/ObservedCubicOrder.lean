module

public import TruthMines.Core.MeasureTheory.GaugeTheory.ObservedTriangle
import Mathlib.Tactic

/-!
# Cubic order for signed kernels and conditional projections

Monotonicity of the scalar cubic trace extends to comparisons of
signed symmetric kernels in quadratic form order. A separate convex
inequality handles an orthogonal compression of a positive kernel.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.Core.MeasureTheory.GaugeTheory.Observed

open _root_.MeasureTheory

variable {X : Type*} [TopologicalSpace X] {A B : Form X}

theorem Sym.add (ha : Sym A) (hb : Sym B) : Sym (A+B) := by
  intro x y
  simp only [ContinuousMap.add_apply, ha x y, hb x y]

theorem Sym.sub (ha : Sym A) (hb : Sym B) : Sym (A-B) := by
  intro x y
  simp only [ContinuousMap.sub_apply, ha x y, hb x y]

variable [MeasurableSpace X] [CompactSpace X]
  [SecondCountableTopology X] [BorelSpace X]

variable (μ : Measure X) [IsFiniteMeasure μ]

theorem plus (K L B : Form X) :
    triple μ K (L+B) (L+B) =
      triple μ K L L + triple μ K L B + triple μ K B L + triple μ K B B := by
  rw [turn, add, turn μ L K (L+B), turn μ B K (L+B), add, add,
    turn μ L L K, turn μ B L K, turn μ L B K, turn μ B B K]
  ring

theorem minus (K L B : Form X) :
    triple μ K (L-B) (L-B) =
      triple μ K L L - triple μ K L B - triple μ K B L + triple μ K B B := by
  rw [turn, sub, turn μ L K (L-B), turn μ B K (L-B), sub, sub,
    turn μ L L K, turn μ B L K, turn μ L B K, turn μ B B K]
  ring

theorem signed_identity (A B : Form X) :
    triple μ (A-B) (A+B) (A+B) + triple μ (A-B) A A + triple μ (A-B) B B =
      2 * (cube μ A - cube μ B) := by
  rw [plus, sub, sub, sub, sub]
  rw [turn μ A B A, turn μ A A B, turn μ B A B, turn μ B B A]
  unfold cube
  ring

theorem positive_identity (A B : Form X) :
    triple μ A (A-B) (A-B) + 2 * triple μ B (A-B) (A-B) =
      cube μ A + 2 * cube μ B - 3 * triple μ A B B := by
  rw [minus, minus]
  rw [turn μ A B A, turn μ A A B, turn μ B A B, turn μ B B A]
  unfold cube
  ring

variable {μ}

theorem order (ha : Sym A) (hb : Sym B) (h : Positive μ (A-B)) :
    cube μ B ≤ cube μ A := by
  linarith only [signed_identity μ A B, h.test ha, h.test hb, h.test (ha.add hb)]

theorem tangent (ha : Sym A) (hb : Sym B) (h : Positive μ A) (k : Positive μ B) :
    3 * triple μ A B B ≤ cube μ A + 2 * cube μ B := by
  linarith only [positive_identity μ A B, h.test (ha.sub hb), k.test (ha.sub hb)]

theorem projected (ha : Sym A) (hb : Sym B) (h : Positive μ A) (k : Positive μ B)
    (cal : ∀ x, energy μ (A-B) (sectionAt B x) = 0) :
    cube μ B ≤ cube μ A := by
  linarith only [tangent ha hb h k, orthogonal hb cal]

theorem comparison {S : Form X} (ha : Sym A) (hb : Sym B) (hs : Sym S)
    (h : Positive μ A) (k : Positive μ B)
    (cal : ∀ x, energy μ (A-B) (sectionAt B x) = 0)
    (dom : Positive μ (B-S)) : cube μ S ≤ cube μ A :=
  (order hb hs dom).trans (projected ha hb h k cal)

end TruthMines.Core.MeasureTheory.GaugeTheory.Observed
