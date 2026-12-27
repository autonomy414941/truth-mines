module

public import TruthMines.Core.MeasureTheory.GaugeTheory.ObservedBlockLoss
import Mathlib.Tactic

/-!
# Splitting both endpoints of an observed kernel

Use a continuous version of the conditional average Q. It suffices
to supply the kernel with its right endpoint averaged, and its
symmetric average over both endpoints. All four blocks, including
the orthogonality identities, are then determined.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.Core.MeasureTheory.GaugeTheory.Observed

open _root_.MeasureTheory SlabPowers DriftKernel

variable {X : Type*} [TopologicalSpace X] [T2Space X] [CompactSpace X]
  [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  (μ : Measure X) [IsProbabilityMeasure μ]

def revForm (A : Form X) : Form X :=
  ⟨fun p => A (p.2,p.1), by fun_prop⟩

omit [T2Space X] [CompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X] in
theorem revForm_apply (A : Form X) (x y : X) : revForm A (x,y) = A (y,x) := rfl

structure Cut (K : Form X) where
  Q : C(X, ℝ) →ₗ[ℝ] C(X, ℝ)
  adj : ∀ f g, dot μ (Q f) g = dot μ f (Q g)
  idem : ∀ f, Q (Q f) = Q f
  right : Form X
  visible : Form X
  first : ∀ x, sectionAt right x = Q (sectionAt K x)
  second : ∀ x, sectionAt visible x = Q (sectionAt (revForm right) x)
  sym : Sym K
  both : Sym visible

namespace Cut

variable {μ} {K : Form X} (c : Cut μ K)

def choose (i : Bool) (f : C(X, ℝ)) := if i then f - c.Q f else c.Q f

omit [T2Space X] [SecondCountableTopology X] in
theorem disjoint {i j : Bool} (h : i ≠ j) (f g : C(X, ℝ)) :
    dot μ (c.choose i f) (c.choose j g) = 0 := by
  cases i <;> cases j
  · contradiction
  · simp only [choose, Bool.false_eq_true, ↓reduceIte]
    rw [dot_comm, dot_sub, c.adj, c.idem, sub_self]
  · simp only [choose, Bool.false_eq_true, ↓reduceIte]
    rw [dot_sub, c.adj, c.idem, sub_self]
  · contradiction

def leftHalf (i : Bool) : Form X :=
  if i then K - revForm c.right else revForm c.right

def piece : Bool → Bool → Form X
  | false, false => c.visible
  | false, true => revForm c.right - c.visible
  | true, false => c.right - c.visible
  | true, true => K - revForm c.right - (c.right - c.visible)

omit [T2Space X] [CompactSpace X] [SecondCountableTopology X] [BorelSpace X] [IsProbabilityMeasure μ] in
theorem reverse (i j : Bool) (x y : X) : c.piece i j (x,y) = c.piece j i (y,x) := by
  cases i <;> cases j <;>
    simp only [piece, ContinuousMap.sub_apply, revForm_apply, c.both x y, c.sym x y]
  ring

omit [T2Space X] [CompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X] in
theorem section_sub (A B : Form X) (x : X) :
    sectionAt (A-B) x = sectionAt A x - sectionAt B x := rfl

omit [T2Space X] [CompactSpace X] [SecondCountableTopology X] [BorelSpace X] [IsProbabilityMeasure μ] in
theorem sections (i j : Bool) (x : X) :
    sectionAt (c.piece i j) x = c.choose j (sectionAt (c.leftHalf i) x) := by
  cases i <;> cases j <;>
    simp only [piece, leftHalf, choose, Bool.false_eq_true, ↓reduceIte, section_sub,
      map_sub, c.first, c.second]

theorem separated (i j k r : Bool) (h : j ≠ k) :
    join μ (c.piece i j) (c.piece k r) = 0 := by
  ext ⟨x,y⟩
  simp only [join_apply, ContinuousMap.zero_apply, fun z => c.reverse k r z y]
  change dot μ (sectionAt (c.piece i j) x) (sectionAt (c.piece r k) y) = 0
  rw [c.sections, c.sections, c.disjoint h]

def blocks : Blocks μ := ⟨c.piece, c.reverse, c.separated⟩

theorem row_eq (i : Bool) : c.blocks.row i = c.leftHalf i := by
  cases i <;> simp only [Blocks.row, blocks, piece, leftHalf, Bool.false_eq_true, ↓reduceIte] <;> abel

theorem whole : c.blocks.whole = K := by
  rw [Blocks.whole, c.row_eq, c.row_eq]
  simp only [leftHalf, Bool.false_eq_true, ↓reduceIte]
  abel

end Cut


end TruthMines.Core.MeasureTheory.GaugeTheory.Observed
