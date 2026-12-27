module

public import TruthMines.Core.MeasureTheory.GaugeTheory.ObservedTrialResidual
import Mathlib.Tactic

/-!
# The visible and hidden blocks of a kernel

Index false is the range of observation and true its orthogonal
complement. Matched middle indices are enforced by orthogonality
under the integral. Neither the rows nor the off-diagonal blocks
are assumed symmetric.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.Core.MeasureTheory.GaugeTheory.Observed

open _root_.MeasureTheory SlabPowers DriftKernel

variable {X : Type*} [TopologicalSpace X] [T2Space X] [CompactSpace X]
  [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  (μ : Measure X) [IsProbabilityMeasure μ]

omit [T2Space X] in
theorem reverse_sections (A B C : Form X) (hs : ∀ x y, B (x,y) = C (y,x)) :
    triple μ A B C = ∫ x, energy μ A (sectionAt C x) ∂μ := by
  rw [turn]
  unfold triple
  rw [integral_prod _ (integrable_walk μ C A B)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  unfold energy
  refine integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
  change C (x,p.1) * A (p.1,p.2) * B (p.2,x) = C (x,p.1) * A p * C (x,p.2)
  rw [hs p.2 x]

theorem incompatible {A B : Form X} (h : join μ A B = 0) (C : Form X) :
    triple μ A B C = 0 := by
  rw [turn, triangle_integral, h]
  simp only [join_apply, ContinuousMap.zero_apply, mul_zero, integral_zero]

omit [T2Space X] in
theorem tri_second (A B C D : Form X) :
    triple μ A (B+C) D = triple μ A B D + triple μ A C D := by
  rw [turn, turn, add, turn μ B D A, turn μ C D A]

omit [T2Space X] in
theorem tri_last (A B C D : Form X) :
    triple μ A B (C+D) = triple μ A B C + triple μ A B D := by
  rw [turn, add, turn μ A B C, turn μ A B D]

structure Blocks where
  part : Bool → Bool → Form X
  symm : ∀ i j x y, part i j (x,y) = part j i (y,x)
  ortho : ∀ i j k r, j ≠ k → join μ (part i j) (part k r) = 0

namespace Blocks

variable {μ} (b : Blocks μ)

def row (i : Bool) := b.part i false + b.part i true

def col (j : Bool) := b.part false j + b.part true j

def whole := b.row false + b.row true

theorem by_col : b.whole = b.col false + b.col true := by
  unfold whole row col
  abel

theorem row_col (i : Bool) (x y : X) : b.row i (x,y) = b.col i (y,x) := by
  simp only [row, col, ContinuousMap.add_apply, b.symm i false x y, b.symm i true x y]

theorem diagonal (i : Bool) : Sym (b.part i i) := b.symm i i

theorem mismatch (i j k r : Bool) (h : j ≠ k) (C : Form X) :
    triple μ (b.part i j) (b.part k r) C = 0 :=
  incompatible μ (b.ortho i j k r h) C

theorem next (i j k : Bool) (C : Form X) :
    triple μ (b.row i) (b.part j k) C = triple μ (b.part i j) (b.part j k) C := by
  cases j
  · rw [row,add,b.mismatch _ _ _ _ (by decide : true ≠ false), add_zero]
  · rw [row,add,b.mismatch _ _ _ _ (by decide : false ≠ true), zero_add]

theorem follow (i j : Bool) (C : Form X) :
    triple μ (b.row i) (b.row j) C = triple μ (b.part i j) (b.row j) C := by
  rw [show b.row j = b.part j false + b.part j true from rfl, tri_second, b.next, b.next,
    ← tri_second]

theorem cycle (i j k : Bool) :
    triple μ (b.row i) (b.row j) (b.row k) =
    triple μ (b.part i j) (b.part j k) (b.part k i) := by
  rw [b.follow, turn, b.next, turn, b.next, turn]

theorem unmatched (i j : Bool) (h : i ≠ j) (C : Form X) :
    triple μ (b.col i) (b.row j) C = 0 := by
  simp only [col, row, add, tri_second, b.mismatch _ i j _ h, add_zero]

theorem defect_integral (i : Bool) :
    triple μ (b.row i) b.whole b.whole =
    ∫ x, energy μ b.whole (sectionAt (b.row i) x) ∂μ := by
  have hx (x y : X) : b.col i (x,y) = b.row i (y,x) := (b.row_col i y x).symm
  rw [← reverse_sections μ b.whole (b.col i) (b.row i) hx,
    turn, turn μ b.whole (b.col i) (b.row i), turn μ (b.row i) b.whole (b.col i)]
  nth_rw 1 [b.by_col]
  cases i
  · rw [add,b.unmatched _ _ (by decide : true ≠ false), add_zero]
  · rw [add,b.unmatched _ _ (by decide : false ≠ true), zero_add]

end Blocks


end TruthMines.Core.MeasureTheory.GaugeTheory.Observed
